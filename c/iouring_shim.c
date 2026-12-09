// Thin Lean FFI shim over liburing.
//
// Conventions:
// - A `Ring` is a Lean external object owning a heap-allocated `ring_t`.
// - liburing returns `-errno` on failure; we turn that into a Lean `IO.Error`.
// - SQE pointers never escape to Lean: each `prep*` call grabs an SQE, fills it
//   and returns, because SQE pointers are only valid until the next submit.
//   If the submission queue is full, `prep*` submits pending SQEs first
//   (except in the middle of a linked chain, which would split the chain).
// - Every SQE carries a heap-allocated `op_t` as its kernel `user_data`. The
//   record holds the caller's `userData` plus references to any Lean objects
//   the kernel reads or writes (buffers, paths) and any C memory it needs
//   (iovecs), so all of it stays alive until the matching CQE has been reaped.
// - A ring is NOT thread-safe; callers must not use one ring from several
//   threads concurrently.

#include <errno.h>
#include <fcntl.h>
#include <limits.h>
#include <pthread.h>
#include <stddef.h>
#include <stdlib.h>
#include <sys/uio.h>
#include <lean/lean.h>
#include <liburing.h>

// Lean's `Statx.ofBytes?` decodes `struct statx` at these offsets.
_Static_assert(sizeof(struct statx) == 256, "statx size");
_Static_assert(offsetof(struct statx, stx_mode) == 28, "statx layout");
_Static_assert(offsetof(struct statx, stx_ino) == 32, "statx layout");
_Static_assert(offsetof(struct statx, stx_size) == 40, "statx layout");
_Static_assert(offsetof(struct statx, stx_atime) == 64, "statx layout");
_Static_assert(offsetof(struct statx, stx_mtime) == 112, "statx layout");
_Static_assert(offsetof(struct statx, stx_dev_minor) == 140, "statx layout");

// What a completion hands back in `Cqe.buffers`, and how to fix up sizes.
enum {
  OP_PLAIN,   // nothing returned
  OP_READ,    // obj: ByteArray, size := res
  OP_WRITE,   // obj: ByteArray, returned unchanged
  OP_READV,   // obj: Array ByteArray, res distributed over iov lengths
  OP_WRITEV,  // obj: Array ByteArray, returned unchanged
  OP_STATX,   // obj: ByteArray holding a struct statx, size := sizeof on success
};

typedef struct {
  uint64_t user_data;  // caller-visible user data
  uint8_t kind;        // OP_*
  lean_object *obj;    // owned; returned in Cqe.buffers (per `kind`), or NULL
  lean_object *keep;   // owned; only kept alive while in flight (paths), or NULL
  struct iovec *iov;   // owned; for vectored ops
  unsigned niov;
} op_t;

typedef struct {
  struct io_uring ring;
  size_t inflight;     // ops prepared but not yet completed
  uint8_t chain_open;  // last prepared SQE has IOSQE_IO_LINK / IOSQE_IO_HARDLINK
} ring_t;

// SQE flags accepted from Lean. Others are rejected until their prerequisites
// are bound: FIXED_FILE (registered files), BUFFER_SELECT (provided buffers),
// CQE_SKIP_SUCCESS (would leave op records without a completion to free them).
#define ALLOWED_SQE_FLAGS (IOSQE_IO_DRAIN | IOSQE_IO_LINK | IOSQE_IO_HARDLINK | IOSQE_ASYNC)
#define LINK_FLAGS (IOSQE_IO_LINK | IOSQE_IO_HARDLINK)

static lean_external_class *g_ring_class = NULL;
static pthread_once_t g_ring_class_once = PTHREAD_ONCE_INIT;

static void op_release(op_t *op) {
  if (op->obj) lean_dec(op->obj);
  if (op->keep) lean_dec(op->keep);
  free(op->iov);
  free(op);
}

// Before freeing the ring, every in-flight op must complete: the kernel may
// still be writing into a buffer we hold. Cancel them all and drain the CQ.
static void ring_finalize(void *p) {
  ring_t *r = (ring_t *)p;
  if (r->inflight > 0) {
    struct io_uring_sqe *sqe = io_uring_get_sqe(&r->ring);
    if (!sqe) {
      io_uring_submit(&r->ring);
      sqe = io_uring_get_sqe(&r->ring);
    }
    if (sqe) {
      io_uring_prep_cancel64(sqe, 0, IORING_ASYNC_CANCEL_ANY);
      io_uring_sqe_set_data(sqe, NULL);  // internal: no op record
    }
    io_uring_submit(&r->ring);
    while (r->inflight > 0) {
      struct io_uring_cqe *cqe;
      int e = io_uring_wait_cqe(&r->ring, &cqe);
      if (e == -EINTR) continue;
      if (e < 0) {
        // Cannot prove the kernel is done with our buffers: leak them (and the
        // ring mapping) rather than risk the kernel writing into freed memory.
        return;
      }
      op_t *op = (op_t *)io_uring_cqe_get_data(cqe);
      if (op && !(cqe->flags & IORING_CQE_F_MORE)) {
        op_release(op);
        r->inflight--;
      }
      io_uring_cqe_seen(&r->ring, cqe);
    }
  }
  io_uring_queue_exit(&r->ring);
  free(r);
}

static void ring_foreach(void *p, b_lean_obj_arg f) { (void)p; (void)f; }

// Registered lazily rather than via a Lean `initialize` block, which would run
// (and fail to find this symbol) when the compiler imports the module.
static void register_ring_class(void) {
  g_ring_class = lean_register_external_class(ring_finalize, ring_foreach);
}

static inline ring_t *ring_of(b_lean_obj_arg o) {
  return (ring_t *)lean_get_external_data(o);
}

static inline lean_obj_res io_errno(int err) {
  return lean_io_result_mk_error(lean_decode_io_error(err, NULL));
}

static inline lean_obj_res io_unit(void) {
  return lean_io_result_mk_ok(lean_box(0));
}

/* ---------- op records and SQE acquisition ---------- */

// Takes ownership of `obj` and `keep` (either may be NULL); releases them on failure.
static op_t *op_new(uint64_t user_data, uint8_t kind, lean_object *obj, lean_object *keep,
                    lean_object **err) {
  op_t *op = malloc(sizeof *op);
  if (!op) {
    if (obj) lean_dec(obj);
    if (keep) lean_dec(keep);
    *err = io_errno(ENOMEM);
    return NULL;
  }
  *op = (op_t){ user_data, kind, obj, keep, NULL, 0 };
  return op;
}

// Get an SQE for `op` with `sqe_flags` set and the record attached.
// Takes ownership of `op`; releases it and stores an IO error on failure.
static struct io_uring_sqe *op_sqe(ring_t *r, op_t *op, uint8_t sqe_flags, lean_object **err) {
  if (sqe_flags & ~ALLOWED_SQE_FLAGS) {
    op_release(op);
    *err = io_errno(EINVAL);
    return NULL;
  }
  struct io_uring_sqe *sqe = io_uring_get_sqe(&r->ring);
  if (!sqe) {
    if (r->chain_open) {
      // Flushing now would submit a linked chain without its tail.
      op_release(op);
      *err = io_errno(EBUSY);
      return NULL;
    }
    int n = io_uring_submit(&r->ring);
    if (n < 0) {
      op_release(op);
      *err = io_errno(-n);
      return NULL;
    }
    sqe = io_uring_get_sqe(&r->ring);
    if (!sqe) {
      op_release(op);
      *err = io_errno(EBUSY);
      return NULL;
    }
  }
  // io_uring_prep_* helpers leave user_data and flags alone, so set them up front.
  io_uring_sqe_set_data(sqe, op);
  io_uring_sqe_set_flags(sqe, sqe_flags);
  r->chain_open = (sqe_flags & LINK_FLAGS) != 0;
  r->inflight++;
  return sqe;
}

/* ---------- read buffers ---------- */

// A buffer the kernel may write `n` bytes into: `b` itself if we hold its only
// reference and it is large enough, otherwise a fresh one. Consumes `b`.
static lean_object *read_buf(lean_object *b, size_t n) {
  if (!lean_is_exclusive(b) || lean_sarray_capacity(b) < n) {
    lean_dec(b);
    b = lean_alloc_sarray(1, 0, n);
  }
  lean_sarray_set_size(b, 0);
  return b;
}

/* ---------- completions ---------- */

static lean_object *array1(lean_object *x) {
  lean_object *a = lean_alloc_array(1, 1);
  lean_array_cptr(a)[0] = x;
  return a;
}

// Cqe := { buffers : Array ByteArray, userData : UInt64, res : Int32, flags : UInt32 }
// Object fields come first, then scalars largest-first.
static lean_obj_res mk_cqe(uint64_t user_data, int32_t res, uint32_t flags, lean_object *buffers) {
  const unsigned base = sizeof(void *);
  lean_object *o = lean_alloc_ctor(0, 1, sizeof(uint64_t) + 2 * sizeof(uint32_t));
  lean_ctor_set(o, 0, buffers);
  lean_ctor_set_uint64(o, base, user_data);
  lean_ctor_set_uint32(o, base + sizeof(uint64_t), (uint32_t)res);
  lean_ctor_set_uint32(o, base + sizeof(uint64_t) + sizeof(uint32_t), flags);
  return o;
}

// Move the op's returned object into a `Cqe.buffers` array, fixing up sizes.
static lean_object *take_buffers(op_t *op, int32_t res) {
  lean_object *obj = op->obj;
  op->obj = NULL;
  switch (op->kind) {
  case OP_READ:
    if (res > 0) lean_sarray_set_size(obj, (size_t)res);
    return array1(obj);
  case OP_STATX:
    if (res == 0) lean_sarray_set_size(obj, sizeof(struct statx));
    return array1(obj);
  case OP_WRITE:
    return array1(obj);
  case OP_READV: {
    size_t left = res > 0 ? (size_t)res : 0;
    for (unsigned i = 0; i < op->niov; i++) {
      size_t n = op->iov[i].iov_len < left ? op->iov[i].iov_len : left;
      lean_sarray_set_size(lean_array_cptr(obj)[i], n);
      left -= n;
    }
    return obj;
  }
  case OP_WRITEV:
    return obj;
  default:
    if (obj) lean_dec(obj);
    return lean_mk_empty_array();
  }
}

// Turn a reaped CQE into a Lean `Cqe`, retiring its op record unless more
// CQEs will follow for it (multishot). Returns NULL for internal CQEs.
static lean_object *reap(ring_t *r, struct io_uring_cqe *cqe) {
  op_t *op = (op_t *)io_uring_cqe_get_data(cqe);
  if (!op) return NULL;
  if (cqe->flags & IORING_CQE_F_MORE)
    return mk_cqe(op->user_data, cqe->res, cqe->flags, lean_mk_empty_array());
  lean_object *res = mk_cqe(op->user_data, cqe->res, cqe->flags, take_buffers(op, cqe->res));
  op_release(op);
  r->inflight--;
  return res;
}

/* ---------- setup ---------- */

// Ring.init (entries : UInt32) (flags : UInt32) : IO Ring
LEAN_EXPORT lean_obj_res lean_io_uring_queue_init(uint32_t entries, uint32_t flags, lean_obj_arg w) {
  pthread_once(&g_ring_class_once, register_ring_class);
  ring_t *r = malloc(sizeof *r);
  if (!r) return io_errno(ENOMEM);
  r->inflight = 0;
  r->chain_open = 0;
  int e = io_uring_queue_init(entries, &r->ring, flags);
  if (e < 0) {
    free(r);
    return io_errno(-e);
  }
  return lean_io_result_mk_ok(lean_alloc_external(g_ring_class, r));
}

/* ---------- prep ---------- */

#define BEGIN(kind, obj, keep)                                           \
  lean_object *err;                                                      \
  op_t *op = op_new(user_data, (kind), (obj), (keep), &err);             \
  if (!op) return err;

#define SQE()                                                            \
  struct io_uring_sqe *sqe = op_sqe(ring_of(rg), op, sqe_flags, &err);   \
  if (!sqe) return err;

// Ring.prepNop (ring : @& Ring) (userData : UInt64) (sqeFlags : UInt8) : IO Unit
LEAN_EXPORT lean_obj_res lean_io_uring_prep_nop(b_lean_obj_arg rg, uint64_t user_data,
                                                uint8_t sqe_flags, lean_obj_arg w) {
  BEGIN(OP_PLAIN, NULL, NULL)
  SQE()
  io_uring_prep_nop(sqe);
  return io_unit();
}

// Ring.prepRead (ring : @& Ring) (fd : Int32) (buf : ByteArray) (nbytes : UInt32)
//   (offset : UInt64) (userData : UInt64) (sqeFlags : UInt8) : IO Unit
LEAN_EXPORT lean_obj_res lean_io_uring_prep_read(b_lean_obj_arg rg, uint32_t fd, lean_obj_arg buf,
                                                 uint32_t nbytes, uint64_t offset,
                                                 uint64_t user_data, uint8_t sqe_flags,
                                                 lean_obj_arg w) {
  buf = read_buf(buf, nbytes);
  BEGIN(OP_READ, buf, NULL)
  SQE()
  io_uring_prep_read(sqe, (int32_t)fd, lean_sarray_cptr(buf), nbytes, offset);
  return io_unit();
}

// Ring.prepWrite (ring : @& Ring) (fd : Int32) (buf : ByteArray) (offset : UInt64)
//   (userData : UInt64) (sqeFlags : UInt8) : IO Unit
LEAN_EXPORT lean_obj_res lean_io_uring_prep_write(b_lean_obj_arg rg, uint32_t fd, lean_obj_arg buf,
                                                  uint64_t offset, uint64_t user_data,
                                                  uint8_t sqe_flags, lean_obj_arg w) {
  BEGIN(OP_WRITE, buf, NULL)
  SQE()
  io_uring_prep_write(sqe, (int32_t)fd, lean_sarray_cptr(buf),
                      (unsigned)lean_sarray_size(buf), offset);
  return io_unit();
}

// Ring.prepReadv (ring : @& Ring) (fd : Int32) (bufs : Array ByteArray) (lens : @& Array UInt32)
//   (offset : UInt64) (userData : UInt64) (sqeFlags : UInt8) : IO Unit
// Buffer i receives up to lens[i] bytes; each is reused under the same rule as prepRead.
LEAN_EXPORT lean_obj_res lean_io_uring_prep_readv(b_lean_obj_arg rg, uint32_t fd, lean_obj_arg bufs,
                                                  b_lean_obj_arg lens, uint64_t offset,
                                                  uint64_t user_data, uint8_t sqe_flags,
                                                  lean_obj_arg w) {
  size_t n = lean_array_size(bufs);
  if (n != lean_array_size(lens) || n > IOV_MAX) {
    lean_dec(bufs);
    return io_errno(EINVAL);
  }
  struct iovec *iov = malloc((n ? n : 1) * sizeof *iov);
  if (!iov) {
    lean_dec(bufs);
    return io_errno(ENOMEM);
  }
  lean_object *out = lean_alloc_array(n, n);
  // Steal elements from an unshared input array so they can stay exclusive.
  int steal = lean_is_exclusive(bufs);
  for (size_t i = 0; i < n; i++) {
    lean_object *b = lean_array_get_core(bufs, i);
    if (steal) lean_array_cptr(bufs)[i] = lean_box(0);
    else lean_inc(b);
    size_t len = lean_unbox_uint32(lean_array_get_core(lens, i));
    b = read_buf(b, len);
    lean_array_cptr(out)[i] = b;
    iov[i] = (struct iovec){ lean_sarray_cptr(b), len };
  }
  lean_dec(bufs);
  BEGIN(OP_READV, out, NULL)
  op->iov = iov;
  op->niov = (unsigned)n;
  SQE()
  io_uring_prep_readv(sqe, (int32_t)fd, iov, (unsigned)n, offset);
  return io_unit();
}

// Ring.prepWritev (ring : @& Ring) (fd : Int32) (bufs : Array ByteArray) (offset : UInt64)
//   (userData : UInt64) (sqeFlags : UInt8) : IO Unit
LEAN_EXPORT lean_obj_res lean_io_uring_prep_writev(b_lean_obj_arg rg, uint32_t fd, lean_obj_arg bufs,
                                                   uint64_t offset, uint64_t user_data,
                                                   uint8_t sqe_flags, lean_obj_arg w) {
  size_t n = lean_array_size(bufs);
  if (n > IOV_MAX) {
    lean_dec(bufs);
    return io_errno(EINVAL);
  }
  struct iovec *iov = malloc((n ? n : 1) * sizeof *iov);
  if (!iov) {
    lean_dec(bufs);
    return io_errno(ENOMEM);
  }
  for (size_t i = 0; i < n; i++) {
    lean_object *b = lean_array_get_core(bufs, i);
    iov[i] = (struct iovec){ lean_sarray_cptr(b), lean_sarray_size(b) };
  }
  BEGIN(OP_WRITEV, bufs, NULL)
  op->iov = iov;
  op->niov = (unsigned)n;
  SQE()
  io_uring_prep_writev(sqe, (int32_t)fd, iov, (unsigned)n, offset);
  return io_unit();
}

// Ring.prepFsync (ring : @& Ring) (fd : Int32) (fsyncFlags : UInt32)
//   (userData : UInt64) (sqeFlags : UInt8) : IO Unit
LEAN_EXPORT lean_obj_res lean_io_uring_prep_fsync(b_lean_obj_arg rg, uint32_t fd, uint32_t fsync_flags,
                                                  uint64_t user_data, uint8_t sqe_flags,
                                                  lean_obj_arg w) {
  BEGIN(OP_PLAIN, NULL, NULL)
  SQE()
  io_uring_prep_fsync(sqe, (int32_t)fd, fsync_flags);
  return io_unit();
}

// Ring.prepFallocate (ring : @& Ring) (fd : Int32) (mode : UInt32) (offset len : UInt64)
//   (userData : UInt64) (sqeFlags : UInt8) : IO Unit
LEAN_EXPORT lean_obj_res lean_io_uring_prep_fallocate(b_lean_obj_arg rg, uint32_t fd, uint32_t mode,
                                                      uint64_t offset, uint64_t len,
                                                      uint64_t user_data, uint8_t sqe_flags,
                                                      lean_obj_arg w) {
  BEGIN(OP_PLAIN, NULL, NULL)
  SQE()
  io_uring_prep_fallocate(sqe, (int32_t)fd, (int)mode, offset, len);
  return io_unit();
}

// Ring.prepStatx (ring : @& Ring) (dirfd : Int32) (path : String) (flags mask : UInt32)
//   (userData : UInt64) (sqeFlags : UInt8) : IO Unit
// The completion's buffer holds a `struct statx` (decode with `Statx.ofBytes?`).
LEAN_EXPORT lean_obj_res lean_io_uring_prep_statx(b_lean_obj_arg rg, uint32_t dirfd, lean_obj_arg path,
                                                  uint32_t flags, uint32_t mask,
                                                  uint64_t user_data, uint8_t sqe_flags,
                                                  lean_obj_arg w) {
  lean_object *buf = lean_alloc_sarray(1, 0, sizeof(struct statx));
  BEGIN(OP_STATX, buf, path)
  SQE()
  io_uring_prep_statx(sqe, (int32_t)dirfd, lean_string_cstr(path), (int)flags, mask,
                      (struct statx *)lean_sarray_cptr(buf));
  return io_unit();
}

// Ring.prepOpenat (ring : @& Ring) (dirfd : Int32) (path : String) (flags mode : UInt32)
//   (userData : UInt64) (sqeFlags : UInt8) : IO Unit
LEAN_EXPORT lean_obj_res lean_io_uring_prep_openat(b_lean_obj_arg rg, uint32_t dirfd, lean_obj_arg path,
                                                   uint32_t flags, uint32_t mode,
                                                   uint64_t user_data, uint8_t sqe_flags,
                                                   lean_obj_arg w) {
  BEGIN(OP_PLAIN, NULL, path)
  SQE()
  io_uring_prep_openat(sqe, (int32_t)dirfd, lean_string_cstr(path), (int)flags, (mode_t)mode);
  return io_unit();
}

// Ring.prepClose (ring : @& Ring) (fd : Int32) (userData : UInt64) (sqeFlags : UInt8) : IO Unit
LEAN_EXPORT lean_obj_res lean_io_uring_prep_close(b_lean_obj_arg rg, uint32_t fd, uint64_t user_data,
                                                  uint8_t sqe_flags, lean_obj_arg w) {
  BEGIN(OP_PLAIN, NULL, NULL)
  SQE()
  io_uring_prep_close(sqe, (int32_t)fd);
  return io_unit();
}

/* ---------- submit / complete ---------- */

// Ring.submit (ring : @& Ring) : IO UInt32
LEAN_EXPORT lean_obj_res lean_io_uring_submit(b_lean_obj_arg rg, lean_obj_arg w) {
  ring_t *r = ring_of(rg);
  int n = io_uring_submit(&r->ring);
  if (n < 0) return io_errno(-n);
  r->chain_open = 0;
  return lean_io_result_mk_ok(lean_box_uint32((uint32_t)n));
}

// Ring.submitAndWait (ring : @& Ring) (waitNr : UInt32) : IO UInt32
LEAN_EXPORT lean_obj_res lean_io_uring_submit_and_wait(b_lean_obj_arg rg, uint32_t wait_nr, lean_obj_arg w) {
  ring_t *r = ring_of(rg);
  int n = io_uring_submit_and_wait(&r->ring, wait_nr);
  if (n < 0) return io_errno(-n);
  r->chain_open = 0;
  return lean_io_result_mk_ok(lean_box_uint32((uint32_t)n));
}

// Ring.waitCqe (ring : @& Ring) : IO Cqe   -- blocks; consumes the CQE
LEAN_EXPORT lean_obj_res lean_io_uring_wait_cqe(b_lean_obj_arg rg, lean_obj_arg w) {
  ring_t *r = ring_of(rg);
  for (;;) {
    struct io_uring_cqe *cqe;
    int e = io_uring_wait_cqe(&r->ring, &cqe);
    if (e < 0) return io_errno(-e);
    lean_object *res = reap(r, cqe);
    io_uring_cqe_seen(&r->ring, cqe);
    if (res) return lean_io_result_mk_ok(res);
  }
}

// Ring.peekCqe (ring : @& Ring) : IO (Option Cqe)   -- non-blocking
LEAN_EXPORT lean_obj_res lean_io_uring_peek_cqe(b_lean_obj_arg rg, lean_obj_arg w) {
  ring_t *r = ring_of(rg);
  for (;;) {
    struct io_uring_cqe *cqe;
    int e = io_uring_peek_cqe(&r->ring, &cqe);
    if (e == -EAGAIN) return lean_io_result_mk_ok(lean_box(0));
    if (e < 0) return io_errno(-e);
    lean_object *res = reap(r, cqe);
    io_uring_cqe_seen(&r->ring, cqe);
    if (res) {
      lean_object *some = lean_alloc_ctor(1, 1, 0);
      lean_ctor_set(some, 0, res);
      return lean_io_result_mk_ok(some);
    }
  }
}

// Ring.inflight (ring : @& Ring) : IO USize -- ops prepared but not yet reaped
LEAN_EXPORT lean_obj_res lean_io_uring_inflight(b_lean_obj_arg rg, lean_obj_arg w) {
  return lean_io_result_mk_ok(lean_box_usize(ring_of(rg)->inflight));
}

// Cqe.check helper: res < 0 → IO error from errno, else the result.
LEAN_EXPORT lean_obj_res lean_io_uring_check_res(uint32_t res, lean_obj_arg w) {
  int32_t r = (int32_t)res;
  if (r < 0) return io_errno(-r);
  return lean_io_result_mk_ok(lean_box_uint32((uint32_t)r));
}

// liburing version the shim was compiled against.
LEAN_EXPORT uint32_t lean_io_uring_major_version(lean_obj_arg unit) { return IO_URING_VERSION_MAJOR; }
LEAN_EXPORT uint32_t lean_io_uring_minor_version(lean_obj_arg unit) { return IO_URING_VERSION_MINOR; }
