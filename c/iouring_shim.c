// Thin Lean FFI shim over liburing.
//
// Conventions:
// - A `Ring` is a Lean external object owning a heap-allocated `ring_t`.
// - liburing returns `-errno` on failure; we turn that into a Lean `IO.Error`.
// - SQE pointers never escape to Lean: each `prep*` call grabs an SQE, fills it
//   and returns, because SQE pointers are only valid until the next submit.
//   If the submission queue is full, `prep*` submits pending SQEs first.
// - Every SQE carries a heap-allocated `op_t` as its kernel `user_data`. The
//   record holds the caller's `userData` plus a reference to any Lean object
//   the kernel reads or writes (buffers, paths), so that object stays alive
//   until the matching CQE has been reaped.
// - A ring is NOT thread-safe; callers must not use one ring from several
//   threads concurrently.

#include <errno.h>
#include <fcntl.h>
#include <pthread.h>
#include <stdlib.h>
#include <lean/lean.h>
#include <liburing.h>

typedef struct {
  uint64_t user_data;  // caller-visible user data
  lean_object *obj;    // owned reference kept alive while in flight, or NULL
  uint8_t return_obj;  // hand `obj` back to Lean in `Cqe.buffer`
  uint8_t is_read;     // `obj` is a ByteArray the kernel reads into
} op_t;

typedef struct {
  struct io_uring ring;
  size_t inflight;     // ops prepared but not yet completed
} ring_t;

static lean_external_class *g_ring_class = NULL;
static pthread_once_t g_ring_class_once = PTHREAD_ONCE_INIT;

static void op_release(op_t *op) {
  if (op->obj) lean_dec(op->obj);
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

// Get an SQE, submitting pending ones first if the queue is full.
// Returns NULL and sets *err (positive errno) on failure.
static struct io_uring_sqe *get_sqe(ring_t *r, int *err) {
  struct io_uring_sqe *sqe = io_uring_get_sqe(&r->ring);
  if (sqe) return sqe;
  int n = io_uring_submit(&r->ring);
  if (n < 0) { *err = -n; return NULL; }
  sqe = io_uring_get_sqe(&r->ring);
  if (!sqe) *err = EBUSY;
  return sqe;
}

// Allocate an op record and an SQE. Takes ownership of `obj` (may be NULL):
// on failure it is released and an IO error is stored in *res.
static struct io_uring_sqe *begin_op(ring_t *r, uint64_t user_data, lean_object *obj,
                                     uint8_t return_obj, uint8_t is_read,
                                     lean_object **res) {
  op_t *op = malloc(sizeof *op);
  if (!op) {
    if (obj) lean_dec(obj);
    *res = io_errno(ENOMEM);
    return NULL;
  }
  *op = (op_t){ user_data, obj, return_obj, is_read };
  int err = 0;
  struct io_uring_sqe *sqe = get_sqe(r, &err);
  if (!sqe) {
    op_release(op);
    *res = io_errno(err);
    return NULL;
  }
  // io_uring_prep_* helpers leave user_data alone, so it can be set up front.
  sqe->user_data = (uint64_t)(uintptr_t)op;
  r->inflight++;
  return sqe;
}

// Cqe := { buffer : Option ByteArray, userData : UInt64, res : Int32, flags : UInt32 }
// Object fields come first, then scalars largest-first.
static lean_obj_res mk_cqe(uint64_t user_data, int32_t res, uint32_t flags, lean_object *buffer) {
  lean_object *opt;
  if (buffer) {
    opt = lean_alloc_ctor(1, 1, 0);
    lean_ctor_set(opt, 0, buffer);
  } else {
    opt = lean_box(0);
  }
  const unsigned base = sizeof(void *);
  lean_object *o = lean_alloc_ctor(0, 1, sizeof(uint64_t) + 2 * sizeof(uint32_t));
  lean_ctor_set(o, 0, opt);
  lean_ctor_set_uint64(o, base, user_data);
  lean_ctor_set_uint32(o, base + sizeof(uint64_t), (uint32_t)res);
  lean_ctor_set_uint32(o, base + sizeof(uint64_t) + sizeof(uint32_t), flags);
  return o;
}

// Turn a reaped CQE into a Lean `Cqe`, retiring its op record unless more
// CQEs will follow for it (multishot). Returns NULL for internal CQEs.
static lean_object *reap(ring_t *r, struct io_uring_cqe *cqe) {
  op_t *op = (op_t *)io_uring_cqe_get_data(cqe);
  if (!op) return NULL;
  int more = (cqe->flags & IORING_CQE_F_MORE) != 0;
  lean_object *buffer = NULL;
  if (!more) {
    if (op->is_read && cqe->res > 0) lean_sarray_set_size(op->obj, (size_t)cqe->res);
    if (op->return_obj) {
      buffer = op->obj;     // transfer our reference to the Cqe
      op->obj = NULL;
    }
    lean_object *res = mk_cqe(op->user_data, cqe->res, cqe->flags, buffer);
    op_release(op);
    r->inflight--;
    return res;
  }
  if (op->return_obj && op->obj) {
    lean_inc(op->obj);
    buffer = op->obj;
  }
  return mk_cqe(op->user_data, cqe->res, cqe->flags, buffer);
}

// Ring.init (entries : UInt32) (flags : UInt32) : IO Ring
LEAN_EXPORT lean_obj_res lean_io_uring_queue_init(uint32_t entries, uint32_t flags, lean_obj_arg w) {
  pthread_once(&g_ring_class_once, register_ring_class);
  ring_t *r = malloc(sizeof *r);
  if (!r) return io_errno(ENOMEM);
  r->inflight = 0;
  int e = io_uring_queue_init(entries, &r->ring, flags);
  if (e < 0) {
    free(r);
    return io_errno(-e);
  }
  return lean_io_result_mk_ok(lean_alloc_external(g_ring_class, r));
}

// Ring.prepNop (ring : @& Ring) (userData : UInt64) : IO Unit
LEAN_EXPORT lean_obj_res lean_io_uring_prep_nop(b_lean_obj_arg rg, uint64_t user_data, lean_obj_arg w) {
  lean_object *err;
  struct io_uring_sqe *sqe = begin_op(ring_of(rg), user_data, NULL, 0, 0, &err);
  if (!sqe) return err;
  io_uring_prep_nop(sqe);
  return io_unit();
}

// Ring.prepRead (ring : @& Ring) (fd : Int32) (buf : ByteArray) (nbytes : UInt32)
//   (offset : UInt64) (userData : UInt64) : IO Unit
// Reuses `buf` if it is unshared and large enough, otherwise allocates a new one.
LEAN_EXPORT lean_obj_res lean_io_uring_prep_read(b_lean_obj_arg rg, uint32_t fd, lean_obj_arg buf,
                                                 uint32_t nbytes, uint64_t offset,
                                                 uint64_t user_data, lean_obj_arg w) {
  if (!lean_is_exclusive(buf) || lean_sarray_capacity(buf) < nbytes) {
    lean_dec(buf);
    buf = lean_alloc_sarray(1, 0, nbytes);
  }
  lean_sarray_set_size(buf, 0);
  lean_object *err;
  struct io_uring_sqe *sqe = begin_op(ring_of(rg), user_data, buf, 1, 1, &err);
  if (!sqe) return err;
  io_uring_prep_read(sqe, (int32_t)fd, lean_sarray_cptr(buf), nbytes, offset);
  return io_unit();
}

// Ring.prepWrite (ring : @& Ring) (fd : Int32) (buf : ByteArray) (offset : UInt64)
//   (userData : UInt64) : IO Unit
// Writes the whole of `buf`; the kernel only reads it, so it may be shared.
LEAN_EXPORT lean_obj_res lean_io_uring_prep_write(b_lean_obj_arg rg, uint32_t fd, lean_obj_arg buf,
                                                  uint64_t offset, uint64_t user_data,
                                                  lean_obj_arg w) {
  lean_object *err;
  struct io_uring_sqe *sqe = begin_op(ring_of(rg), user_data, buf, 1, 0, &err);
  if (!sqe) return err;
  io_uring_prep_write(sqe, (int32_t)fd, lean_sarray_cptr(buf),
                      (unsigned)lean_sarray_size(buf), offset);
  return io_unit();
}

// Ring.prepOpenat (ring : @& Ring) (dirfd : Int32) (path : String) (flags mode : UInt32)
//   (userData : UInt64) : IO Unit
LEAN_EXPORT lean_obj_res lean_io_uring_prep_openat(b_lean_obj_arg rg, uint32_t dirfd, lean_obj_arg path,
                                                   uint32_t flags, uint32_t mode,
                                                   uint64_t user_data, lean_obj_arg w) {
  lean_object *err;
  struct io_uring_sqe *sqe = begin_op(ring_of(rg), user_data, path, 0, 0, &err);
  if (!sqe) return err;
  io_uring_prep_openat(sqe, (int32_t)dirfd, lean_string_cstr(path), (int)flags, (mode_t)mode);
  return io_unit();
}

// Ring.prepClose (ring : @& Ring) (fd : Int32) (userData : UInt64) : IO Unit
LEAN_EXPORT lean_obj_res lean_io_uring_prep_close(b_lean_obj_arg rg, uint32_t fd, uint64_t user_data,
                                                  lean_obj_arg w) {
  lean_object *err;
  struct io_uring_sqe *sqe = begin_op(ring_of(rg), user_data, NULL, 0, 0, &err);
  if (!sqe) return err;
  io_uring_prep_close(sqe, (int32_t)fd);
  return io_unit();
}

// Ring.submit (ring : @& Ring) : IO UInt32
LEAN_EXPORT lean_obj_res lean_io_uring_submit(b_lean_obj_arg rg, lean_obj_arg w) {
  int n = io_uring_submit(&ring_of(rg)->ring);
  if (n < 0) return io_errno(-n);
  return lean_io_result_mk_ok(lean_box_uint32((uint32_t)n));
}

// Ring.submitAndWait (ring : @& Ring) (waitNr : UInt32) : IO UInt32
LEAN_EXPORT lean_obj_res lean_io_uring_submit_and_wait(b_lean_obj_arg rg, uint32_t wait_nr, lean_obj_arg w) {
  int n = io_uring_submit_and_wait(&ring_of(rg)->ring, wait_nr);
  if (n < 0) return io_errno(-n);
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
