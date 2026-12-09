// Thin Lean FFI shim over liburing.
//
// Conventions:
// - A `Ring` is a Lean external object owning a heap-allocated `ring_t`.
// - liburing returns `-errno` on failure; we turn that into a Lean `IO.Error`.
// - SQE pointers never escape to Lean: each `prep*` call grabs an SQE, fills it
//   and returns, because SQE pointers are only valid until the next submit.
//   If the submission queue is full, `prep*` submits pending SQEs first
//   (except in the middle of a linked chain, which would split the chain).
// - Every op gets a fresh 64-bit id (`OpId`, never reused within a ring) which
//   is its kernel `user_data`; cancellation targets ops by this id. A per-ring
//   table maps ids to heap-allocated `op_t` records holding the caller's
//   `userData` plus references to any Lean objects the kernel reads or writes
//   (buffers, paths) and any C memory it needs (iovecs, timespecs), so all of
//   it stays alive until the op's final CQE has been reaped. Kernel user_data
//   values not in the table (0 for our internal cancel, liburing's own
//   timeout SQEs) are internal and never surface to Lean.
// - A ring is NOT thread-safe; callers must not use one ring from several
//   threads concurrently.

#include <errno.h>
#include <fcntl.h>
#include <limits.h>
#include <pthread.h>
#include <stddef.h>
#include <stdio.h>
#include <stdlib.h>
#include <sys/uio.h>
#include <lean/lean.h>
#include <liburing.h>

// Lean's `SockAddr` encoding writes sa_family in host byte order assuming
// little-endian, and its `Opcode` constants mirror enum io_uring_op.
_Static_assert(__BYTE_ORDER__ == __ORDER_LITTLE_ENDIAN__, "little-endian host");
_Static_assert(IORING_OP_NOP == 0 && IORING_OP_READV == 1 && IORING_OP_WRITEV == 2 &&
               IORING_OP_FSYNC == 3 && IORING_OP_TIMEOUT == 11 && IORING_OP_TIMEOUT_REMOVE == 12 &&
               IORING_OP_ACCEPT == 13 && IORING_OP_ASYNC_CANCEL == 14 &&
               IORING_OP_LINK_TIMEOUT == 15 && IORING_OP_CONNECT == 16 &&
               IORING_OP_FALLOCATE == 17 && IORING_OP_OPENAT == 18 && IORING_OP_CLOSE == 19 &&
               IORING_OP_STATX == 21 && IORING_OP_READ == 22 && IORING_OP_WRITE == 23 &&
               IORING_OP_SEND == 26 && IORING_OP_RECV == 27 && IORING_OP_SHUTDOWN == 34 &&
               IORING_OP_SOCKET == 45 && IORING_OP_BIND == 56 && IORING_OP_LISTEN == 57,
               "Opcode constants in IoUring/Raw.lean");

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
  OP_ACCEPT,  // obj: ByteArray holding the peer's sockaddr, size := addrlen on success
};

typedef struct {
  uint64_t id;         // OpId: the kernel user_data
  uint64_t user_data;  // caller-visible user data
  uint8_t kind;        // OP_*
  lean_object *obj;    // owned; returned in Cqe.buffers (per `kind`), or NULL
  lean_object *keep;   // owned; only kept alive while in flight (paths), or NULL
  struct iovec *iov;   // owned; for vectored ops
  unsigned niov;
  struct __kernel_timespec ts;  // for timeout ops
  socklen_t addrlen;   // for accept: in/out length of the peer address buffer
} op_t;

// Open-addressing hash table id -> op_t*, linear probing, key 0 = empty.
typedef struct {
  uint64_t *keys;
  op_t **vals;
  size_t cap;  // power of two (or 0)
  size_t len;
} optable_t;

typedef struct {
  struct io_uring ring;
  uint32_t features;   // IORING_FEAT_* reported by the kernel at setup
  optable_t ops;       // ops prepared but not yet completed
  uint64_t next_id;    // next OpId; starts at 1
  uint8_t chain_open;  // last prepared SQE has IOSQE_IO_LINK / IOSQE_IO_HARDLINK
} ring_t;

static inline size_t optable_slot(const optable_t *t, uint64_t k) {
  return (size_t)((k * 0x9E3779B97F4A7C15ull) >> 32) & (t->cap - 1);
}

static op_t *optable_get(const optable_t *t, uint64_t k) {
  if (k == 0 || t->cap == 0) return NULL;
  for (size_t i = optable_slot(t, k);; i = (i + 1) & (t->cap - 1)) {
    if (t->keys[i] == k) return t->vals[i];
    if (t->keys[i] == 0) return NULL;
  }
}

static void optable_put_nogrow(optable_t *t, uint64_t k, op_t *v) {
  size_t i = optable_slot(t, k);
  while (t->keys[i] != 0) i = (i + 1) & (t->cap - 1);
  t->keys[i] = k;
  t->vals[i] = v;
  t->len++;
}

// Returns 0, or ENOMEM.
static int optable_put(optable_t *t, uint64_t k, op_t *v) {
  if ((t->len + 1) * 2 > t->cap) {
    size_t ncap = t->cap ? t->cap * 2 : 64;
    optable_t n = { calloc(ncap, sizeof(uint64_t)), calloc(ncap, sizeof(op_t *)), ncap, 0 };
    if (!n.keys || !n.vals) {
      free(n.keys);
      free(n.vals);
      return ENOMEM;
    }
    for (size_t i = 0; i < t->cap; i++)
      if (t->keys[i]) optable_put_nogrow(&n, t->keys[i], t->vals[i]);
    free(t->keys);
    free(t->vals);
    *t = n;
  }
  optable_put_nogrow(t, k, v);
  return 0;
}

// Backward-shift deletion keeps probe chains intact without tombstones.
static void optable_del(optable_t *t, uint64_t k) {
  if (t->cap == 0) return;
  size_t mask = t->cap - 1, i = optable_slot(t, k);
  while (t->keys[i] != k) {
    if (t->keys[i] == 0) return;
    i = (i + 1) & mask;
  }
  t->len--;
  for (size_t j = (i + 1) & mask; t->keys[j] != 0; j = (j + 1) & mask) {
    size_t home = optable_slot(t, t->keys[j]);
    // Move j into the hole at i unless its home lies cyclically in (i, j].
    if (((j - home) & mask) >= ((j - i) & mask)) {
      t->keys[i] = t->keys[j];
      t->vals[i] = t->vals[j];
      i = j;
    }
  }
  t->keys[i] = 0;
  t->vals[i] = NULL;
}

// SQE flags accepted from Lean. Others are rejected until their prerequisites
// are bound: FIXED_FILE (registered files), BUFFER_SELECT (provided buffers),
// CQE_SKIP_SUCCESS (would leave op records without a completion to free them).
#define ALLOWED_SQE_FLAGS (IOSQE_IO_DRAIN | IOSQE_IO_LINK | IOSQE_IO_HARDLINK | IOSQE_ASYNC)
#define LINK_FLAGS (IOSQE_IO_LINK | IOSQE_IO_HARDLINK)

static lean_external_class *g_ring_class = NULL;
// Live op records across all rings (diagnostics: leak checks in tests).
static _Atomic size_t g_live_ops = 0;
static pthread_once_t g_ring_class_once = PTHREAD_ONCE_INIT;

static void op_release(op_t *op) {
  g_live_ops--;
  if (op->obj) lean_dec(op->obj);
  if (op->keep) lean_dec(op->keep);
  free(op->iov);
  free(op);
}

static void ring_free(ring_t *r) {
  io_uring_queue_exit(&r->ring);
  free(r->ops.keys);
  free(r->ops.vals);
  free(r);
}

// Release the records of SQEs the kernel has not consumed (from its SQ head
// to our local tail). Only valid when nothing will consume them any more:
// after a failed submit on a ring without an SQPOLL thread.
static void release_unconsumed(ring_t *r) {
  struct io_uring_sq *sq = &r->ring.sq;
  unsigned shift = (r->ring.flags & IORING_SETUP_SQE128) ? 1 : 0;
  // liburing maps SQ index i to sqes[i & mask] (identity sq array, or NO_SQARRAY)
  for (unsigned i = io_uring_smp_load_acquire(sq->khead); i != sq->sqe_tail; i++) {
    struct io_uring_sqe *sqe = &sq->sqes[(i & sq->ring_mask) << shift];
    op_t *op = optable_get(&r->ops, sqe->user_data);
    if (op) {
      optable_del(&r->ops, op->id);
      op_release(op);
    }
  }
}

// Before freeing the ring, every in-flight op must complete: the kernel may
// still be writing into a buffer we hold. Cancel them all and drain the CQ.
// If that is impossible (the submit fails, e.g. a SINGLE_ISSUER ring dropped
// on another thread, or a ring never enabled), ops the kernel never saw are
// freed, and if any submitted ones remain, the ring and their records are
// leaked rather than risk the kernel writing into freed memory.
static void ring_finalize(void *p) {
  ring_t *r = (ring_t *)p;
  if (r->ops.len > 0) {
    struct io_uring_sqe *sqe = io_uring_get_sqe(&r->ring);
    if (!sqe) {
      io_uring_submit(&r->ring);
      sqe = io_uring_get_sqe(&r->ring);
    }
    if (sqe) {
      io_uring_prep_cancel64(sqe, 0, IORING_ASYNC_CANCEL_ANY);
      io_uring_sqe_set_data64(sqe, 0);  // internal: no op record
    }
    if (io_uring_submit(&r->ring) < 0) {
      if (!(r->ring.flags & IORING_SETUP_SQPOLL)) release_unconsumed(r);
      if (r->ops.len == 0) ring_free(r);
      return;
    }
    while (r->ops.len > 0) {
      struct io_uring_cqe *cqe;
      int e = io_uring_wait_cqe(&r->ring, &cqe);
      if (e == -EINTR) continue;
      if (e < 0) {
        // Cannot prove the kernel is done with our buffers: leak them (and the
        // ring mapping) rather than risk the kernel writing into freed memory.
        return;
      }
      op_t *op = optable_get(&r->ops, cqe->user_data);
      if (op && !(cqe->flags & IORING_CQE_F_MORE)) {
        optable_del(&r->ops, op->id);
        op_release(op);
      }
      io_uring_cqe_seen(&r->ring, cqe);
    }
  }
  ring_free(r);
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
  *op = (op_t){ .user_data = user_data, .kind = kind, .obj = obj, .keep = keep };
  g_live_ops++;
  return op;
}

// Get an SQE for `op` with `sqe_flags` set and the record attached.
// Takes ownership of `op`; releases it and stores an IO error on failure.
static struct io_uring_sqe *op_sqe(ring_t *r, op_t *op, uint8_t sqe_flags, lean_object **err) {
  int e = 0;
  struct io_uring_sqe *sqe = NULL;
  if (sqe_flags & ~ALLOWED_SQE_FLAGS) { e = EINVAL; goto fail; }
  op->id = r->next_id++;
  if ((e = optable_put(&r->ops, op->id, op))) goto fail;
  sqe = io_uring_get_sqe(&r->ring);
  if (!sqe) {
    // Flushing in the middle of a linked chain would submit it without its tail.
    if (r->chain_open) { e = EBUSY; goto unregister; }
    int n = io_uring_submit(&r->ring);
    if (n < 0) { e = -n; goto unregister; }
    sqe = io_uring_get_sqe(&r->ring);
    // With SQPOLL the kernel thread consumes SQEs asynchronously: wait for room.
    while (!sqe && (r->ring.flags & IORING_SETUP_SQPOLL)) {
      int w = io_uring_sqring_wait(&r->ring);
      if (w < 0 && w != -EINTR) { e = -w; goto unregister; }
      sqe = io_uring_get_sqe(&r->ring);
    }
    if (!sqe) { e = EBUSY; goto unregister; }
  }
  // io_uring_prep_* helpers leave user_data and flags alone, so set them up front.
  io_uring_sqe_set_data64(sqe, op->id);
  io_uring_sqe_set_flags(sqe, sqe_flags);
  r->chain_open = (sqe_flags & LINK_FLAGS) != 0;
  return sqe;
unregister:
  optable_del(&r->ops, op->id);
fail:
  op_release(op);
  *err = io_errno(e);
  return NULL;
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

// Cqe := { buffers : Array ByteArray, userData : UInt64, opId : OpId, res : Int32, flags : UInt32 }
// Object fields come first, then scalars largest-first (in declaration order
// among equal sizes). `OpId` is a single-field structure over UInt64, which
// Lean represents as a plain uint64_t.
static lean_obj_res mk_cqe(const op_t *op, int32_t res, uint32_t flags, lean_object *buffers) {
  const unsigned base = sizeof(void *);
  lean_object *o = lean_alloc_ctor(0, 1, 2 * sizeof(uint64_t) + 2 * sizeof(uint32_t));
  lean_ctor_set(o, 0, buffers);
  lean_ctor_set_uint64(o, base, op->user_data);
  lean_ctor_set_uint64(o, base + 8, op->id);
  lean_ctor_set_uint32(o, base + 16, (uint32_t)res);
  lean_ctor_set_uint32(o, base + 20, flags);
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
  case OP_ACCEPT:
    if (res >= 0) {
      size_t cap = lean_sarray_capacity(obj);
      lean_sarray_set_size(obj, op->addrlen < cap ? op->addrlen : cap);
    }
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

// Kernel user_data values we use for SQEs that have no op record: our own
// cancel-all in the finalizer, and liburing's internal timeout SQEs.
static inline int internal_user_data(uint64_t ud) {
  return ud == 0 || ud == LIBURING_UDATA_TIMEOUT;
}

static lean_obj_res unknown_op_error(uint64_t ud) {
  char msg[96];
  snprintf(msg, sizeof msg, "io_uring: completion for unknown op id %llu", (unsigned long long)ud);
  return lean_io_result_mk_error(lean_mk_io_user_error(lean_mk_string(msg)));
}

// Turn a reaped CQE into a Lean `Cqe`, retiring its op record unless more
// CQEs will follow for it (multishot). Returns NULL for internal CQEs, and
// stores an IO error in *err for a completion whose id we never issued (or
// already retired), which would indicate a bug in this shim.
static lean_object *reap(ring_t *r, struct io_uring_cqe *cqe, lean_object **err) {
  op_t *op = optable_get(&r->ops, cqe->user_data);
  if (!op) {
    if (!internal_user_data(cqe->user_data)) *err = unknown_op_error(cqe->user_data);
    return NULL;
  }
  if (cqe->flags & IORING_CQE_F_MORE)
    return mk_cqe(op, cqe->res, cqe->flags, lean_mk_empty_array());
  lean_object *res = mk_cqe(op, cqe->res, cqe->flags, take_buffers(op, cqe->res));
  optable_del(&r->ops, op->id);
  op_release(op);
  return res;
}

/* ---------- setup ---------- */

// Setup flags accepted from Lean. Rejected: NO_MMAP and REGISTERED_FD_ONLY
// (need caller-provided memory / a registered ring fd), HYBRID_IOPOLL (needs
// a delay parameter), SQE128/CQE32/SQE_MIXED/CQE_MIXED (big entries are only
// meaningful for uring_cmd, not bound), SQ_REWIND and anything newer.
#define ALLOWED_SETUP_FLAGS                                                         \
  (IORING_SETUP_IOPOLL | IORING_SETUP_SQPOLL | IORING_SETUP_SQ_AFF |                \
   IORING_SETUP_CQSIZE | IORING_SETUP_CLAMP | IORING_SETUP_ATTACH_WQ |              \
   IORING_SETUP_R_DISABLED | IORING_SETUP_SUBMIT_ALL | IORING_SETUP_COOP_TASKRUN |  \
   IORING_SETUP_TASKRUN_FLAG | IORING_SETUP_SINGLE_ISSUER |                         \
   IORING_SETUP_DEFER_TASKRUN | IORING_SETUP_NO_SQARRAY)

// Ring.initRaw (entries flags cqEntries sqThreadCpu sqThreadIdle : UInt32) (wqFd : Int32) : IO Ring
LEAN_EXPORT lean_obj_res lean_io_uring_queue_init_params(uint32_t entries, uint32_t flags,
                                                         uint32_t cq_entries, uint32_t sq_thread_cpu,
                                                         uint32_t sq_thread_idle, uint32_t wq_fd,
                                                         lean_obj_arg w) {
  pthread_once(&g_ring_class_once, register_ring_class);
  if (flags & ~ALLOWED_SETUP_FLAGS) return io_errno(EINVAL);
  ring_t *r = malloc(sizeof *r);
  if (!r) return io_errno(ENOMEM);
  r->ops = (optable_t){ NULL, NULL, 0, 0 };
  r->next_id = 1;
  r->chain_open = 0;
  struct io_uring_params p = {
    .flags = flags, .cq_entries = cq_entries, .sq_thread_cpu = sq_thread_cpu,
    .sq_thread_idle = sq_thread_idle, .wq_fd = wq_fd,
  };
  int e = io_uring_queue_init_params(entries, &r->ring, &p);
  if (e < 0) {
    free(r);
    return io_errno(-e);
  }
  r->features = p.features;
  return lean_io_result_mk_ok(lean_alloc_external(g_ring_class, r));
}

// Immutable facts about a ring, fixed at setup.
LEAN_EXPORT uint32_t lean_io_uring_features(b_lean_obj_arg rg) { return ring_of(rg)->features; }
LEAN_EXPORT uint32_t lean_io_uring_setup_flags(b_lean_obj_arg rg) { return ring_of(rg)->ring.flags; }
LEAN_EXPORT uint32_t lean_io_uring_sq_entries(b_lean_obj_arg rg) { return ring_of(rg)->ring.sq.ring_entries; }
LEAN_EXPORT uint32_t lean_io_uring_cq_entries(b_lean_obj_arg rg) { return ring_of(rg)->ring.cq.ring_entries; }
LEAN_EXPORT uint32_t lean_io_uring_ring_fd(b_lean_obj_arg rg) { return (uint32_t)ring_of(rg)->ring.ring_fd; }

// Ring.enable (ring : @& Ring) : IO Unit   -- for rings set up with R_DISABLED
LEAN_EXPORT lean_obj_res lean_io_uring_enable(b_lean_obj_arg rg, lean_obj_arg w) {
  int e = io_uring_enable_rings(&ring_of(rg)->ring);
  if (e < 0) return io_errno(-e);
  return io_unit();
}

// Ring.getEvents (ring : @& Ring) : IO Unit   -- flush deferred completions (DEFER_TASKRUN)
LEAN_EXPORT lean_obj_res lean_io_uring_get_events(b_lean_obj_arg rg, lean_obj_arg w) {
  int e = io_uring_get_events(&ring_of(rg)->ring);
  if (e < 0) return io_errno(-e);
  return io_unit();
}

/* ---------- prep ---------- */

#define BEGIN(kind, obj, keep)                                           \
  lean_object *err;                                                      \
  op_t *op = op_new(user_data, (kind), (obj), (keep), &err);             \
  if (!op) return err;

#define SQE()                                                            \
  struct io_uring_sqe *sqe = op_sqe(ring_of(rg), op, sqe_flags, &err);   \
  if (!sqe) return err;

// Every prep returns the new op's OpId.
#define RETURN_ID() return lean_io_result_mk_ok(lean_box_uint64(sqe->user_data))

static inline struct __kernel_timespec ns_to_ts(uint64_t ns) {
  return (struct __kernel_timespec){ (int64_t)(ns / 1000000000u), (long long)(ns % 1000000000u) };
}

// Ring.prepNop (ring : @& Ring) (userData : UInt64) (sqeFlags : UInt8) : IO OpId
LEAN_EXPORT lean_obj_res lean_io_uring_prep_nop(b_lean_obj_arg rg, uint64_t user_data,
                                                uint8_t sqe_flags, lean_obj_arg w) {
  BEGIN(OP_PLAIN, NULL, NULL)
  SQE()
  io_uring_prep_nop(sqe);
  RETURN_ID();
}

// Ring.prepRead (ring : @& Ring) (fd : Int32) (buf : ByteArray) (nbytes : UInt32)
//   (offset : UInt64) (userData : UInt64) (sqeFlags : UInt8) : IO OpId
LEAN_EXPORT lean_obj_res lean_io_uring_prep_read(b_lean_obj_arg rg, uint32_t fd, lean_obj_arg buf,
                                                 uint32_t nbytes, uint64_t offset,
                                                 uint64_t user_data, uint8_t sqe_flags,
                                                 lean_obj_arg w) {
  buf = read_buf(buf, nbytes);
  BEGIN(OP_READ, buf, NULL)
  SQE()
  io_uring_prep_read(sqe, (int32_t)fd, lean_sarray_cptr(buf), nbytes, offset);
  RETURN_ID();
}

// Ring.prepWrite (ring : @& Ring) (fd : Int32) (buf : ByteArray) (offset : UInt64)
//   (userData : UInt64) (sqeFlags : UInt8) : IO OpId
LEAN_EXPORT lean_obj_res lean_io_uring_prep_write(b_lean_obj_arg rg, uint32_t fd, lean_obj_arg buf,
                                                  uint64_t offset, uint64_t user_data,
                                                  uint8_t sqe_flags, lean_obj_arg w) {
  BEGIN(OP_WRITE, buf, NULL)
  SQE()
  io_uring_prep_write(sqe, (int32_t)fd, lean_sarray_cptr(buf),
                      (unsigned)lean_sarray_size(buf), offset);
  RETURN_ID();
}

// Ring.prepReadv (ring : @& Ring) (fd : Int32) (bufs : Array ByteArray) (lens : @& Array UInt32)
//   (offset : UInt64) (userData : UInt64) (sqeFlags : UInt8) : IO OpId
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
  RETURN_ID();
}

// Ring.prepWritev (ring : @& Ring) (fd : Int32) (bufs : Array ByteArray) (offset : UInt64)
//   (userData : UInt64) (sqeFlags : UInt8) : IO OpId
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
  RETURN_ID();
}

// Ring.prepFsync (ring : @& Ring) (fd : Int32) (fsyncFlags : UInt32)
//   (userData : UInt64) (sqeFlags : UInt8) : IO OpId
LEAN_EXPORT lean_obj_res lean_io_uring_prep_fsync(b_lean_obj_arg rg, uint32_t fd, uint32_t fsync_flags,
                                                  uint64_t user_data, uint8_t sqe_flags,
                                                  lean_obj_arg w) {
  BEGIN(OP_PLAIN, NULL, NULL)
  SQE()
  io_uring_prep_fsync(sqe, (int32_t)fd, fsync_flags);
  RETURN_ID();
}

// Ring.prepFallocate (ring : @& Ring) (fd : Int32) (mode : UInt32) (offset len : UInt64)
//   (userData : UInt64) (sqeFlags : UInt8) : IO OpId
LEAN_EXPORT lean_obj_res lean_io_uring_prep_fallocate(b_lean_obj_arg rg, uint32_t fd, uint32_t mode,
                                                      uint64_t offset, uint64_t len,
                                                      uint64_t user_data, uint8_t sqe_flags,
                                                      lean_obj_arg w) {
  BEGIN(OP_PLAIN, NULL, NULL)
  SQE()
  io_uring_prep_fallocate(sqe, (int32_t)fd, (int)mode, offset, len);
  RETURN_ID();
}

// Ring.prepStatx (ring : @& Ring) (dirfd : Int32) (path : String) (flags mask : UInt32)
//   (userData : UInt64) (sqeFlags : UInt8) : IO OpId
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
  RETURN_ID();
}

// Ring.prepOpenat (ring : @& Ring) (dirfd : Int32) (path : String) (flags mode : UInt32)
//   (userData : UInt64) (sqeFlags : UInt8) : IO OpId
LEAN_EXPORT lean_obj_res lean_io_uring_prep_openat(b_lean_obj_arg rg, uint32_t dirfd, lean_obj_arg path,
                                                   uint32_t flags, uint32_t mode,
                                                   uint64_t user_data, uint8_t sqe_flags,
                                                   lean_obj_arg w) {
  BEGIN(OP_PLAIN, NULL, path)
  SQE()
  io_uring_prep_openat(sqe, (int32_t)dirfd, lean_string_cstr(path), (int)flags, (mode_t)mode);
  RETURN_ID();
}

// Ring.prepClose (ring : @& Ring) (fd : Int32) (userData : UInt64) (sqeFlags : UInt8) : IO OpId
LEAN_EXPORT lean_obj_res lean_io_uring_prep_close(b_lean_obj_arg rg, uint32_t fd, uint64_t user_data,
                                                  uint8_t sqe_flags, lean_obj_arg w) {
  BEGIN(OP_PLAIN, NULL, NULL)
  SQE()
  io_uring_prep_close(sqe, (int32_t)fd);
  RETURN_ID();
}


/* ---------- timeouts and cancellation ---------- */

// Ring.prepTimeout (ring : @& Ring) (ns : UInt64) (count flags : UInt32)
//   (userData : UInt64) (sqeFlags : UInt8) : IO OpId
LEAN_EXPORT lean_obj_res lean_io_uring_prep_timeout(b_lean_obj_arg rg, uint64_t ns, uint32_t count,
                                                    uint32_t flags, uint64_t user_data,
                                                    uint8_t sqe_flags, lean_obj_arg w) {
  BEGIN(OP_PLAIN, NULL, NULL)
  op->ts = ns_to_ts(ns);
  SQE()
  io_uring_prep_timeout(sqe, &op->ts, count, flags);
  RETURN_ID();
}

// Ring.prepLinkTimeout (ring : @& Ring) (ns : UInt64) (flags : UInt32)
//   (userData : UInt64) (sqeFlags : UInt8) : IO OpId
LEAN_EXPORT lean_obj_res lean_io_uring_prep_link_timeout(b_lean_obj_arg rg, uint64_t ns, uint32_t flags,
                                                         uint64_t user_data, uint8_t sqe_flags,
                                                         lean_obj_arg w) {
  BEGIN(OP_PLAIN, NULL, NULL)
  op->ts = ns_to_ts(ns);
  SQE()
  io_uring_prep_link_timeout(sqe, &op->ts, flags);
  RETURN_ID();
}

// Ring.prepTimeoutRemove (ring : @& Ring) (target : OpId) (flags : UInt32)
//   (userData : UInt64) (sqeFlags : UInt8) : IO OpId
LEAN_EXPORT lean_obj_res lean_io_uring_prep_timeout_remove(b_lean_obj_arg rg, uint64_t target,
                                                           uint32_t flags, uint64_t user_data,
                                                           uint8_t sqe_flags, lean_obj_arg w) {
  BEGIN(OP_PLAIN, NULL, NULL)
  SQE()
  io_uring_prep_timeout_remove(sqe, target, flags);
  RETURN_ID();
}

// Ring.prepTimeoutUpdate (ring : @& Ring) (target : OpId) (ns : UInt64) (flags : UInt32)
//   (userData : UInt64) (sqeFlags : UInt8) : IO OpId
LEAN_EXPORT lean_obj_res lean_io_uring_prep_timeout_update(b_lean_obj_arg rg, uint64_t target,
                                                           uint64_t ns, uint32_t flags,
                                                           uint64_t user_data, uint8_t sqe_flags,
                                                           lean_obj_arg w) {
  BEGIN(OP_PLAIN, NULL, NULL)
  op->ts = ns_to_ts(ns);
  SQE()
  io_uring_prep_timeout_update(sqe, &op->ts, target, flags);
  RETURN_ID();
}

// Ring.prepCancel (ring : @& Ring) (target : OpId) (flags : UInt32)
//   (userData : UInt64) (sqeFlags : UInt8) : IO OpId
LEAN_EXPORT lean_obj_res lean_io_uring_prep_cancel(b_lean_obj_arg rg, uint64_t target, uint32_t flags,
                                                   uint64_t user_data, uint8_t sqe_flags,
                                                   lean_obj_arg w) {
  BEGIN(OP_PLAIN, NULL, NULL)
  SQE()
  io_uring_prep_cancel64(sqe, target, (int)flags);
  RETURN_ID();
}

/* ---------- sockets ---------- */

// Ring.prepSocket (ring : @& Ring) (domain type protocol : UInt32)
//   (userData : UInt64) (sqeFlags : UInt8) : IO OpId
LEAN_EXPORT lean_obj_res lean_io_uring_prep_socket(b_lean_obj_arg rg, uint32_t domain, uint32_t type,
                                                   uint32_t protocol, uint64_t user_data,
                                                   uint8_t sqe_flags, lean_obj_arg w) {
  BEGIN(OP_PLAIN, NULL, NULL)
  SQE()
  io_uring_prep_socket(sqe, (int)domain, (int)type, (int)protocol, 0);
  RETURN_ID();
}

// Ring.prepConnect / prepBind (ring : @& Ring) (fd : Int32) (addr : ByteArray)
//   (userData : UInt64) (sqeFlags : UInt8) : IO OpId
// `addr` is an encoded sockaddr (see `SockAddr.toBytes`), kept alive in flight.
LEAN_EXPORT lean_obj_res lean_io_uring_prep_connect(b_lean_obj_arg rg, uint32_t fd, lean_obj_arg addr,
                                                    uint64_t user_data, uint8_t sqe_flags,
                                                    lean_obj_arg w) {
  BEGIN(OP_PLAIN, NULL, addr)
  SQE()
  io_uring_prep_connect(sqe, (int32_t)fd, (const struct sockaddr *)lean_sarray_cptr(addr),
                        (socklen_t)lean_sarray_size(addr));
  RETURN_ID();
}

LEAN_EXPORT lean_obj_res lean_io_uring_prep_bind(b_lean_obj_arg rg, uint32_t fd, lean_obj_arg addr,
                                                 uint64_t user_data, uint8_t sqe_flags,
                                                 lean_obj_arg w) {
  BEGIN(OP_PLAIN, NULL, addr)
  SQE()
  io_uring_prep_bind(sqe, (int32_t)fd, (const struct sockaddr *)lean_sarray_cptr(addr),
                     (socklen_t)lean_sarray_size(addr));
  RETURN_ID();
}

// Ring.prepListen (ring : @& Ring) (fd : Int32) (backlog : UInt32)
//   (userData : UInt64) (sqeFlags : UInt8) : IO OpId
LEAN_EXPORT lean_obj_res lean_io_uring_prep_listen(b_lean_obj_arg rg, uint32_t fd, uint32_t backlog,
                                                   uint64_t user_data, uint8_t sqe_flags,
                                                   lean_obj_arg w) {
  BEGIN(OP_PLAIN, NULL, NULL)
  SQE()
  io_uring_prep_listen(sqe, (int32_t)fd, (int)backlog);
  RETURN_ID();
}

// Ring.prepAccept (ring : @& Ring) (fd : Int32) (flags : UInt32) (wantPeer : UInt8)
//   (userData : UInt64) (sqeFlags : UInt8) : IO OpId
// With wantPeer, the completion returns the peer's encoded sockaddr as its buffer.
LEAN_EXPORT lean_obj_res lean_io_uring_prep_accept(b_lean_obj_arg rg, uint32_t fd, uint32_t flags,
                                                   uint8_t want_peer, uint64_t user_data,
                                                   uint8_t sqe_flags, lean_obj_arg w) {
  lean_object *buf = want_peer ? lean_alloc_sarray(1, 0, sizeof(struct sockaddr_storage)) : NULL;
  BEGIN(want_peer ? OP_ACCEPT : OP_PLAIN, buf, NULL)
  op->addrlen = sizeof(struct sockaddr_storage);
  SQE()
  io_uring_prep_accept(sqe, (int32_t)fd,
                       want_peer ? (struct sockaddr *)lean_sarray_cptr(buf) : NULL,
                       want_peer ? &op->addrlen : NULL, (int)flags);
  RETURN_ID();
}

// Ring.prepMultishotAccept (ring : @& Ring) (fd : Int32) (flags : UInt32)
//   (userData : UInt64) (sqeFlags : UInt8) : IO OpId
// One CQE per accepted connection, with IORING_CQE_F_MORE while it stays armed.
LEAN_EXPORT lean_obj_res lean_io_uring_prep_multishot_accept(b_lean_obj_arg rg, uint32_t fd,
                                                             uint32_t flags, uint64_t user_data,
                                                             uint8_t sqe_flags, lean_obj_arg w) {
  BEGIN(OP_PLAIN, NULL, NULL)
  SQE()
  io_uring_prep_multishot_accept(sqe, (int32_t)fd, NULL, NULL, (int)flags);
  RETURN_ID();
}

// Ring.prepSend (ring : @& Ring) (fd : Int32) (buf : ByteArray) (flags : UInt32)
//   (userData : UInt64) (sqeFlags : UInt8) : IO OpId
LEAN_EXPORT lean_obj_res lean_io_uring_prep_send(b_lean_obj_arg rg, uint32_t fd, lean_obj_arg buf,
                                                 uint32_t flags, uint64_t user_data,
                                                 uint8_t sqe_flags, lean_obj_arg w) {
  BEGIN(OP_WRITE, buf, NULL)
  SQE()
  io_uring_prep_send(sqe, (int32_t)fd, lean_sarray_cptr(buf), lean_sarray_size(buf), (int)flags);
  RETURN_ID();
}

// Ring.prepRecv (ring : @& Ring) (fd : Int32) (buf : ByteArray) (nbytes : UInt32) (flags : UInt32)
//   (userData : UInt64) (sqeFlags : UInt8) : IO OpId
// Buffer handling as for prepRead.
LEAN_EXPORT lean_obj_res lean_io_uring_prep_recv(b_lean_obj_arg rg, uint32_t fd, lean_obj_arg buf,
                                                 uint32_t nbytes, uint32_t flags,
                                                 uint64_t user_data, uint8_t sqe_flags,
                                                 lean_obj_arg w) {
  buf = read_buf(buf, nbytes);
  BEGIN(OP_READ, buf, NULL)
  SQE()
  io_uring_prep_recv(sqe, (int32_t)fd, lean_sarray_cptr(buf), nbytes, (int)flags);
  RETURN_ID();
}

// Ring.prepShutdown (ring : @& Ring) (fd : Int32) (how : UInt32)
//   (userData : UInt64) (sqeFlags : UInt8) : IO OpId
LEAN_EXPORT lean_obj_res lean_io_uring_prep_shutdown(b_lean_obj_arg rg, uint32_t fd, uint32_t how,
                                                     uint64_t user_data, uint8_t sqe_flags,
                                                     lean_obj_arg w) {
  BEGIN(OP_PLAIN, NULL, NULL)
  SQE()
  io_uring_prep_shutdown(sqe, (int32_t)fd, (int)how);
  RETURN_ID();
}

/* ---------- probing ---------- */

// Ring.opSupported (ring : @& Ring) (opcode : UInt8) : IO Bool
LEAN_EXPORT lean_obj_res lean_io_uring_op_supported(b_lean_obj_arg rg, uint8_t opcode, lean_obj_arg w) {
  struct io_uring_probe *probe = io_uring_get_probe_ring(&ring_of(rg)->ring);
  if (!probe) return io_errno(ENOMEM);
  int ok = io_uring_opcode_supported(probe, opcode);
  io_uring_free_probe(probe);
  return lean_io_result_mk_ok(lean_box(ok ? 1 : 0));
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
    if (e == -EINTR) continue;
    if (e < 0) return io_errno(-e);
    lean_object *err = NULL;
    lean_object *res = reap(r, cqe, &err);
    io_uring_cqe_seen(&r->ring, cqe);
    if (err) return err;
    if (res) return lean_io_result_mk_ok(res);
  }
}

// Ring.waitCqeTimeout (ring : @& Ring) (ns : UInt64) : IO (Option Cqe)
// Blocks for at most `ns` (restarted if interrupted by a signal); none on timeout.
LEAN_EXPORT lean_obj_res lean_io_uring_wait_cqe_timeout(b_lean_obj_arg rg, uint64_t ns, lean_obj_arg w) {
  ring_t *r = ring_of(rg);
  for (;;) {
    struct io_uring_cqe *cqe;
    struct __kernel_timespec ts = ns_to_ts(ns);
    int e = io_uring_wait_cqe_timeout(&r->ring, &cqe, &ts);
    if (e == -EINTR) continue;
    if (e == -ETIME) return lean_io_result_mk_ok(lean_box(0));
    if (e < 0) return io_errno(-e);
    lean_object *err = NULL;
    lean_object *res = reap(r, cqe, &err);
    io_uring_cqe_seen(&r->ring, cqe);
    if (err) return err;
    if (res) {
      lean_object *some = lean_alloc_ctor(1, 1, 0);
      lean_ctor_set(some, 0, res);
      return lean_io_result_mk_ok(some);
    }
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
    lean_object *err = NULL;
    lean_object *res = reap(r, cqe, &err);
    io_uring_cqe_seen(&r->ring, cqe);
    if (err) return err;
    if (res) {
      lean_object *some = lean_alloc_ctor(1, 1, 0);
      lean_ctor_set(some, 0, res);
      return lean_io_result_mk_ok(some);
    }
  }
}

// Ring.inflight (ring : @& Ring) : IO USize -- ops prepared but not yet reaped
LEAN_EXPORT lean_obj_res lean_io_uring_inflight(b_lean_obj_arg rg, lean_obj_arg w) {
  return lean_io_result_mk_ok(lean_box_usize(ring_of(rg)->ops.len));
}

// Cqe.check helper: res < 0 → IO error from errno, else the result.
LEAN_EXPORT lean_obj_res lean_io_uring_check_res(uint32_t res, lean_obj_arg w) {
  int32_t r = (int32_t)res;
  if (r < 0) return io_errno(-r);
  return lean_io_result_mk_ok(lean_box_uint32((uint32_t)r));
}

// liveOpRecords : IO USize
LEAN_EXPORT lean_obj_res lean_io_uring_live_ops(lean_obj_arg w) {
  return lean_io_result_mk_ok(lean_box_usize(g_live_ops));
}

// liburing version the shim was compiled against.
LEAN_EXPORT uint32_t lean_io_uring_major_version(lean_obj_arg unit) { return IO_URING_VERSION_MAJOR; }
LEAN_EXPORT uint32_t lean_io_uring_minor_version(lean_obj_arg unit) { return IO_URING_VERSION_MINOR; }
