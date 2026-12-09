// Thin Lean FFI shim over liburing.
//
// Conventions:
// - A `Ring` is a Lean external object owning a heap-allocated `struct io_uring`.
//   Its finalizer calls `io_uring_queue_exit`.
// - liburing returns `-errno` on failure; we turn that into a Lean `IO.Error`.
// - SQE pointers never escape to Lean: each `prep*` call grabs an SQE, fills it
//   and returns, because SQE pointers are only valid until the next submit.
// - A ring is NOT thread-safe; callers must not use one ring from several
//   threads concurrently.

#include <errno.h>
#include <pthread.h>
#include <stdlib.h>
#include <lean/lean.h>
#include <liburing.h>

static lean_external_class *g_ring_class = NULL;
static pthread_once_t g_ring_class_once = PTHREAD_ONCE_INIT;

static void ring_finalize(void *p) {
  struct io_uring *ring = (struct io_uring *)p;
  io_uring_queue_exit(ring);
  free(ring);
}

static void ring_foreach(void *p, b_lean_obj_arg f) { (void)p; (void)f; }

static inline struct io_uring *ring_of(b_lean_obj_arg o) {
  return (struct io_uring *)lean_get_external_data(o);
}

static inline lean_obj_res io_errno(int err) {
  return lean_io_result_mk_error(lean_decode_io_error(err, NULL));
}

// Cqe := { userData : UInt64, res : Int32, flags : UInt32 }
// All-scalar structure: no object fields, scalars laid out largest-first.
static lean_obj_res mk_cqe(const struct io_uring_cqe *cqe) {
  lean_object *o = lean_alloc_ctor(0, 0, sizeof(uint64_t) + 2 * sizeof(uint32_t));
  lean_ctor_set_uint64(o, 0, cqe->user_data);
  lean_ctor_set_uint32(o, sizeof(uint64_t), (uint32_t)cqe->res);
  lean_ctor_set_uint32(o, sizeof(uint64_t) + sizeof(uint32_t), cqe->flags);
  return o;
}

// Registered lazily rather than via a Lean `initialize` block, which would run
// (and fail to find this symbol) when the compiler imports the module.
static void register_ring_class(void) {
  g_ring_class = lean_register_external_class(ring_finalize, ring_foreach);
}

// Ring.init (entries : UInt32) (flags : UInt32) : IO Ring
LEAN_EXPORT lean_obj_res lean_io_uring_queue_init(uint32_t entries, uint32_t flags, lean_obj_arg w) {
  pthread_once(&g_ring_class_once, register_ring_class);
  struct io_uring *ring = malloc(sizeof *ring);
  if (!ring) return io_errno(ENOMEM);
  int r = io_uring_queue_init(entries, ring, flags);
  if (r < 0) {
    free(ring);
    return io_errno(-r);
  }
  return lean_io_result_mk_ok(lean_alloc_external(g_ring_class, ring));
}

// Ring.prepNop (ring : @& Ring) (userData : UInt64) : IO Bool
// Returns false if the submission queue is full.
LEAN_EXPORT lean_obj_res lean_io_uring_prep_nop(b_lean_obj_arg r, uint64_t user_data, lean_obj_arg w) {
  struct io_uring_sqe *sqe = io_uring_get_sqe(ring_of(r));
  if (!sqe) return lean_io_result_mk_ok(lean_box(0));
  io_uring_prep_nop(sqe);
  io_uring_sqe_set_data64(sqe, user_data);
  return lean_io_result_mk_ok(lean_box(1));
}

// Ring.submit (ring : @& Ring) : IO UInt32
LEAN_EXPORT lean_obj_res lean_io_uring_submit(b_lean_obj_arg r, lean_obj_arg w) {
  int n = io_uring_submit(ring_of(r));
  if (n < 0) return io_errno(-n);
  return lean_io_result_mk_ok(lean_box_uint32((uint32_t)n));
}

// Ring.submitAndWait (ring : @& Ring) (waitNr : UInt32) : IO UInt32
LEAN_EXPORT lean_obj_res lean_io_uring_submit_and_wait(b_lean_obj_arg r, uint32_t wait_nr, lean_obj_arg w) {
  int n = io_uring_submit_and_wait(ring_of(r), wait_nr);
  if (n < 0) return io_errno(-n);
  return lean_io_result_mk_ok(lean_box_uint32((uint32_t)n));
}

// Ring.waitCqe (ring : @& Ring) : IO Cqe   -- blocks; marks the CQE as seen
LEAN_EXPORT lean_obj_res lean_io_uring_wait_cqe(b_lean_obj_arg r, lean_obj_arg w) {
  struct io_uring *ring = ring_of(r);
  struct io_uring_cqe *cqe;
  int e = io_uring_wait_cqe(ring, &cqe);
  if (e < 0) return io_errno(-e);
  lean_object *res = mk_cqe(cqe);
  io_uring_cqe_seen(ring, cqe);
  return lean_io_result_mk_ok(res);
}

// Ring.peekCqe (ring : @& Ring) : IO (Option Cqe)   -- non-blocking
LEAN_EXPORT lean_obj_res lean_io_uring_peek_cqe(b_lean_obj_arg r, lean_obj_arg w) {
  struct io_uring *ring = ring_of(r);
  struct io_uring_cqe *cqe;
  int e = io_uring_peek_cqe(ring, &cqe);
  if (e == -EAGAIN) return lean_io_result_mk_ok(lean_box(0));
  if (e < 0) return io_errno(-e);
  lean_object *some = lean_alloc_ctor(1, 1, 0);
  lean_ctor_set(some, 0, mk_cqe(cqe));
  io_uring_cqe_seen(ring, cqe);
  return lean_io_result_mk_ok(some);
}

// liburing version the shim was compiled against.
LEAN_EXPORT uint32_t lean_io_uring_major_version(lean_obj_arg unit) { return IO_URING_VERSION_MAJOR; }
LEAN_EXPORT uint32_t lean_io_uring_minor_version(lean_obj_arg unit) { return IO_URING_VERSION_MINOR; }
