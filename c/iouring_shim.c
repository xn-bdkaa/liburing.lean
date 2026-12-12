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
#include <string.h>
#include <poll.h>
#include <netinet/in.h>
#include <netinet/tcp.h>
#include <sys/eventfd.h>
#include <sys/mman.h>
#include <sys/socket.h>
#include <linux/openat2.h>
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
               IORING_OP_SOCKET == 45 && IORING_OP_BIND == 56 && IORING_OP_LISTEN == 57 &&
               IORING_OP_READ_FIXED == 4 && IORING_OP_WRITE_FIXED == 5 &&
               IORING_OP_POLL_ADD == 6 && IORING_OP_POLL_REMOVE == 7 &&
               IORING_OP_SYNC_FILE_RANGE == 8 && IORING_OP_SENDMSG == 9 && IORING_OP_RECVMSG == 10 &&
               IORING_OP_FADVISE == 24 && IORING_OP_OPENAT2 == 28 && IORING_OP_SPLICE == 30 &&
               IORING_OP_TEE == 33 && IORING_OP_RENAMEAT == 35 && IORING_OP_UNLINKAT == 36 &&
               IORING_OP_MKDIRAT == 37 && IORING_OP_SYMLINKAT == 38 && IORING_OP_LINKAT == 39 &&
               IORING_OP_URING_CMD == 46 && IORING_OP_FTRUNCATE == 55 && IORING_OP_PIPE == 62,
               "Opcode constants in IoUring/Raw.lean");

// Constants Lean hardcodes because they are the same on every Linux
// architecture we support (x86-64, aarch64). Arch-dependent ones (O_DIRECTORY,
// O_NOFOLLOW, O_DIRECT, ...) are exported by lean_io_uring_open_flag instead.
_Static_assert(O_WRONLY == 01 && O_RDWR == 02 && O_CREAT == 0100 && O_EXCL == 0200 &&
               O_TRUNC == 01000 && O_APPEND == 02000 && O_NONBLOCK == 04000 &&
               O_CLOEXEC == 02000000, "OpenFlags");
_Static_assert(EPERM == 1 && ENOENT == 2 && EINTR == 4 && ENXIO == 6 && EBADF == 9 &&
               EAGAIN == 11 && EACCES == 13 && EBUSY == 16 && EEXIST == 17 && EXDEV == 18 &&
               ENOTDIR == 20 && EISDIR == 21 && EINVAL == 22 && EPIPE == 32 && ENOTEMPTY == 39 &&
               ETIME == 62 && EBADFD == 77 && EMSGSIZE == 90 && EOPNOTSUPP == 95 &&
               EADDRINUSE == 98 && ECONNRESET == 104 && ENOBUFS == 105 && ENOTCONN == 107 &&
               ECONNREFUSED == 111 && EALREADY == 114 && ECANCELED == 125, "Errno");
_Static_assert(POLLIN == 1 && POLLPRI == 2 && POLLOUT == 4 && POLLERR == 8 && POLLHUP == 0x10 &&
               POLLNVAL == 0x20 && POLLRDHUP == 0x2000, "PollMask");
_Static_assert(SOL_SOCKET == 1 && SO_REUSEADDR == 2 && SO_TYPE == 3 && SO_ERROR == 4 &&
               SO_SNDBUF == 7 && SO_RCVBUF == 8 && SO_KEEPALIVE == 9 && SO_REUSEPORT == 15 &&
               IPPROTO_TCP == 6 && TCP_NODELAY == 1 && IPPROTO_IPV6 == 41 && IPV6_V6ONLY == 26 &&
               SCM_RIGHTS == 1 && MSG_TRUNC == 0x20 && MSG_CTRUNC == 0x08, "socket constants");
_Static_assert(sizeof(struct cmsghdr) == 16 && CMSG_ALIGN(1) == 8, "Cmsg encoding");
_Static_assert(AT_REMOVEDIR == 0x200 && AT_SYMLINK_FOLLOW == 0x400 && AT_SYMLINK_NOFOLLOW == 0x100 &&
               RENAME_NOREPLACE == 1 && RENAME_EXCHANGE == 2 && RESOLVE_NO_XDEV == 1 &&
               RESOLVE_NO_SYMLINKS == 4 && RESOLVE_BENEATH == 8 && RESOLVE_IN_ROOT == 0x10 &&
               SPLICE_F_MOVE == 1 && SPLICE_F_NONBLOCK == 2 && SPLICE_F_MORE == 4 &&
               SPLICE_F_GIFT == 8 && POSIX_FADV_NORMAL == 0 && POSIX_FADV_RANDOM == 1 &&
               POSIX_FADV_SEQUENTIAL == 2 && POSIX_FADV_WILLNEED == 3 && POSIX_FADV_DONTNEED == 4 &&
               POSIX_FADV_NOREUSE == 5 && SYNC_FILE_RANGE_WAIT_BEFORE == 1 &&
               SYNC_FILE_RANGE_WRITE == 2 && SYNC_FILE_RANGE_WAIT_AFTER == 4 &&
               EFD_CLOEXEC == O_CLOEXEC && EFD_NONBLOCK == O_NONBLOCK && EFD_SEMAPHORE == 1,
               "filesystem constants");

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
  OP_SELECT,  // kernel-selected buffer from group `bgid`: copied out, then recycled
  OP_RECVMSG, // obj: data, aux[0]: source address, aux[1]: control; returns 4 buffers
  OP_SENDMSG, // obj: data (returned); aux: destination address and control (kept)
  OP_PIPE,    // obj: 8-byte ByteArray the kernel writes the two fds into
};

struct ring_s;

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
  struct ring_s *ring; // owning ring, once queued
  int32_t bgid;        // provided-buffer group the op selects from, or -1
  uint8_t fixed_buf;   // uses the ring's registered (fixed) buffers
  uint8_t counted;     // counted in its ring's per-resource in-flight totals
  uint8_t recvmsg;     // OP_SELECT op whose buffers hold an io_uring_recvmsg_out
  lean_object *aux[2]; // owned; extra objects kept alive (second path, address, control)
  struct msghdr msg;   // for sendmsg/recvmsg
  struct iovec iov1;   // single data iovec for sendmsg/recvmsg
  struct open_how how; // for openat2
} op_t;

// A provided buffer ring: `count` buffers of `size` bytes in ring-owned memory.
typedef struct {
  uint16_t bgid;
  struct io_uring_buf_ring *br;
  unsigned count, size;
  void *mem;
  size_t maplen;
  size_t inflight;     // queued ops selecting from this group
} bufring_t;

// Open-addressing hash table id -> op_t*, linear probing, key 0 = empty.
typedef struct {
  uint64_t *keys;
  op_t **vals;
  size_t cap;  // power of two (or 0)
  size_t len;
} optable_t;

typedef struct ring_s {
  struct io_uring ring;
  uint32_t features;   // IORING_FEAT_* reported by the kernel at setup
  // Registered (fixed) buffers: ring-owned memory, `fbuf_count` x `fbuf_size`.
  void *fbuf_mem;
  size_t fbuf_count, fbuf_size, fbuf_maplen;
  size_t fbuf_inflight;  // queued ops using fixed buffers
  bufring_t *brs;        // provided buffer rings
  size_t nbrs;           // number of entries in brs
  optable_t ops;       // ops prepared but not yet completed
  uint64_t next_id;    // next OpId; starts at 1
  uint8_t chain_open;  // last prepared SQE has IOSQE_IO_LINK / IOSQE_IO_HARDLINK
  uint8_t exited;      // io_uring_queue_exit already ran (explicit close)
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

// SQE flags accepted from Lean. BUFFER_SELECT is set by the shim itself (the
// *Select preps), never by callers; CQE_SKIP_SUCCESS is rejected because it
// would leave op records without a completion to free them.
#define ALLOWED_SQE_FLAGS \
  (IOSQE_FIXED_FILE | IOSQE_IO_DRAIN | IOSQE_IO_LINK | IOSQE_IO_HARDLINK | IOSQE_ASYNC)
#define LINK_FLAGS (IOSQE_IO_LINK | IOSQE_IO_HARDLINK)

static lean_external_class *g_ring_class = NULL;
// Live op records across all rings (diagnostics: leak checks in tests).
static _Atomic size_t g_live_ops = 0;
static pthread_once_t g_ring_class_once = PTHREAD_ONCE_INIT;

static bufring_t *find_br(struct ring_s *r, int32_t bgid);

static void op_release(op_t *op) {
  g_live_ops--;
  for (int i = 0; i < 2; i++)
    if (op->aux[i]) lean_dec(op->aux[i]);
  if (op->counted) {
    if (op->bgid >= 0) find_br(op->ring, op->bgid)->inflight--;
    if (op->fixed_buf) op->ring->fbuf_inflight--;
  }
  if (op->obj) lean_dec(op->obj);
  if (op->keep) lean_dec(op->keep);
  free(op->iov);
  free(op);
}

// Unmap the kernel rings and close the ring fd. Only safe once no op can
// still touch ring-owned memory. Idempotent.
static void ring_teardown(ring_t *r) {
  if (r->exited) return;
  r->exited = 1;
  for (size_t i = 0; i < r->nbrs; i++)
    io_uring_free_buf_ring(&r->ring, r->brs[i].br, r->brs[i].count, r->brs[i].bgid);
  io_uring_queue_exit(&r->ring);  // also unregisters files and buffers
  for (size_t i = 0; i < r->nbrs; i++) munmap(r->brs[i].mem, r->brs[i].maplen);
  if (r->fbuf_mem) munmap(r->fbuf_mem, r->fbuf_maplen);
}

// Only called once no op can still touch ring-owned memory.
static void ring_free(ring_t *r) {
  ring_teardown(r);
  free(r->brs);
  free(r->ops.keys);
  free(r->ops.vals);
  free(r);
}

static bufring_t *find_br(ring_t *r, int32_t bgid) {
  for (size_t i = 0; i < r->nbrs; i++)
    if (r->brs[i].bgid == bgid) return &r->brs[i];
  return NULL;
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

// Get an SQE, submitting pending ones first if the queue is full. With
// SQPOLL the kernel thread consumes SQEs asynchronously, so also wait for
// room. Returns NULL with *err set (positive errno) on failure.
static struct io_uring_sqe *get_sqe_flush(ring_t *r, int *err) {
  struct io_uring_sqe *sqe = io_uring_get_sqe(&r->ring);
  if (sqe) return sqe;
  int n = io_uring_submit(&r->ring);
  if (n < 0) { *err = -n; return NULL; }
  sqe = io_uring_get_sqe(&r->ring);
  while (!sqe && (r->ring.flags & IORING_SETUP_SQPOLL)) {
    int w = io_uring_sqring_wait(&r->ring);
    if (w < 0 && w != -EINTR) { *err = -w; return NULL; }
    sqe = io_uring_get_sqe(&r->ring);
  }
  if (!sqe) *err = EBUSY;
  return sqe;
}

// Before freeing the ring, every in-flight op must complete: the kernel may
// still be writing into a buffer we hold. Cancel them all and drain the CQ.
// Cancel and reap all outstanding ops. Returns 1 iff afterwards no op can
// still touch ring-owned memory; on 0 the ring mapping must be leaked rather
// than risk the kernel writing into freed memory.
// If that is impossible (the submit fails, e.g. a SINGLE_ISSUER ring dropped
// on another thread, or a ring never enabled), ops the kernel never saw are
// freed, and if any submitted ones remain, 0 is returned.
static int ring_drain(ring_t *r) {
  if (r->ops.len == 0) return 1;
  int e = 0;
  struct io_uring_sqe *sqe = get_sqe_flush(r, &e);
  if (sqe) {
    io_uring_prep_cancel64(sqe, 0, IORING_ASYNC_CANCEL_ANY);
    io_uring_sqe_set_data64(sqe, 0);  // internal: no op record
  }
  if (!sqe || io_uring_submit(&r->ring) < 0) {
    // Without a queued cancel, pending ops may never complete: don't wait.
    if (!(r->ring.flags & IORING_SETUP_SQPOLL)) release_unconsumed(r);
    return r->ops.len == 0;
  }
  while (r->ops.len > 0) {
    struct io_uring_cqe *cqe;
    int e = io_uring_wait_cqe(&r->ring, &cqe);
    if (e == -EINTR) continue;
    if (e < 0) {
      // Cannot prove the kernel is done with our buffers: signal failure so
      // the caller leaks the ring (and its mapping) rather than risk the
      // kernel writing into freed memory.
      return 0;
    }
    op_t *op = optable_get(&r->ops, cqe->user_data);
    if (op && !(cqe->flags & IORING_CQE_F_MORE)) {
      optable_del(&r->ops, op->id);
      op_release(op);
    }
    io_uring_cqe_seen(&r->ring, cqe);
  }
  return 1;
}

static void ring_finalize(void *p) {
  ring_t *r = (ring_t *)p;
  if (ring_drain(r)) ring_free(r);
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

// A ring explicitly closed via lean_io_uring_queue_exit has its kernel
// mappings unmapped and its fd closed; any further operation would touch
// unmapped memory or a reused fd. Reject with EBADF.
#define CHECK_ALIVE(r) do { if ((r)->exited) return io_errno(EBADF); } while (0)

// Bind the C string of a path argument, rejecting embedded NUL bytes with
// EINVAL (the kernel would silently truncate the path at the first '\0').
// On failure *err is set and NULL is returned. Borrows `s`.
static inline const char *path_cstr(b_lean_obj_arg s, lean_object **err) {
  const char *p = lean_string_cstr(s);
  // lean_string_size is a raw size_t: byte length *including* the '\0'
  // terminator (lean.h), so a NUL-free path has strlen(p) + 1 == lean_string_size(s).
  if (strlen(p) + 1 != lean_string_size(s)) {
    *err = io_errno(EINVAL);
    return NULL;
  }
  return p;
}

// Validate a path argument before any op record is created, and bind its C
// string as <p>_c. On failure the owned `p` is released and the error returned.
#define PATH_CHECK(p)                                                          \
  lean_object *p##_err = NULL;                                                 \
  const char *p##_c = path_cstr((p), &p##_err);                                \
  if (!p##_c) { lean_dec(p); return p##_err; }

// Two-path variant: binds <p>_c and <q>_c, releasing both owned strings on failure.
#define PATH2_CHECK(p, q)                                                      \
  lean_object *p##_err = NULL, *q##_err = NULL;                                \
  const char *p##_c = path_cstr((p), &p##_err);                                \
  const char *q##_c = path_cstr((q), &q##_err);                                \
  if (!p##_c || !q##_c) {                                                      \
    lean_dec(p); lean_dec(q);                                                  \
    return p##_c ? q##_err : p##_err;                                          \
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
  *op = (op_t){ .user_data = user_data, .kind = kind, .obj = obj, .keep = keep, .bgid = -1 };
  g_live_ops++;
  return op;
}

// Get an SQE for `op` with `sqe_flags` set and the record attached.
// Takes ownership of `op`; releases it and stores an IO error on failure.
static struct io_uring_sqe *op_sqe(ring_t *r, op_t *op, uint8_t sqe_flags, lean_object **err) {
  int e = 0;
  struct io_uring_sqe *sqe = NULL;
  if (r->exited) { e = EBADF; goto fail; }
  if (sqe_flags & ~ALLOWED_SQE_FLAGS) { e = EINVAL; goto fail; }
  op->id = r->next_id;
  if (++r->next_id == 0) r->next_id = 1;  // 0 is reserved (empty slot / internal cancels)
  if ((e = optable_put(&r->ops, op->id, op))) goto fail;
  sqe = io_uring_get_sqe(&r->ring);
  if (!sqe) {
    // Flushing in the middle of a linked chain would submit it without its tail.
    if (r->chain_open) { e = EBUSY; goto unregister; }
    if (!(sqe = get_sqe_flush(r, &e))) goto unregister;
  }
  // io_uring_prep_* helpers leave user_data and flags alone, so set them up front.
  io_uring_sqe_set_data64(sqe, op->id);
  io_uring_sqe_set_flags(sqe, sqe_flags);
  r->chain_open = (sqe_flags & LINK_FLAGS) != 0;
  op->ring = r;
  op->counted = 1;
  if (op->bgid >= 0) find_br(r, op->bgid)->inflight++;
  if (op->fixed_buf) r->fbuf_inflight++;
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

// `Cqe.buffers` of a recvmsg: #[data, source address, control, msg_flags (4 bytes LE)].
static lean_object *recvmsg_buffers(lean_object *data, lean_object *name, lean_object *ctl,
                                    uint32_t msg_flags) {
  lean_object *fl = lean_alloc_sarray(1, 4, 4);
  memcpy(lean_sarray_cptr(fl), &msg_flags, 4);
  lean_object *a = lean_alloc_array(4, 4);
  lean_array_cptr(a)[0] = data;
  lean_array_cptr(a)[1] = name;
  lean_array_cptr(a)[2] = ctl;
  lean_array_cptr(a)[3] = fl;
  return a;
}

static lean_object *bytes_of(const void *p, size_t n) {
  lean_object *b = lean_alloc_sarray(1, n, n);
  if (n) memcpy(lean_sarray_cptr(b), p, n);
  return b;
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
  case OP_PIPE:
    if (res == 0) lean_sarray_set_size(obj, 2 * sizeof(int));
    return array1(obj);
  case OP_SENDMSG:
    return array1(obj);
  case OP_RECVMSG: {
    lean_object *name = op->aux[0], *ctl = op->aux[1];
    op->aux[0] = op->aux[1] = NULL;
    if (res >= 0) {
      size_t n = (size_t)res < lean_sarray_capacity(obj) ? (size_t)res : lean_sarray_capacity(obj);
      lean_sarray_set_size(obj, n);
      lean_sarray_set_size(name, op->msg.msg_namelen < lean_sarray_capacity(name)
                                   ? op->msg.msg_namelen : lean_sarray_capacity(name));
      if (ctl) lean_sarray_set_size(ctl, op->msg.msg_controllen < lean_sarray_capacity(ctl)
                                         ? op->msg.msg_controllen : lean_sarray_capacity(ctl));
    }
    return recvmsg_buffers(obj, name, ctl ? ctl : lean_alloc_sarray(1, 0, 0),
                           res >= 0 ? (uint32_t)op->msg.msg_flags : 0);
  }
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
// For a completion that consumed a provided buffer: copy its data into a
// fresh ByteArray and hand the buffer straight back to the kernel.
static lean_object *select_buffers(ring_t *r, op_t *op, struct io_uring_cqe *cqe) {
  if (!(cqe->flags & IORING_CQE_F_BUFFER)) return lean_mk_empty_array();
  bufring_t *g = find_br(r, op->bgid);
  unsigned bid = cqe->flags >> IORING_CQE_BUFFER_SHIFT;
  char *addr = (char *)g->mem + (size_t)bid * g->size;
  size_t n = cqe->res > 0 ? (size_t)cqe->res : 0;
  if (n > g->size) n = g->size;
  lean_object *result;
  if (op->recvmsg) {
    // Buffer layout: io_uring_recvmsg_out, name, control, payload.
    struct io_uring_recvmsg_out *o = io_uring_recvmsg_validate(addr, (int)n, &op->msg);
    if (o) {
      size_t nl = o->namelen < op->msg.msg_namelen ? o->namelen : op->msg.msg_namelen;
      size_t cl = o->controllen < op->msg.msg_controllen ? o->controllen : op->msg.msg_controllen;
      result = recvmsg_buffers(
        bytes_of(io_uring_recvmsg_payload(o, &op->msg),
                 io_uring_recvmsg_payload_length(o, (int)n, &op->msg)),
        bytes_of(io_uring_recvmsg_name(o), nl),
        bytes_of((char *)io_uring_recvmsg_name(o) + op->msg.msg_namelen, cl), o->flags);
    } else {
      result = lean_mk_empty_array();
    }
  } else {
    result = array1(bytes_of(addr, n));
  }
  io_uring_buf_ring_add(g->br, addr, g->size, (unsigned short)bid,
                        io_uring_buf_ring_mask(g->count), 0);
  io_uring_buf_ring_advance(g->br, 1);
  return result;
}

static lean_object *reap(ring_t *r, struct io_uring_cqe *cqe, lean_object **err) {
  op_t *op = optable_get(&r->ops, cqe->user_data);
  if (!op) {
    if (!internal_user_data(cqe->user_data)) *err = unknown_op_error(cqe->user_data);
    return NULL;
  }
  int more = (cqe->flags & IORING_CQE_F_MORE) != 0;
  lean_object *bufs = op->kind == OP_SELECT ? select_buffers(r, op, cqe)
                    : more ? lean_mk_empty_array() : take_buffers(op, cqe->res);
  if (more) return mk_cqe(op, cqe->res, cqe->flags, bufs);
  lean_object *res = mk_cqe(op, cqe->res, cqe->flags, bufs);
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
  r->exited = 0;
  r->fbuf_mem = NULL;
  r->fbuf_count = r->fbuf_size = r->fbuf_maplen = r->fbuf_inflight = 0;
  r->brs = NULL;
  r->nbrs = 0;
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

// Immutable facts about a ring, fixed at setup. These only read fields of the
// embedded struct io_uring (never the mmap'd rings), so they stay valid after
// an explicit close and are deliberately not CHECK_ALIVE-guarded.
LEAN_EXPORT uint32_t lean_io_uring_features(b_lean_obj_arg rg) { return ring_of(rg)->features; }
LEAN_EXPORT uint32_t lean_io_uring_setup_flags(b_lean_obj_arg rg) { return ring_of(rg)->ring.flags; }
LEAN_EXPORT uint32_t lean_io_uring_sq_entries(b_lean_obj_arg rg) { return ring_of(rg)->ring.sq.ring_entries; }
LEAN_EXPORT uint32_t lean_io_uring_cq_entries(b_lean_obj_arg rg) { return ring_of(rg)->ring.cq.ring_entries; }
LEAN_EXPORT uint32_t lean_io_uring_ring_fd(b_lean_obj_arg rg) { return (uint32_t)ring_of(rg)->ring.ring_fd; }

// Ring.enable (ring : @& Ring) : IO Unit   -- for rings set up with R_DISABLED
LEAN_EXPORT lean_obj_res lean_io_uring_enable(b_lean_obj_arg rg, lean_obj_arg w) {
  CHECK_ALIVE(ring_of(rg));
  int e = io_uring_enable_rings(&ring_of(rg)->ring);
  if (e < 0) return io_errno(-e);
  return io_unit();
}

// Ring.getEvents (ring : @& Ring) : IO Unit   -- flush deferred completions (DEFER_TASKRUN)
LEAN_EXPORT lean_obj_res lean_io_uring_get_events(b_lean_obj_arg rg, lean_obj_arg w) {
  CHECK_ALIVE(ring_of(rg));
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
  CHECK_ALIVE(ring_of(rg));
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
  CHECK_ALIVE(ring_of(rg));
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
  CHECK_ALIVE(ring_of(rg));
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
  CHECK_ALIVE(ring_of(rg));
  size_t n = lean_array_size(bufs);
  if (n != lean_array_size(lens) || n > IOV_MAX) {
    lean_dec(bufs);
    return io_errno(EINVAL);
  }
  lean_object *out = lean_alloc_array(n, n);
  // BEGIN owns `out` from here on (releases it if op_new fails).
  BEGIN(OP_READV, out, NULL)
  // Allocate iov only after the op record exists, so a malloc failure can
  // release it together with the op instead of leaking it.
  struct iovec *iov = malloc((n ? n : 1) * sizeof *iov);
  if (!iov) {
    op_release(op);
    return io_errno(ENOMEM);
  }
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
  CHECK_ALIVE(ring_of(rg));
  size_t n = lean_array_size(bufs);
  if (n > IOV_MAX) {
    lean_dec(bufs);
    return io_errno(EINVAL);
  }
  // BEGIN owns `bufs` from here on (releases it if op_new fails).
  BEGIN(OP_WRITEV, bufs, NULL)
  // Allocate iov only after the op record exists, so a malloc failure can
  // release it together with the op instead of leaking it.
  struct iovec *iov = malloc((n ? n : 1) * sizeof *iov);
  if (!iov) {
    op_release(op);
    return io_errno(ENOMEM);
  }
  for (size_t i = 0; i < n; i++) {
    lean_object *b = lean_array_get_core(bufs, i);
    iov[i] = (struct iovec){ lean_sarray_cptr(b), lean_sarray_size(b) };
  }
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
  CHECK_ALIVE(ring_of(rg));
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
  CHECK_ALIVE(ring_of(rg));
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
  CHECK_ALIVE(ring_of(rg));
  PATH_CHECK(path)
  lean_object *buf = lean_alloc_sarray(1, 0, sizeof(struct statx));
  BEGIN(OP_STATX, buf, path)
  SQE()
  io_uring_prep_statx(sqe, (int32_t)dirfd, path_c, (int)flags, mask,
                      (struct statx *)lean_sarray_cptr(buf));
  RETURN_ID();
}

// Ring.prepOpenat (ring : @& Ring) (dirfd : Int32) (path : String) (flags mode : UInt32)
//   (userData : UInt64) (sqeFlags : UInt8) : IO OpId
LEAN_EXPORT lean_obj_res lean_io_uring_prep_openat(b_lean_obj_arg rg, uint32_t dirfd, lean_obj_arg path,
                                                   uint32_t flags, uint32_t mode,
                                                   uint64_t user_data, uint8_t sqe_flags,
                                                   lean_obj_arg w) {
  CHECK_ALIVE(ring_of(rg));
  PATH_CHECK(path)
  BEGIN(OP_PLAIN, NULL, path)
  SQE()
  io_uring_prep_openat(sqe, (int32_t)dirfd, path_c, (int)flags, (mode_t)mode);
  RETURN_ID();
}

// Ring.prepClose (ring : @& Ring) (fd : Int32) (userData : UInt64) (sqeFlags : UInt8) : IO OpId
LEAN_EXPORT lean_obj_res lean_io_uring_prep_close(b_lean_obj_arg rg, uint32_t fd, uint64_t user_data,
                                                  uint8_t sqe_flags, lean_obj_arg w) {
  CHECK_ALIVE(ring_of(rg));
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
  CHECK_ALIVE(ring_of(rg));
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
  CHECK_ALIVE(ring_of(rg));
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
  CHECK_ALIVE(ring_of(rg));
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
  CHECK_ALIVE(ring_of(rg));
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
  CHECK_ALIVE(ring_of(rg));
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
  CHECK_ALIVE(ring_of(rg));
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
  CHECK_ALIVE(ring_of(rg));
  BEGIN(OP_PLAIN, NULL, addr)
  SQE()
  io_uring_prep_connect(sqe, (int32_t)fd, (const struct sockaddr *)lean_sarray_cptr(addr),
                        (socklen_t)lean_sarray_size(addr));
  RETURN_ID();
}

LEAN_EXPORT lean_obj_res lean_io_uring_prep_bind(b_lean_obj_arg rg, uint32_t fd, lean_obj_arg addr,
                                                 uint64_t user_data, uint8_t sqe_flags,
                                                 lean_obj_arg w) {
  CHECK_ALIVE(ring_of(rg));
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
  CHECK_ALIVE(ring_of(rg));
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
  CHECK_ALIVE(ring_of(rg));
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
  CHECK_ALIVE(ring_of(rg));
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
  CHECK_ALIVE(ring_of(rg));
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
  CHECK_ALIVE(ring_of(rg));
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
  CHECK_ALIVE(ring_of(rg));
  BEGIN(OP_PLAIN, NULL, NULL)
  SQE()
  io_uring_prep_shutdown(sqe, (int32_t)fd, (int)how);
  RETURN_ID();
}

/* ---------- registered files ---------- */

static int *fd_array(b_lean_obj_arg fds) {
  size_t n = lean_array_size(fds);
  int *a = malloc((n ? n : 1) * sizeof *a);
  if (a)
    for (size_t i = 0; i < n; i++) a[i] = (int32_t)lean_unbox_uint32(lean_array_get_core(fds, i));
  return a;
}

// Ring.registerFiles (ring : @& Ring) (fds : @& Array Int32) : IO Unit
LEAN_EXPORT lean_obj_res lean_io_uring_register_files(b_lean_obj_arg rg, b_lean_obj_arg fds, lean_obj_arg w) {
  CHECK_ALIVE(ring_of(rg));
  int *a = fd_array(fds);
  if (!a) return io_errno(ENOMEM);
  int e = io_uring_register_files(&ring_of(rg)->ring, a, (unsigned)lean_array_size(fds));
  free(a);
  return e < 0 ? io_errno(-e) : io_unit();
}

// Ring.registerFilesSparse (ring : @& Ring) (n : UInt32) : IO Unit
LEAN_EXPORT lean_obj_res lean_io_uring_register_files_sparse(b_lean_obj_arg rg, uint32_t n, lean_obj_arg w) {
  CHECK_ALIVE(ring_of(rg));
  int e = io_uring_register_files_sparse(&ring_of(rg)->ring, n);
  return e < 0 ? io_errno(-e) : io_unit();
}

// Ring.updateFiles (ring : @& Ring) (off : UInt32) (fds : @& Array Int32) : IO UInt32
LEAN_EXPORT lean_obj_res lean_io_uring_update_files(b_lean_obj_arg rg, uint32_t off, b_lean_obj_arg fds,
                                                    lean_obj_arg w) {
  CHECK_ALIVE(ring_of(rg));
  int *a = fd_array(fds);
  if (!a) return io_errno(ENOMEM);
  int n = io_uring_register_files_update(&ring_of(rg)->ring, off, a, (unsigned)lean_array_size(fds));
  free(a);
  return n < 0 ? io_errno(-n) : lean_io_result_mk_ok(lean_box_uint32((uint32_t)n));
}

// Ring.unregisterFiles (ring : @& Ring) : IO Unit
LEAN_EXPORT lean_obj_res lean_io_uring_unregister_files(b_lean_obj_arg rg, lean_obj_arg w) {
  CHECK_ALIVE(ring_of(rg));
  int e = io_uring_unregister_files(&ring_of(rg)->ring);
  return e < 0 ? io_errno(-e) : io_unit();
}

// Ring.prepOpenatDirect (ring : @& Ring) (dirfd : Int32) (path : String) (flags mode fileIndex : UInt32)
//   (userData : UInt64) (sqeFlags : UInt8) : IO OpId
LEAN_EXPORT lean_obj_res lean_io_uring_prep_openat_direct(b_lean_obj_arg rg, uint32_t dirfd,
                                                          lean_obj_arg path, uint32_t flags,
                                                          uint32_t mode, uint32_t file_index,
                                                          uint64_t user_data, uint8_t sqe_flags,
                                                          lean_obj_arg w) {
  CHECK_ALIVE(ring_of(rg));
  PATH_CHECK(path)
  BEGIN(OP_PLAIN, NULL, path)
  SQE()
  io_uring_prep_openat_direct(sqe, (int32_t)dirfd, path_c, (int)flags,
                              (mode_t)mode, file_index);
  RETURN_ID();
}

// Ring.prepSocketDirect (ring : @& Ring) (domain type protocol fileIndex : UInt32)
//   (userData : UInt64) (sqeFlags : UInt8) : IO OpId
LEAN_EXPORT lean_obj_res lean_io_uring_prep_socket_direct(b_lean_obj_arg rg, uint32_t domain,
                                                          uint32_t type, uint32_t protocol,
                                                          uint32_t file_index, uint64_t user_data,
                                                          uint8_t sqe_flags, lean_obj_arg w) {
  CHECK_ALIVE(ring_of(rg));
  BEGIN(OP_PLAIN, NULL, NULL)
  SQE()
  io_uring_prep_socket_direct(sqe, (int)domain, (int)type, (int)protocol, file_index, 0);
  RETURN_ID();
}

// Ring.prepAcceptDirect (ring : @& Ring) (fd : Int32) (flags fileIndex : UInt32)
//   (userData : UInt64) (sqeFlags : UInt8) : IO OpId
LEAN_EXPORT lean_obj_res lean_io_uring_prep_accept_direct(b_lean_obj_arg rg, uint32_t fd, uint32_t flags,
                                                          uint32_t file_index, uint64_t user_data,
                                                          uint8_t sqe_flags, lean_obj_arg w) {
  CHECK_ALIVE(ring_of(rg));
  BEGIN(OP_PLAIN, NULL, NULL)
  SQE()
  io_uring_prep_accept_direct(sqe, (int32_t)fd, NULL, NULL, (int)flags, file_index);
  RETURN_ID();
}

// Ring.prepCloseDirect (ring : @& Ring) (fileIndex : UInt32) (userData : UInt64) (sqeFlags : UInt8) : IO OpId
LEAN_EXPORT lean_obj_res lean_io_uring_prep_close_direct(b_lean_obj_arg rg, uint32_t file_index,
                                                         uint64_t user_data, uint8_t sqe_flags,
                                                         lean_obj_arg w) {
  CHECK_ALIVE(ring_of(rg));
  BEGIN(OP_PLAIN, NULL, NULL)
  SQE()
  io_uring_prep_close_direct(sqe, file_index);
  RETURN_ID();
}

/* ---------- registered (fixed) buffers ---------- */

static void *map_anon(size_t len, size_t *maplen) {
  size_t page = 4096;
  long sz = sysconf(_SC_PAGESIZE);
  if (sz > 0) page = (size_t)sz;
  *maplen = (len + page - 1) / page * page;
  void *m = mmap(NULL, *maplen, PROT_READ | PROT_WRITE, MAP_PRIVATE | MAP_ANONYMOUS, -1, 0);
  return m == MAP_FAILED ? NULL : m;
}

// Ring.registerBuffers (ring : @& Ring) (count size : UInt32) : IO Unit
// Allocates `count` ring-owned buffers of `size` bytes and registers them.
LEAN_EXPORT lean_obj_res lean_io_uring_register_buffers(b_lean_obj_arg rg, uint32_t count, uint32_t size,
                                                        lean_obj_arg w) {
  CHECK_ALIVE(ring_of(rg));
  ring_t *r = ring_of(rg);
  if (r->fbuf_mem) return io_errno(EBUSY);
  if (count == 0 || size == 0 || count > (1u << 14) || size > (1u << 30)) return io_errno(EINVAL);
  size_t maplen;
  char *mem = map_anon((size_t)count * size, &maplen);
  if (!mem) return io_errno(ENOMEM);
  struct iovec *iov = malloc(count * sizeof *iov);
  if (!iov) { munmap(mem, maplen); return io_errno(ENOMEM); }
  for (uint32_t i = 0; i < count; i++) iov[i] = (struct iovec){ mem + (size_t)i * size, size };
  int e = io_uring_register_buffers(&r->ring, iov, count);
  free(iov);
  if (e < 0) { munmap(mem, maplen); return io_errno(-e); }
  r->fbuf_mem = mem;
  r->fbuf_count = count;
  r->fbuf_size = size;
  r->fbuf_maplen = maplen;
  return io_unit();
}

// Ring.unregisterBuffers (ring : @& Ring) : IO Unit   -- EBUSY while fixed-buffer ops are queued
LEAN_EXPORT lean_obj_res lean_io_uring_unregister_buffers(b_lean_obj_arg rg, lean_obj_arg w) {
  CHECK_ALIVE(ring_of(rg));
  ring_t *r = ring_of(rg);
  if (!r->fbuf_mem) return io_errno(ENXIO);
  if (r->fbuf_inflight) return io_errno(EBUSY);
  int e = io_uring_unregister_buffers(&r->ring);
  if (e < 0) return io_errno(-e);
  munmap(r->fbuf_mem, r->fbuf_maplen);
  r->fbuf_mem = NULL;
  r->fbuf_count = r->fbuf_size = r->fbuf_maplen = 0;
  return io_unit();
}

// Pointer to bytes [off, off+len) of fixed buffer idx, or NULL if out of range.
static char *fbuf_range(ring_t *r, uint32_t idx, uint32_t off, uint32_t len) {
  if (!r->fbuf_mem || idx >= r->fbuf_count || (uint64_t)off + len > r->fbuf_size) return NULL;
  return (char *)r->fbuf_mem + (size_t)idx * r->fbuf_size + off;
}

// Ring.fixedBufferRead (ring : @& Ring) (idx off len : UInt32) : IO ByteArray
LEAN_EXPORT lean_obj_res lean_io_uring_fixed_buffer_read(b_lean_obj_arg rg, uint32_t idx, uint32_t off,
                                                         uint32_t len, lean_obj_arg w) {
  CHECK_ALIVE(ring_of(rg));
  char *p = fbuf_range(ring_of(rg), idx, off, len);
  if (!p) return io_errno(EINVAL);
  lean_object *b = lean_alloc_sarray(1, len, len);
  memcpy(lean_sarray_cptr(b), p, len);
  return lean_io_result_mk_ok(b);
}

// Ring.fixedBufferWrite (ring : @& Ring) (idx off : UInt32) (data : @& ByteArray) : IO Unit
LEAN_EXPORT lean_obj_res lean_io_uring_fixed_buffer_write(b_lean_obj_arg rg, uint32_t idx, uint32_t off,
                                                          b_lean_obj_arg data, lean_obj_arg w) {
  CHECK_ALIVE(ring_of(rg));
  size_t n = lean_sarray_size(data);
  if (n > UINT32_MAX) return io_errno(EINVAL);
  char *p = fbuf_range(ring_of(rg), idx, off, (uint32_t)n);
  if (!p) return io_errno(EINVAL);
  memcpy(p, lean_sarray_cptr(data), n);
  return io_unit();
}

// Ring.prepReadFixed / prepWriteFixed (ring : @& Ring) (fd : Int32) (bufIndex bufOffset len : UInt32)
//   (offset : UInt64) (userData : UInt64) (sqeFlags : UInt8) : IO OpId
#define FIXED_RW(name, prep)                                                                     \
  LEAN_EXPORT lean_obj_res name(b_lean_obj_arg rg, uint32_t fd, uint32_t idx, uint32_t boff,      \
                                uint32_t len, uint64_t offset, uint64_t user_data,               \
                                uint8_t sqe_flags, lean_obj_arg w) {                             \
    CHECK_ALIVE(ring_of(rg));                                                                    \
    char *p = fbuf_range(ring_of(rg), idx, boff, len);                                           \
    if (!p) return io_errno(EINVAL);                                                             \
    BEGIN(OP_PLAIN, NULL, NULL)                                                                  \
    op->fixed_buf = 1;                                                                           \
    SQE()                                                                                        \
    prep(sqe, (int32_t)fd, p, len, offset, (int)idx);                                            \
    RETURN_ID();                                                                                 \
  }
FIXED_RW(lean_io_uring_prep_read_fixed, io_uring_prep_read_fixed)
FIXED_RW(lean_io_uring_prep_write_fixed, io_uring_prep_write_fixed)

/* ---------- provided buffer rings ---------- */

// Ring.setupBufRing (ring : @& Ring) (bgid : UInt16) (count size : UInt32) : IO Unit
// `count` (a power of two, at most 32768) ring-owned buffers of `size` bytes.
LEAN_EXPORT lean_obj_res lean_io_uring_setup_buf_ring(b_lean_obj_arg rg, uint16_t bgid, uint32_t count,
                                                      uint32_t size, lean_obj_arg w) {
  CHECK_ALIVE(ring_of(rg));
  ring_t *r = ring_of(rg);
  if (find_br(r, bgid)) return io_errno(EEXIST);
  if (count == 0 || count > 32768 || (count & (count - 1)) || size == 0 || size > (1u << 30))
    return io_errno(EINVAL);
  bufring_t *brs = realloc(r->brs, (r->nbrs + 1) * sizeof *brs);
  if (!brs) return io_errno(ENOMEM);
  r->brs = brs;
  size_t maplen;
  char *mem = map_anon((size_t)count * size, &maplen);
  if (!mem) return io_errno(ENOMEM);
  int e = 0;
  struct io_uring_buf_ring *br = io_uring_setup_buf_ring(&r->ring, count, bgid, 0, &e);
  if (!br) { munmap(mem, maplen); return io_errno(-e); }
  for (uint32_t i = 0; i < count; i++)
    io_uring_buf_ring_add(br, mem + (size_t)i * size, size, (unsigned short)i,
                          io_uring_buf_ring_mask(count), (int)i);
  io_uring_buf_ring_advance(br, (int)count);
  r->brs[r->nbrs++] = (bufring_t){ bgid, br, count, size, mem, maplen, 0 };
  return io_unit();
}

// Ring.freeBufRing (ring : @& Ring) (bgid : UInt16) : IO Unit   -- EBUSY while ops select from it
LEAN_EXPORT lean_obj_res lean_io_uring_free_buf_ring(b_lean_obj_arg rg, uint16_t bgid, lean_obj_arg w) {
  CHECK_ALIVE(ring_of(rg));
  ring_t *r = ring_of(rg);
  bufring_t *g = find_br(r, bgid);
  if (!g) return io_errno(ENOENT);
  if (g->inflight) return io_errno(EBUSY);
  int e = io_uring_free_buf_ring(&r->ring, g->br, g->count, g->bgid);
  if (e < 0) return io_errno(-e);
  munmap(g->mem, g->maplen);
  *g = r->brs[--r->nbrs];
  return io_unit();
}

static inline void select_group(struct io_uring_sqe *sqe, uint16_t bgid) {
  sqe->flags |= IOSQE_BUFFER_SELECT;
  sqe->buf_group = bgid;
}

#define SELECT_BEGIN()                                    \
  if (!find_br(ring_of(rg), bgid)) return io_errno(ENOENT); \
  BEGIN(OP_SELECT, NULL, NULL)                            \
  op->bgid = bgid;

// Ring.prepReadSelect (ring : @& Ring) (fd : Int32) (bgid : UInt16) (nbytes : UInt32) (offset : UInt64)
//   (userData : UInt64) (sqeFlags : UInt8) : IO OpId
LEAN_EXPORT lean_obj_res lean_io_uring_prep_read_select(b_lean_obj_arg rg, uint32_t fd, uint16_t bgid,
                                                        uint32_t nbytes, uint64_t offset,
                                                        uint64_t user_data, uint8_t sqe_flags,
                                                        lean_obj_arg w) {
  CHECK_ALIVE(ring_of(rg));
  SELECT_BEGIN()
  SQE()
  io_uring_prep_read(sqe, (int32_t)fd, NULL, nbytes, offset);
  select_group(sqe, bgid);
  RETURN_ID();
}

// Ring.prepRecvSelect (ring : @& Ring) (fd : Int32) (bgid : UInt16) (flags : UInt32)
//   (userData : UInt64) (sqeFlags : UInt8) : IO OpId
LEAN_EXPORT lean_obj_res lean_io_uring_prep_recv_select(b_lean_obj_arg rg, uint32_t fd, uint16_t bgid,
                                                        uint32_t flags, uint64_t user_data,
                                                        uint8_t sqe_flags, lean_obj_arg w) {
  CHECK_ALIVE(ring_of(rg));
  SELECT_BEGIN()
  SQE()
  io_uring_prep_recv(sqe, (int32_t)fd, NULL, 0, (int)flags);
  select_group(sqe, bgid);
  RETURN_ID();
}

// Ring.prepRecvMultishot (ring : @& Ring) (fd : Int32) (bgid : UInt16) (flags : UInt32)
//   (userData : UInt64) (sqeFlags : UInt8) : IO OpId
LEAN_EXPORT lean_obj_res lean_io_uring_prep_recv_multishot(b_lean_obj_arg rg, uint32_t fd, uint16_t bgid,
                                                           uint32_t flags, uint64_t user_data,
                                                           uint8_t sqe_flags, lean_obj_arg w) {
  CHECK_ALIVE(ring_of(rg));
  SELECT_BEGIN()
  SQE()
  io_uring_prep_recv_multishot(sqe, (int32_t)fd, NULL, 0, (int)flags);
  select_group(sqe, bgid);
  RETURN_ID();
}

/* ---------- polling ---------- */

// Ring.prepPollAdd / prepPollMultishot (ring : @& Ring) (fd : Int32) (mask : UInt32)
//   (userData : UInt64) (sqeFlags : UInt8) : IO OpId    -- res: the ready events
LEAN_EXPORT lean_obj_res lean_io_uring_prep_poll_add(b_lean_obj_arg rg, uint32_t fd, uint32_t mask,
                                                     uint64_t user_data, uint8_t sqe_flags,
                                                     lean_obj_arg w) {
  CHECK_ALIVE(ring_of(rg));
  BEGIN(OP_PLAIN, NULL, NULL)
  SQE()
  io_uring_prep_poll_add(sqe, (int32_t)fd, mask);
  RETURN_ID();
}

LEAN_EXPORT lean_obj_res lean_io_uring_prep_poll_multishot(b_lean_obj_arg rg, uint32_t fd, uint32_t mask,
                                                           uint64_t user_data, uint8_t sqe_flags,
                                                           lean_obj_arg w) {
  CHECK_ALIVE(ring_of(rg));
  BEGIN(OP_PLAIN, NULL, NULL)
  SQE()
  io_uring_prep_poll_multishot(sqe, (int32_t)fd, mask);
  RETURN_ID();
}

// Ring.prepPollRemove (ring : @& Ring) (target : OpId) (userData : UInt64) (sqeFlags : UInt8) : IO OpId
LEAN_EXPORT lean_obj_res lean_io_uring_prep_poll_remove(b_lean_obj_arg rg, uint64_t target,
                                                        uint64_t user_data, uint8_t sqe_flags,
                                                        lean_obj_arg w) {
  CHECK_ALIVE(ring_of(rg));
  BEGIN(OP_PLAIN, NULL, NULL)
  SQE()
  io_uring_prep_poll_remove(sqe, target);
  RETURN_ID();
}

// Ring.prepPollUpdate (ring : @& Ring) (target : OpId) (mask flags : UInt32)
//   (userData : UInt64) (sqeFlags : UInt8) : IO OpId
// Changes the event mask (and, with IORING_POLL_ADD_MULTI, multishot-ness) of a
// pending poll. Changing its user_data is refused: OpIds must stay stable.
LEAN_EXPORT lean_obj_res lean_io_uring_prep_poll_update(b_lean_obj_arg rg, uint64_t target, uint32_t mask,
                                                        uint32_t flags, uint64_t user_data,
                                                        uint8_t sqe_flags, lean_obj_arg w) {
  CHECK_ALIVE(ring_of(rg));
  if (flags & ~(IORING_POLL_ADD_MULTI | IORING_POLL_ADD_LEVEL)) return io_errno(EINVAL);
  BEGIN(OP_PLAIN, NULL, NULL)
  SQE()
  // new_user_data must be 0 unless IORING_POLL_UPDATE_USER_DATA is set (else -EINVAL)
  io_uring_prep_poll_update(sqe, target, 0, mask, flags | IORING_POLL_UPDATE_EVENTS);
  RETURN_ID();
}

/* ---------- datagrams and messages ---------- */

// Ring.prepSendTo (ring : @& Ring) (fd : Int32) (buf : ByteArray) (addr : ByteArray) (flags : UInt32)
//   (userData : UInt64) (sqeFlags : UInt8) : IO OpId
LEAN_EXPORT lean_obj_res lean_io_uring_prep_sendto(b_lean_obj_arg rg, uint32_t fd, lean_obj_arg buf,
                                                   lean_obj_arg addr, uint32_t flags,
                                                   uint64_t user_data, uint8_t sqe_flags,
                                                   lean_obj_arg w) {
  CHECK_ALIVE(ring_of(rg));
  BEGIN(OP_WRITE, buf, addr)
  SQE()
  io_uring_prep_sendto(sqe, (int32_t)fd, lean_sarray_cptr(buf), lean_sarray_size(buf), (int)flags,
                       (const struct sockaddr *)lean_sarray_cptr(addr),
                       (socklen_t)lean_sarray_size(addr));
  RETURN_ID();
}

// Ring.prepSendMsg (ring : @& Ring) (fd : Int32) (buf addr control : ByteArray) (flags : UInt32)
//   (userData : UInt64) (sqeFlags : UInt8) : IO OpId
// Empty `addr`: no destination (connected socket). Empty `control`: no ancillary data.
LEAN_EXPORT lean_obj_res lean_io_uring_prep_sendmsg(b_lean_obj_arg rg, uint32_t fd, lean_obj_arg buf,
                                                    lean_obj_arg addr, lean_obj_arg ctl,
                                                    uint32_t flags, uint64_t user_data,
                                                    uint8_t sqe_flags, lean_obj_arg w) {
  CHECK_ALIVE(ring_of(rg));
  BEGIN(OP_SENDMSG, buf, NULL)
  op->aux[0] = addr;
  op->aux[1] = ctl;
  op->iov1 = (struct iovec){ lean_sarray_cptr(buf), lean_sarray_size(buf) };
  op->msg = (struct msghdr){
    .msg_name = lean_sarray_size(addr) ? lean_sarray_cptr(addr) : NULL,
    .msg_namelen = (socklen_t)lean_sarray_size(addr),
    .msg_iov = &op->iov1, .msg_iovlen = 1,
    .msg_control = lean_sarray_size(ctl) ? lean_sarray_cptr(ctl) : NULL,
    .msg_controllen = lean_sarray_size(ctl),
  };
  SQE()
  io_uring_prep_sendmsg(sqe, (int32_t)fd, &op->msg, flags);
  RETURN_ID();
}

// Ring.prepRecvMsg (ring : @& Ring) (fd : Int32) (buf : ByteArray) (nbytes controlLen flags : UInt32)
//   (userData : UInt64) (sqeFlags : UInt8) : IO OpId
// Buffers back: #[data, source address, control, msg_flags]; `buf` reused as in prepRead.
LEAN_EXPORT lean_obj_res lean_io_uring_prep_recvmsg(b_lean_obj_arg rg, uint32_t fd, lean_obj_arg buf,
                                                    uint32_t nbytes, uint32_t ctl_len, uint32_t flags,
                                                    uint64_t user_data, uint8_t sqe_flags,
                                                    lean_obj_arg w) {
  CHECK_ALIVE(ring_of(rg));
  buf = read_buf(buf, nbytes);
  BEGIN(OP_RECVMSG, buf, NULL)
  lean_object *name = lean_alloc_sarray(1, 0, sizeof(struct sockaddr_storage));
  lean_object *ctl = ctl_len ? lean_alloc_sarray(1, 0, ctl_len) : NULL;
  op->aux[0] = name;
  op->aux[1] = ctl;
  op->iov1 = (struct iovec){ lean_sarray_cptr(buf), nbytes };
  op->msg = (struct msghdr){
    .msg_name = lean_sarray_cptr(name), .msg_namelen = sizeof(struct sockaddr_storage),
    .msg_iov = &op->iov1, .msg_iovlen = 1,
    .msg_control = ctl ? lean_sarray_cptr(ctl) : NULL, .msg_controllen = ctl_len,
  };
  SQE()
  io_uring_prep_recvmsg(sqe, (int32_t)fd, &op->msg, flags);
  RETURN_ID();
}

// Ring.prepRecvMsgMultishot (ring : @& Ring) (fd : Int32) (bgid : UInt16) (controlLen flags : UInt32)
//   (userData : UInt64) (sqeFlags : UInt8) : IO OpId
// One completion per message, each with buffers like prepRecvMsg, from group `bgid`.
LEAN_EXPORT lean_obj_res lean_io_uring_prep_recvmsg_multishot(b_lean_obj_arg rg, uint32_t fd,
                                                              uint16_t bgid, uint32_t ctl_len,
                                                              uint32_t flags, uint64_t user_data,
                                                              uint8_t sqe_flags, lean_obj_arg w) {
  CHECK_ALIVE(ring_of(rg));
  if (!find_br(ring_of(rg), bgid)) return io_errno(ENOENT);
  BEGIN(OP_SELECT, NULL, NULL)
  op->bgid = bgid;
  op->recvmsg = 1;
  op->msg = (struct msghdr){ .msg_namelen = sizeof(struct sockaddr_storage), .msg_controllen = ctl_len };
  SQE()
  io_uring_prep_recvmsg_multishot(sqe, (int32_t)fd, &op->msg, flags);
  select_group(sqe, bgid);
  RETURN_ID();
}

/* ---------- socket options ---------- */

// Ring.prepSetsockopt (ring : @& Ring) (fd : Int32) (level optname : UInt32) (value : ByteArray)
//   (userData : UInt64) (sqeFlags : UInt8) : IO OpId          -- Linux 6.7+
LEAN_EXPORT lean_obj_res lean_io_uring_prep_setsockopt(b_lean_obj_arg rg, uint32_t fd, uint32_t level,
                                                       uint32_t optname, lean_obj_arg value,
                                                       uint64_t user_data, uint8_t sqe_flags,
                                                       lean_obj_arg w) {
  CHECK_ALIVE(ring_of(rg));
  BEGIN(OP_PLAIN, NULL, value)
  SQE()
  io_uring_prep_cmd_sock(sqe, SOCKET_URING_OP_SETSOCKOPT, (int32_t)fd, (int)level, (int)optname,
                         lean_sarray_cptr(value), (int)lean_sarray_size(value));
  RETURN_ID();
}

// Ring.prepGetsockopt (ring : @& Ring) (fd : Int32) (level optname len : UInt32)
//   (userData : UInt64) (sqeFlags : UInt8) : IO OpId          -- Linux 6.7+; res: the length
LEAN_EXPORT lean_obj_res lean_io_uring_prep_getsockopt(b_lean_obj_arg rg, uint32_t fd, uint32_t level,
                                                       uint32_t optname, uint32_t len,
                                                       uint64_t user_data, uint8_t sqe_flags,
                                                       lean_obj_arg w) {
  CHECK_ALIVE(ring_of(rg));
  lean_object *buf = lean_alloc_sarray(1, 0, len);
  BEGIN(OP_READ, buf, NULL)
  SQE()
  io_uring_prep_cmd_sock(sqe, SOCKET_URING_OP_GETSOCKOPT, (int32_t)fd, (int)level, (int)optname,
                         lean_sarray_cptr(buf), (int)len);
  RETURN_ID();
}

/* ---------- filesystem ---------- */

#define PATH_OP(name, args, prep_call)                                                  \
  LEAN_EXPORT lean_obj_res name args {                                                  \
    PATH_CHECK(path)                                                                    \
    if (ring_of(rg)->exited) { lean_dec(path); return io_errno(EBADF); }                \
    BEGIN(OP_PLAIN, NULL, path)                                                         \
    SQE()                                                                               \
    prep_call;                                                                          \
    RETURN_ID();                                                                        \
  }

// Ring.prepMkdirat (ring) (dirfd : Int32) (path : String) (mode : UInt32) (userData) (sqeFlags)
PATH_OP(lean_io_uring_prep_mkdirat,
        (b_lean_obj_arg rg, uint32_t dirfd, lean_obj_arg path, uint32_t mode, uint64_t user_data,
         uint8_t sqe_flags, lean_obj_arg w),
        io_uring_prep_mkdirat(sqe, (int32_t)dirfd, path_c, (mode_t)mode))

// Ring.prepUnlinkat (ring) (dirfd : Int32) (path : String) (flags : UInt32) (userData) (sqeFlags)
PATH_OP(lean_io_uring_prep_unlinkat,
        (b_lean_obj_arg rg, uint32_t dirfd, lean_obj_arg path, uint32_t flags, uint64_t user_data,
         uint8_t sqe_flags, lean_obj_arg w),
        io_uring_prep_unlinkat(sqe, (int32_t)dirfd, path_c, (int)flags))

#define PATH2_OP(name, args, prep_call)                                                 \
  LEAN_EXPORT lean_obj_res name args {                                                  \
    PATH2_CHECK(path, path2)                                                            \
    if (ring_of(rg)->exited) { lean_dec(path); lean_dec(path2); return io_errno(EBADF); } \
    BEGIN(OP_PLAIN, NULL, path)                                                         \
    op->aux[0] = path2;                                                                 \
    SQE()                                                                               \
    prep_call;                                                                          \
    RETURN_ID();                                                                        \
  }

// Ring.prepRenameat (ring) (olddirfd : Int32) (path : String) (newdirfd : Int32) (path2 : String)
//   (flags : UInt32) (userData) (sqeFlags)
PATH2_OP(lean_io_uring_prep_renameat,
         (b_lean_obj_arg rg, uint32_t olddfd, lean_obj_arg path, uint32_t newdfd, lean_obj_arg path2,
          uint32_t flags, uint64_t user_data, uint8_t sqe_flags, lean_obj_arg w),
         io_uring_prep_renameat(sqe, (int32_t)olddfd, path_c, (int32_t)newdfd,
                                path2_c, flags))

// Ring.prepLinkat (ring) (olddirfd : Int32) (path : String) (newdirfd : Int32) (path2 : String)
//   (flags : UInt32) (userData) (sqeFlags)
PATH2_OP(lean_io_uring_prep_linkat,
         (b_lean_obj_arg rg, uint32_t olddfd, lean_obj_arg path, uint32_t newdfd, lean_obj_arg path2,
          uint32_t flags, uint64_t user_data, uint8_t sqe_flags, lean_obj_arg w),
         io_uring_prep_linkat(sqe, (int32_t)olddfd, path_c, (int32_t)newdfd,
                              path2_c, (int)flags))

// Ring.prepSymlinkat (ring) (target : String) (newdirfd : Int32) (linkpath : String) (userData) (sqeFlags)
PATH2_OP(lean_io_uring_prep_symlinkat,
         (b_lean_obj_arg rg, lean_obj_arg path, uint32_t newdfd, lean_obj_arg path2,
          uint64_t user_data, uint8_t sqe_flags, lean_obj_arg w),
         io_uring_prep_symlinkat(sqe, path_c, (int32_t)newdfd, path2_c))

// Ring.prepOpenat2 (ring) (dirfd : Int32) (path : String) (flags mode resolve : UInt64) (userData) (sqeFlags)
LEAN_EXPORT lean_obj_res lean_io_uring_prep_openat2(b_lean_obj_arg rg, uint32_t dirfd, lean_obj_arg path,
                                                    uint64_t flags, uint64_t mode, uint64_t resolve,
                                                    uint64_t user_data, uint8_t sqe_flags,
                                                    lean_obj_arg w) {
  CHECK_ALIVE(ring_of(rg));
  PATH_CHECK(path)
  BEGIN(OP_PLAIN, NULL, path)
  op->how = (struct open_how){ .flags = flags, .mode = mode, .resolve = resolve };
  SQE()
  io_uring_prep_openat2(sqe, (int32_t)dirfd, path_c, &op->how);
  RETURN_ID();
}

// Ring.prepFtruncate (ring) (fd : Int32) (len : UInt64) (userData) (sqeFlags)   -- Linux 6.9+
LEAN_EXPORT lean_obj_res lean_io_uring_prep_ftruncate(b_lean_obj_arg rg, uint32_t fd, uint64_t len,
                                                      uint64_t user_data, uint8_t sqe_flags,
                                                      lean_obj_arg w) {
  CHECK_ALIVE(ring_of(rg));
  BEGIN(OP_PLAIN, NULL, NULL)
  SQE()
  io_uring_prep_ftruncate(sqe, (int32_t)fd, (loff_t)len);
  RETURN_ID();
}

// Ring.prepFadvise (ring) (fd : Int32) (offset len : UInt64) (advice : UInt32) (userData) (sqeFlags)
LEAN_EXPORT lean_obj_res lean_io_uring_prep_fadvise(b_lean_obj_arg rg, uint32_t fd, uint64_t offset,
                                                    uint64_t len, uint32_t advice, uint64_t user_data,
                                                    uint8_t sqe_flags, lean_obj_arg w) {
  CHECK_ALIVE(ring_of(rg));
  BEGIN(OP_PLAIN, NULL, NULL)
  SQE()
  io_uring_prep_fadvise64(sqe, (int32_t)fd, offset, (off_t)len, (int)advice);
  RETURN_ID();
}

// Ring.prepSyncFileRange (ring) (fd : Int32) (offset : UInt64) (len flags : UInt32) (userData) (sqeFlags)
LEAN_EXPORT lean_obj_res lean_io_uring_prep_sync_file_range(b_lean_obj_arg rg, uint32_t fd, uint64_t offset,
                                                            uint32_t len, uint32_t flags,
                                                            uint64_t user_data, uint8_t sqe_flags,
                                                            lean_obj_arg w) {
  CHECK_ALIVE(ring_of(rg));
  BEGIN(OP_PLAIN, NULL, NULL)
  SQE()
  io_uring_prep_sync_file_range(sqe, (int32_t)fd, len, offset, (int)flags);
  RETURN_ID();
}

// Ring.prepPipe (ring) (flags : UInt32) (userData) (sqeFlags)   -- buffer: both fds (decode with Cqe.pipeFds?)
LEAN_EXPORT lean_obj_res lean_io_uring_prep_pipe(b_lean_obj_arg rg, uint32_t flags, uint64_t user_data,
                                                 uint8_t sqe_flags, lean_obj_arg w) {
  CHECK_ALIVE(ring_of(rg));
  lean_object *fds = lean_alloc_sarray(1, 0, 2 * sizeof(int));
  BEGIN(OP_PIPE, fds, NULL)
  SQE()
  io_uring_prep_pipe(sqe, (int *)lean_sarray_cptr(fds), (int)flags);
  RETURN_ID();
}

// Ring.prepSplice (ring) (fdIn : Int32) (offIn : Int64) (fdOut : Int32) (offOut : Int64) (nbytes flags : UInt32)
//   (userData) (sqeFlags)   -- offsets -1: use (and advance) the file position / pipes
LEAN_EXPORT lean_obj_res lean_io_uring_prep_splice(b_lean_obj_arg rg, uint32_t fd_in, uint64_t off_in,
                                                   uint32_t fd_out, uint64_t off_out, uint32_t nbytes,
                                                   uint32_t flags, uint64_t user_data,
                                                   uint8_t sqe_flags, lean_obj_arg w) {
  CHECK_ALIVE(ring_of(rg));
  BEGIN(OP_PLAIN, NULL, NULL)
  SQE()
  io_uring_prep_splice(sqe, (int32_t)fd_in, (int64_t)off_in, (int32_t)fd_out, (int64_t)off_out,
                       nbytes, flags);
  RETURN_ID();
}

// Ring.prepTee (ring) (fdIn fdOut : Int32) (nbytes flags : UInt32) (userData) (sqeFlags)
LEAN_EXPORT lean_obj_res lean_io_uring_prep_tee(b_lean_obj_arg rg, uint32_t fd_in, uint32_t fd_out,
                                                uint32_t nbytes, uint32_t flags, uint64_t user_data,
                                                uint8_t sqe_flags, lean_obj_arg w) {
  CHECK_ALIVE(ring_of(rg));
  BEGIN(OP_PLAIN, NULL, NULL)
  SQE()
  io_uring_prep_tee(sqe, (int32_t)fd_in, (int32_t)fd_out, nbytes, flags);
  RETURN_ID();
}

// Ring.prepCancelFd (ring) (fd : Int32) (flags : UInt32) (userData) (sqeFlags)
// Cancels the first (with CancelFlags.all: every) op on `fd`; res: the count with `all`.
LEAN_EXPORT lean_obj_res lean_io_uring_prep_cancel_fd(b_lean_obj_arg rg, uint32_t fd, uint32_t flags,
                                                      uint64_t user_data, uint8_t sqe_flags,
                                                      lean_obj_arg w) {
  CHECK_ALIVE(ring_of(rg));
  BEGIN(OP_PLAIN, NULL, NULL)
  SQE()
  io_uring_prep_cancel_fd(sqe, (int32_t)fd, flags);
  RETURN_ID();
}

/* ---------- eventfd and batch reaping ---------- */

// Ring.registerEventfd (ring : @& Ring) (fd : Int32) (async : Bool) : IO Unit
LEAN_EXPORT lean_obj_res lean_io_uring_register_eventfd(b_lean_obj_arg rg, uint32_t fd, uint8_t async,
                                                        lean_obj_arg w) {
  CHECK_ALIVE(ring_of(rg));
  ring_t *r = ring_of(rg);
  int e = async ? io_uring_register_eventfd_async(&r->ring, (int32_t)fd)
                : io_uring_register_eventfd(&r->ring, (int32_t)fd);
  return e < 0 ? io_errno(-e) : io_unit();
}

// Ring.unregisterEventfd (ring : @& Ring) : IO Unit
LEAN_EXPORT lean_obj_res lean_io_uring_unregister_eventfd(b_lean_obj_arg rg, lean_obj_arg w) {
  CHECK_ALIVE(ring_of(rg));
  int e = io_uring_unregister_eventfd(&ring_of(rg)->ring);
  return e < 0 ? io_errno(-e) : io_unit();
}

// Ring.waitBatch (ring : @& Ring) (waitNr max : UInt32) (timeoutNs : UInt64) : IO (Array Cqe)
// Waits until at least `waitNr` completions are ready (or `timeoutNs` passes; 0 = no
// timeout; waitNr = 0: don't wait), then reaps up to `max` of them in one go.
LEAN_EXPORT lean_obj_res lean_io_uring_wait_batch(b_lean_obj_arg rg, uint32_t wait_nr, uint32_t max,
                                                  uint64_t timeout_ns, lean_obj_arg w) {
  CHECK_ALIVE(ring_of(rg));
  ring_t *r = ring_of(rg);
  if (wait_nr > 0) {
    for (;;) {
      struct io_uring_cqe *cqe;
      struct __kernel_timespec ts = ns_to_ts(timeout_ns);
      int e = io_uring_wait_cqes(&r->ring, &cqe, wait_nr, timeout_ns ? &ts : NULL, NULL);
      if (e == -EINTR) continue;
      if (e == -ETIME) break;
      if (e < 0) return io_errno(-e);
      break;
    }
  }
  lean_object *out = lean_mk_empty_array();
  lean_object *err = NULL;
  struct io_uring_cqe *cqes[64];
  while (lean_array_size(out) < max) {
    unsigned want = max - (unsigned)lean_array_size(out);
    unsigned n = io_uring_peek_batch_cqe(&r->ring, cqes, want < 64 ? want : 64);
    if (n == 0) break;
    for (unsigned i = 0; i < n; i++) {
      lean_object *c = reap(r, cqes[i], err ? &(lean_object *){NULL} : &err);
      if (c) out = lean_array_push(out, c);
    }
    io_uring_cq_advance(&r->ring, n);
  }
  if (err) {
    lean_dec(out);
    return err;
  }
  return lean_io_result_mk_ok(out);
}

/* ---------- plain syscalls (outside the ring) ---------- */

// Blocking helpers for things io_uring cannot do (or only on newer kernels).

// Sys.setsockopt (fd : Int32) (level optname : UInt32) (value : @& ByteArray) : IO Unit
LEAN_EXPORT lean_obj_res lean_io_uring_sys_setsockopt(uint32_t fd, uint32_t level, uint32_t optname,
                                                      b_lean_obj_arg value, lean_obj_arg w) {
  if (setsockopt((int32_t)fd, (int)level, (int)optname, lean_sarray_cptr(value),
                 (socklen_t)lean_sarray_size(value)) < 0)
    return io_errno(errno);
  return io_unit();
}

// Sys.getsockopt (fd : Int32) (level optname len : UInt32) : IO ByteArray
LEAN_EXPORT lean_obj_res lean_io_uring_sys_getsockopt(uint32_t fd, uint32_t level, uint32_t optname,
                                                      uint32_t len, lean_obj_arg w) {
  lean_object *b = lean_alloc_sarray(1, 0, len);
  socklen_t l = len;
  if (getsockopt((int32_t)fd, (int)level, (int)optname, lean_sarray_cptr(b), &l) < 0) {
    int e = errno;
    lean_dec(b);
    return io_errno(e);
  }
  lean_sarray_set_size(b, l < len ? l : len);
  return lean_io_result_mk_ok(b);
}

static lean_obj_res sockname(uint32_t fd, int peer) {
  struct sockaddr_storage ss;
  socklen_t l = sizeof ss;
  int e = peer ? getpeername((int32_t)fd, (struct sockaddr *)&ss, &l)
               : getsockname((int32_t)fd, (struct sockaddr *)&ss, &l);
  if (e < 0) return io_errno(errno);
  return lean_io_result_mk_ok(bytes_of(&ss, l < sizeof ss ? l : sizeof ss));
}

// Sys.getsockname / getpeername (fd : Int32) : IO ByteArray   -- encoded sockaddr
LEAN_EXPORT lean_obj_res lean_io_uring_sys_getsockname(uint32_t fd, lean_obj_arg w) { return sockname(fd, 0); }
LEAN_EXPORT lean_obj_res lean_io_uring_sys_getpeername(uint32_t fd, lean_obj_arg w) { return sockname(fd, 1); }

// Sys.eventfd (initval flags : UInt32) : IO Int32
LEAN_EXPORT lean_obj_res lean_io_uring_sys_eventfd(uint32_t initval, uint32_t flags, lean_obj_arg w) {
  int fd = eventfd(initval, (int)flags);
  if (fd < 0) return io_errno(errno);
  return lean_io_result_mk_ok(lean_box_uint32((uint32_t)fd));
}

// Arch-dependent open(2) flags: 0 directory, 1 nofollow, 2 direct, 3 path, 4 tmpfile,
// 5 noatime, 6 sync, 7 dsync.
LEAN_EXPORT uint32_t lean_io_uring_open_flag(uint8_t which) {
  static const uint32_t v[] = { O_DIRECTORY, O_NOFOLLOW, O_DIRECT, O_PATH, O_TMPFILE,
                                O_NOATIME, O_SYNC, O_DSYNC };
  return which < sizeof v / sizeof v[0] ? v[which] : 0;
}

/* ---------- probing ---------- */

// Ring.opSupported (ring : @& Ring) (opcode : UInt8) : IO Bool
LEAN_EXPORT lean_obj_res lean_io_uring_op_supported(b_lean_obj_arg rg, uint8_t opcode, lean_obj_arg w) {
  CHECK_ALIVE(ring_of(rg));
  struct io_uring_probe *probe = io_uring_get_probe_ring(&ring_of(rg)->ring);
  if (!probe) return io_errno(ENOMEM);
  int ok = io_uring_opcode_supported(probe, opcode);
  io_uring_free_probe(probe);
  return lean_io_result_mk_ok(lean_box(ok ? 1 : 0));
}

/* ---------- submit / complete ---------- */

// Ring.submit (ring : @& Ring) : IO UInt32
LEAN_EXPORT lean_obj_res lean_io_uring_submit(b_lean_obj_arg rg, lean_obj_arg w) {
  CHECK_ALIVE(ring_of(rg));
  ring_t *r = ring_of(rg);
  int n = io_uring_submit(&r->ring);
  if (n < 0) return io_errno(-n);
  r->chain_open = 0;
  return lean_io_result_mk_ok(lean_box_uint32((uint32_t)n));
}

// Ring.close: drain outstanding ops, then io_uring_queue_exit (unmaps the
// rings, closes the ring fd). The ring must not be used afterwards; the
// finalizer skips the teardown via the exited flag. Fails with EBUSY if
// outstanding ops could not be drained (the ring is then left untouched).
LEAN_EXPORT lean_obj_res lean_io_uring_queue_exit(b_lean_obj_arg rg, lean_obj_arg w) {
  ring_t *r = ring_of(rg);
  if (r->exited) return io_unit();
  if (!ring_drain(r)) return io_errno(EBUSY);
  ring_teardown(r);
  return io_unit();
}

// Ring.submitAndWait (ring : @& Ring) (waitNr : UInt32) : IO UInt32
LEAN_EXPORT lean_obj_res lean_io_uring_submit_and_wait(b_lean_obj_arg rg, uint32_t wait_nr, lean_obj_arg w) {
  CHECK_ALIVE(ring_of(rg));
  ring_t *r = ring_of(rg);
  int n = io_uring_submit_and_wait(&r->ring, wait_nr);
  if (n < 0) return io_errno(-n);
  r->chain_open = 0;
  return lean_io_result_mk_ok(lean_box_uint32((uint32_t)n));
}

// Ring.waitCqe (ring : @& Ring) : IO Cqe   -- blocks; consumes the CQE
LEAN_EXPORT lean_obj_res lean_io_uring_wait_cqe(b_lean_obj_arg rg, lean_obj_arg w) {
  CHECK_ALIVE(ring_of(rg));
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
  CHECK_ALIVE(ring_of(rg));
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
  CHECK_ALIVE(ring_of(rg));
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
  CHECK_ALIVE(ring_of(rg));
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
LEAN_EXPORT uint32_t lean_io_uring_major_version(b_lean_obj_arg unit) { return IO_URING_VERSION_MAJOR; }
LEAN_EXPORT uint32_t lean_io_uring_minor_version(b_lean_obj_arg unit) { return IO_URING_VERSION_MINOR; }
