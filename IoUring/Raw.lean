/-!
# IoUring.Raw

Thin bindings to [liburing](https://github.com/axboe/liburing), close to 1:1
with the C API: `UInt64` user data, `Int32` results (`-errno` on failure).
A typed layer is meant to be built on top of this module.

Every `prep*` call queues one submission queue entry (SQE). If the submission
queue is full, pending entries are submitted first, except in the middle of a
linked chain, where `prep*` fails with `EBUSY` instead of splitting the chain.
Nothing reaches the kernel until `submit`/`submitAndWait` (or such an
automatic flush).

Every `prep*` returns the new operation's `OpId`, which identifies it to
`prepCancel`, `prepTimeoutRemove` and `prepTimeoutUpdate`, and is reported
back in `Cqe.opId`. `userData` is carried through untouched for the caller.

Buffers and paths passed to `prep*` are kept alive by the ring until the
matching completion is reaped with `waitCqe`/`peekCqe`; buffers are handed
back in `Cqe.buffers`.

A `Ring` is not thread-safe: do not use one ring from several threads at once.
-/

namespace IoUring.Raw

/-- liburing version this library was compiled against. -/
@[extern "lean_io_uring_major_version"] opaque majorVersion : Unit → UInt32
@[extern "lean_io_uring_minor_version"] opaque minorVersion : Unit → UInt32

/-! ## Constants -/

/-- `AT_FDCWD`: resolve relative paths against the current directory. -/
def atFdcwd : Int32 := -100

/-- Use (and advance) the file's current position instead of an explicit offset. -/
def currentPos : UInt64 := UInt64.ofNat (2^64 - 1)

/-!
Per-SQE flags (`IOSQE_*`), the last argument of every `prep*`.
Only these are accepted for now; others fail with `EINVAL` until the features
they depend on are bound (`FIXED_FILE`, `BUFFER_SELECT`, `CQE_SKIP_SUCCESS`).
-/
namespace SqeFlags
/-- Start only after all previously submitted SQEs have completed. -/
def ioDrain    : UInt8 := 0x02
/-- Link the next SQE: it starts after this one completes, and is cancelled
(`-ECANCELED`) if this one fails. -/
def ioLink     : UInt8 := 0x04
/-- Like `ioLink`, but the chain continues even if this one fails. -/
def ioHardlink : UInt8 := 0x08
/-- Always issue from an io-wq worker instead of trying inline first. -/
def async      : UInt8 := 0x10
end SqeFlags

/-! Common `open(2)` flags (values shared by Linux x86-64 and aarch64). -/
namespace OpenFlags
def rdonly   : UInt32 := 0o0
def wronly   : UInt32 := 0o1
def rdwr     : UInt32 := 0o2
def creat    : UInt32 := 0o100
def excl     : UInt32 := 0o200
def trunc    : UInt32 := 0o1000
def append   : UInt32 := 0o2000
def nonblock : UInt32 := 0o4000
def cloexec  : UInt32 := 0o2000000
end OpenFlags

/-! `AT_*` flags for `prepStatx`. -/
namespace AtFlags
def symlinkNofollow : UInt32 := 0x100
def emptyPath       : UInt32 := 0x1000
end AtFlags

/-! `STATX_*` mask bits for `prepStatx`. -/
namespace StatxMask
def basicStats : UInt32 := 0x7ff
def btime      : UInt32 := 0x800
end StatxMask

/-! `IORING_FSYNC_*` flags for `prepFsync`. -/
namespace FsyncFlags
def datasync : UInt32 := 1
end FsyncFlags

/-! `FALLOC_FL_*` modes for `prepFallocate`. -/
namespace FallocateMode
def keepSize  : UInt32 := 0x01
def punchHole : UInt32 := 0x02
def zeroRange : UInt32 := 0x10
end FallocateMode

/-! Timeout flags (`IORING_TIMEOUT_*`) for `prepTimeout`, `prepLinkTimeout`, `prepTimeoutUpdate`. -/
namespace TimeoutFlags
/-- The timeout is an absolute time on the chosen clock, not a duration. -/
def abs          : UInt32 := 0x01
/-- Use `CLOCK_BOOTTIME` (default: `CLOCK_MONOTONIC`). -/
def boottime     : UInt32 := 0x04
/-- Use `CLOCK_REALTIME`. -/
def realtime     : UInt32 := 0x08
/-- Expiry does not count as a failure: `res` is still `-ETIME`, but an
SQE linked after the timeout (`SqeFlags.ioLink`) runs instead of being
cancelled. -/
def etimeSuccess : UInt32 := 0x20
/-- Fire repeatedly (every period; `count` times, or forever if 0). -/
def multishot    : UInt32 := 0x40
end TimeoutFlags

/-! Cancel flags (`IORING_ASYNC_CANCEL_*`) for `prepCancel`. -/
namespace CancelFlags
/-- Cancel every op matching the target, not just the first. -/
def all : UInt32 := 0x01
/-- Ignore the target and cancel any (with `all`: every) in-flight op. -/
def any : UInt32 := 0x04
end CancelFlags

/-! Error numbers that io_uring results commonly carry (negated in `Cqe.res`). -/
namespace Errno
def enoent    : Int32 := 2
def eintr     : Int32 := 4
def ebadf     : Int32 := 9
def ebusy     : Int32 := 16
def einval    : Int32 := 22
def etime     : Int32 := 62
def ealready  : Int32 := 114
def ecanceled : Int32 := 125
end Errno

/-! ## Completions -/

/--
Identifies a queued operation within its ring. Assigned by `prep*` from a
per-ring counter starting at 1, so ids are never reused.
-/
structure OpId where
  val : UInt64
  deriving BEq, Hashable, Ord, Repr, Inhabited

instance : ToString OpId := ⟨fun i => s!"op#{i.val}"⟩

/-- A completion queue entry, copied out of the ring (already marked as seen). -/
structure Cqe where
  /-- Buffers returned to the caller:
  * `prepRead`/`prepWrite`/`prepStatx`: one buffer;
  * `prepReadv`/`prepWritev`: the buffer array;
  * other ops: empty.

  After a successful read, buffer sizes reflect the bytes read. -/
  buffers : Array ByteArray := #[]
  userData : UInt64
  /-- The op this completion belongs to, as returned by its `prep*`. -/
  opId : OpId
  /-- Result of the operation; negative values are `-errno`. -/
  res : Int32
  flags : UInt32
  deriving Inhabited

/-- The first returned buffer, for single-buffer ops. -/
def Cqe.buffer? (c : Cqe) : Option ByteArray := c.buffers[0]?

instance : Repr Cqe where
  reprPrec c _ :=
    s!"\{ opId := {c.opId}, userData := {c.userData}, res := {c.res}, flags := {c.flags}, " ++
    s!"buffers := {c.buffers.map (·.size)} bytes }"

@[extern "lean_io_uring_check_res"]
private opaque checkRes (res : Int32) : IO UInt32

/-- The non-negative result, or an `IO.Error` decoded from `-res`. -/
def Cqe.check (c : Cqe) : IO UInt32 := checkRes c.res

/-! ## statx -/

structure StatxTimestamp where
  sec : Int64
  nsec : UInt32
  deriving Repr, BEq, Inhabited

/-- Decoded `struct statx`. Fields not requested in the mask may be zero. -/
structure Statx where
  mask : UInt32
  blksize : UInt32
  attributes : UInt64
  nlink : UInt32
  uid : UInt32
  gid : UInt32
  mode : UInt16
  ino : UInt64
  size : UInt64
  blocks : UInt64
  attributesMask : UInt64
  atime : StatxTimestamp
  btime : StatxTimestamp
  ctime : StatxTimestamp
  mtime : StatxTimestamp
  rdevMajor : UInt32
  rdevMinor : UInt32
  devMajor : UInt32
  devMinor : UInt32
  deriving Repr, Inhabited

namespace Statx

-- Little-endian decoding; the C shim statically asserts the layout.
private def u8 (b : ByteArray) (o : Nat) : UInt64 := (b.get! o).toUInt64
private def u64 (b : ByteArray) (o : Nat) : UInt64 :=
  (List.range 8).foldl (fun acc i => acc ||| (u8 b (o + i) <<< (8 * i).toUInt64)) 0
private def u32 (b : ByteArray) (o : Nat) : UInt32 :=
  ((List.range 4).foldl (fun acc i => acc ||| (u8 b (o + i) <<< (8 * i).toUInt64)) 0).toUInt32
private def u16 (b : ByteArray) (o : Nat) : UInt16 :=
  (u8 b o ||| (u8 b (o + 1) <<< 8)).toUInt16
private def ts (b : ByteArray) (o : Nat) : StatxTimestamp :=
  { sec := (u64 b o).toInt64, nsec := u32 b (o + 8) }

/-- Decode the buffer returned by a successful `prepStatx`. -/
def ofBytes? (b : ByteArray) : Option Statx :=
  if b.size < 256 then none else some {
    mask := u32 b 0, blksize := u32 b 4, attributes := u64 b 8,
    nlink := u32 b 16, uid := u32 b 20, gid := u32 b 24, mode := u16 b 28,
    ino := u64 b 32, size := u64 b 40, blocks := u64 b 48, attributesMask := u64 b 56,
    atime := ts b 64, btime := ts b 80, ctime := ts b 96, mtime := ts b 112,
    rdevMajor := u32 b 128, rdevMinor := u32 b 132,
    devMajor := u32 b 136, devMinor := u32 b 140 }

end Statx

/-! ## Ring -/

private opaque RingPointed : NonemptyType

/--
An `io_uring` instance. When no longer referenced, in-flight operations are
cancelled and drained, then the ring is torn down with `io_uring_queue_exit`.
-/
def Ring : Type := RingPointed.type

instance : Nonempty Ring := RingPointed.property

namespace Ring

/-- `io_uring_queue_init(entries, ring, flags)`. -/
@[extern "lean_io_uring_queue_init"]
opaque init (entries : UInt32) (flags : UInt32 := 0) : IO Ring

/-- Queue a no-op. -/
@[extern "lean_io_uring_prep_nop"]
opaque prepNop (ring : @& Ring) (userData : UInt64) (sqeFlags : UInt8 := 0) : IO OpId

/--
Queue a read of up to `nbytes` from `fd` at `offset` (or `currentPos`).

`buf` is reused if this is its only reference and its capacity is at least
`nbytes`; otherwise a fresh buffer is allocated. The filled buffer comes back
in `Cqe.buffers`.
-/
@[extern "lean_io_uring_prep_read"]
opaque prepRead (ring : @& Ring) (fd : Int32) (buf : ByteArray) (nbytes : UInt32)
  (offset : UInt64) (userData : UInt64) (sqeFlags : UInt8 := 0) : IO OpId

/--
Queue a write of all of `buf` to `fd` at `offset` (or `currentPos`).
`Cqe.res` is the number of bytes written, which may be fewer than `buf.size`.
-/
@[extern "lean_io_uring_prep_write"]
opaque prepWrite (ring : @& Ring) (fd : Int32) (buf : ByteArray)
  (offset : UInt64) (userData : UInt64) (sqeFlags : UInt8 := 0) : IO OpId

/--
Queue `preadv`: buffer `i` receives up to `lens[i]` bytes, filled in order.
`bufs` and `lens` must have the same size (else `EINVAL`). Each buffer is
reused under the same rule as `prepRead`. The buffers come back in
`Cqe.buffers`, sized by how many bytes each received.
-/
@[extern "lean_io_uring_prep_readv"]
opaque prepReadv (ring : @& Ring) (fd : Int32) (bufs : Array ByteArray) (lens : @& Array UInt32)
  (offset : UInt64) (userData : UInt64) (sqeFlags : UInt8 := 0) : IO OpId

/-- Queue `pwritev` of all of `bufs`, in order. -/
@[extern "lean_io_uring_prep_writev"]
opaque prepWritev (ring : @& Ring) (fd : Int32) (bufs : Array ByteArray)
  (offset : UInt64) (userData : UInt64) (sqeFlags : UInt8 := 0) : IO OpId

/-- Queue `fsync(fd)`, or `fdatasync` with `FsyncFlags.datasync`. -/
@[extern "lean_io_uring_prep_fsync"]
opaque prepFsync (ring : @& Ring) (fd : Int32) (fsyncFlags : UInt32 := 0)
  (userData : UInt64) (sqeFlags : UInt8 := 0) : IO OpId

/-- Queue `fallocate(fd, mode, offset, len)`. -/
@[extern "lean_io_uring_prep_fallocate"]
opaque prepFallocate (ring : @& Ring) (fd : Int32) (mode : UInt32) (offset len : UInt64)
  (userData : UInt64) (sqeFlags : UInt8 := 0) : IO OpId

/--
Queue `statx(dirfd, path, flags, mask)`. On success the completion's buffer
holds a `struct statx`; decode it with `Statx.ofBytes?`.
-/
@[extern "lean_io_uring_prep_statx"]
opaque prepStatx (ring : @& Ring) (dirfd : Int32) (path : String) (flags mask : UInt32)
  (userData : UInt64) (sqeFlags : UInt8 := 0) : IO OpId

/-- Queue `openat(dirfd, path, flags, mode)`. `Cqe.res` is the new fd. -/
@[extern "lean_io_uring_prep_openat"]
opaque prepOpenat (ring : @& Ring) (dirfd : Int32) (path : String) (flags : UInt32)
  (mode : UInt32) (userData : UInt64) (sqeFlags : UInt8 := 0) : IO OpId

/-- Queue `close(fd)`. -/
@[extern "lean_io_uring_prep_close"]
opaque prepClose (ring : @& Ring) (fd : Int32) (userData : UInt64) (sqeFlags : UInt8 := 0) :
  IO OpId

/--
Queue a timeout of `ns` nanoseconds (or an absolute time with
`TimeoutFlags.abs`). Completes with `-ETIME` when it expires, or with `0` once
`count` other completions have been posted (`count = 0`: only on expiry).
-/
@[extern "lean_io_uring_prep_timeout"]
opaque prepTimeout (ring : @& Ring) (ns : UInt64) (count : UInt32 := 0) (flags : UInt32 := 0)
  (userData : UInt64) (sqeFlags : UInt8 := 0) : IO OpId

/--
Queue a deadline for the previous SQE, which must have been queued with
`SqeFlags.ioLink`. If it expires first, that op is cancelled (`-ECANCELED`)
and this completes with `-ETIME`; otherwise this completes with `-ECANCELED`.
-/
@[extern "lean_io_uring_prep_link_timeout"]
opaque prepLinkTimeout (ring : @& Ring) (ns : UInt64) (flags : UInt32 := 0)
  (userData : UInt64) (sqeFlags : UInt8 := 0) : IO OpId

/-- Queue removal of the timeout `target`; it completes with `-ECANCELED`.
This op completes with `0`, or `-ENOENT` if `target` is not a pending timeout. -/
@[extern "lean_io_uring_prep_timeout_remove"]
opaque prepTimeoutRemove (ring : @& Ring) (target : OpId) (flags : UInt32 := 0)
  (userData : UInt64) (sqeFlags : UInt8 := 0) : IO OpId

/-- Queue an update of the pending timeout `target` to `ns`. -/
@[extern "lean_io_uring_prep_timeout_update"]
opaque prepTimeoutUpdate (ring : @& Ring) (target : OpId) (ns : UInt64) (flags : UInt32 := 0)
  (userData : UInt64) (sqeFlags : UInt8 := 0) : IO OpId

/--
Queue cancellation of `target`. The target completes with `-ECANCELED` (its
buffers are returned as usual). This op completes with `0`, `-ENOENT` if no
such op is in flight, or `-EALREADY` if it is already running and cannot be
interrupted. With `CancelFlags.all`, `res` is the number cancelled.
-/
@[extern "lean_io_uring_prep_cancel"]
opaque prepCancel (ring : @& Ring) (target : OpId) (flags : UInt32 := 0)
  (userData : UInt64) (sqeFlags : UInt8 := 0) : IO OpId

/-- `io_uring_submit`: returns the number of SQEs submitted. -/
@[extern "lean_io_uring_submit"]
opaque submit (ring : @& Ring) : IO UInt32

/-- `io_uring_submit_and_wait`: submit, then wait for at least `waitNr` completions. -/
@[extern "lean_io_uring_submit_and_wait"]
opaque submitAndWait (ring : @& Ring) (waitNr : UInt32) : IO UInt32

/-- Block until a completion is available, then consume it. -/
@[extern "lean_io_uring_wait_cqe"]
opaque waitCqe (ring : @& Ring) : IO Cqe

/-- Wait at most `ns` nanoseconds for a completion; `none` on timeout. -/
@[extern "lean_io_uring_wait_cqe_timeout"]
opaque waitCqeTimeout (ring : @& Ring) (ns : UInt64) : IO (Option Cqe)

/-- Consume a completion if one is available, without blocking. -/
@[extern "lean_io_uring_peek_cqe"]
opaque peekCqe (ring : @& Ring) : IO (Option Cqe)

/-- Number of operations queued but not yet reaped. -/
@[extern "lean_io_uring_inflight"]
opaque inflight (ring : @& Ring) : IO USize

/-- Submit and wait for a single completion. Convenience for one-op-at-a-time use. -/
def run1 (ring : Ring) : IO Cqe := do
  discard <| ring.submitAndWait 1
  ring.waitCqe

end Ring

end IoUring.Raw
