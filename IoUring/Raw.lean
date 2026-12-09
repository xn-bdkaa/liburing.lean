/-!
# IoUring.Raw

Thin bindings to [liburing](https://github.com/axboe/liburing), close to 1:1
with the C API: `UInt64` user data, `Int32` results (`-errno` on failure).
A typed layer is meant to be built on top of this module.

Every `prep*` call queues one submission queue entry (SQE). If the submission
queue is full, pending entries are submitted first. Nothing reaches the kernel
until `submit`/`submitAndWait` (or such an automatic flush).

Buffers and paths passed to `prep*` are kept alive by the ring until the
matching completion is reaped with `waitCqe`/`peekCqe`; read and write
buffers are handed back in `Cqe.buffer`.

A `Ring` is not thread-safe: do not use one ring from several threads at once.
-/

namespace IoUring.Raw

/-- liburing version this library was compiled against. -/
@[extern "lean_io_uring_major_version"] opaque majorVersion : Unit → UInt32
@[extern "lean_io_uring_minor_version"] opaque minorVersion : Unit → UInt32

/-- A completion queue entry, copied out of the ring (already marked as seen). -/
structure Cqe where
  /-- For `prepRead`/`prepWrite`: the buffer, returned to the caller.
  After a successful read its size is the number of bytes read. -/
  buffer : Option ByteArray := none
  userData : UInt64
  /-- Result of the operation; negative values are `-errno`. -/
  res : Int32
  flags : UInt32
  deriving Inhabited

instance : Repr Cqe where
  reprPrec c _ :=
    s!"\{ userData := {c.userData}, res := {c.res}, flags := {c.flags}, " ++
    s!"buffer := {c.buffer.map (·.size)} bytes }"

@[extern "lean_io_uring_check_res"]
private opaque checkRes (res : Int32) : IO UInt32

/-- The non-negative result, or an `IO.Error` decoded from `-res`. -/
def Cqe.check (c : Cqe) : IO UInt32 := checkRes c.res

/-- `AT_FDCWD`: resolve relative paths against the current directory. -/
def atFdcwd : Int32 := -100

/-- Use (and advance) the file's current position instead of an explicit offset. -/
def currentPos : UInt64 := UInt64.ofNat (2^64 - 1)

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
opaque prepNop (ring : @& Ring) (userData : UInt64) : IO Unit

/--
Queue a read of up to `nbytes` from `fd` at `offset` (or `currentPos`).

`buf` is reused if this is its only reference and its capacity is at least
`nbytes`; otherwise a fresh buffer is allocated. The filled buffer comes back
in `Cqe.buffer`.
-/
@[extern "lean_io_uring_prep_read"]
opaque prepRead (ring : @& Ring) (fd : Int32) (buf : ByteArray) (nbytes : UInt32)
  (offset : UInt64) (userData : UInt64) : IO Unit

/--
Queue a write of all of `buf` to `fd` at `offset` (or `currentPos`).
`Cqe.res` is the number of bytes written, which may be fewer than `buf.size`.
The buffer comes back in `Cqe.buffer`.
-/
@[extern "lean_io_uring_prep_write"]
opaque prepWrite (ring : @& Ring) (fd : Int32) (buf : ByteArray)
  (offset : UInt64) (userData : UInt64) : IO Unit

/-- Queue `openat(dirfd, path, flags, mode)`. `Cqe.res` is the new fd. -/
@[extern "lean_io_uring_prep_openat"]
opaque prepOpenat (ring : @& Ring) (dirfd : Int32) (path : String) (flags : UInt32)
  (mode : UInt32) (userData : UInt64) : IO Unit

/-- Queue `close(fd)`. -/
@[extern "lean_io_uring_prep_close"]
opaque prepClose (ring : @& Ring) (fd : Int32) (userData : UInt64) : IO Unit

/-- `io_uring_submit`: returns the number of SQEs submitted. -/
@[extern "lean_io_uring_submit"]
opaque submit (ring : @& Ring) : IO UInt32

/-- `io_uring_submit_and_wait`: submit, then wait for at least `waitNr` completions. -/
@[extern "lean_io_uring_submit_and_wait"]
opaque submitAndWait (ring : @& Ring) (waitNr : UInt32) : IO UInt32

/-- Block until a completion is available, then consume it. -/
@[extern "lean_io_uring_wait_cqe"]
opaque waitCqe (ring : @& Ring) : IO Cqe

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
