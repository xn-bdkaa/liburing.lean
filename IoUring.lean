/-!
# IoUring

Thin bindings to [liburing](https://github.com/axboe/liburing).

A `Ring` is not thread-safe: do not use one ring from several threads at once.
-/

namespace IoUring

/-- liburing version this library was compiled against. -/
@[extern "lean_io_uring_major_version"] opaque majorVersion : Unit → UInt32
@[extern "lean_io_uring_minor_version"] opaque minorVersion : Unit → UInt32

/-- A completion queue entry, copied out of the ring (already marked as seen). -/
structure Cqe where
  userData : UInt64
  /-- Result of the operation; negative values are `-errno`. -/
  res : Int32
  flags : UInt32
  deriving Repr, Inhabited

private opaque RingPointed : NonemptyType

/-- An `io_uring` instance. Torn down with `io_uring_queue_exit` when no longer referenced. -/
def Ring : Type := RingPointed.type

instance : Nonempty Ring := RingPointed.property

namespace Ring

/-- `io_uring_queue_init(entries, ring, flags)`. -/
@[extern "lean_io_uring_queue_init"]
opaque init (entries : UInt32) (flags : UInt32 := 0) : IO Ring

/-- Queue a NOP. Returns `false` if the submission queue is full. -/
@[extern "lean_io_uring_prep_nop"]
opaque prepNop (ring : @& Ring) (userData : UInt64) : IO Bool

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

end Ring

end IoUring
