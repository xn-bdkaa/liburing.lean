import Std
import IoUring.Typed

/-!
# IoUring.Async

An asynchronous, callback-driven interface on top of `IoUring.Typed`.

Where `Typed.Op.wait` blocks the calling thread until one specific op
completes, this layer lets you:

* queue many ops and submit them without waiting (`AsyncRing.submit`),
* register a continuation per op (`AsyncOp.onComplete`) that runs when its
  completion is reaped,
* drive the ring non-blockingly (`AsyncRing.poll`) or run an event loop
  (`AsyncRing.run`, or the blocking `AsyncRing.runBlocking`) that dispatches
  completions to continuations,
* or fork an op onto a promise (`AsyncOp.fork`) that the event loop resolves
  and that you join with `Task.get` / `AsyncOp.await`.

Threading model: the ring is only ever touched by the thread that calls
`poll`/`run`/`wait` (a ring is not thread-safe, see `IoUring.Raw`). `fork`
does **not** spawn a worker that waits on the ring — it registers an
`onComplete` continuation and returns a `Task` over an `IO.Promise`, so the
promise is resolved by the event-loop thread when the completion is dispatched.
Joining the task (`Task.get`, `await`) blocks the *joining* thread only.

Multishot ops (`prepMultishotAccept`, `prepRecvMultishot`, `prepPollMultishot`)
keep their continuation registered while the kernel flags completions with
`CqeFlags.more`; the final completion (error, EOF, cancellation) arrives
without `more` and releases the handler. `fork` resolves on the *first*
completion — use `onComplete` for multishot ops.

Completions for ops with no registered continuation are buffered in the
underlying `Typed.Ring.pending` (see `AsyncRing.pendingCount`), so mixing
`.wait` and callbacks on *different* ops of the same ring works. Don't wait
*and* track the same op: the first reaper wins. Prefer registering `onComplete`
before the op is submitted/polled; `poll` re-scans `pending` every round, so a
late registration still dispatches on the next `poll`.

```lean
let ring ← AsyncRing.init 8
let openA ← ring.prepOpenat atFdcwd "/tmp/x" (OpenFlags.rdwr ||| OpenFlags.creat) 0o600
let openT ← openA.fork
ring.run                          -- resolves openT's promise on this thread
let fd ← openT.get.getOrThrow
let w ← ring.prepWrite fd "hi\n".toUTF8 0
w.onComplete fun r => IO.println s!"wrote {r}"
let rd ← ring.prepRead fd 16 0
rd.onComplete fun r => IO.println s!"read {r}"
ring.run                          -- event loop until all handlers fired
```
-/

namespace IoUring.Async

open IoUring.Typed

/-! ## Async ring and ops -/

/-- A typed ring plus the table of pending completion handlers, keyed by
`OpId` (`Std.HashMap`, so lookup/removal is O(1) per completion). -/
structure AsyncRing (cap : Nat) where
  ring : Typed.Ring cap
  handlers : IO.Ref (Std.HashMap Raw.OpId (Raw.Cqe → IO Unit))

/-- Create an async ring with `entries` SQ entries (power of two, as in
`Typed.Ring.init`). -/
def AsyncRing.init (entries : UInt32) (flags : UInt32 := 0)
    (hpow2 : Typed.isPow2 entries.toNat = true := by decide) :
    IO (AsyncRing entries.toNat) := do
  let ring ← Typed.Ring.init entries flags hpow2
  return { ring, handlers := ← IO.mkRef {} }

/-- Wrap an existing typed ring. -/
def AsyncRing.wrap (cap : Nat) (ring : Typed.Ring cap) : IO (AsyncRing cap) := do
  return { ring, handlers := ← IO.mkRef {} }

/-- An in-flight op on an `AsyncRing`, eligible for continuation registration. -/
structure AsyncOp (cap : Nat) (α : Type) where
  ring : AsyncRing cap
  op : Op cap α

namespace AsyncRing

variable {cap : Nat}
variable {n numFiles numBufs bufSize : Nat}

/-- Number of continuations currently registered. -/
def pendingHandlers (r : AsyncRing cap) : IO Nat := do
  return (← r.handlers.get).size

/-- Number of completions buffered in the typed ring's `pending` (ops without a
registered continuation, e.g. never `.wait`ed). They are re-scanned by every
`poll`; the buffer only shrinks when they are dispatched or waited on. -/
def pendingCount (r : AsyncRing cap) : IO Nat := do
  return (← r.ring.pending.get).size

/-- Submit all queued SQEs without waiting. Returns the number submitted. -/
def submit (r : AsyncRing cap) : IO Nat := r.ring.submit

/-- Number of ops submitted but not yet reaped. -/
def inflight (r : AsyncRing cap) : IO Nat := r.ring.inflight

/-- Dispatch one completion to its registered continuation.
Returns `true` if a handler was found (and run). Multishot handlers stay
registered while `CqeFlags.more` is set; the removal goes through
`handlers.modify` so it can't clobber handlers registered re-entrantly. -/
private def dispatch (r : AsyncRing cap) (cqe : Raw.Cqe) : IO Bool := do
  let hs ← r.handlers.get
  if let some h := hs.get? cqe.opId then
    unless (cqe.flags &&& Raw.CqeFlags.more != 0) do
      r.handlers.modify (·.erase cqe.opId)
    h cqe
    return true
  else
    return false

/-- Dispatch every completion buffered in the typed ring's `pending` (from
earlier rounds where the op had no handler yet). Returns how many were
dispatched; the rest stay buffered. -/
private def drainPending (r : AsyncRing cap) : IO Nat := do
  let mut n := 0
  let mut rest : Array Raw.Cqe := #[]
  for cqe in ← r.ring.pending.get do
    if ← r.dispatch cqe then n := n + 1 else rest := rest.push cqe
  r.ring.pending.set rest
  return n

/-- One non-blocking round: submit queued SQEs, reap whatever completions are
ready, and run the matching continuations. Completions without a registered
handler are buffered in the typed ring's `pending` (so `Op.wait` still works
for them). Returns the number of completions dispatched. -/
def poll (r : AsyncRing cap) (max : UInt32 := 64) : IO Nat := do
  discard <| r.ring.submit
  let mut n ← r.drainPending
  -- fresh completions from the kernel
  for cqe in ← r.ring.raw.peekBatch max do
    if ← r.dispatch cqe then n := n + 1 else r.ring.pending.modify (·.push cqe)
  return n

/-- Event loop: poll until no continuations remain registered. When a round
dispatches nothing, sleeps `idleMs` (default 1 ms) instead of blocking a
runtime worker on `waitCqe` — pass `idleMs := 0` to busy-poll (lowest latency,
burns a core), or use `runBlocking` on a dedicated thread. -/
partial def run (r : AsyncRing cap) (idleMs : UInt32 := 1) : IO Unit := do
  let rec loop : IO Unit := do
    if (← r.handlers.get).isEmpty then return ()
    let n ← r.poll
    if n == 0 && idleMs > 0 then IO.sleep idleMs
    loop
  loop

/-- Blocking event loop: drain any completions already buffered in `pending`,
then submit and wait on the kernel (`waitCqe`) for the next completion instead
of sleeping — lowest tail latency when this thread is the ring's only driver.
`waitCqe` blocks the calling OS worker, so run this on a dedicated thread, not
on every runtime worker. -/
partial def runBlocking (r : AsyncRing cap) : IO Unit := do
  if (← r.handlers.get).isEmpty then return ()
  let n ← r.drainPending
  if n == 0 then do
    discard <| r.ring.submit
    let cqe ← r.ring.raw.waitCqe
    if ← r.dispatch cqe then pure () else r.ring.pending.modify (·.push cqe)
  runBlocking r

/-! ### Tracking ops -/

/-- Track an op created through the underlying typed ring. -/
def track {α : Type} (r : AsyncRing cap) (mk : Typed.Ring cap → IO (Op cap α)) :
    IO (AsyncOp cap α) := do
  return { ring := r, op := ← mk r.ring }

/-! ### Prep wrappers — each returns a trackable `AsyncOp` -/

def prepNop (r : AsyncRing cap) (userData : UInt64 := 0) (sqeFlags : UInt8 := 0) :
    IO (AsyncOp cap Unit) :=
  r.track (·.prepNop userData sqeFlags)

def prepRead (r : AsyncRing cap) (fd : Fd .open) (len : Nat) (offset : UInt64)
    (userData : UInt64 := 0) (sqeFlags : UInt8 := 0) : IO (AsyncOp cap ByteArray) :=
  r.track (·.prepRead fd len offset userData sqeFlags)

def prepWrite (r : AsyncRing cap) (fd : Fd .open) (data : ByteArray) (offset : UInt64)
    (userData : UInt64 := 0) (sqeFlags : UInt8 := 0) : IO (AsyncOp cap Nat) :=
  r.track (·.prepWrite fd data offset userData sqeFlags)

def prepFsync (r : AsyncRing cap) (fd : Fd .open) (flags : UInt32 := 0)
    (userData : UInt64 := 0) (sqeFlags : UInt8 := 0) : IO (AsyncOp cap Unit) :=
  r.track (·.prepFsync fd flags userData sqeFlags)

def prepOpenat (r : AsyncRing cap) (dirFd : Fd .open) (path : String) (flags mode : UInt32)
    (userData : UInt64 := 0) (sqeFlags : UInt8 := 0) : IO (AsyncOp cap (Fd .open)) :=
  r.track (·.prepOpenat dirFd path flags mode userData sqeFlags)

def prepClose (r : AsyncRing cap) (fd : Fd .open)
    (userData : UInt64 := 0) (sqeFlags : UInt8 := 0) : IO (AsyncOp cap (Fd .closed)) :=
  r.track (·.prepClose fd userData sqeFlags)

def prepSocket (r : AsyncRing cap) (domain type protocol : UInt32)
    (userData : UInt64 := 0) (sqeFlags : UInt8 := 0) : IO (AsyncOp cap (Fd .open)) :=
  r.track (·.prepSocket domain type protocol userData sqeFlags)

def prepBind (r : AsyncRing cap) (fd : Fd .open) (addr : Raw.SockAddr)
    (userData : UInt64 := 0) (sqeFlags : UInt8 := 0) : IO (AsyncOp cap Unit) :=
  r.track (·.prepBind fd addr userData sqeFlags)

def prepListen (r : AsyncRing cap) (fd : Fd .open) (backlog : UInt32)
    (userData : UInt64 := 0) (sqeFlags : UInt8 := 0) : IO (AsyncOp cap Unit) :=
  r.track (·.prepListen fd backlog userData sqeFlags)

def prepAccept (r : AsyncRing cap) (fd : Fd .open) (flags : UInt32 := 0)
    (userData : UInt64 := 0) (sqeFlags : UInt8 := 0) : IO (AsyncOp cap (Fd .open)) :=
  r.track (·.prepAccept fd flags userData sqeFlags)

/-- Multishot accept: the continuation fires once per incoming connection
(`Except.ok fd`) and stays registered while `CqeFlags.more` is set; it ends
with an error completion. -/
def prepMultishotAccept (r : AsyncRing cap) (fd : Fd .open) (flags : UInt32 := 0)
    (userData : UInt64 := 0) (sqeFlags : UInt8 := 0) : IO (AsyncOp cap (Fd .open)) :=
  r.track (·.prepMultishotAccept fd flags userData sqeFlags)

def prepConnect (r : AsyncRing cap) (fd : Fd .open) (addr : Raw.SockAddr)
    (userData : UInt64 := 0) (sqeFlags : UInt8 := 0) : IO (AsyncOp cap Unit) :=
  r.track (·.prepConnect fd addr userData sqeFlags)

def prepSend (r : AsyncRing cap) (fd : Fd .open) (data : ByteArray) (flags : UInt32 := 0)
    (userData : UInt64 := 0) (sqeFlags : UInt8 := 0) : IO (AsyncOp cap Nat) :=
  r.track (·.prepSend fd data flags userData sqeFlags)

def prepRecv (r : AsyncRing cap) (fd : Fd .open) (len : Nat) (flags : UInt32 := 0)
    (userData : UInt64 := 0) (sqeFlags : UInt8 := 0) : IO (AsyncOp cap ByteArray) :=
  r.track (·.prepRecv fd len flags userData sqeFlags)

/-- Create a provided-buffer group for `*Select`/multishot recv ops. -/
def setupBufRing (r : AsyncRing cap) (bgid : UInt16) (count size : UInt32) : IO Unit :=
  r.ring.setupBufRing bgid count size

/-- Free a provided-buffer group. -/
def freeBufRing (r : AsyncRing cap) (bgid : UInt16) : IO Unit :=
  r.ring.freeBufRing bgid

/-- Multishot recv: the continuation fires once per received chunk (the bytes)
from buffer group `bgid`, staying registered while `CqeFlags.more` is set;
it ends on EOF (`Except.ok` of 0 bytes), error, or cancellation. -/
def prepRecvMultishot (r : AsyncRing cap) (fd : Fd .open) (bgid : UInt16) (flags : UInt32 := 0)
    (userData : UInt64 := 0) (sqeFlags : UInt8 := 0) : IO (AsyncOp cap ByteArray) :=
  r.track (·.prepRecvMultishot fd bgid flags userData sqeFlags)

/-- Multishot poll: the continuation fires each time `fd` becomes ready
(`Except.ok mask`, a `PollMask`), staying registered while `CqeFlags.more`
is set; it ends on error or cancellation. -/
def prepPollMultishot (r : AsyncRing cap) (fd : Fd .open) (mask : UInt32)
    (userData : UInt64 := 0) (sqeFlags : UInt8 := 0) : IO (AsyncOp cap Nat) :=
  r.track (·.prepPollMultishot fd mask userData sqeFlags)

def prepTimeout (r : AsyncRing cap) (ns : UInt64) (count : UInt32 := 0) (flags : UInt32 := 0)
    (userData : UInt64 := 0) (sqeFlags : UInt8 := 0) : IO (AsyncOp cap Unit) :=
  r.track (·.prepTimeout ns count flags userData sqeFlags)

def prepReadv (r : AsyncRing cap) (fd : Fd .open) (lens : Array UInt32) (offset : UInt64)
    (userData : UInt64 := 0) (sqeFlags : UInt8 := 0) : IO (AsyncOp cap (Array ByteArray)) :=
  r.track (·.prepReadv fd lens offset userData sqeFlags)

def prepWritev (r : AsyncRing cap) (fd : Fd .open) (bufs : Array ByteArray) (offset : UInt64)
    (userData : UInt64 := 0) (sqeFlags : UInt8 := 0) : IO (AsyncOp cap Nat) :=
  r.track (·.prepWritev fd bufs offset userData sqeFlags)

def prepStatx (r : AsyncRing cap) (dirFd : Fd .open) (path : String) (flags mask : UInt32)
    (userData : UInt64 := 0) (sqeFlags : UInt8 := 0) : IO (AsyncOp cap Raw.Statx) :=
  r.track (·.prepStatx dirFd path flags mask userData sqeFlags)

def prepMkdirat (r : AsyncRing cap) (dirFd : Fd .open) (path : String) (mode : UInt32)
    (userData : UInt64 := 0) (sqeFlags : UInt8 := 0) : IO (AsyncOp cap Unit) :=
  r.track (·.prepMkdirat dirFd path mode userData sqeFlags)

def prepUnlinkat (r : AsyncRing cap) (dirFd : Fd .open) (path : String) (flags : UInt32 := 0)
    (userData : UInt64 := 0) (sqeFlags : UInt8 := 0) : IO (AsyncOp cap Unit) :=
  r.track (·.prepUnlinkat dirFd path flags userData sqeFlags)

def prepShutdown (r : AsyncRing cap) (fd : Fd .open) (how : UInt32)
    (userData : UInt64 := 0) (sqeFlags : UInt8 := 0) : IO (AsyncOp cap Unit) :=
  r.track (·.prepShutdown fd how userData sqeFlags)

/-- Pinned-buffer read; see `Typed.Ring.prepReadPinned` for the ownership
convention and the shim's exclusive-buffer guarantee. -/
def prepReadPinned (r : AsyncRing cap) (fd : Fd .open) (buf : PinnedBuffer n .owned)
    (offset : UInt64) (userData : UInt64 := 0) (sqeFlags : UInt8 := 0) :
    IO (AsyncOp cap (PinnedReadResult n)) :=
  r.track (·.prepReadPinned fd buf offset userData sqeFlags)

/-! ### Registered tables -/

def registerFiles (r : AsyncRing cap) (fds : Array Int32) : IO (FileTable fds.size) :=
  r.ring.registerFiles fds

def registerFilesSparse (r : AsyncRing cap) (n : UInt32) : IO (FileTable n.toNat) :=
  r.ring.registerFilesSparse n

def unregisterFiles (r : AsyncRing cap) : IO Unit := r.ring.unregisterFiles

def registerBuffers (r : AsyncRing cap) (count size : UInt32) :
    IO (BufferTable count.toNat size.toNat) :=
  r.ring.registerBuffers count size

def unregisterBuffers (r : AsyncRing cap) : IO Unit := r.ring.unregisterBuffers

def prepReadFixedFile (r : AsyncRing cap) (table : FileTable numFiles)
    (fileIdx : FixedFile numFiles) (len : Nat) (offset : UInt64)
    (userData : UInt64 := 0) (sqeFlags : UInt8 := 0) : IO (AsyncOp cap ByteArray) :=
  r.track (·.prepReadFixedFile table fileIdx len offset userData sqeFlags)

def prepWriteFixedFile (r : AsyncRing cap) (table : FileTable numFiles)
    (fileIdx : FixedFile numFiles) (data : ByteArray) (offset : UInt64)
    (userData : UInt64 := 0) (sqeFlags : UInt8 := 0) : IO (AsyncOp cap Nat) :=
  r.track (·.prepWriteFixedFile table fileIdx data offset userData sqeFlags)

def prepOpenatDirect (r : AsyncRing cap) (table : FileTable numFiles) (dirFd : Fd .open)
    (path : String) (flags mode : UInt32) (fileIndex : Fin numFiles)
    (userData : UInt64 := 0) (sqeFlags : UInt8 := 0) : IO (AsyncOp cap Unit) :=
  r.track (·.prepOpenatDirect table dirFd path flags mode fileIndex userData sqeFlags)

def prepCloseDirect (r : AsyncRing cap) (table : FileTable numFiles) (fileIdx : Fin numFiles)
    (userData : UInt64 := 0) (sqeFlags : UInt8 := 0) : IO (AsyncOp cap Unit) :=
  r.track (·.prepCloseDirect table fileIdx userData sqeFlags)

def prepReadFixedBuf (r : AsyncRing cap) (table : BufferTable numBufs bufSize)
    (fd : Fd .open) (bufIdx : Fin numBufs) (bufOffset len : UInt32) (offset : UInt64)
    (userData : UInt64 := 0) (sqeFlags : UInt8 := 0) : IO (AsyncOp cap Unit) :=
  r.track (·.prepReadFixedBuf table fd bufIdx bufOffset len offset userData sqeFlags)

def prepWriteFixedBuf (r : AsyncRing cap) (table : BufferTable numBufs bufSize)
    (fd : Fd .open) (bufIdx : Fin numBufs) (bufOffset len : UInt32) (offset : UInt64)
    (userData : UInt64 := 0) (sqeFlags : UInt8 := 0) : IO (AsyncOp cap Unit) :=
  r.track (·.prepWriteFixedBuf table fd bufIdx bufOffset len offset userData sqeFlags)

/-! ### Linked SQEs -/

def prepReadLinked (r : AsyncRing cap) (fd : Fd .open) (len : Nat) (offset : UInt64)
    (userData : UInt64 := 0) : IO (AsyncOp cap ByteArray) :=
  r.track (·.prepReadLinked fd len offset userData)

def prepWriteLinked (r : AsyncRing cap) (fd : Fd .open) (data : ByteArray) (offset : UInt64)
    (userData : UInt64 := 0) : IO (AsyncOp cap Nat) :=
  r.track (·.prepWriteLinked fd data offset userData)

def prepCloseLinked (r : AsyncRing cap) (fd : Fd .open)
    (userData : UInt64 := 0) : IO (AsyncOp cap (Fd .closed)) :=
  r.track (·.prepCloseLinked fd userData)

def prepNopLinked (r : AsyncRing cap) (userData : UInt64 := 0) : IO (AsyncOp cap Unit) :=
  r.track (·.prepNopLinked userData)

end AsyncRing

namespace AsyncOp

variable {cap : Nat} {α : Type}

/-- Register the continuation for this op's completion. Registering twice for
the same op *replaces* the previous continuation (the handler table is a map
keyed by `OpId`). For multishot ops the continuation fires once per completion
and stays registered while the kernel sets `CqeFlags.more`. Prefer registering
before the op is submitted/polled; `poll` re-scans the ring's `pending`
buffer, so a late registration still dispatches on the next `poll`. -/
def onComplete [OpResult α] (a : AsyncOp cap α) (cb : Except Errno α → IO Unit) : IO Unit :=
  a.ring.handlers.modify (·.insert a.op.opId fun cqe => cb (OpResult.extract cqe))

/-- Fork the op onto a promise that the event loop resolves: internally an
`onComplete` continuation is registered, and the returned `Task` completes
when `poll`/`run` dispatches this op's completion. No background thread ever
touches the ring, so the single-thread invariant is preserved. The task
resolves on the *first* completion — for multishot ops use `onComplete`.
Join with `Task.get` after driving the ring with `run`/`poll`, or use
`AsyncOp.await`, which drives the ring for you.

The `none` branch of `result?` is reachable if the promise is dropped without
ever resolving (e.g. the ring is abandoned with the op in flight): the task
then completes with `.error (.unknown (-1))` instead of hanging forever. -/
def fork [OpResult α] (a : AsyncOp cap α) : IO (Task (Except Errno α)) := do
  let p ← IO.Promise.new   -- IO.Promise (Option (Except Errno α)); Option for Nonempty
  a.onComplete fun res => p.resolve (some res)
  return (p.result?).map fun o => match o with
    | some (some r) => r
    | _ => .error (.unknown (-1))  -- only if p was dropped unresolved

/-- Fork and join in one call: drives `poll` on the **calling** thread until
the forked task has finished (i.e. this op's completion was dispatched), then
returns its result — like `fork`, it resolves on the *first* completion, so for
multishot ops prefer `onComplete`. Only safe when called from the thread that
owns the ring (the same thread that would call `run`) — calling it while
another thread drives the ring races on the ring state. Termination is keyed
on `IO.hasFinished` of the task, not on handler-table contents, so it does not
depend on `OpId` uniqueness. -/
partial def await [OpResult α] (a : AsyncOp cap α) : IO (Except Errno α) := do
  let t ← a.fork
  let rec loop : IO Unit := do
    if ← IO.hasFinished t then return ()
    let n ← a.ring.poll
    if n == 0 then IO.sleep 1
    loop
  loop
  return t.get

/-- Queue cancellation of this op; the op's own completion then arrives with
`Except.error .ecanceled` (multishot ops end with a final non-`more`
completion). -/
def cancel (a : AsyncOp cap α) (flags : UInt32 := 0) (userData : UInt64 := 0)
    (sqeFlags : UInt8 := 0) : IO (AsyncOp cap Nat) :=
  a.ring.track (·.prepCancel a.op flags userData sqeFlags)

/-- Blocking wait, as in the typed layer — an escape hatch when you don't want
callbacks for this op. Don't combine with `onComplete`/`fork` on the same op. -/
def wait [OpResult α] (a : AsyncOp cap α) : IO (Except Errno α) := a.op.wait

end AsyncOp

end IoUring.Async
