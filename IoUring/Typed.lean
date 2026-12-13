import Init.Tactics
import IoUring.Raw
import IoUring.Model

/-!
# IoUring.Typed

A dependently-typed layer over `IoUring.Raw`.

```
let ring ← Ring.init 8
let op ← ring.prepOpenat atFdcwd "/tmp/x" (OpenFlags.rdwr ||| OpenFlags.creat) 0o600
match ← op.wait with
| Except.ok fd => …   -- fd : Fd .open
| Except.error e => …
```

Dependent-type constraints expressed:

* **`Fd (s : FdState)`** — the state `s` (`.open` / `.closed`) is a type-level
  phantom parameter. All I/O ops (`prepRead`, `prepWrite`, `prepSend`, …)
  accept only `Fd .open`. `prepClose` consumes an `Fd .open` and produces
  `Op (Fd .closed)` — a closed fd can't be used for I/O at the type level
  (once you rebind to the returned `Fd .closed`).
* **`Op α`** — the result type `α` is fixed per operation kind. Waiting
  yields `Except Errno α`, never a raw `Int32`.
* **`Errno`** — an inductive type; errors are named constructors, not
  magic numbers.
-/

namespace IoUring.Typed

/-! ## Errors -/

/-- Typed errno values. `unknown n` carries any unrecognised negative result. -/
inductive Errno where
  | eperm | enoent | eintr | enxio | ebadf | eagain | eacces | ebusy | eexist
  | exdev | enotdir | eisdir | einval | epipe | enotempty | etime | ebadfd
  | emsgsize | eopnotsupp | eaddrinuse | econnreset | enobufs | enotconn
  | econnrefused | ealready | ecanceled
  | unknown (n : Int32)
  deriving Repr, BEq

/-- Decode a positive errno into the typed `Errno`. -/
def Errno.ofPos (n : Int32) : Errno :=
  match n with
  | 1 => .eperm | 2 => .enoent | 4 => .eintr | 6 => .enxio | 9 => .ebadf
  | 11 => .eagain | 13 => .eacces | 16 => .ebusy | 17 => .eexist | 18 => .exdev
  | 20 => .enotdir | 21 => .eisdir | 22 => .einval | 32 => .epipe | 39 => .enotempty
  | 62 => .etime | 77 => .ebadfd | 90 => .emsgsize | 95 => .eopnotsupp
  | 98 => .eaddrinuse | 104 => .econnreset | 105 => .enobufs | 107 => .enotconn
  | 111 => .econnrefused | 114 => .ealready | 125 => .ecanceled
  | _ => .unknown n

/-- Decode a `Cqe.res` (negated errno on failure) into `Except Errno UInt32`. -/
def cqeResult (cqe : Raw.Cqe) : Except Errno UInt32 :=
  if cqe.res < 0 then .error (Errno.ofPos (-cqe.res))
  else .ok cqe.res.toUInt32

instance : ToString Errno where
  toString e := match e with
    | .eperm => "EPERM" | .enoent => "ENOENT" | .eintr => "EINTR" | .enxio => "ENXIO"
    | .ebadf => "EBADF" | .eagain => "EAGAIN" | .eacces => "EACCES" | .ebusy => "EBUSY"
    | .eexist => "EEXIST" | .exdev => "EXDEV" | .enotdir => "ENOTDIR" | .eisdir => "EISDIR"
    | .einval => "EINVAL" | .epipe => "EPIPE" | .enotempty => "ENOTEMPTY" | .etime => "ETIME"
    | .ebadfd => "EBADFD" | .emsgsize => "EMSGSIZE" | .eopnotsupp => "EOPNOTSUPP"
    | .eaddrinuse => "EADDRINUSE" | .econnreset => "ECONNRESET" | .enobufs => "ENOBUFS"
    | .enotconn => "ENOTCONN" | .econnrefused => "ECONNREFUSED" | .ealready => "EALREADY"
    | .ecanceled => "ECANCELED" | .unknown n => s!"errno({n})"

/-! ## File descriptors with phantom state -/

/-- The lifecycle state of a file descriptor, tracked at the type level.
I/O operations only accept `Fd .open`; closing produces `Fd .closed`. -/
inductive FdState where
  | open | closed
  deriving Repr, BEq

instance : ToString FdState where
  toString
    | .open => "open"
    | .closed => "closed"

/-- A file descriptor in state `s`. The phantom parameter `s` prevents
I/O on closed descriptors once the caller rebinds to the `Fd .closed`
returned by `prepClose`. -/
structure Fd (s : FdState) where
  raw : Int32
  deriving Repr, BEq

instance {s : FdState} : ToString (Fd s) := ⟨fun f => s!"fd({f.raw}, {s})"⟩

/-- `AT_FDCWD`: resolve relative paths against the current directory. -/
def atFdcwd : Fd .open := { raw := Raw.atFdcwd }

/-! ## Pinned buffers with type-level capacity and state -/

/-- Buffer lifecycle state: `.owned` means user code holds it exclusively,
`.inFlight` means the kernel may be reading/writing it asynchronously.
Lean 4 is non-linear, so the transition is a *convention*, not enforced by the
type system: `prepReadPinned` takes the `.owned` handle (treat the variable as
consumed — don't reuse it) and the completion hands the buffer back in `.owned`
inside `PinnedReadResult n`. The `.inFlight` phantom exists for wrappers that
thread ownership explicitly (the verified `IoUring.Bridge` layer ties buffers
to ops via `LeasedOp`). -/
inductive BufState where
  | owned | inFlight
  deriving Repr, BEq

instance : ToString BufState where
  toString
    | .owned => "owned"
    | .inFlight => "inFlight"

/-- A buffer of capacity `n` bytes in state `s`. The phantom parameters `n` and `s`
track capacity and ownership at the type level.

* `n` enables `BytesRead n` — a read result provably ≤ `n`.
* `s` prevents using an in-flight buffer for another op until its completion
  returns it to `.owned`. -/
structure PinnedBuffer (n : Nat) (s : BufState) where
  data : ByteArray

/-- A successful read result: `k` bytes were read, provably `k ≤ n`.
Construct with `BytesRead.mk` providing the proof. -/
def BytesRead (n : Nat) := { k : Nat // k ≤ n }

instance {n : Nat} : ToString (BytesRead n) := ⟨fun b => s!"{b.val}≤{n} bytes"⟩

/-- Wrap a raw byte count into a `BytesRead n`, given a proof that it's ≤ n. -/
def BytesRead.ofNat {n k : Nat} (h : k ≤ n) : BytesRead n := ⟨k, h⟩

/-- Create a pinned buffer of capacity `n` from a `ByteArray` with sufficient size. -/
def PinnedBuffer.ofByteArray (data : ByteArray) (n : Nat) : PinnedBuffer n .owned :=
  { data }

/-- Validated variant of `ofByteArray`: requires `n ≤ data.size`, else `none`. -/
def PinnedBuffer.ofByteArray? (data : ByteArray) (n : Nat) : Option (PinnedBuffer n .owned) :=
  if n ≤ data.size then some { data } else none

/-- Allocate a fresh owned pinned buffer of capacity `n`. -/
def PinnedBuffer.alloc (n : Nat) : PinnedBuffer n .owned :=
  { data := ByteArray.emptyWithCapacity n }

/-! ## Registered resources with `Fin` indices -/

/-- A reference to a registered (fixed) file slot, bounded by `numFiles`.
Eliminates `EBADF` from out-of-range slot indices at the type level. -/
def FixedFile (numFiles : Nat) := Fin numFiles

/-- A reference to a registered buffer slot, bounded by `numBufs`. -/
def FixedBuf (numBufs : Nat) := Fin numBufs

/-- Token returned by `Ring.registerFiles`: proves a fixed-file table of `numFiles`
slots exists, so `Fin numFiles` indices are tied to the actually-registered size. -/
structure FileTable (numFiles : Nat) where
  private mk ::

/-- Token returned by `Ring.registerBuffers`: proves a fixed-buffer table of
`numBufs` buffers of `bufSize` bytes each. -/
structure BufferTable (numBufs bufSize : Nat) where
  private mk ::

/-! ## Result extraction typeclass -/

/-- How to turn a raw `Cqe` into a typed result `α`.
The instance determines what `Op α` yields when waited on. -/
class OpResult (α : Type) where
  extract : Raw.Cqe → Except Errno α

/-- Ops that just need success/failure (nop, fsync, shutdown, …). -/
instance : OpResult Unit where
  extract cqe := (cqeResult cqe).map fun _ => ()

/-- Ops whose result is the raw non-negative `Cqe.res` (e.g. bytes written/sent). -/
instance : OpResult UInt32 where
  extract := cqeResult

/-- Same, as `Nat`. -/
instance : OpResult Nat where
  extract cqe := (cqeResult cqe).map (·.toNat)

/-- Read/recv: the data arrives in `Cqe.buffers[0]`. -/
instance : OpResult ByteArray where
  extract cqe :=
    match cqeResult cqe with
    | .error e => .error e
    | .ok _ =>
      match cqe.buffer? with
      | some b => .ok b
      | none => .error (.unknown (-1))

/-- readv: all buffers, each sized by bytes received. -/
instance : OpResult (Array ByteArray) where
  extract cqe :=
    match cqeResult cqe with
    | .error e => .error e
    | .ok _ => .ok cqe.buffers

/-- openat / socket / accept produce `Fd .open`; close produces `Fd .closed`.
The state is a phantom parameter supplied by the caller. A closed fd gets
`raw = -1`, never 0 (stdin) — so an unwrapped `.raw` can't be passed by accident. -/
instance {s : FdState} : OpResult (Fd s) where
  extract cqe := (cqeResult cqe).map fun n =>
    { raw := (if s == .closed then -1 else n.toInt32) : Fd s }

/-- statx: decode the buffer. -/
instance : OpResult Raw.Statx where
  extract cqe :=
    match cqeResult cqe with
    | .error e => .error e
    | .ok _ =>
      match cqe.buffer?.bind Raw.Statx.ofBytes? with
      | some s => .ok s
      | none => .error (.unknown (-1))

/-- Pinned read result: bytes read (raw count) paired with the returned buffer. -/
instance : OpResult (Nat × ByteArray) where
  extract cqe :=
    match cqeResult cqe with
    | .error e => .error e
    | .ok res =>
      match cqe.buffer? with
      | some b => .ok (res.toNat, b)
      | none => .error (.unknown (-1))

/-- A pinned read's result: bytes read (provably ≤ `n`) plus the buffer back in
`.owned`. The `BytesRead n` proof is discharged at runtime from the CQE's `res`,
so callers never construct `BytesRead` proofs by hand. -/
structure PinnedReadResult (n : Nat) where
  bytesRead : BytesRead n
  buf : PinnedBuffer n .owned

/-- Extract a `PinnedReadResult n`: checks `res ≤ n` at runtime and builds the proof. -/
instance {n : Nat} : OpResult (PinnedReadResult n) where
  extract cqe :=
    match cqeResult cqe with
    | .error e => .error e
    | .ok res =>
      match cqe.buffer? with
      | some b =>
        if h : res.toNat ≤ n then
          .ok { bytesRead := ⟨res.toNat, h⟩, buf := { data := b } }
        else
          .error (.unknown (-1))  -- kernel returned more than the buffer capacity
      | none => .error (.unknown (-1))

/-! ## GADT describing operations -/

/-- A GADT describing each operation kind and its exact result type.
Carried by `Op` to enable type-safe dispatch, cancellation by kind,
and typed SQE chaining. -/
inductive OpDesc : Type → Type where
  | read (fd : Fd .open) (buf : PinnedBuffer n .owned) (offset : UInt64)
      : OpDesc (PinnedReadResult n)
  | write (fd : Fd .open) (data : ByteArray) (offset : UInt64)
      : OpDesc Nat
  | readv (fd : Fd .open) (lens : Array UInt32) (offset : UInt64)
      : OpDesc (Array ByteArray)
  | writev (fd : Fd .open) (bufs : Array ByteArray) (offset : UInt64)
      : OpDesc Nat
  | openat (dirFd : Fd .open) (path : String) (flags mode : UInt32)
      : OpDesc (Fd .open)
  | close (fd : Fd .open)
      : OpDesc (Fd .closed)
  | socket (domain type protocol : UInt32)
      : OpDesc (Fd .open)
  | bind (fd : Fd .open) (addr : Raw.SockAddr)
      : OpDesc Unit
  | listen (fd : Fd .open) (backlog : UInt32)
      : OpDesc Unit
  | accept (fd : Fd .open) (flags : UInt32)
      : OpDesc (Fd .open)
  | connect (fd : Fd .open) (addr : Raw.SockAddr)
      : OpDesc Unit
  | send (fd : Fd .open) (data : ByteArray) (flags : UInt32)
      : OpDesc Nat
  | recv (fd : Fd .open) (len : Nat) (flags : UInt32)
      : OpDesc ByteArray
  | shutdown (fd : Fd .open) (how : UInt32)
      : OpDesc Unit
  | fsync (fd : Fd .open) (flags : UInt32)
      : OpDesc Unit
  | statx (dirFd : Fd .open) (path : String) (flags mask : UInt32)
      : OpDesc Raw.Statx
  | nop
      : OpDesc Unit
  | timeout (ns : UInt64)
      : OpDesc Unit

/-! ## Ring capacity -/

/-- Proof that `n` is a power of two (or zero). Discharged by `decide` for constants. -/
def IsPow2 (n : Nat) : Prop := n = 0 ∨ ∃ k, n = 2 ^ k

/-- `decide`-able power-of-two check for concrete `n`. -/
def isPow2 (n : Nat) : Bool := n > 0 && (n &&& (n - 1)) == 0

/-! ## Ring and operations -/

/-- A typed io_uring with a buffer for completions that arrived but haven't
been matched to their `Op` yet. The phantom `cap` records the SQ capacity
(power-of-two, as required by the kernel). The `state` ref tracks the
abstract `Model.RingState` for verification — it is advanced by the verified
`IoUring.Bridge` ops (not by the plain `prep*`/`wait` below) to match a valid
`Model.Step`. -/
structure Ring (cap : Nat) where
  raw : Raw.Ring
  /-- Completions reaped from the kernel but not yet claimed by `Op.wait`. -/
  pending : IO.Ref (Array Raw.Cqe)
  /-- Abstract state for proof-carrying verification; advanced by
  `IoUring.Bridge` operations, not by `Ring.prep*`/`Op.wait`. -/
  state : IO.Ref Model.RingState

/-- Wrap a raw ring, recording its SQ capacity as a phantom parameter. -/
def Ring.wrap (cap : Nat) (raw : Raw.Ring) : IO (Ring cap) := do
  let pending ← IO.mkRef (#[] : Array Raw.Cqe)
  let state ← IO.mkRef (Model.RingState.init cap)
  return { raw, pending, state }

/-- An in-flight operation that will produce a result of type `α`.
The `OpResult α` instance (supplied at the `wait` call site) determines how
the raw `Cqe` is decoded. -/
structure Op (cap : Nat) (α : Type) where
  ring : Ring cap
  opId : Raw.OpId
  /-- GADT descriptor, if the op was created through the verified Bridge layer. -/
  desc : Option (OpDesc α) := none

/-- Wait for this operation to complete, returning a typed result.
Completions for other ops are buffered in the ring and served to their
respective `Op.wait` calls. -/
partial def Op.wait {cap : Nat} {α : Type} [OpResult α] (op : Op cap α) : IO (Except Errno α) := do
  -- First, check if our completion is already in the pending buffer.
  let p : Array Raw.Cqe ← op.ring.pending.get
  let mut found : Option Raw.Cqe := none
  let mut rest : Array Raw.Cqe := #[]
  for cqe in p do
    if found.isNone && cqe.opId == op.opId then
      found := some cqe
    else
      rest := rest.push cqe
  if let some cqe := found then
    op.ring.pending.set rest
    return OpResult.extract cqe
  -- Not pending: submit and wait, buffering non-matching completions.
  discard <| op.ring.raw.submit
  let rec loop : IO (Except Errno α) := do
    let cqe ← op.ring.raw.waitCqe
    if cqe.opId == op.opId then
      return OpResult.extract cqe
    else
      op.ring.pending.modify (·.push cqe)
      loop
  loop

namespace Ring

variable {cap : Nat}

/-- Create a typed ring with `entries` SQ entries. `entries` must be a power of two
(the kernel rounds non-powers-of-two up, which would make the phantom `cap` smaller
than the kernel's actual SQ size); `hpow2` is discharged by `decide` for constants. -/
def init (entries : UInt32) (flags : UInt32 := 0)
    (hpow2 : isPow2 entries.toNat = true := by decide) : IO (Ring entries.toNat) := do
  Ring.wrap entries.toNat (← Raw.Ring.init entries flags)

/-- The SQ capacity recorded at init (phantom type parameter). -/
def capacity (_r : Ring cap) : Nat := cap

/-- Number of ops currently in flight (submitted but not yet reaped). -/
def inflight (r : Ring cap) : IO Nat := do
  return (← r.raw.inflight).toNat

/-- Submit all pending SQEs. Returns the number submitted. -/
def submit (r : Ring cap) : IO Nat := do
  return (← r.raw.submit).toNat

/-- Submit and wait for one op. Convenience wrapper around `Op.wait`. -/
def run {α : Type} [OpResult α] (_r : Ring cap) (op : Op cap α) : IO (Except Errno α) := op.wait

/-! ### Registered tables -/

/-- Register `fds` as the fixed-file table; returns a `FileTable fds.size` token. -/
def registerFiles (r : Ring cap) (fds : Array Int32) : IO (FileTable fds.size) := do
  let _ ← r.raw.registerFiles fds
  return {}

/-- Register a sparse fixed-file table of `n` slots; returns the token. -/
def registerFilesSparse (r : Ring cap) (n : UInt32) : IO (FileTable n.toNat) := do
  let _ ← r.raw.registerFilesSparse n
  return {}

/-- Unregister the fixed-file table. -/
def unregisterFiles (r : Ring cap) : IO Unit := r.raw.unregisterFiles

/-- Register `count` fixed buffers of `size` bytes; returns the token. -/
def registerBuffers (r : Ring cap) (count size : UInt32) : IO (BufferTable count.toNat size.toNat) := do
  let _ ← r.raw.registerBuffers count size
  return {}

/-- Unregister the fixed-buffer table. -/
def unregisterBuffers (r : Ring cap) : IO Unit := r.raw.unregisterBuffers

/-! ### File I/O — all require `Fd .open` -/

/-- Queue a read of up to `len` bytes from `fd` at `offset`. -/
def prepRead (r : Ring cap) (fd : Fd .open) (len : Nat) (offset : UInt64) (userData : UInt64 := 0)
    (sqeFlags : UInt8 := 0) : IO (Op cap ByteArray) := do
  if len > 0xFFFFFFFF then throw <| IO.userError "prepRead: len exceeds UInt32.max"
  let opId ← r.raw.prepRead fd.raw .empty len.toUInt32 offset userData sqeFlags
  return { ring := r, opId }

/-- Queue a write of `data` to `fd` at `offset`. Result: bytes written. -/
def prepWrite (r : Ring cap) (fd : Fd .open) (data : ByteArray) (offset : UInt64) (userData : UInt64 := 0)
    (sqeFlags : UInt8 := 0) : IO (Op cap Nat) := do
  let opId ← r.raw.prepWrite fd.raw data offset userData sqeFlags
  return { ring := r, opId }

/-- Queue `preadv`. Result: the buffers, each sized by bytes received. -/
def prepReadv (r : Ring cap) (fd : Fd .open) (lens : Array UInt32) (offset : UInt64)
    (userData : UInt64 := 0) (sqeFlags : UInt8 := 0) : IO (Op cap (Array ByteArray)) := do
  let bufs := lens.map fun n => ByteArray.emptyWithCapacity n.toNat
  let opId ← r.raw.prepReadv fd.raw bufs lens offset userData sqeFlags
  return { ring := r, opId }

/-- Queue `pwritev`. Result: bytes written. -/
def prepWritev (r : Ring cap) (fd : Fd .open) (bufs : Array ByteArray) (offset : UInt64)
    (userData : UInt64 := 0) (sqeFlags : UInt8 := 0) : IO (Op cap Nat) := do
  let opId ← r.raw.prepWritev fd.raw bufs offset userData sqeFlags
  return { ring := r, opId }

/-- Queue `fsync(fd)`. -/
def prepFsync (r : Ring cap) (fd : Fd .open) (flags : UInt32 := 0) (userData : UInt64 := 0)
    (sqeFlags : UInt8 := 0) : IO (Op cap Unit) := do
  let opId ← r.raw.prepFsync fd.raw flags userData sqeFlags
  return { ring := r, opId }

/-- Queue `close(fd)`. Consumes an `Fd .open`, produces `Fd .closed`.
After rebinding to the result, the fd can no longer be used for I/O. -/
def prepClose (r : Ring cap) (fd : Fd .open) (userData : UInt64 := 0) (sqeFlags : UInt8 := 0) :
    IO (Op cap (Fd .closed)) := do
  let opId ← r.raw.prepClose fd.raw userData sqeFlags
  return { ring := r, opId }

/-! ### File management — dirfd must be `Fd .open` -/

/-- Queue `openat(dirfd, path, flags, mode)`. Result: the new `Fd .open`. -/
def prepOpenat (r : Ring cap) (dirFd : Fd .open) (path : String) (flags : UInt32) (mode : UInt32)
    (userData : UInt64 := 0) (sqeFlags : UInt8 := 0) : IO (Op cap (Fd .open)) := do
  let opId ← r.raw.prepOpenat dirFd.raw path flags mode userData sqeFlags
  return { ring := r, opId }

/-- Queue `statx(dirfd, path, flags, mask)`. Result: decoded `Statx`. -/
def prepStatx (r : Ring cap) (dirFd : Fd .open) (path : String) (flags mask : UInt32)
    (userData : UInt64 := 0) (sqeFlags : UInt8 := 0) : IO (Op cap Raw.Statx) := do
  let opId ← r.raw.prepStatx dirFd.raw path flags mask userData sqeFlags
  return { ring := r, opId }

/-- Queue `mkdirat(dirfd, path, mode)`. -/
def prepMkdirat (r : Ring cap) (dirFd : Fd .open) (path : String) (mode : UInt32)
    (userData : UInt64 := 0) (sqeFlags : UInt8 := 0) : IO (Op cap Unit) := do
  let opId ← r.raw.prepMkdirat dirFd.raw path mode userData sqeFlags
  return { ring := r, opId }

/-- Queue `unlinkat(dirfd, path, flags)`. -/
def prepUnlinkat (r : Ring cap) (dirFd : Fd .open) (path : String) (flags : UInt32 := 0)
    (userData : UInt64 := 0) (sqeFlags : UInt8 := 0) : IO (Op cap Unit) := do
  let opId ← r.raw.prepUnlinkat dirFd.raw path flags userData sqeFlags
  return { ring := r, opId }

/-! ### Sockets — all require `Fd .open` -/

/-- Queue `socket(domain, type, protocol)`. Result: the new `Fd .open`. -/
def prepSocket (r : Ring cap) (domain type protocol : UInt32)
    (userData : UInt64 := 0) (sqeFlags : UInt8 := 0) : IO (Op cap (Fd .open)) := do
  let opId ← r.raw.prepSocket domain type protocol userData sqeFlags
  return { ring := r, opId }

/-- Queue `bind(fd, addr)`. -/
def prepBind (r : Ring cap) (fd : Fd .open) (addr : Raw.SockAddr) (userData : UInt64 := 0)
    (sqeFlags : UInt8 := 0) : IO (Op cap Unit) := do
  let opId ← r.raw.prepBind fd.raw addr userData sqeFlags
  return { ring := r, opId }

/-- Queue `listen(fd, backlog)`. -/
def prepListen (r : Ring cap) (fd : Fd .open) (backlog : UInt32) (userData : UInt64 := 0)
    (sqeFlags : UInt8 := 0) : IO (Op cap Unit) := do
  let opId ← r.raw.prepListen fd.raw backlog userData sqeFlags
  return { ring := r, opId }

/-- Queue `accept(fd, flags)`. Result: the connection's `Fd .open`. -/
def prepAccept (r : Ring cap) (fd : Fd .open) (flags : UInt32 := 0) (userData : UInt64 := 0)
    (sqeFlags : UInt8 := 0) : IO (Op cap (Fd .open)) := do
  let opId ← r.raw.prepAccept fd.raw flags false userData sqeFlags
  return { ring := r, opId }

/-- Queue `connect(fd, addr)`. -/
def prepConnect (r : Ring cap) (fd : Fd .open) (addr : Raw.SockAddr) (userData : UInt64 := 0)
    (sqeFlags : UInt8 := 0) : IO (Op cap Unit) := do
  let opId ← r.raw.prepConnect fd.raw addr userData sqeFlags
  return { ring := r, opId }

/-- Queue `send(fd, data, flags)`. Result: bytes sent. -/
def prepSend (r : Ring cap) (fd : Fd .open) (data : ByteArray) (flags : UInt32 := 0)
    (userData : UInt64 := 0) (sqeFlags : UInt8 := 0) : IO (Op cap Nat) := do
  let opId ← r.raw.prepSend fd.raw data flags userData sqeFlags
  return { ring := r, opId }

/-- Queue `recv(fd, len, flags)`. Result: the received bytes. -/
def prepRecv (r : Ring cap) (fd : Fd .open) (len : Nat) (flags : UInt32 := 0)
    (userData : UInt64 := 0) (sqeFlags : UInt8 := 0) : IO (Op cap ByteArray) := do
  if len > 0xFFFFFFFF then throw <| IO.userError "prepRecv: len exceeds UInt32.max"
  let opId ← r.raw.prepRecv fd.raw .empty len.toUInt32 flags userData sqeFlags
  return { ring := r, opId }

/-- Queue `shutdown(fd, how)`. -/
def prepShutdown (r : Ring cap) (fd : Fd .open) (how : UInt32) (userData : UInt64 := 0)
    (sqeFlags : UInt8 := 0) : IO (Op cap Unit) := do
  let opId ← r.raw.prepShutdown fd.raw how userData sqeFlags
  return { ring := r, opId }

/-! ### Misc -/

/-- Queue a no-op. -/
def prepNop (r : Ring cap) (userData : UInt64 := 0) (sqeFlags : UInt8 := 0) : IO (Op cap Unit) := do
  let opId ← r.raw.prepNop userData sqeFlags
  return { ring := r, opId }

/-- Queue a timeout of `ns` nanoseconds. Completes with `.error .etime` on expiry. -/
def prepTimeout (r : Ring cap) (ns : UInt64) (count : UInt32 := 0) (flags : UInt32 := 0)
    (userData : UInt64 := 0) (sqeFlags : UInt8 := 0) : IO (Op cap Unit) := do
  let opId ← r.raw.prepTimeout ns count flags userData sqeFlags
  return { ring := r, opId }

/-- Queue cancellation of `target`. Result: the CQE `res` — with `CancelFlags.all`,
the number of ops cancelled; 0 on success for a single target; error if not found. -/
def prepCancel {α : Type} (r : Ring cap) (target : Op cap α) (flags : UInt32 := 0)
    (userData : UInt64 := 0) (sqeFlags : UInt8 := 0) : IO (Op cap Nat) := do
  let opId ← r.raw.prepCancel target.opId flags userData sqeFlags
  return { ring := r, opId }

/-! ### Multishot ops and provided buffers -/

/-- Queue a multishot accept: one completion per connection (`res` = its fd),
flagged `CqeFlags.more` while the op stays armed. It ends with a completion
without `more` — on error, or after `prepCancel`. -/
def prepMultishotAccept (r : Ring cap) (fd : Fd .open) (flags : UInt32 := 0)
    (userData : UInt64 := 0) (sqeFlags : UInt8 := 0) : IO (Op cap (Fd .open)) := do
  let opId ← r.raw.prepMultishotAccept fd.raw flags userData sqeFlags
  return { ring := r, opId }

/-- Create provided-buffer group `bgid` with `count` ring-owned buffers of
`size` bytes each, for `*Select` and multishot recv ops. -/
def setupBufRing (r : Ring cap) (bgid : UInt16) (count size : UInt32) : IO Unit :=
  r.raw.setupBufRing bgid count size

/-- Free provided-buffer group `bgid`. -/
def freeBufRing (r : Ring cap) (bgid : UInt16) : IO Unit :=
  r.raw.freeBufRing bgid

/-- Queue a multishot `recv`: one completion per received chunk (the bytes,
copied out of a buffer from group `bgid`), flagged `CqeFlags.more` while armed.
Ends on EOF (`res = 0`), error, an empty pool, or `prepCancel`. -/
def prepRecvMultishot (r : Ring cap) (fd : Fd .open) (bgid : UInt16) (flags : UInt32 := 0)
    (userData : UInt64 := 0) (sqeFlags : UInt8 := 0) : IO (Op cap ByteArray) := do
  let opId ← r.raw.prepRecvMultishot fd.raw bgid flags userData sqeFlags
  return { ring := r, opId }

/-- Queue a multishot poll for `mask` on `fd`: a completion (`res` = the ready
events) each time `fd` becomes ready, flagged `CqeFlags.more` while armed,
until removed, cancelled or an error. -/
def prepPollMultishot (r : Ring cap) (fd : Fd .open) (mask : UInt32)
    (userData : UInt64 := 0) (sqeFlags : UInt8 := 0) : IO (Op cap Nat) := do
  let opId ← r.raw.prepPollMultishot fd.raw mask userData sqeFlags
  return { ring := r, opId }

/-! ### Pinned-buffer reads -/

/-- Queue a read of up to `buf`'s capacity from `fd` at `offset` into a pinned buffer.
Result: `PinnedReadResult n` — bytes read with a proof `bytesRead ≤ n`, plus the
buffer back in `.owned`.

The buffer is passed by convention: don't use `buf` again until the op
completes (Lean 4 is non-linear, so this isn't type-enforced; see `BufState`).
The C shim only writes into `buf.data` in place when it is exclusively owned
(refcount 1) with enough capacity — otherwise it allocates a fresh buffer — so
a shared or undersized `ByteArray` is never mutated under you (see
`Raw.Ring.prepRead`). -/
def prepReadPinned (r : Ring cap) (fd : Fd .open) (buf : PinnedBuffer n .owned) (offset : UInt64)
    (userData : UInt64 := 0) (sqeFlags : UInt8 := 0) : IO (Op cap (PinnedReadResult n)) := do
  if n > 0xFFFFFFFF then throw <| IO.userError "prepReadPinned: n exceeds UInt32.max"
  let opId ← r.raw.prepRead fd.raw buf.data n.toUInt32 offset userData sqeFlags
  return { ring := r, opId }

/-! ### Registered (fixed) files with `Fin` indices -/

/-- Queue a read from registered file slot `fileIdx : Fin numFiles`.
The `Fin` bound eliminates `EBADF` from out-of-range slot indices. -/
def prepReadFixedFile (r : Ring cap) (_table : FileTable numFiles) (fileIdx : FixedFile numFiles) (len : Nat) (offset : UInt64)
    (userData : UInt64 := 0) (sqeFlags : UInt8 := 0) : IO (Op cap ByteArray) := do
  if len > 0xFFFFFFFF then throw <| IO.userError "prepReadFixedFile: len exceeds UInt32.max"
  let opId ← r.raw.prepRead fileIdx.val.toInt32 .empty len.toUInt32 offset userData
    (sqeFlags ||| Raw.SqeFlags.fixedFile)
  return { ring := r, opId }

/-- Queue a write to registered file slot `fileIdx : Fin numFiles`. -/
def prepWriteFixedFile (r : Ring cap) (_table : FileTable numFiles) (fileIdx : FixedFile numFiles) (data : ByteArray) (offset : UInt64)
    (userData : UInt64 := 0) (sqeFlags : UInt8 := 0) : IO (Op cap Nat) := do
  let opId ← r.raw.prepWrite fileIdx.val.toInt32 data offset userData
    (sqeFlags ||| Raw.SqeFlags.fixedFile)
  return { ring := r, opId }

/-- Queue `openat` into registered-file slot `fileIndex` (a `Fin numFiles`),
so the result fd goes directly into the registered table. -/
def prepOpenatDirect (r : Ring cap) (_table : FileTable numFiles) (dirFd : Fd .open) (path : String)
    (flags mode : UInt32) (fileIndex : Fin numFiles)
    (userData : UInt64 := 0) (sqeFlags : UInt8 := 0) : IO (Op cap Unit) := do
  let opId ← r.raw.prepOpenatDirect dirFd.raw path flags mode fileIndex.val.toUInt32 userData sqeFlags
  return { ring := r, opId }

/-- Queue closing of registered-file slot `fileIdx`. -/
def prepCloseDirect (r : Ring cap) (_table : FileTable numFiles) (fileIdx : Fin numFiles)
    (userData : UInt64 := 0) (sqeFlags : UInt8 := 0) : IO (Op cap Unit) := do
  let opId ← r.raw.prepCloseDirect fileIdx.val.toUInt32 userData sqeFlags
  return { ring := r, opId }

/-! ### Registered (fixed) buffers with `Fin` indices -/

/-- Queue a read into fixed buffer `bufIdx : Fin numBufs` at `bufOffset`.
The `Fin` bound eliminates `EFAULT` from out-of-range buffer indices. -/
def prepReadFixedBuf (r : Ring cap) (_table : BufferTable numBufs bufSize) (fd : Fd .open) (bufIdx : Fin numBufs)
    (bufOffset len : UInt32) (offset : UInt64)
    (userData : UInt64 := 0) (sqeFlags : UInt8 := 0) : IO (Op cap Unit) := do
  let opId ← r.raw.prepReadFixed fd.raw bufIdx.val.toUInt32 bufOffset len offset userData sqeFlags
  return { ring := r, opId }

/-- Queue a write from fixed buffer `bufIdx : Fin numBufs` at `bufOffset`. -/
def prepWriteFixedBuf (r : Ring cap) (_table : BufferTable numBufs bufSize) (fd : Fd .open) (bufIdx : Fin numBufs)
    (bufOffset len : UInt32) (offset : UInt64)
    (userData : UInt64 := 0) (sqeFlags : UInt8 := 0) : IO (Op cap Unit) := do
  let opId ← r.raw.prepWriteFixed fd.raw bufIdx.val.toUInt32 bufOffset len offset userData sqeFlags
  return { ring := r, opId }

/-! ### SQE linking (IOSQE_IO_LINK chains) -/

/-- Queue a linked read: the next SQE submitted will run only after this completes.
Use `sqeFlags := 0` on the final op in the chain to terminate it. -/
def prepReadLinked (r : Ring cap) (fd : Fd .open) (len : Nat) (offset : UInt64)
    (userData : UInt64 := 0) : IO (Op cap ByteArray) := do
  if len > 0xFFFFFFFF then throw <| IO.userError "prepReadLinked: len exceeds UInt32.max"
  let opId ← r.raw.prepRead fd.raw .empty len.toUInt32 offset userData Raw.SqeFlags.ioLink
  return { ring := r, opId }

/-- Queue a linked write, chained after the previous SQE. -/
def prepWriteLinked (r : Ring cap) (fd : Fd .open) (data : ByteArray) (offset : UInt64)
    (userData : UInt64 := 0) : IO (Op cap Nat) := do
  let opId ← r.raw.prepWrite fd.raw data offset userData Raw.SqeFlags.ioLink
  return { ring := r, opId }

/-- Queue a linked close, chained after the previous SQE. -/
def prepCloseLinked (r : Ring cap) (fd : Fd .open) (userData : UInt64 := 0) :
    IO (Op cap (Fd .closed)) := do
  let opId ← r.raw.prepClose fd.raw userData Raw.SqeFlags.ioLink
  return { ring := r, opId }

/-- Queue a linked nop, chained after the previous SQE. -/
def prepNopLinked (r : Ring cap) (userData : UInt64 := 0) : IO (Op cap Unit) := do
  let opId ← r.raw.prepNop userData Raw.SqeFlags.ioLink
  return { ring := r, opId }

end Ring

end IoUring.Typed
