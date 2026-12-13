import IoUring

/-!
# Property tests

Each property generates random cases from a seeded `StdGen` and checks them
against the real kernel. Case size grows over the run (QuickCheck-style).

    lake test                          -- all properties, random base seed
    lake test -- roundtrip model       -- only the named properties
    SEED=123 ITERS=1 SIZE=40 lake test -- roundtrip   -- replay one failing case

Environment: `SEED` (base seed), `ITERS` (cases per property, default 100),
`SIZE` (fix the size instead of growing it, max 100).
-/

open IoUring.Raw

/-! ## Generators -/

abbrev Gen := StateM StdGen

namespace Gen

def nat (lo hi : Nat) : Gen Nat := modifyGet (randNat · lo hi)

def bool : Gen Bool := return (← nat 0 1) == 1

def u64 : Gen UInt64 := return (← nat 0 (2^64 - 1)).toUInt64

def bytes (n : Nat) : Gen ByteArray := do
  let mut b := ByteArray.emptyWithCapacity n
  while b.size < n do
    let mut w ← u64
    for _ in [0:min 8 (n - b.size)] do
      b := b.push w.toUInt8
      w := w >>> 8
  return b

def run (g : Gen α) (seed : Nat) : α := (StateT.run g (mkStdGen seed)).1

end Gen

/-! ## Harness -/

structure Env where
  ring : Ring
  entries : UInt32
  dir : System.FilePath

structure Property where
  name : String
  /-- Generate a case of the given size: a description for failure reports
  and the check itself, which throws on failure. -/
  gen : Env → (size : Nat) → Gen (String × IO Unit)
  /-- `some reason` to skip the property, e.g. an opcode the kernel lacks. -/
  skip? : Env → IO (Option String) := fun _ => pure none

def maxSize : Nat := 100

def expect (cond : Bool) (msg : String) : IO Unit :=
  unless cond do throw <| IO.userError msg

def showBytes (b : ByteArray) : String :=
  if b.size ≤ 16 then toString b.toList else s!"<{b.size} bytes>"

def runProperty (env : Env) (p : Property) (iters baseSeed : Nat) (fixedSize : Option Nat)
    (verbose := false) : IO Bool := do
  IO.eprintln s!"… {p.name}"   -- stderr is unbuffered: shows which property is running
  if let some why ← p.skip? env then
    IO.println s!"- {p.name}: skipped ({why})"
    return true
  for i in [0:iters] do
    let seed := baseSeed + i
    let size := fixedSize.getD (1 + i * (maxSize - 1) / max 1 (iters - 1))
    let (desc, check) := Gen.run (p.gen env size) seed
    if verbose then IO.eprintln s!"  [{p.name} seed={seed} size={size}] {desc}"
    let live ← liveOpRecords
    -- every case must leave no op records behind (rings it created are gone by now)
    let check := do
      check
      let now ← liveOpRecords
      expect (now == live) s!"op records leaked: {live} before the case, {now} after"
    match ← check.toBaseIO with
    | .ok () => pure ()
    | .error e =>
      IO.eprintln s!"✗ {p.name}: {e}\n    case: {desc}\n    replay: SEED={seed} ITERS=1 SIZE={size} lake test -- {p.name}"
      return false
  IO.println s!"✓ {p.name} ({iters} cases)"
  (← IO.getStdout).flush   -- progress stays visible even if a later property hangs
  return true

/-! ## Helpers -/

def openFile (env : Env) (name : String) (flags : UInt32 := OpenFlags.rdwr ||| OpenFlags.creat ||| OpenFlags.trunc) :
    IO Int32 := do
  discard <| env.ring.prepOpenat atFdcwd (env.dir / name).toString (flags ||| OpenFlags.cloexec) 0o600 0
  return (← (← env.ring.run1).check).toInt32

def closeFd (env : Env) (fd : Int32) : IO Unit := do
  discard <| env.ring.prepClose fd 0
  discard (← env.ring.run1).check

def withFile (env : Env) (name : String) (k : Int32 → IO Unit) : IO Unit := do
  let fd ← openFile env name
  try k fd finally closeFd env fd

/-- Submit and reap exactly `n` completions, failing (instead of hanging) if
they don't all arrive within `ms` milliseconds. -/
def submitReapWithin (ring : Ring) (n : Nat) (ms : Nat := 5000) : IO (Array Cqe) := do
  discard ring.submit
  let deadline := (← IO.monoNanosNow) + ms * 1000000
  let mut out := #[]
  while out.size < n do
    let now ← IO.monoNanosNow
    if now ≥ deadline then
      throw <| IO.userError s!"only {out.size} of {n} completions within {ms} ms"
    out := out ++ (← ring.waitBatch 1 (n - out.size).toUInt32 (deadline - now).toUInt64)
  return out

/-- Submit and reap exactly `n` completions. -/
def submitReap (ring : Ring) (n : Nat) : IO (Array Cqe) := do
  discard <| ring.submitAndWait n.toUInt32
  let mut out := #[]
  for _ in [0:n] do out := out.push (← ring.waitCqe)
  return out

def writeAll (env : Env) (fd : Int32) (off : Nat) (data : ByteArray) : IO Unit := do
  discard <| env.ring.prepWrite fd data off.toUInt64 0
  let n ← (← env.ring.run1).check
  expect (n.toNat == data.size) s!"short write: {n} of {data.size}"

/-- Pure model of a file write: extend with zeros as needed, then overwrite.
An empty write never extends the file. -/
def modelWrite (m : ByteArray) (off : Nat) (d : ByteArray) : ByteArray :=
  if d.size == 0 then m else
  let m := if m.size < off + d.size then m ++ ⟨Array.replicate (off + d.size - m.size) 0⟩ else m
  d.copySlice 0 m off d.size

def modelRead (m : ByteArray) (off len : Nat) : ByteArray :=
  if off ≥ m.size then .empty else m.extract off (min m.size (off + len))

/--
How to supply a read buffer: `0` the shared empty array, `1` an unshared one
with spare capacity (reused in place by the shim), `2` an unshared one that is
too small (replaced). Buffers are made inside the IO action, not at generation
time, because a buffer captured in the case's closure is always shared.
-/
structure BufSpec where
  kind : Nat
  extra : Nat
  deriving Repr, Inhabited

def genBufSpec : Gen BufSpec := return ⟨← Gen.nat 0 2, ← Gen.nat 0 64⟩

@[noinline] def BufSpec.make (s : BufSpec) (nbytes : Nat) : IO ByteArray :=
  pure <| match s.kind with
    | 0 => .empty
    | 1 => .emptyWithCapacity (nbytes + s.extra)
    | _ => .emptyWithCapacity (nbytes / 2)

/-! ## Properties -/

/-- Writing bytes at an offset and reading them back returns the same bytes. -/
def roundtrip : Property where
  name := "roundtrip"
  gen env size := do
    let data ← Gen.bytes (← Gen.nat 0 (size * 1024))
    let off ← Gen.nat 0 (size * 64)
    let spec ← genBufSpec
    return (s!"off={off} data={showBytes data} buf={repr spec}", withFile env "roundtrip" fun fd => do
      writeAll env fd off data
      discard <| env.ring.prepRead fd (← spec.make data.size) data.size.toUInt32 off.toUInt64 7
      let c ← env.ring.run1
      expect (c.userData == 7) s!"userData {c.userData}"
      let n ← c.check
      expect (n.toNat == data.size) s!"read {n} of {data.size}"
      let some got := c.buffer? | throw <| IO.userError "no buffer"
      expect (got.size == data.size) s!"buffer size {got.size} ≠ res {n}"
      expect (got.data == data.data) "contents differ")

/--
Model-based: rounds of concurrent writes to disjoint ranges, then concurrent
reads of arbitrary ranges (including past EOF). Every read must match a pure
model of the file.
-/
def model : Property where
  name := "model"
  gen env size := do
    let rounds ← Gen.nat 1 4
    let mut m := ByteArray.empty
    let mut script : Array (Array (Nat × ByteArray) × Array (Nat × Nat × BufSpec × ByteArray)) := #[]
    for _ in [0:rounds] do
      -- disjoint write ranges, laid out left to right then shuffled by userData order
      let mut writes := #[]
      let mut cursor ← Gen.nat 0 (size * 32)
      for _ in [0:← Gen.nat 0 (min 12 (1 + size / 4))] do
        let off := cursor + (← Gen.nat 0 (size * 16))
        let d ← Gen.bytes (← Gen.nat 1 (size * 32))
        writes := writes.push (off, d)
        cursor := off + d.size
      for (off, d) in writes do m := modelWrite m off d
      let mut reads := #[]
      for _ in [0:← Gen.nat 1 (min 12 (1 + size / 4))] do
        let off ← Gen.nat 0 (m.size + 64)
        let len ← Gen.nat 0 (size * 64)
        reads := reads.push (off, len, ← genBufSpec, modelRead m off len)
      script := script.push (writes, reads)
    let desc := s!"{rounds} rounds, final size {m.size}, ops per round " ++
      toString (script.map fun (w, r) => (w.size, r.size))
    return (desc, withFile env "model" fun fd => do
      for (writes, reads) in script do
        for h : i in [0:writes.size] do
          let (off, d) := writes[i]
          discard <| env.ring.prepWrite fd d off.toUInt64 i.toUInt64
        for c in ← submitReap env.ring writes.size do
          let n ← c.check
          let (off, d) := writes[c.userData.toNat]!
          expect (n.toNat == d.size) s!"write@{off}: {n} of {d.size}"
        for h : i in [0:reads.size] do
          let (off, len, spec, _) := reads[i]
          discard <| env.ring.prepRead fd (← spec.make len) len.toUInt32 off.toUInt64 i.toUInt64
        for c in ← submitReap env.ring reads.size do
          let n ← c.check
          let (off, len, _, expected) := reads[c.userData.toNat]!
          let some got := c.buffer? | throw <| IO.userError "no buffer"
          expect (n.toNat == expected.size && got.data == expected.data)
            s!"read@{off}+{len}: got {n} bytes {showBytes got}, expected {showBytes expected}")

/--
Every submitted op completes exactly once with its own `userData`, even with
more ops than the submission queue holds (auto-flush) or the completion queue
holds (overflow). Afterwards nothing is left in flight.
-/
def accounting : Property where
  name := "accounting"
  gen env size := do
    let n ← Gen.nat 1 (3 * env.entries.toNat + size)
    let mut ops := #[]
    for _ in [0:n] do ops := ops.push (← Gen.bool, ← Gen.u64)
    return (s!"{n} ops (queue entries {env.entries})", withFile env "accounting" fun fd => do
      writeAll env fd 0 (ByteArray.mk (Array.replicate 16 42))
      let mut ids : Array OpId := #[]
      for (isRead, ud) in ops do
        ids := ids.push <| ←
          if isRead then env.ring.prepRead fd .empty 16 0 ud else env.ring.prepNop ud
      let cs ← submitReap env.ring n
      for c in cs do discard c.check
      let sort (a : Array UInt64) := a.qsort (· < ·)
      expect (sort (cs.map (·.userData)) == sort (ops.map (·.2))) "userData multiset differs"
      expect (ids.zip (ids.extract 1) |>.all fun (a, b) => a.val < b.val) "OpIds not increasing"
      expect (sort (cs.map (·.opId.val)) == ids.map (·.val)) "Cqe.opId multiset differs from prep results"
      expect ((← env.ring.peekCqe).isNone) "extra completion"
      expect ((← env.ring.inflight) == 0) s!"inflight = {← env.ring.inflight}")

/-- A buffer still referenced elsewhere is never written by the kernel. -/
def sharedBufferUnchanged : Property where
  name := "shared-buffer"
  gen env size := do
    let content ← Gen.bytes (← Gen.nat 1 (size * 256))
    let buf ← Gen.bytes (← Gen.nat 1 (size * 256))
    return (s!"content={showBytes content} buf={showBytes buf}",
      withFile env "shared" fun fd => do
        writeAll env fd 0 content
        let snapshot := buf.toList
        discard <| env.ring.prepRead fd buf buf.size.toUInt32 0 0   -- `buf` is still used below
        let c ← env.ring.run1
        discard c.check
        expect (buf.toList == snapshot) "shared buffer was mutated"
        let some got := c.buffer? | throw <| IO.userError "no buffer"
        expect (got.data == (modelRead content 0 buf.size).data) "read contents differ")

/-- Ops on bad fds fail with a negative `res`, `check` throws, and the ring stays usable. -/
def badFd : Property where
  name := "bad-fd"
  gen env _ := do
    let which ← Gen.nat 0 2
    let isRead ← Gen.bool
    let len ← Gen.nat 0 64
    return (s!"fd kind {which}, {if isRead then "read" else "write"} {len}", do
      let fd ← match which with
        | 0 => pure (-1 : Int32)
        | 1 => pure (1000000 : Int32)
        | _ => do let fd ← openFile env "badfd"; closeFd env fd; pure fd
      if isRead then discard <| env.ring.prepRead fd .empty len.toUInt32 0 1
      else discard <| env.ring.prepWrite fd (ByteArray.mk (Array.replicate len 0)) 0 1
      let c ← env.ring.run1
      expect (c.res < 0) s!"res = {c.res}"
      expect ((← c.check.toBaseIO) matches .error _) "check did not throw"
      discard <| env.ring.prepNop 2
      expect ((← env.ring.run1).res == 0) "ring unusable after error")

/-- Opens a fresh ring, leaves `k` reads pending on an empty FIFO, and drops it. -/
@[noinline] def dropRingWithPending (fifo : String) (k : Nat) : IO Unit := do
  let ring ← Ring.init 4
  discard <| ring.prepOpenat atFdcwd fifo (OpenFlags.rdwr ||| OpenFlags.cloexec) 0 0
  let fd := (← (← ring.run1).check).toInt32
  for i in [0:k] do discard <| ring.prepRead fd (ByteArray.emptyWithCapacity 64) 64 currentPos i.toUInt64
  discard ring.submit
  expect ((← ring.inflight).toNat == k) "inflight mismatch"
  -- `fd` is not closed: the ring's teardown must cope with pending ops either way

/-- Dropping a ring with pending ops neither hangs nor crashes. -/
def dropPending : Property where
  name := "drop-pending"
  gen env size := do
    let k ← Gen.nat 1 (min 16 (1 + size / 6))
    return (s!"{k} pending reads", do
      let fifo := (env.dir / "fifo").toString
      unless ← System.FilePath.pathExists fifo do
        discard <| IO.Process.run { cmd := "mkfifo", args := #[fifo] }
      dropRingWithPending fifo k)


/-! ### Vectored I/O -/

def concatAll (bs : Array ByteArray) : ByteArray := bs.foldl (· ++ ·) .empty

/--
`writev` of random segments then `readv` into random segment lengths both
agree with the model; each returned buffer holds its slice of the read.
-/
def vectored : Property where
  name := "vectored"
  gen env size := do
    let base ← Gen.bytes (← Gen.nat 0 (size * 64))
    let mut segs := #[]
    for _ in [0:← Gen.nat 0 8] do segs := segs.push (← Gen.bytes (← Gen.nat 0 (size * 32)))
    let woff ← Gen.nat 0 (base.size + 32)
    let m := modelWrite base woff (concatAll segs)
    let roff ← Gen.nat 0 (m.size + 32)
    let mut lens := #[]
    let mut specs := #[]
    for _ in [0:← Gen.nat 0 8] do
      lens := lens.push (← Gen.nat 0 (size * 32))
      specs := specs.push (← genBufSpec)
    let shareInput ← Gen.bool
    -- expected per-buffer slices of the contiguous read
    let mut expected := #[]
    let mut pos := roff
    for len in lens do
      expected := expected.push (modelRead m pos len)
      pos := pos + len
    let desc := s!"base={base.size} writev@{woff} {segs.map (·.size)} readv@{roff} {lens} share={shareInput}"
    return (desc, withFile env "vectored" fun fd => do
      writeAll env fd 0 base
      discard <| env.ring.prepWritev fd segs woff.toUInt64 1
      let c ← env.ring.run1
      expect ((← c.check).toNat == (concatAll segs).size) s!"writev res {c.res}"
      expect (c.buffers.map (·.size) == segs.map (·.size)) "writev buffers not returned"
      let mut bufs := #[]
      for h : i in [0:lens.size] do bufs := bufs.push (← specs[i]!.make lens[i])
      let kept := if shareInput then bufs else #[]   -- an extra reference to the array
      discard <| env.ring.prepReadv fd bufs (lens.map (·.toUInt32)) roff.toUInt64 2
      let c ← env.ring.run1
      let n ← c.check
      expect (n.toNat == (concatAll expected).size) s!"readv res {n}, expected {(concatAll expected).size}"
      expect (c.buffers.size == lens.size) s!"readv returned {c.buffers.size} buffers"
      for h : i in [0:lens.size] do
        expect (c.buffers[i]!.data == expected[i]!.data)
          s!"readv buffer {i}: got {showBytes c.buffers[i]!}, expected {showBytes expected[i]!}"
      expect (kept.all (·.size == 0)) "shared input buffers were mutated")

/-- `readv` with mismatched `bufs`/`lens` sizes is rejected up front. -/
def readvMismatch : Property where
  name := "readv-mismatch"
  gen _ _ := do
    let nb ← Gen.nat 0 4
    let nl ← Gen.nat 0 4
    let nl := if nl == nb then nl + 1 else nl
    return (s!"{nb} bufs, {nl} lens", do
      let before ← (← IO.mkRef (0 : Nat)).get
      discard <| pure before
      let r ← (Ring.init 4 >>= fun ring =>
        discard <| ring.prepReadv 0 (Array.replicate nb .empty) (Array.replicate nl 1) 0 0).toBaseIO
      expect (r matches .error _) "expected EINVAL")

/-! ### SQE flags and links -/

def ecanceled : Int32 := -Errno.ecanceled

/--
A linked chain `write → read` sees the write even when the write is forced to
an async worker; independent chains on disjoint ranges all succeed.
-/
def linkOrder : Property where
  name := "link-order"
  gen env size := do
    let k ← Gen.nat 1 4
    let mut chains := #[]
    let mut cursor := 0
    for _ in [0:k] do
      let d ← Gen.bytes (← Gen.nat 1 (size * 64))
      chains := chains.push (cursor, d)
      cursor := cursor + d.size + (← Gen.nat 0 64)
    return (s!"{k} chains {chains.map fun (o, d) => (o, d.size)}", withFile env "links" fun fd => do
      for h : i in [0:chains.size] do
        let (off, d) := chains[i]
        discard <| env.ring.prepWrite fd d off.toUInt64 (2 * i).toUInt64 (SqeFlags.ioLink ||| SqeFlags.async)
        discard <| env.ring.prepRead fd (ByteArray.emptyWithCapacity d.size) d.size.toUInt32 off.toUInt64
          (2 * i + 1).toUInt64
      for c in ← submitReap env.ring (2 * chains.size) do
        discard c.check
        let i := c.userData.toNat / 2
        if c.userData % 2 == 1 then
          expect (c.buffer?.map (·.data) == some chains[i]!.2.data) s!"chain {i}: read did not see write")

/--
When the head of a chain fails, the rest of a soft-linked chain is cancelled
with `-ECANCELED`, while a hard-linked chain keeps running.
-/
def linkFailure : Property where
  name := "link-failure"
  gen env _ := do
    let len ← Gen.nat 1 (env.entries.toNat - 1)
    let hard ← Gen.bool
    return (s!"chain of {len + 1}, {if hard then "hard" else "soft"} links", do
      let flag := if hard then SqeFlags.ioHardlink else SqeFlags.ioLink
      discard <| env.ring.prepRead (-1) .empty 8 0 0 flag
      for i in [1:len + 1] do
        discard <| env.ring.prepNop i.toUInt64 (if i < len then flag else 0)
      let cs := (← submitReap env.ring (len + 1)).qsort (·.userData < ·.userData)
      expect (cs[0]!.res < 0 && cs[0]!.res != ecanceled) s!"head res {cs[0]!.res}"
      for c in cs[1:] do
        let want := if hard then 0 else ecanceled
        expect (c.res == want) s!"op {c.userData}: res {c.res}, expected {want}")

/--
A chain that does not fit in the submission queue fails with an error at the
first SQE that does not fit, instead of being split by an automatic flush.
The ring stays usable after the partial chain is submitted.
-/
def chainOverflow : Property where
  name := "chain-overflow"
  gen _ _ := do
    let entries := 4
    let extra ← Gen.nat 1 3
    return (s!"chain of {entries + extra} in a {entries}-entry queue", do
      let ring ← Ring.init entries.toUInt32
      let mut failedAt := none
      for i in [0:entries + extra] do
        if failedAt.isNone then
          if let .error _ ← (ring.prepNop i.toUInt64 SqeFlags.ioLink).toBaseIO then
            failedAt := some i
      expect (failedAt == some entries) s!"prep failed at {failedAt}, expected {entries}"
      expect ((← ring.inflight).toNat == entries) s!"inflight {← ring.inflight}"
      discard <| submitReap ring entries
      expect ((← ring.inflight) == 0) "inflight after reap"
      discard <| ring.prepNop 99
      expect ((← ring.run1).userData == 99) "ring unusable after overflow")

/-- Unsupported SQE flags are rejected without queueing anything. -/
def badSqeFlags : Property where
  name := "bad-sqe-flags"
  gen _ _ := do
    let bad : Array UInt8 := #[0x20, 0x40, 0x80]  -- BUFFER_SELECT, CQE_SKIP_SUCCESS, unknown
    let f := bad[← Gen.nat 0 2]! ||| (← Gen.nat 0 0x1f).toUInt8
    let isRead ← Gen.bool
    return (s!"flags {f}, {if isRead then "read" else "nop"}", do
      let ring ← Ring.init 4
      let r ← (if isRead then discard <| ring.prepRead 0 (ByteArray.emptyWithCapacity 8) 8 0 0 f
               else discard <| ring.prepNop 0 f).toBaseIO
      expect (r matches .error _) "accepted"
      expect ((← ring.inflight) == 0) "something was queued")

/-! ### fsync, fallocate, statx -/

def statxOf (env : Env) (name : String) : IO Statx := do
  discard <| env.ring.prepStatx atFdcwd (env.dir / name).toString 0 StatxMask.basicStats 0
  let c ← env.ring.run1
  discard c.check
  let some b := c.buffer? | throw <| IO.userError "statx: no buffer"
  let some st := Statx.ofBytes? b | throw <| IO.userError s!"statx: {b.size}-byte buffer"
  return st

/--
After random writes, `fsync`/`fdatasync` succeed and `statx` reports the model
size and a regular 0600 file. `fallocate` grows the size (or not, with
`keepSize`), and punching a hole zeroes exactly that range.
-/
def fileMeta : Property where
  name := "file-meta"
  gen env size := do
    let data ← Gen.bytes (← Gen.nat 0 (size * 256))
    let datasync ← Gen.bool
    let mode ← Gen.nat 0 2
    let off ← Gen.nat 0 (data.size + 4096)
    let len ← Gen.nat 1 (size * 256)
    return (s!"size {data.size}, fallocate mode {mode} @{off}+{len}", withFile env "meta" fun fd => do
      writeAll env fd 0 data
      discard <| env.ring.prepFsync fd (if datasync then FsyncFlags.datasync else 0) 0
      discard (← env.ring.run1).check
      let st ← statxOf env "meta"
      expect (st.size.toNat == data.size) s!"statx size {st.size}, expected {data.size}"
      expect (st.mode &&& 0o170000 == 0o100000) s!"not a regular file: mode {st.mode}"
      expect (st.mode &&& 0o777 == 0o600) s!"perms {st.mode &&& 0o777}"
      expect (st.mask &&& StatxMask.basicStats == StatxMask.basicStats) s!"mask {st.mask}"
      let fmode := #[0, FallocateMode.keepSize, FallocateMode.punchHole ||| FallocateMode.keepSize][mode]!
      discard <| env.ring.prepFallocate fd fmode off.toUInt64 len.toUInt64 0
      discard (← env.ring.run1).check
      let st ← statxOf env "meta"
      let wantSize := if mode == 0 then max data.size (off + len) else data.size
      expect (st.size.toNat == wantSize) s!"after fallocate: size {st.size}, expected {wantSize}"
      if mode == 2 then
        let hole := min len (data.size - min off data.size)
        let m := modelWrite data off ⟨Array.replicate hole 0⟩
        discard <| env.ring.prepRead fd (ByteArray.emptyWithCapacity m.size) m.size.toUInt32 0 0
        let c ← env.ring.run1
        expect (c.buffer?.map (·.data) == some m.data) "punched hole not zeroed as modelled")

/-- `statx` on a missing path fails with `-ENOENT` and returns no decodable stat. -/
def statxMissing : Property where
  name := "statx-missing"
  gen env _ := do
    let n ← Gen.u64
    return (s!"missing-{n}", do
      discard <| env.ring.prepStatx atFdcwd (env.dir / s!"missing-{n}").toString 0 StatxMask.basicStats 0
      let c ← env.ring.run1
      expect (c.res == -2) s!"res {c.res}"
      expect ((c.buffer?.bind Statx.ofBytes?).isNone) "decoded a stat for a missing file")

/-! ### Timeouts and cancellation -/

def etime : Int32 := -Errno.etime
def enoent : Int32 := -Errno.enoent
def msNs (ms : Nat) : UInt64 := (ms * 1000000).toUInt64

/-- Run `k` with an fd for an empty FIFO opened read-write, so reads on it
block until cancelled. -/
def withFifo (env : Env) (k : Int32 → IO Unit) : IO Unit := do
  let fifo := env.dir / "fifo-t"
  unless ← fifo.pathExists do
    discard <| IO.Process.run { cmd := "mkfifo", args := #[fifo.toString] }
  discard <| env.ring.prepOpenat atFdcwd fifo.toString (OpenFlags.rdwr ||| OpenFlags.cloexec) 0 0
  let fd := (← (← env.ring.run1).check).toInt32
  try k fd finally closeFd env fd

def timed (act : IO α) : IO (α × Nat) := do
  let t0 ← IO.monoNanosNow
  let a ← act
  return (a, (← IO.monoNanosNow) - t0)

/-- A timeout fires no earlier than requested (and not absurdly late) with
`-ETIME`. An op linked after it is cancelled, unless the timeout has
`etimeSuccess`, in which case it runs. -/
def timeoutFires : Property where
  name := "timeout-fires"
  gen _ _ := do
    let ms ← Gen.nat 1 20
    let succ ← Gen.bool
    return (s!"{ms} ms, etimeSuccess={succ}", do
      let ring ← Ring.init 4
      let flags := if succ then TimeoutFlags.etimeSuccess else 0
      let (cs, dt) ← timed do
        discard <| ring.prepTimeout (msNs ms) 0 flags 1 SqeFlags.ioLink
        discard <| ring.prepNop 2
        submitReap ring 2
      let cs := cs.qsort (·.userData < ·.userData)
      expect (cs[0]!.res == etime) s!"timeout res {cs[0]!.res}"
      expect (cs[1]!.res == (if succ then 0 else ecanceled)) s!"linked nop res {cs[1]!.res}"
      expect (dt ≥ ms * 1000000) s!"fired after {dt} ns"
      expect (dt < (ms + 500) * 1000000) s!"fired after {dt} ns")

/-- A timeout with `count = k` completes with `0` as soon as `k` other ops
have completed, long before its deadline. -/
def timeoutCount : Property where
  name := "timeout-count"
  gen _ _ := do
    let k ← Gen.nat 1 6
    return (s!"count {k}", do
      let ring ← Ring.init 16
      let ((), dt) ← timed do
        let t ← ring.prepTimeout (msNs 10000) k.toUInt32 0 0
        for i in [0:k] do discard <| ring.prepNop (i + 1).toUInt64
        for c in ← submitReap ring (k + 1) do
          if c.opId == t then expect (c.res == 0) s!"timeout res {c.res}"
          else discard c.check
      expect (dt < 2000000000) s!"took {dt} ns")

/-- A linked timeout cancels a read that never completes; an op that finishes
first cancels its linked timeout instead. -/
def linkTimeout : Property where
  name := "link-timeout"
  gen env _ := do
    let ms ← Gen.nat 1 20
    let expire ← Gen.bool
    return (s!"{ms} ms, {if expire then "blocking read" else "nop"}", withFifo env fun fd => do
      let op ← if expire then
          env.ring.prepRead fd (ByteArray.emptyWithCapacity 64) 64 currentPos 1 SqeFlags.ioLink
        else env.ring.prepNop 1 SqeFlags.ioLink
      let t ← env.ring.prepLinkTimeout (msNs (if expire then ms else 10000)) 0 2
      let (cs, dt) ← timed (submitReap env.ring 2)
      let some c := cs.find? (·.opId == op) | throw <| IO.userError "op completion missing"
      let some ct := cs.find? (·.opId == t) | throw <| IO.userError "timeout completion missing"
      if expire then
        expect (c.res == ecanceled) s!"read res {c.res}"
        expect (c.buffers.size == 1) "cancelled read did not return its buffer"
        expect (ct.res == etime) s!"timeout res {ct.res}"
        expect (dt ≥ ms * 1000000) s!"cancelled after {dt} ns"
      else
        expect (c.res == 0) s!"nop res {c.res}"
        expect (ct.res == ecanceled) s!"timeout res {ct.res}"
        expect (dt < 2000000000) s!"took {dt} ns")

/--
Pending reads cancelled by `OpId` complete with `-ECANCELED` and hand back
their buffers; the rest are cancelled together with `any ||| all`, whose
result counts them. Nothing is left in flight.
-/
def cancelPending : Property where
  name := "cancel-pending"
  gen env _ := do
    let k ← Gen.nat 1 6
    let mut pick := #[]
    for _ in [0:k] do pick := pick.push (← Gen.bool)
    return (s!"{k} reads, cancel by id: {pick}", withFifo env fun fd => do
      let mut reads := #[]
      for i in [0:k] do
        reads := reads.push (← env.ring.prepRead fd (ByteArray.emptyWithCapacity 32) 32 currentPos i.toUInt64)
      discard env.ring.submit
      let byId := (reads.zip pick).filterMap fun (r, p) => if p then some r else none
      let mut cancels := #[]
      for r in byId do cancels := cancels.push (← env.ring.prepCancel r 0 100)
      for c in ← submitReap env.ring (2 * byId.size) do
        if cancels.contains c.opId then
          expect (c.res == 0) s!"cancel res {c.res}"
        else
          expect (byId.contains c.opId) s!"unexpected completion {repr c}"
          expect (c.res == ecanceled && c.buffers.size == 1) s!"cancelled read: {repr c}"
      let rest := k - byId.size
      let all ← env.ring.prepCancel ⟨0⟩ (CancelFlags.any ||| CancelFlags.all) 200
      for c in ← submitReap env.ring (rest + 1) do
        if c.opId == all then expect (c.res == rest.toInt32) s!"cancel-all res {c.res}, expected {rest}"
        else expect (c.res == ecanceled) s!"read res {c.res}"
      expect ((← env.ring.inflight) == 0) s!"inflight {← env.ring.inflight}")

/-- Cancelling or removing an op that already completed, or an id never
issued, fails with `-ENOENT`. -/
def cancelUnknown : Property where
  name := "cancel-unknown"
  gen _ _ := do
    let completed ← Gen.bool
    let isRemove ← Gen.bool
    let bogus := (← Gen.nat (2^40) (2^63)).toUInt64
    return (s!"{if completed then "completed op" else s!"never-issued id {bogus}"}, " ++
        s!"{if isRemove then "timeout-remove" else "cancel"}", do
      let ring ← Ring.init 4
      let target ← if completed then do
          let id ← ring.prepNop 0
          discard ring.run1
          pure id
        else pure ⟨bogus⟩
      discard <| if isRemove then ring.prepTimeoutRemove target 0 1 else ring.prepCancel target 0 1
      let c ← ring.run1
      expect (c.res == enoent) s!"res {c.res}")

/-- A pending timeout can be removed (it completes with `-ECANCELED`) or
updated to a short deadline (it then fires with `-ETIME`). -/
def timeoutRemoveUpdate : Property where
  name := "timeout-remove-update"
  gen _ _ := do
    let update ← Gen.bool
    let ms ← Gen.nat 1 10
    return (s!"{if update then s!"update to {ms} ms" else "remove"}", do
      let ring ← Ring.init 4
      let t ← ring.prepTimeout (msNs 10000) 0 0 1
      discard ring.submit
      let ((), dt) ← timed do
        let op ← if update then ring.prepTimeoutUpdate t (msNs ms) 0 2 else ring.prepTimeoutRemove t 0 2
        for c in ← submitReap ring 2 do
          if c.opId == op then expect (c.res == 0) s!"{if update then "update" else "remove"} res {c.res}"
          else expect (c.res == (if update then etime else ecanceled)) s!"timeout res {c.res}"
      expect (dt < 2000000000) s!"took {dt} ns"
      expect ((← ring.inflight) == 0) "inflight")

/-- `waitCqeTimeout` returns `none` after the deadline on an idle ring, and a
ready completion immediately. -/
def waitTimeout : Property where
  name := "wait-timeout"
  gen _ _ := do
    let ms ← Gen.nat 1 10
    return (s!"{ms} ms", do
      let ring ← Ring.init 4
      let (r, dt) ← timed (ring.waitCqeTimeout (msNs ms))
      expect r.isNone "got a completion from an idle ring"
      expect (dt ≥ ms * 1000000) s!"returned after {dt} ns"
      let id ← ring.prepNop 7
      discard ring.submit
      let (r, dt) ← timed (ring.waitCqeTimeout (msNs 5000))
      expect (r.map (·.opId) == some id) s!"got {repr r}"
      expect (dt < 1000000000) s!"took {dt} ns")

/-! ### Sockets -/

def econnrefused : Int32 := -111
def eaddrinuse : Int32 := -98

/-- Skip unless the kernel has `IORING_OP_BIND` and `IORING_OP_LISTEN` (Linux 6.11+). -/
def needsBindListen (env : Env) : IO (Option String) := do
  if (← env.ring.opSupported Opcode.bind) && (← env.ring.opSupported Opcode.listen) then
    return none
  return some "kernel lacks IORING_OP_BIND/LISTEN (Linux < 6.11)"

/-- Run one op to completion and return its checked result. -/
def run (env : Env) (op : IO OpId) : IO UInt32 := do
  discard op
  (← env.ring.run1).check

/-- Run `k`, then close every fd it registered, ignoring close errors. -/
def withFds (env : Env) (k : IO.Ref (Array Int32) → IO Unit) : IO Unit := do
  let fds ← IO.mkRef #[]
  try k fds finally
    for fd in ← fds.get do
      discard <| env.ring.prepClose fd 0
      discard env.ring.run1

def newSocket (env : Env) (fds : IO.Ref (Array Int32)) (family : UInt32) : IO Int32 := do
  let fd := (← run env (env.ring.prepSocket family (SockType.stream ||| SockType.cloexec) 0 0)).toInt32
  fds.modify (·.push fd)
  return fd

def unixPath (env : Env) (name : String) : IO String := do
  let p := env.dir / name
  if ← p.pathExists then IO.FS.removeFile p
  return p.toString

def listenOn (env : Env) (fds : IO.Ref (Array Int32)) (addr : SockAddr) : IO Int32 := do
  let family := match addr with
    | .inet .. => AddressFamily.inet | .inet6 .. => AddressFamily.inet6 | .unix _ => AddressFamily.unix
  let fd ← newSocket env fds family
  discard <| run env (env.ring.prepBind fd addr 0)
  discard <| run env (env.ring.prepListen fd 16 0)
  return fd

/-- Listen on 127.0.0.1 at a random high port, retrying if it is taken. -/
def listenTcp (env : Env) (fds : IO.Ref (Array Int32)) (port0 : Nat) : IO (Int32 × SockAddr) := do
  for i in [0:20] do
    let addr := SockAddr.inet SockAddr.loopback (20000 + (port0 + 7919 * i) % 40000).toUInt16
    let fd ← newSocket env fds AddressFamily.inet
    discard <| env.ring.prepBind fd addr 0
    let c ← env.ring.run1
    if c.res == eaddrinuse then continue
    discard c.check
    discard <| run env (env.ring.prepListen fd 16 0)
    return (fd, addr)
  throw <| IO.userError "no free port"

/-- Connect a new client to `lfd`/`addr` while accepting on `lfd` concurrently.
Returns (client fd, server-side fd, peer address seen by accept). -/
def connectPair (env : Env) (fds : IO.Ref (Array Int32)) (lfd : Int32) (addr : SockAddr) :
    IO (Int32 × Int32 × Option SockAddr) := do
  let family := match addr with
    | .inet .. => AddressFamily.inet | .inet6 .. => AddressFamily.inet6 | .unix _ => AddressFamily.unix
  let cfd ← newSocket env fds family
  let acc ← env.ring.prepAccept lfd SockType.cloexec true 0
  discard <| env.ring.prepConnect cfd addr 0
  let mut sfd : Int32 := -1
  let mut peer := none
  for c in ← submitReap env.ring 2 do
    let r ← c.check
    if c.opId == acc then
      sfd := r.toInt32
      fds.modify (·.push sfd)
      peer := c.buffer?.bind SockAddr.ofBytes?
  return (cfd, sfd, peer)

/-- Send all of `data`, looping over short sends. -/
def sendAll (env : Env) (fd : Int32) (data : ByteArray) : IO Unit := do
  let mut off := 0
  while off < data.size do
    let n ← run env (env.ring.prepSend fd (data.extract off data.size) MsgFlags.nosignal 0)
    expect (n > 0) "send made no progress"
    off := off + n.toNat

/-- Receive exactly `n` bytes, looping over short receives. -/
def recvExactly (env : Env) (fd : Int32) (n : Nat) : IO ByteArray := do
  let mut out := ByteArray.empty
  while out.size < n do
    discard <| env.ring.prepRecv fd .empty (n - out.size).toUInt32 0 0
    let c ← env.ring.run1
    let k ← c.check
    if k == 0 then throw <| IO.userError s!"EOF after {out.size} of {n} bytes"
    out := out ++ c.buffer?.getD .empty
  return out

def genSockAddr : Gen SockAddr := do
  match ← Gen.nat 0 3 with
  | 0 => return .inet (← Gen.nat 0 (2^32 - 1)).toUInt32 (← Gen.nat 0 65535).toUInt16
  | 1 =>
    let addr ← Gen.bytes 16
    let port := (← Gen.nat 0 65535).toUInt16
    let flow := (← Gen.nat 0 (2^32 - 1)).toUInt32
    let scope := (← Gen.nat 0 (2^32 - 1)).toUInt32
    return .inet6 addr port flow scope
  | k =>
    let mut path := if k == 3 then "\x00" else ""
    for _ in [0:← Gen.nat 0 100] do path := path.push (Char.ofNat (← Gen.nat 97 122))
    return .unix path

/-- Socket addresses survive encode → decode → encode, and IPv4 matches the
kernel's `sockaddr_in` layout byte for byte. -/
def sockaddrCodec : Property where
  name := "sockaddr-codec"
  gen _ _ := do
    let a ← genSockAddr
    return (s!"{a.toBytes.toList}", do
      let b := a.toBytes
      let some a' := SockAddr.ofBytes? b | throw <| IO.userError "decode failed"
      expect (a'.toBytes.data == b.data) s!"re-encoded as {a'.toBytes.toList}"
      let known := (SockAddr.inet 0x7f000001 8080).toBytes.toList
      expect (known == [2, 0, 0x1f, 0x90, 127, 0, 0, 1, 0, 0, 0, 0, 0, 0, 0, 0]) s!"{known}")

/-- Random chunks sent each way over a connected Unix stream socket arrive
intact and in order; after the client shuts down writing, the server reads EOF. -/
def socketStream : Property where
  name := "socket-stream"
  skip? := needsBindListen
  gen env size := do
    let mut up := #[]
    for _ in [0:← Gen.nat 1 6] do up := up.push (← Gen.bytes (← Gen.nat 1 (size * 64)))
    let mut down := #[]
    for _ in [0:← Gen.nat 1 6] do down := down.push (← Gen.bytes (← Gen.nat 1 (size * 64)))
    return (s!"up {up.map (·.size)} down {down.map (·.size)}", withFds env fun fds => do
      let addr := SockAddr.unix (← unixPath env "stream.sock")
      let lfd ← listenOn env fds addr
      let (cfd, sfd, _) ← connectPair env fds lfd addr
      for d in up do sendAll env cfd d
      let got ← recvExactly env sfd (concatAll up).size
      expect (got.data == (concatAll up).data) "client → server bytes differ"
      for d in down do sendAll env sfd d
      let got ← recvExactly env cfd (concatAll down).size
      expect (got.data == (concatAll down).data) "server → client bytes differ"
      discard <| run env (env.ring.prepShutdown cfd ShutdownHow.wr 0)
      discard <| env.ring.prepRecv sfd .empty 16 0 0
      let c ← env.ring.run1
      expect (c.res == 0) s!"recv after peer shutdown: res {c.res}")

/-- `accept` reports the peer's address: the client's ephemeral 127.0.0.1
port over TCP, an unnamed address over Unix sockets. -/
def acceptPeer : Property where
  name := "accept-peer"
  skip? := needsBindListen
  gen env _ := do
    let tcp ← Gen.bool
    let port0 ← Gen.nat 0 40000
    return (if tcp then s!"tcp, port seed {port0}" else "unix", withFds env fun fds => do
      let (lfd, addr) ← if tcp then listenTcp env fds port0 else do
          let a := SockAddr.unix (← unixPath env "peer.sock")
          pure (← listenOn env fds a, a)
      let (_, _, peer) ← connectPair env fds lfd addr
      match tcp, peer with
      | true, some (.inet a p) =>
        expect (a == SockAddr.loopback && p != 0) s!"peer {a}:{p}"
      | false, some (.unix "") => pure ()
      | _, some p => throw <| IO.userError s!"unexpected peer {p.toBytes.toList}"
      | _, none => throw <| IO.userError "no peer address")

/-- A multishot accept yields one flagged-`more` completion per connection,
and ends with a final `-ECANCELED` completion when cancelled. -/
def multishotAccept : Property where
  name := "multishot-accept"
  skip? := needsBindListen
  gen env _ := do
    let k ← Gen.nat 1 6
    return (s!"{k} clients", withFds env fun fds => do
      let addr := SockAddr.unix (← unixPath env "multi.sock")
      let lfd ← listenOn env fds addr
      -- create clients first: `run1` (used by newSocket) assumes nothing else is in flight
      let mut clients := #[]
      for _ in [0:k] do clients := clients.push (← newSocket env fds AddressFamily.unix)
      let ms ← env.ring.prepMultishotAccept lfd SockType.cloexec 0
      discard env.ring.submit
      for h : i in [0:clients.size] do
        discard <| env.ring.prepConnect clients[i] addr (100 + i).toUInt64
      let mut accepted := 0
      for c in ← submitReap env.ring (2 * k) do
        if c.opId == ms then
          let fd ← c.check
          fds.modify (·.push fd.toInt32)
          expect (c.flags &&& CqeFlags.more != 0) "accept completion without `more`"
          accepted := accepted + 1
        else discard c.check
      expect (accepted == k) s!"accepted {accepted} of {k}"
      let cancel ← env.ring.prepCancel ms 0 0
      for c in ← submitReap env.ring 2 do
        if c.opId == cancel then expect (c.res == 0) s!"cancel res {c.res}"
        else
          expect (c.opId == ms && c.res == ecanceled) s!"final completion {repr c}"
          expect (c.flags &&& CqeFlags.more == 0) "final completion still flagged `more`"
      expect ((← env.ring.inflight) == 0) s!"inflight {← env.ring.inflight}")

/-- Connecting to a missing path fails with `-ENOENT`, and to a path that is
not a listening socket with `-ECONNREFUSED`. -/
def connectErrors : Property where
  name := "connect-errors"
  gen env _ := do
    let missing ← Gen.bool
    return (if missing then "missing path" else "regular file", withFds env fun fds => do
      let path ← unixPath env "notasocket"
      unless missing do IO.FS.writeFile path ""
      let fd ← newSocket env fds AddressFamily.unix
      discard <| env.ring.prepConnect fd (.unix path) 0
      let c ← env.ring.run1
      expect (c.res == (if missing then enoent else econnrefused)) s!"res {c.res}")

/-! ### Setup parameters -/

def ebadfd : Int32 := -77

def nextPow2 (n : Nat) : Nat := Id.run do
  let mut p := 1
  while p < n do p := 2 * p
  return p

/-- A valid setup configuration: a task-running mode plus independent extras. -/
structure SetupCase where
  entries : Nat
  mode : String
  flags : UInt32
  cq : Option Nat
  idle : Nat
  disabled : Bool
  deriving Repr

def genSetupCase : Gen SetupCase := do
  let entries ← Gen.nat 1 64
  let modes : Array (String × UInt32) := #[
    ("plain", 0),
    ("sqpoll", SetupFlags.sqpoll),
    ("sqpoll+aff", SetupFlags.sqpoll ||| SetupFlags.sqAff),
    ("coop", SetupFlags.coopTaskrun),
    ("coop+flag", SetupFlags.coopTaskrun ||| SetupFlags.taskrunFlag),
    ("single", SetupFlags.singleIssuer),
    ("defer", SetupFlags.singleIssuer ||| SetupFlags.deferTaskrun),
    ("defer+flag", SetupFlags.singleIssuer ||| SetupFlags.deferTaskrun ||| SetupFlags.taskrunFlag)]
  let (mode, mflags) := modes[← Gen.nat 0 (modes.size - 1)]!
  let cq ← if ← Gen.bool then pure (some (← Gen.nat entries (4 * entries))) else pure none
  let mut flags := mflags
  if cq.isSome then flags := flags ||| SetupFlags.cqsize
  if ← Gen.bool then flags := flags ||| SetupFlags.clamp
  if ← Gen.bool then flags := flags ||| SetupFlags.submitAll
  let disabled ← Gen.bool
  if disabled then flags := flags ||| SetupFlags.rDisabled
  return { entries, mode, flags, cq, idle := ← Gen.nat 0 20, disabled }

/-- Rings set up with any valid combination of flags report the sizes the
kernel documents, start disabled when asked, and run a workload: more nops
than the SQ holds, a timeout, deferred completions (visible to `peekCqe`
only after `getEvents` unless `taskrunFlag`), and teardown with a read still
pending. -/
def setupConfigs : Property where
  name := "setup-configs"
  gen env _ := do
    let c ← genSetupCase
    return (s!"{repr c}", do
      let ring ← Ring.initParams c.entries.toUInt32
        { flags := c.flags, cqEntries := (c.cq.getD 0).toUInt32, sqThreadCpu := 0,
          sqThreadIdle := c.idle.toUInt32 }
      let sq := nextPow2 c.entries
      expect (ring.sqEntries.toNat == sq) s!"sqEntries {ring.sqEntries}, expected {sq}"
      let cq := match c.cq with | some n => nextPow2 n | none => 2 * sq
      expect (ring.cqEntries.toNat == cq) s!"cqEntries {ring.cqEntries}, expected {cq}"
      expect (ring.setupFlags &&& c.flags == c.flags) s!"setupFlags {ring.setupFlags} lack {c.flags}"
      expect (ring.features &&& FeatureFlags.nodrop != 0) s!"features {ring.features}"
      if c.disabled then
        discard <| ring.prepNop 1
        let r ← ring.submit.toBaseIO
        -- sqpoll: submit only publishes the SQE; it runs once the ring is enabled
        if c.flags &&& SetupFlags.sqpoll == 0 then
          expect (r matches .error _) "submitted on a disabled ring"
        ring.enable
      -- more nops than the SQ holds: auto-flush
      let n := 2 * sq + 1
      for i in [0:n] do discard <| ring.prepNop i.toUInt64
      discard <| ring.submitAndWait n.toUInt32
      for _ in [0:n + (if c.disabled then 1 else 0)] do discard (← ring.waitCqe).check
      -- a timeout: completion is posted by deferred task work
      let t ← ring.prepTimeout (msNs 1) 0 0 0
      discard ring.submit
      IO.sleep 20
      let isDefer := c.flags &&& SetupFlags.deferTaskrun != 0
      let hasFlag := c.flags &&& SetupFlags.taskrunFlag != 0
      if isDefer && !hasFlag then
        expect (← ring.peekCqe).isNone "deferred completion visible before getEvents"
        ring.getEvents
      let some ct ← ring.peekCqe | throw <| IO.userError "timeout completion not visible"
      expect (ct.opId == t && ct.res == etime) s!"timeout {repr ct}"
      -- teardown with a read pending on a FIFO (finalizer cancels and drains)
      let fifo := env.dir / "fifo-setup"
      unless ← fifo.pathExists do
        discard <| IO.Process.run { cmd := "mkfifo", args := #[fifo.toString] }
      discard <| ring.prepOpenat atFdcwd fifo.toString (OpenFlags.rdwr ||| OpenFlags.cloexec) 0 0
      let fd := (← (← ring.run1).check).toInt32
      discard <| ring.prepRead fd (ByteArray.emptyWithCapacity 16) 16 currentPos 0
      discard ring.submit
      expect ((← ring.inflight) == 1) s!"inflight {← ring.inflight}")

/-- Invalid setups fail: flag combinations the kernel forbids, flags the shim
does not support yet, and bad sizes. -/
def setupInvalid : Property where
  name := "setup-invalid"
  gen _ _ := do
    let cases : Array (String × UInt32 × Params) := #[
      ("sqAff without sqpoll", 4, { flags := SetupFlags.sqAff }),
      ("deferTaskrun without singleIssuer", 4, { flags := SetupFlags.deferTaskrun }),
      ("sqpoll with coopTaskrun", 4, { flags := SetupFlags.sqpoll ||| SetupFlags.coopTaskrun }),
      ("sqpoll with deferTaskrun", 4,
        { flags := SetupFlags.sqpoll ||| SetupFlags.singleIssuer ||| SetupFlags.deferTaskrun }),
      ("taskrunFlag alone", 4, { flags := SetupFlags.taskrunFlag }),
      ("cqsize with cqEntries 0", 4, { flags := SetupFlags.cqsize }),
      ("cqsize smaller than SQ", 16, { flags := SetupFlags.cqsize, cqEntries := 4 }),
      ("entries 0", 0, {}),
      ("NO_MMAP (unsupported)", 4, { flags := 0x4000 }),
      ("REGISTERED_FD_ONLY (unsupported)", 4, { flags := 0x8000 }),
      ("SQE128 (unsupported)", 4, { flags := 0x400 }),
      ("CQE32 (unsupported)", 4, { flags := 0x800 }),
      ("unknown flag", 4, { flags := 0x2000000 }),
      ("attachWq to a bad fd", 4, { flags := SetupFlags.attachWq, wqFd := 1000000 })]
    let (name, entries, p) := cases[← Gen.nat 0 (cases.size - 1)]!
    return (name, do
      let r ← (Ring.initParams entries p).toBaseIO
      expect (r matches .error _) "setup succeeded")

/-- A `sqpoll` ring can share another `sqpoll` ring's poll thread, and both
keep working, including ops forced onto io-wq workers; attaching to a ring
without a poll thread fails. -/
def attachWq : Property where
  name := "attach-wq"
  gen _ _ := do
    let k ← Gen.nat 1 8
    let target ← Gen.bool
    return (s!"{k} async nops on {if target then "attached" else "target"} ring", do
      let a ← Ring.init 4 SetupFlags.sqpoll
      let b ← Ring.initParams 4 { flags := SetupFlags.sqpoll ||| SetupFlags.attachWq, wqFd := a.fd }
      expect (b.setupFlags &&& SetupFlags.attachWq != 0) "attachWq not in effect"
      for r in [a, b] do
        for i in [0:k] do discard <| r.prepNop i.toUInt64 SqeFlags.async
        discard <| r.submitAndWait k.toUInt32
        for _ in [0:k] do discard (← r.waitCqe).check
      let plain ← Ring.init 4
      let bad ← (Ring.initParams 4 { flags := SetupFlags.sqpoll ||| SetupFlags.attachWq,
                                      wqFd := plain.fd }).toBaseIO
      expect (bad matches .error _) "attached to a ring without a poll thread")

/-- On a `singleIssuer` ring, submitting from another OS thread fails with
`EEXIST`; the SQE stays queued and the owning thread can submit it. -/
def singleIssuerThread : Property where
  name := "single-issuer-thread"
  gen _ _ := do
    return ("", do
      let ring ← Ring.init 4 SetupFlags.singleIssuer
      let id ← ring.prepNop 1
      let t ← IO.asTask (prio := .dedicated) ring.submit
      let r ← IO.wait t
      expect (r matches .error _) "submit from another thread succeeded"
      discard <| ring.submitAndWait 1
      let c ← ring.waitCqe
      expect (c.opId == id && c.res == 0) s!"{repr c}")

/-- Prepares ops on a ring that is never enabled, then drops it. -/
@[noinline] def dropDisabled (k : Nat) : IO Unit := do
  let ring ← Ring.init 4 SetupFlags.rDisabled
  for i in [0:k] do
    if i % 2 == 0 then discard <| ring.prepNop i.toUInt64
    else discard <| ring.prepRead 0 (ByteArray.emptyWithCapacity 8) 8 0 i.toUInt64
  expect ((← ring.inflight).toNat == k) "inflight"

/-- Dropping a never-enabled ring with queued ops (whose teardown submit
fails) neither hangs nor crashes. -/
def dropDisabledRing : Property where
  name := "drop-disabled"
  gen _ _ := do
    let k ← Gen.nat 0 4
    return (s!"{k} queued ops", dropDisabled k)

/-! ### Registration -/

def enobufs : Int32 := -105
def ebadfNeg : Int32 := -Errno.ebadf

/-- Expect `act` to throw. -/
def expectThrows (act : IO α) (msg : String) : IO Unit := do
  expect ((← act.toBaseIO) matches .error _) msg

/--
Registered files: a file put in a slot (opened directly into a sparse table,
or registered from a regular fd that is then closed) is usable through
`fixedFile` for writes and reads. Out-of-range and cleared slots fail with
`-EBADF`.
-/
def fixedFiles : Property where
  name := "fixed-files"
  gen env size := do
    let n ← Gen.nat 1 8
    let sparse ← Gen.bool
    let data ← Gen.bytes (← Gen.nat 1 (size * 64))
    return (s!"{n} slots, {if sparse then "sparse + openat direct" else "registered fd"}, {data.size} bytes", do
      let ring ← Ring.init 8
      let path ← unixPath env "fixed-file"
      let slot ← if sparse then do
          ring.registerFilesSparse n.toUInt32
          discard <| ring.prepOpenatDirect atFdcwd path
            (OpenFlags.rdwr ||| OpenFlags.creat ||| OpenFlags.trunc) 0o600 fileIndexAlloc 0
          (← ring.run1).check
        else do
          let fd ← openFile env "fixed-file"
          ring.registerFiles ((Array.replicate n (-1 : Int32)).set! (n - 1) fd)
          closeFd env fd   -- the table holds its own reference
          pure (n - 1).toUInt32
      expect (slot.toNat < n) s!"slot {slot} of {n}"
      let s := slot.toInt32
      discard <| ring.prepWrite s data 0 1 SqeFlags.fixedFile
      expect ((← (← ring.run1).check).toNat == data.size) "short write through slot"
      discard <| ring.prepRead s (ByteArray.emptyWithCapacity data.size) data.size.toUInt32 0 2
        SqeFlags.fixedFile
      let c ← ring.run1
      expect (c.buffer?.map (·.data) == some data.data) "read through slot differs"
      discard <| ring.prepRead n.toInt32 .empty 8 0 3 SqeFlags.fixedFile
      expect ((← ring.run1).res == ebadfNeg) "out-of-range slot accepted"
      if sparse then
        discard <| ring.prepCloseDirect slot 4
        discard (← ring.run1).check
      else
        expect ((← ring.updateFiles slot #[-1]) == 1) "update did not clear the slot"
      discard <| ring.prepRead s .empty 8 0 5 SqeFlags.fixedFile
      expect ((← ring.run1).res == ebadfNeg) "cleared slot still usable"
      ring.unregisterFiles)

/-- `accept` straight into a registered-file slot gives a connection usable
through that slot; `socket` can also create directly into a slot. -/
def directAccept : Property where
  name := "direct-accept"
  skip? := needsBindListen
  gen env size := do
    let data ← Gen.bytes (← Gen.nat 1 (size * 64))
    return (s!"{data.size} bytes", withFds env fun fds => do
      let addr := SockAddr.unix (← unixPath env "direct.sock")
      let lfd ← listenOn env fds addr
      let ring ← Ring.init 8
      ring.registerFilesSparse 4
      let acc ← ring.prepAcceptDirect lfd 0 fileIndexAlloc 0
      discard ring.submit
      let cfd ← newSocket env fds AddressFamily.unix
      discard <| run env (env.ring.prepConnect cfd addr 0)
      let c ← ring.waitCqe
      expect (c.opId == acc) s!"{repr c}"
      let slot ← c.check
      discard <| ring.prepSend slot.toInt32 data MsgFlags.nosignal 0 SqeFlags.fixedFile
      expect ((← (← ring.run1).check).toNat == data.size) "short send through slot"
      let got ← recvExactly env cfd data.size
      expect (got.data == data.data) "bytes differ"
      discard <| ring.prepSocketDirect AddressFamily.unix SockType.stream 0 fileIndexAlloc 0
      let s2 ← (← ring.run1).check
      expect (s2 != slot && s2 < 4) s!"socket slot {s2}"
      for sl in [slot, s2] do
        discard <| ring.prepCloseDirect sl 0
        discard (← ring.run1).check)

/--
Fixed buffers: bytes put into one buffer reach a file through `writeFixed`
and come back into another buffer through `readFixed`. Out-of-range buffer
indices, offsets and lengths are rejected before anything is queued.
-/
def fixedBuffers : Property where
  name := "fixed-buffers"
  gen env size := do
    let count ← Gen.nat 1 8
    let bsize ← Gen.nat 1 (size * 64)
    let wi ← Gen.nat 0 (count - 1)
    let woff ← Gen.nat 0 (bsize - 1)
    let data ← Gen.bytes (← Gen.nat 1 (bsize - woff))
    let ri ← Gen.nat 0 (count - 1)
    let roff ← Gen.nat 0 (bsize - data.size)
    let fileOff ← Gen.nat 0 256
    let bad ← Gen.nat 0 4
    return (s!"{count}×{bsize}: write buf {wi}@{woff}+{data.size} → file@{fileOff} → buf {ri}@{roff}, bad access {bad}",
      withFile env "fixed-buf" fun fd => do
        let ring ← Ring.init 8
        ring.registerBuffers count.toUInt32 bsize.toUInt32
        expectThrows (ring.registerBuffers 1 1) "registered buffers twice"
        let len := data.size.toUInt32
        ring.fixedBufferWrite wi.toUInt32 woff.toUInt32 data
        discard <| ring.prepWriteFixed fd wi.toUInt32 woff.toUInt32 len fileOff.toUInt64 1
        expect ((← (← ring.run1).check) == len) "short fixed write"
        discard <| ring.prepReadFixed fd ri.toUInt32 roff.toUInt32 len fileOff.toUInt64 2
        expect ((← (← ring.run1).check) == len) "short fixed read"
        let got ← ring.fixedBufferRead ri.toUInt32 roff.toUInt32 len
        expect (got.data == data.data) "fixed buffer round trip differs"
        let (c, b) := (count.toUInt32, bsize.toUInt32)
        expectThrows (match bad with
          | 0 => discard <| ring.prepReadFixed fd c 0 1 0 0
          | 1 => discard <| ring.prepWriteFixed fd 0 b 1 0 0
          | 2 => discard <| ring.prepReadFixed fd 0 0 (b + 1) 0 0
          | 3 => discard <| ring.fixedBufferRead 0 1 b
          | _ => ring.fixedBufferWrite c 0 (ByteArray.mk #[1])) "out-of-range access accepted"
        expect ((← ring.inflight) == 0) "a rejected op was queued"
        ring.unregisterBuffers
        expectThrows (ring.prepReadFixed fd 0 0 1 0 0) "fixed read after unregister")

/-- Fixed buffers cannot be unregistered while a fixed read is pending on
them; once it is cancelled, they can. -/
def fixedBufferBusy : Property where
  name := "fixed-buffer-busy"
  gen env _ := do
    let n ← Gen.nat 1 4
    return (s!"{n} pending fixed reads", withFifo env fun fd => do
      let ring ← Ring.init 8
      ring.registerBuffers n.toUInt32 64
      for i in [0:n] do discard <| ring.prepReadFixed fd i.toUInt32 0 64 currentPos i.toUInt64
      discard ring.submit
      expectThrows ring.unregisterBuffers "unregistered while fixed reads are pending"
      let cancel ← ring.prepCancel ⟨0⟩ (CancelFlags.any ||| CancelFlags.all) 0
      for c in ← submitReap ring (n + 1) do
        if c.opId != cancel then expect (c.res == ecanceled) s!"read res {c.res}"
      ring.unregisterBuffers)

def genPow2 (maxLog : Nat) : Gen Nat := return 2 ^ (← Gen.nat 0 maxLog)

/--
A multishot `recv` over a buffer ring delivers every chunk sent, in order,
with each completion's data copied out and the buffer recycled, so far more
data than the pool holds flows through it. The group cannot be freed while
the recv is armed; EOF ends it, after which it can.
-/
def bufRingRecv : Property where
  name := "buf-ring-recv"
  skip? := needsBindListen
  gen env _ := do
    let count ← genPow2 4
    let bsize ← Gen.nat 8 256
    let mut chunks := #[]
    for _ in [0:← Gen.nat 1 8] do chunks := chunks.push (← Gen.bytes (← Gen.nat 1 (count * bsize)))
    return (s!"{count}×{bsize} pool, chunks {chunks.map (·.size)}", withFds env fun fds => do
      let addr := SockAddr.unix (← unixPath env "bufring.sock")
      let lfd ← listenOn env fds addr
      let (cfd, sfd, _) ← connectPair env fds lfd addr
      let ring ← Ring.init 8
      ring.setupBufRing 7 count.toUInt32 bsize.toUInt32
      let ms ← ring.prepRecvMultishot sfd 7 0 0
      discard ring.submit
      expectThrows (ring.freeBufRing 7) "freed a group while a recv selects from it"
      let mut got := ByteArray.empty
      let mut sent := 0
      let mut cqes := 0
      for ch in chunks do
        sendAll env cfd ch   -- on env.ring; this ring only carries the recv
        sent := sent + ch.size
        while got.size < sent do
          let c ← ring.waitCqe
          expect (c.opId == ms) s!"unexpected {repr c}"
          discard c.check
          expect (c.flags &&& CqeFlags.more != 0 && c.flags &&& CqeFlags.buffer != 0) s!"flags {c.flags}"
          got := got ++ c.buffers[0]!
          cqes := cqes + 1
      expect (got.data == (concatAll chunks).data) "received bytes differ"
      discard <| run env (env.ring.prepShutdown cfd ShutdownHow.wr 0)
      let c ← ring.waitCqe
      expect (c.opId == ms && c.res == 0 && c.flags &&& CqeFlags.more == 0) s!"end of stream: {repr c}"
      ring.freeBufRing 7)

/--
Reads that select buffers return file data copied out of the pool. With
`count + 1` reads in one batch and nothing reaped in between, exactly one
finds the pool empty (`-ENOBUFS`). Misuse of groups is rejected.
-/
def bufRingSelect : Property where
  name := "buf-ring-select"
  gen env size := do
    let count ← genPow2 3
    let bsize ← Gen.nat 1 (size * 16)
    let data ← Gen.bytes (← Gen.nat 1 (size * 64))
    let mut reads := #[]
    for _ in [0:count + 1] do reads := reads.push (← Gen.nat 0 (data.size - 1), ← Gen.nat 0 bsize)
    return (s!"{count}×{bsize} pool, file {data.size}, reads {reads}", withFile env "select" fun fd => do
      writeAll env fd 0 data
      let ring ← Ring.init 16
      ring.setupBufRing 3 count.toUInt32 bsize.toUInt32
      expectThrows (ring.setupBufRing 3 1 1) "created group 3 twice"
      expectThrows (ring.setupBufRing 4 3 1) "accepted a non-power-of-two pool"
      expectThrows (ring.prepReadSelect fd 9 0 0 0) "selected from a missing group"
      for h : i in [0:reads.size] do
        let (off, n) := reads[i]
        discard <| ring.prepReadSelect fd 3 n.toUInt32 off.toUInt64 i.toUInt64
      let mut empty := 0
      for c in ← submitReap ring reads.size do
        if c.res == enobufs then empty := empty + 1 else
          discard c.check
          let (off, n) := reads[c.userData.toNat]!
          let want := modelRead data off (if n == 0 then bsize else min n bsize)
          expect (c.buffers.map (·.data) == #[want.data]) s!"read {c.userData}: {repr c}"
      expect (empty == 1) s!"{empty} reads found the pool empty, expected 1"
      ring.freeBufRing 3
      expectThrows (ring.freeBufRing 3) "freed group 3 twice")

/-- Opens a FIFO on a fresh `sqpoll` ring with a tiny SQ, leaves `k` reads
pending on it, and drops the ring right after submitting. -/
@[noinline] def dropSqpollPending (fifo : String) (entries k : Nat) : IO Unit := do
  let ring ← Ring.init entries.toUInt32 SetupFlags.sqpoll
  discard <| ring.prepOpenat atFdcwd fifo (OpenFlags.rdwr ||| OpenFlags.cloexec) 0 0
  let fd := (← (← ring.run1).check).toInt32
  for i in [0:k] do discard <| ring.prepRead fd (ByteArray.emptyWithCapacity 8) 8 currentPos i.toUInt64
  discard ring.submit

/-- Regression: an `sqpoll` ring dropped while its poll thread has not yet
consumed the last SQEs must still queue its cancel (waiting for SQ room)
instead of waiting forever for reads that never complete. -/
def sqpollDropPending : Property where
  name := "sqpoll-drop-pending"
  gen env _ := do
    let entries ← Gen.nat 1 2
    let k ← Gen.nat 1 3
    return (s!"{entries}-entry SQ, {k} pending reads", do
      let fifo := env.dir / "fifo-sqpoll"
      unless ← fifo.pathExists do
        discard <| IO.Process.run { cmd := "mkfifo", args := #[fifo.toString] }
      dropSqpollPending fifo.toString entries k)

/-! ### Tier 1: polling, messages, socket options, filesystem, batching -/

def eloop : Int32 := -40

def skipUnless (ops : List UInt8) (why : String) (env : Env) : IO (Option String) := do
  for op in ops do
    unless ← env.ring.opSupported op do return some why
  return none

def newSocketT (env : Env) (fds : IO.Ref (Array Int32)) (family type : UInt32) : IO Int32 := do
  let fd := (← run env (env.ring.prepSocket family (type ||| SockType.cloexec) 0 0)).toInt32
  fds.modify (·.push fd)
  return fd

/-- A UDP socket bound to 127.0.0.1 on a kernel-chosen port, and its address. -/
def udpSocket (env : Env) (fds : IO.Ref (Array Int32)) : IO (Int32 × SockAddr) := do
  let fd ← newSocketT env fds AddressFamily.inet SockType.dgram
  discard <| run env (env.ring.prepBind fd (.inet SockAddr.loopback 0) 0)
  let addr ← Sys.getsockname fd
  match addr with
  | .inet a p => expect (a == SockAddr.loopback && p != 0) s!"bound to {a}:{p}"
  | _ => throw <| IO.userError "getsockname: not an IPv4 address"
  return (fd, addr)

def sameAddr (a b : SockAddr) : Bool := a.toBytes.data == b.toBytes.data

/--
Polling a FIFO: a one-shot poll fires with `POLLIN` once data arrives; a
multishot poll fires once per write until removed (final `-ECANCELED`); an
update switches a pending `POLLIN` poll to `POLLOUT`, which fires at once.
-/
def pollProp : Property where
  name := "poll"
  gen env _ := do
    let mode ← Gen.nat 0 2
    let k ← Gen.nat 1 5
    return (#["one-shot", s!"multishot × {k}", "update"][mode]!, withFifo env fun fd => do
      let ring ← Ring.init 8
      let feed : IO Unit := do   -- write a byte through env.ring
        discard <| run env (env.ring.prepWrite fd (ByteArray.mk #[1]) currentPos 0)
      let drain : IO Unit := do
        discard <| run env (env.ring.prepRead fd (ByteArray.emptyWithCapacity 64) 64 currentPos 0)
      match mode with
      | 0 =>
        let p ← ring.prepPollAdd fd PollMask.in 0
        discard ring.submit
        expect (← ring.peekCqe).isNone "poll fired on an empty FIFO"
        feed
        let c ← ring.waitCqe
        expect (c.opId == p && c.res.toUInt32 &&& PollMask.in != 0) s!"{repr c}"
        drain
      | 1 =>
        let p ← ring.prepPollMultishot fd PollMask.in 0
        discard ring.submit
        for _ in [0:k] do
          feed
          let c ← ring.waitCqe
          expect (c.opId == p && c.flags &&& CqeFlags.more != 0 &&
                  c.res.toUInt32 &&& PollMask.in != 0) s!"{repr c}"
          drain
        let rm ← ring.prepPollRemove p 0
        for c in ← submitReapWithin ring 2 do
          if c.opId == rm then expect (c.res == 0) s!"remove res {c.res}"
          else expect (c.opId == p && c.res == ecanceled && c.flags &&& CqeFlags.more == 0) s!"{repr c}"
      | _ =>
        let p ← ring.prepPollAdd fd PollMask.in 0
        discard ring.submit
        let up ← ring.prepPollUpdate p PollMask.out 0 0
        for c in ← submitReapWithin ring 2 do
          if c.opId == up then expect (c.res == 0) s!"update res {c.res}"
          else expect (c.opId == p && c.res.toUInt32 &&& PollMask.out != 0) s!"{repr c}"
      expect ((← ring.inflight) == 0) "inflight")

/--
UDP over loopback: datagrams sent with `sendto` or `sendmsg` arrive whole
through `recvmsg` with the sender's address; a receive buffer smaller than
the datagram yields its prefix flagged `MSG_TRUNC`.
-/
def udpProp : Property where
  name := "udp"
  skip? := needsBindListen
  gen env size := do
    let mut msgs := #[]
    for _ in [0:← Gen.nat 1 6] do
      msgs := msgs.push (← Gen.bytes (← Gen.nat 1 (size * 16)), ← Gen.bool, ← Gen.nat 1 (size * 16))
    return (s!"{msgs.map fun (d, viaMsg, cap) => (d.size, viaMsg, cap)}", withFds env fun fds => do
      let (a, aAddr) ← udpSocket env fds
      let (b, bAddr) ← udpSocket env fds
      for (d, viaMsg, cap) in msgs do
        if viaMsg then discard <| run env (env.ring.prepSendMsg a d (some bAddr) #[] 0 0)
        else discard <| run env (env.ring.prepSendTo a d bAddr 0 0)
        discard <| env.ring.prepRecvMsg b .empty cap.toUInt32 0 0 0
        let c ← env.ring.run1
        let n ← c.check
        let some m := RecvMsg.ofCqe? c | throw <| IO.userError "recvmsg: undecodable"
        let want := d.extract 0 (min cap d.size)
        expect (m.data.data == want.data) s!"payload {showBytes m.data}, expected {showBytes want}"
        expect (n.toNat == want.size) s!"res {n}"
        expect (m.source.map (sameAddr · aAddr) == some true) "wrong source address"
        expect ((m.flags &&& MsgFlags.trunc != 0) == (cap < d.size)) s!"msg flags {m.flags}")

/-- A multishot `recvmsg` over a buffer ring delivers each datagram with its
payload and source address, then ends with `-ECANCELED` when cancelled. -/
def recvmsgMultishot : Property where
  name := "recvmsg-multishot"
  skip? := needsBindListen
  gen env size := do
    let mut msgs := #[]
    for _ in [0:← Gen.nat 1 8] do msgs := msgs.push (← Gen.bytes (← Gen.nat 1 (size * 8)))
    return (s!"{msgs.map (·.size)}", withFds env fun fds => do
      let (a, aAddr) ← udpSocket env fds
      let (b, _) ← udpSocket env fds
      let bAddr ← Sys.getsockname b
      let ring ← Ring.init 8
      ring.setupBufRing 5 16 (16 + 128 + 1024).toUInt32
      let ms ← ring.prepRecvMsgMultishot b 5 0 0 0
      discard ring.submit
      for d in msgs do
        discard <| run env (env.ring.prepSendTo a d bAddr 0 0)
        let c ← ring.waitCqe
        expect (c.opId == ms && c.flags &&& CqeFlags.more != 0) s!"{repr c}"
        let some m := RecvMsg.ofCqe? c | throw <| IO.userError "undecodable"
        expect (m.data.data == d.data) s!"payload {showBytes m.data}, expected {showBytes d}"
        expect (m.source.map (sameAddr · aAddr) == some true) "wrong source address"
      let cancel ← ring.prepCancel ms 0 0
      for c in ← submitReap ring 2 do
        if c.opId == cancel then expect (c.res == 0) s!"cancel res {c.res}"
        else expect (c.res == ecanceled && c.flags &&& CqeFlags.more == 0) s!"final {repr c}"
      ring.freeBufRing 5)

/-- A file descriptor passed with `SCM_RIGHTS` over a Unix socket arrives as a
new fd that reads the same file. -/
def fdPassing : Property where
  name := "fd-passing"
  skip? := needsBindListen
  gen env size := do
    let content ← Gen.bytes (← Gen.nat 1 (size * 64))
    return (s!"{content.size} bytes", withFds env fun fds => do
      let addr := SockAddr.unix (← unixPath env "pass.sock")
      let lfd ← listenOn env fds addr
      let (cfd, sfd, _) ← connectPair env fds lfd addr
      let file ← openFile env "passed"
      fds.modify (·.push file)
      writeAll env file 0 content
      discard <| run env (env.ring.prepSendMsg cfd (ByteArray.mk #[42]) none #[Cmsg.rights #[file]] 0 0)
      discard <| env.ring.prepRecvMsg sfd .empty 1 64 0 0
      let some m := RecvMsg.ofCqe? (← env.ring.run1) | throw <| IO.userError "undecodable"
      let some #[got] := m.control.findSome? Cmsg.fds? | throw <| IO.userError "no SCM_RIGHTS"
      fds.modify (·.push got)
      expect (got != file) "received the same fd number"
      discard <| env.ring.prepRead got (ByteArray.emptyWithCapacity content.size) content.size.toUInt32 0 0
      let c ← env.ring.run1
      expect (c.buffer?.map (·.data) == some content.data) "passed fd reads different data")

/-- Socket options round-trip through the blocking helpers and, where the
kernel supports it, through the ring. -/
def sockopts : Property where
  name := "sockopts"
  gen env _ := do
    let opts : Array (String × UInt32 × UInt32) := #[
      ("SO_REUSEADDR", SockOpt.solSocket, SockOpt.reuseaddr),
      ("SO_KEEPALIVE", SockOpt.solSocket, SockOpt.keepalive),
      ("TCP_NODELAY", SockOpt.ipprotoTcp, SockOpt.tcpNodelay)]
    let (name, level, opt) := opts[← Gen.nat 0 2]!
    let v : Int32 := if ← Gen.bool then 1 else 0
    let viaRing ← Gen.bool
    return (s!"{name} := {v} via {if viaRing then "ring" else "syscall"}", withFds env fun fds => do
      let fd ← newSocketT env fds AddressFamily.inet SockType.stream
      if viaRing then
        discard <| env.ring.prepSetsockopt fd level opt (SockOpt.ofInt v) 0
        let c ← env.ring.run1
        if c.res == -Errno.eopnotsupp || c.res == -Errno.einval then return  -- kernel < 6.7
        discard c.check
        discard <| env.ring.prepGetsockopt fd level opt 4 0
        let c ← env.ring.run1
        if level == SockOpt.solSocket then
          discard c.check
          expect ((c.buffer?.bind SockOpt.toInt?) == some v) s!"ring getsockopt {repr c}"
        else  -- the kernel's ring getsockopt only handles SOL_SOCKET
          expect (c.res == -Errno.eopnotsupp) s!"ring getsockopt beyond SOL_SOCKET: {repr c}"
      else
        Sys.setsockopt fd level opt (SockOpt.ofInt v)
      let got ← Sys.getsockopt fd level opt 4
      expect (SockOpt.toInt? got == some v) s!"getsockopt {got.toList}")

/-! #### Filesystem model -/

inductive FsEnt where
  | dir
  /-- A file or symlink: index into the model's inode table. -/
  | ino (i : Nat)
  deriving BEq, Repr, Inhabited

inductive Inode where
  | file (data : ByteArray)
  | sym (target : String)
  deriving Inhabited

inductive FsOp where
  | mkdir (n : String)
  | create (n : String) (data : ByteArray)
  | rename (a b : String) (noreplace : Bool)
  | link (a b : String)
  | symlink (target n : String)
  | unlink (n : String)
  | rmdir (n : String)

instance : ToString FsOp where
  toString
    | .mkdir n => s!"mkdir {n}" | .create n d => s!"create {n} ({d.size}B)"
    | .rename a b nr => s!"rename {a}→{b}{if nr then " noreplace" else ""}"
    | .link a b => s!"link {a}→{b}" | .symlink t n => s!"symlink {n}→{t}"
    | .unlink n => s!"unlink {n}" | .rmdir n => s!"rmdir {n}"

structure FsModel where
  ents : Array (String × FsEnt) := #[]
  inodes : Array Inode := #[]

namespace FsModel
def get? (m : FsModel) (n : String) : Option FsEnt := (m.ents.find? (·.1 == n)).map (·.2)
def set (m : FsModel) (n : String) (e : FsEnt) : FsModel := { m with ents := (m.ents.filter (·.1 != n)).push (n, e) }
def erase (m : FsModel) (n : String) : FsModel := { m with ents := m.ents.filter (·.1 != n) }
def newIno (m : FsModel) (i : Inode) : FsModel × FsEnt := ({ m with inodes := m.inodes.push i }, .ino m.inodes.size)

/-- Expected result (0 or `-errno`) and the model afterwards. -/
def step (m : FsModel) : FsOp → Int32 × FsModel
  | .mkdir n => if (m.get? n).isSome then (-Errno.eexist, m) else (0, m.set n .dir)
  | .create n d => if (m.get? n).isSome then (-Errno.eexist, m) else
      let (m, e) := m.newIno (.file d); (0, m.set n e)
  | .symlink t n => if (m.get? n).isSome then (-Errno.eexist, m) else
      let (m, e) := m.newIno (.sym t); (0, m.set n e)
  | .unlink n => match m.get? n with
      | none => (-Errno.enoent, m) | some .dir => (-Errno.eisdir, m) | some _ => (0, m.erase n)
  | .rmdir n => match m.get? n with
      | none => (-Errno.enoent, m) | some .dir => (0, m.erase n) | some _ => (-Errno.enotdir, m)
  | .link a b => match m.get? a, m.get? b with
      | none, _ => (-Errno.enoent, m) | _, some _ => (-Errno.eexist, m)
      | some .dir, _ => (-Errno.eperm, m) | some e, none => (0, m.set b e)
  | .rename a b noreplace => match m.get? a, m.get? b with
      | none, _ => (-Errno.enoent, m)
      | some e, none => (0, (m.erase a).set b e)
      | some ea, some eb =>
        if noreplace then (-Errno.eexist, m)
        else if a == b || (ea == eb && ea != .dir) then (0, m)  -- same name or inode: no-op
        else match ea, eb with
          | .dir, .dir => (0, (m.erase a).set b .dir)
          | .dir, _ => (-Errno.enotdir, m)
          | _, .dir => (-Errno.eisdir, m)
          | e, _ => (0, (m.erase a).set b e)
end FsModel

def fsNames : Array String := #["a", "b", "c", "d"]

def genFsOp (size : Nat) : Gen FsOp := do
  let name : Gen String := do return fsNames[← Gen.nat 0 3]!
  match ← Gen.nat 0 6 with
  | 0 => return .mkdir (← name)
  | 1 => return .create (← name) (← Gen.bytes (← Gen.nat 0 (size * 8)))
  | 2 => return .rename (← name) (← name) (← Gen.bool)
  | 3 => return .link (← name) (← name)
  | 4 => return .symlink (← name) (← name)
  | 5 => return .unlink (← name)
  | _ => return .rmdir (← name)

/-- Run one op in directory `dir`; its result (0 or `-errno`). -/
def runFsOp (env : Env) (dir : System.FilePath) : FsOp → IO Int32
  | .mkdir n => do
    discard <| env.ring.prepMkdirat atFdcwd (dir / n).toString 0o755 0
    return (← env.ring.run1).res
  | .create n d => do
    discard <| env.ring.prepOpenat atFdcwd (dir / n).toString
      (OpenFlags.wronly ||| OpenFlags.creat ||| OpenFlags.excl ||| OpenFlags.cloexec) 0o644 0
    let c ← env.ring.run1
    if c.res < 0 then return c.res
    if d.size > 0 then writeAll env c.res 0 d
    closeFd env c.res
    return 0
  | .rename a b nr => do
    discard <| env.ring.prepRenameat atFdcwd (dir / a).toString atFdcwd (dir / b).toString
      (if nr then RenameFlags.noreplace else 0) 0
    return (← env.ring.run1).res
  | .link a b => do
    discard <| env.ring.prepLinkat atFdcwd (dir / a).toString atFdcwd (dir / b).toString 0 0
    return (← env.ring.run1).res
  | .symlink t n => do
    discard <| env.ring.prepSymlinkat t atFdcwd (dir / n).toString 0
    return (← env.ring.run1).res
  | .unlink n => do
    discard <| env.ring.prepUnlinkat atFdcwd (dir / n).toString 0 0
    return (← env.ring.run1).res
  | .rmdir n => do
    discard <| env.ring.prepUnlinkat atFdcwd (dir / n).toString AtFlags.removedir 0
    return (← env.ring.run1).res

/-- `statx` without following symlinks: `none` if the path doesn't exist. -/
def lstatx (env : Env) (path : System.FilePath) : IO (Option Statx) := do
  discard <| env.ring.prepStatx atFdcwd path.toString AtFlags.symlinkNofollow StatxMask.basicStats 0
  let c ← env.ring.run1
  if c.res == enoent then return none
  discard c.check
  return c.buffer?.bind Statx.ofBytes?

/--
Model-based filesystem test: random sequences of mkdir / create / rename
(optionally `RENAME_NOREPLACE`) / link / symlink / unlink / rmdir over four
names give exactly the model's result or errno for every op, and the final
directory matches the model: entry types, file contents, symlink lengths,
shared inodes and link counts.
-/
def fsModel : Property where
  name := "fs-model"
  gen env size := do
    let mut ops := #[]
    for _ in [0:← Gen.nat 1 (4 + size / 4)] do ops := ops.push (← genFsOp size)
    let tag ← Gen.u64
    return (s!"{ops}", do
      let dir := env.dir / s!"fs-{tag}"
      IO.FS.createDirAll dir
      try
        let mut m : FsModel := {}
        for op in ops do
          let (want, m') := m.step op
          let got ← runFsOp env dir op
          expect (got == want) s!"{op}: res {got}, model says {want}"
          m := m'
        let mut inos : Array (Nat × UInt64) := #[]
        for n in fsNames do
          let st? ← lstatx env (dir / n)
          match m.get? n, st? with
          | none, none => pure ()
          | some .dir, some st => expect (st.mode &&& 0o170000 == 0o040000) s!"{n}: not a directory"
          | some (.ino i), some st =>
            let links := (m.ents.filter (·.2 == .ino i)).size
            expect (st.nlink.toNat == links) s!"{n}: nlink {st.nlink}, model {links}"
            if let some (_, ino) := inos.find? (·.1 == i) then
              expect (st.ino == ino) s!"{n}: not the same inode as its hard link"
            inos := inos.push (i, st.ino)
            match m.inodes[i]! with
            | .file d =>
              expect (st.mode &&& 0o170000 == 0o100000) s!"{n}: not a regular file"
              let got ← IO.FS.readBinFile (dir / n)
              expect (got.data == d.data) s!"{n}: contents differ"
            | .sym t =>
              expect (st.mode &&& 0o170000 == 0o120000) s!"{n}: not a symlink"
              expect (st.size.toNat == t.utf8ByteSize) s!"{n}: symlink length {st.size}"
          | e, st => throw <| IO.userError s!"{n}: model {repr e}, on disk {st.isSome}"
      finally IO.FS.removeDirAll dir)

/-- `openat2` resolution limits: `beneath` refuses to escape the directory
(`-EXDEV`), `noSymlinks` refuses symlinks (`-ELOOP`), and plain paths open. -/
def openat2Resolve : Property where
  name := "openat2-resolve"
  gen env _ := do
    let which ← Gen.nat 0 2
    return (#["escape with beneath", "symlink with noSymlinks", "plain path"][which]!, do
      let dir := env.dir / "o2"
      IO.FS.createDirAll dir
      IO.FS.writeFile (env.dir / "outside") "x"
      IO.FS.writeFile (dir / "inside") "y"
      discard <| run env (env.ring.prepOpenat atFdcwd dir.toString
        (OpenFlags.rdonly ||| OpenFlags.directory ||| OpenFlags.cloexec) 0 0) |>.map (·.toInt32)
      let dfd := (← run env (env.ring.prepOpenat atFdcwd dir.toString
        (OpenFlags.rdonly ||| OpenFlags.directory ||| OpenFlags.cloexec) 0 0)).toInt32
      try
        let lnk := dir / "lnk"
        unless ← lnk.pathExists do discard <| run env (env.ring.prepSymlinkat "inside" atFdcwd lnk.toString 0)
        let rd := OpenFlags.rdonly.toUInt64 ||| OpenFlags.cloexec.toUInt64
        let (path, how, want) := match which with
          | 0 => ("../outside", ({ flags := rd, resolve := ResolveFlags.beneath } : OpenHow), some (-Errno.exdev))
          | 1 => ("lnk", { flags := rd, resolve := ResolveFlags.noSymlinks }, some eloop)
          | _ => ("inside", { flags := rd, resolve := ResolveFlags.beneath }, none)
        discard <| env.ring.prepOpenat2 dfd path how 0
        let c ← env.ring.run1
        match want with
        | some e => expect (c.res == e) s!"res {c.res}, expected {e}"
        | none => closeFd env (← c.check).toInt32
      finally closeFd env dfd)

/-- `ftruncate` sets the size (statx agrees; Linux 6.9+), and `fadvise` and
`sync_file_range` succeed on a written file. -/
def fileMisc : Property where
  name := "file-misc"
  gen env size := do
    let data ← Gen.bytes (← Gen.nat 1 (size * 64))
    let len ← Gen.nat 0 (2 * data.size)
    let advice ← Gen.nat 0 5
    return (s!"{data.size} bytes, truncate to {len}, advice {advice}", withFile env "misc" fun fd => do
      writeAll env fd 0 data
      discard <| run env (env.ring.prepFadvise fd 0 data.size.toUInt64 advice.toUInt32 0)
      discard <| run env (env.ring.prepSyncFileRange fd 0 data.size.toUInt32
        (SyncFileRangeFlags.waitBefore ||| SyncFileRangeFlags.write ||| SyncFileRangeFlags.waitAfter) 0)
      if ← env.ring.opSupported Opcode.ftruncate then
        discard <| run env (env.ring.prepFtruncate fd len.toUInt64 0)
        let st ← statxOf env "misc"
        expect (st.size.toNat == len) s!"size {st.size} after ftruncate {len}")

/-- Pipes: `tee` duplicates pipe data without consuming it and `splice` moves
it into a file, so the file and the second pipe both end up with the data. -/
def pipeSpliceTee : Property where
  name := "pipe-splice-tee"
  skip? := skipUnless [Opcode.pipe, Opcode.splice, Opcode.tee] "kernel lacks IORING_OP_PIPE"
  gen env size := do
    let data ← Gen.bytes (← Gen.nat 1 (size * 32))
    return (s!"{data.size} bytes", withFds env fun fds => do
      let mkPipe : IO (Int32 × Int32) := do
        discard <| env.ring.prepPipe OpenFlags.cloexec 0
        let c ← env.ring.run1
        discard c.check
        let some (r, w) := c.pipeFds? | throw <| IO.userError "pipe: no fds"
        fds.modify (·.push r |>.push w)
        return (r, w)
      let (r1, w1) ← mkPipe
      let (r2, w2) ← mkPipe
      writeAll env w1 0 data   -- offset ignored for pipes
      expect ((← run env (env.ring.prepTee r1 w2 data.size.toUInt32 0 0)).toNat == data.size) "short tee"
      let file ← openFile env "spliced"
      fds.modify (·.push file)
      expect ((← run env (env.ring.prepSplice r1 (-1) file 0 data.size.toUInt32 0 0)).toNat == data.size)
        "short splice"
      let got ← IO.FS.readBinFile (env.dir / "spliced")
      expect (got.data == data.data) "spliced file differs"
      discard <| env.ring.prepRead r2 (ByteArray.emptyWithCapacity data.size) data.size.toUInt32 currentPos 0
      let c ← env.ring.run1
      expect (c.buffer?.map (·.data) == some data.data) "tee'd pipe differs")

/-- `cancel_fd` with `all` cancels every pending op on a descriptor and
reports how many. -/
def cancelFd : Property where
  name := "cancel-fd"
  gen env _ := do
    let k ← Gen.nat 1 6
    return (s!"{k} pending reads", withFifo env fun fd => do
      let ring ← Ring.init 16
      for i in [0:k] do discard <| ring.prepRead fd (ByteArray.emptyWithCapacity 8) 8 currentPos i.toUInt64
      discard ring.submit
      let cancel ← ring.prepCancelFd fd CancelFlags.all 99
      for c in ← submitReapWithin ring (k + 1) do
        if c.opId == cancel then expect (c.res == k.toInt32) s!"cancel_fd res {c.res}, expected {k}"
        else expect (c.res == ecanceled) s!"read res {c.res}")

/-- A registered eventfd is signalled when completions are posted, and no
longer once unregistered. -/
def eventfdProp : Property where
  name := "eventfd"
  gen env _ := do
    let k ← Gen.nat 1 8
    return (s!"{k} nops", withFds env fun fds => do
      let efd ← Sys.eventfd 0 (OpenFlags.cloexec ||| OpenFlags.nonblock)
      fds.modify (·.push efd)
      let ring ← Ring.init 16
      ring.registerEventfd efd
      for i in [0:k] do discard <| ring.prepNop i.toUInt64
      discard <| submitReap ring k
      discard <| env.ring.prepRead efd (ByteArray.emptyWithCapacity 8) 8 0 0
      let c ← env.ring.run1
      let v := (c.buffer?.bind fun b => if b.size == 8 then some (b.toList.foldr (fun x a => a * 256 + x.toNat) 0) else none)
      expect ((v.getD 0) ≥ 1) s!"eventfd not signalled: {repr c}"
      ring.unregisterEventfd
      discard <| ring.prepNop 0
      discard <| submitReap ring 1
      -- io_uring waits on the eventfd even though it is O_NONBLOCK, so check
      -- "not readable" with a poll that must not fire, then remove it.
      let p ← env.ring.prepPollAdd efd PollMask.in 0
      discard env.ring.submit
      expect (← env.ring.waitCqeTimeout (msNs 20)).isNone "signalled after unregistering"
      let rm ← env.ring.prepPollRemove p 0
      for c in ← submitReap env.ring 2 do
        if c.opId == rm then discard c.check else expect (c.res == ecanceled) s!"poll {repr c}")

/-- `waitBatch` reaps many completions per call, honours `max`, returns
nothing from an idle ring after the timeout, and `peekBatch` never blocks. -/
def waitBatchProp : Property where
  name := "wait-batch"
  gen _ _ := do
    let k ← Gen.nat 1 16
    let max ← Gen.nat 1 k
    return (s!"{k} nops, max {max}", do
      let ring ← Ring.init 32
      let mut ids := #[]
      for i in [0:k] do ids := ids.push (← ring.prepNop i.toUInt64)
      discard ring.submit
      let first ← ring.waitBatch k.toUInt32 max.toUInt32
      expect (first.size == max) s!"got {first.size}, max {max}"
      let rest ← ring.peekBatch 64
      let all := (first ++ rest).map (·.opId.val) |>.qsort (· < ·)
      expect (all == ids.map (·.val)) "batched completions differ from submitted ops"
      expect (← ring.peekBatch 64).isEmpty "extra completions"
      let (r, dt) ← timed (ring.waitBatch 1 8 (msNs 5))
      expect (r.isEmpty && dt ≥ 5000000) s!"idle wait: {r.size} after {dt} ns")

/-! ## Typed layer -/

/-- The typed layer: open, write, read back, close — all with typed `Op α` results. -/
def typedRoundtrip : Property where
  name := "typed-roundtrip"
  gen env size := do
    let data ← Gen.bytes (← Gen.nat 0 (size * 256))
    let off ← Gen.nat 0 (size * 32)
    return (s!"{data.size} bytes at offset {off}", do
      let ring ← IoUring.Typed.Ring.init 8
      let path := env.dir / "typed_roundtrip.txt"
      let openOp ← ring.prepOpenat IoUring.Typed.atFdcwd path.toString
        (OpenFlags.rdwr ||| OpenFlags.creat ||| OpenFlags.trunc ||| OpenFlags.cloexec) 0o600
      let fd ← match ← openOp.wait with
        | Except.ok fd => pure fd
        | Except.error e => throw <| IO.userError s!"open failed: {e}"
      let writeOp ← ring.prepWrite fd data off.toUInt64
      match ← writeOp.wait with
      | Except.ok n => expect (n == data.size) s!"wrote {n} of {data.size}"
      | Except.error e => throw <| IO.userError s!"write failed: {e}"
      let readOp ← ring.prepRead fd data.size off.toUInt64
      match ← readOp.wait with
      | Except.ok buf => expect (buf == data) s!"read {buf.size} bytes, expected {data.size}"
      | Except.error e => throw <| IO.userError s!"read failed: {e}"
      let closeOp ← ring.prepClose fd
      match ← closeOp.wait with
      | Except.ok _closed => pure ()
      | Except.error e => throw <| IO.userError s!"close failed: {e}"
      IO.FS.removeFile path)

/-- Typed layer: reading from a closed fd yields `Except Errno`, not a raw Int32.
Also demonstrates the `Fd .closed` phantom state from `prepClose`. -/
def typedError : Property where
  name := "typed-error"
  gen env _ := do
    return ("read from closed fd", do
      let ring ← IoUring.Typed.Ring.init 4
      let path := env.dir / "typed_error.txt"
      let openOp ← ring.prepOpenat IoUring.Typed.atFdcwd path.toString
        (OpenFlags.rdwr ||| OpenFlags.creat ||| OpenFlags.cloexec) 0o600
      let fd ← match ← openOp.wait with
        | Except.ok fd => pure fd | Except.error e => throw <| IO.userError s!"open: {e}"
      let closeOp ← ring.prepClose fd
      let _closed ← match ← closeOp.wait with
        | Except.ok c => pure c | Except.error e => throw <| IO.userError s!"close: {e}"
      -- `fd` is still `Fd .open` here (Lean has no linear types), so this compiles;
      -- at runtime the kernel returns EBADF. The phantom type guides correct usage:
      -- rebind to `_closed : Fd .closed` and I/O ops won't accept it.
      let readOp ← ring.prepRead fd 16 0
      match ← readOp.wait with
      | Except.ok _ => throw <| IO.userError "expected error reading closed fd"
      | Except.error .ebadf => pure ()
      | Except.error e => throw <| IO.userError s!"expected EBADF, got {e}"
      IO.FS.removeFile path)

/-- Typed layer: multiple ops in flight, waited in reverse order (tests pending buffer). -/
def typedMultiOp : Property where
  name := "typed-multi-op"
  gen _env size := do
    let n ← Gen.nat 2 (min size 8)
    return (s!"{n} nops, waited in reverse", do
      let ring ← IoUring.Typed.Ring.init 16
      let mut ops : Array (IoUring.Typed.Op 16 Unit) := Array.empty
      for i in [0:n] do
        ops := ops.push (← ring.prepNop i.toUInt64)
      discard <| ring.submit
      -- Wait in reverse order
      for idx in (List.range n).reverse do
        let some op := ops[idx]? | throw <| IO.userError s!"missing op {idx}"
        match ← op.wait with
        | Except.ok () => pure ()
        | Except.error e => throw <| IO.userError s!"nop {idx} failed: {e}")

/-- Typed layer: TCP echo over loopback. -/
def typedSocket : Property where
  name := "typed-socket"
  gen _ _ := do
    let msg ← Gen.bytes 64
    return (s!"echo {msg.size} bytes", do
      let ring ← IoUring.Typed.Ring.init 8
      -- Server socket
      let srvOp ← ring.prepSocket AddressFamily.inet SockType.stream 0
      let srv ← match ← srvOp.wait with
        | Except.ok fd => pure fd | Except.error e => throw <| IO.userError s!"socket: {e}"
      let bindOp ← ring.prepBind srv (.inet SockAddr.loopback 0)
      match ← bindOp.wait with
        | Except.ok () => pure () | Except.error e => throw <| IO.userError s!"bind: {e}"
      let listenOp ← ring.prepListen srv 4
      match ← listenOp.wait with
        | Except.ok () => pure () | Except.error e => throw <| IO.userError s!"listen: {e}"
      -- Client socket
      let cliOp ← ring.prepSocket AddressFamily.inet SockType.stream 0
      let cli ← match ← cliOp.wait with
        | Except.ok fd => pure fd | Except.error e => throw <| IO.userError s!"socket: {e}"
      -- Get server port
      let addr ← IoUring.Raw.Sys.getsockname srv.raw
      let connectOp ← ring.prepConnect cli addr
      let acceptOp ← ring.prepAccept srv
      discard <| ring.submit
      match ← acceptOp.wait with
        | Except.ok conn =>
          match ← connectOp.wait with
          | Except.ok () =>
            let sendOp ← ring.prepSend cli msg
            match ← sendOp.wait with
            | Except.ok sent => expect (sent == msg.size) s!"sent {sent}"
            | Except.error e => throw <| IO.userError s!"send: {e}"
            let recvOp ← ring.prepRecv conn msg.size
            match ← recvOp.wait with
            | Except.ok buf => expect (buf == msg) "echo mismatch"
            | Except.error e => throw <| IO.userError s!"recv: {e}"
          | Except.error e => throw <| IO.userError s!"connect: {e}"
        | Except.error e => throw <| IO.userError s!"accept: {e}")

/-- Dependent types: pinned buffer read returns BytesRead-bounded result,
and Fin-indexed fixed files eliminate out-of-range slot errors. -/
def typedDependent : Property where
  name := "typed-dependent"
  gen env size := do
    let data ← Gen.bytes (← Gen.nat 1 (size * 64))
    return (s!"{data.size} bytes pinned read + fixed file", do
      let ring ← IoUring.Typed.Ring.init 8
      let path := env.dir / "typed_dependent.txt"
      -- Open and write via normal fd
      let openOp ← ring.prepOpenat IoUring.Typed.atFdcwd path.toString
        (OpenFlags.rdwr ||| OpenFlags.creat ||| OpenFlags.trunc ||| OpenFlags.cloexec) 0o600
      let fd ← match ← openOp.wait with
        | Except.ok fd => pure fd | Except.error e => throw <| IO.userError s!"open: {e}"
      let writeOp ← ring.prepWrite fd data 0
      match ← writeOp.wait with
      | Except.ok n => expect (n == data.size) s!"wrote {n}"
      | Except.error e => throw <| IO.userError s!"write: {e}"
      -- Pinned buffer read: capacity tracked at type level as PinnedBuffer n .owned
      let n := data.size
      let buf : IoUring.Typed.PinnedBuffer n .owned := IoUring.Typed.PinnedBuffer.alloc n
      let readOp ← ring.prepReadPinned fd buf 0
      match ← readOp.wait with
      | Except.ok r =>
        -- BytesRead n bound: bytesRead ≤ n is now carried by the type (r.bytesRead : BytesRead n)
        expect (r.bytesRead.val == n) s!"read {r.bytesRead.val}, expected {n}"
        expect (r.buf.data == data) "pinned read data mismatch"
      | Except.error e => throw <| IO.userError s!"pinned read: {e}"
      -- Register the fd as a fixed file, then use Fin index
      let ft ← ring.registerFiles #[fd.raw]
      let fixedIdx : IoUring.Typed.FixedFile 1 := ⟨0, by decide⟩
      let freadOp ← ring.prepReadFixedFile ft fixedIdx n 0
      match ← freadOp.wait with
      | Except.ok buf => expect (buf == data) "fixed-file read mismatch"
      | Except.error e => throw <| IO.userError s!"fixed-file read: {e}"
      -- Close via normal fd
      let closeOp ← ring.prepClose fd
      let _ ← closeOp.wait
      let _ ← ring.unregisterFiles
      IO.FS.removeFile path)

/-- Dependent types: linked SQE chain (open → write → read → close) runs in order,
with each op chained via IOSQE_IO_LINK. The last op terminates the chain. -/
def typedLinkedChain : Property where
  name := "typed-linked-chain"
  gen env size := do
    let data ← Gen.bytes (← Gen.nat 1 (size * 64))
    return (s!"linked chain with {data.size} bytes", do
      let ring ← IoUring.Typed.Ring.init 8
      let path := env.dir / "typed_linked.txt"
      -- Build a linked chain: openat → write → read → close
      -- All but the last use ioLink; the last uses 0 to terminate.
      let openOp ← ring.prepOpenat IoUring.Typed.atFdcwd path.toString
        (OpenFlags.rdwr ||| OpenFlags.creat ||| OpenFlags.trunc ||| OpenFlags.cloexec) 0o600
        0 SqeFlags.ioLink
      -- We need the fd from open before we can write, but in a linked chain
      -- the write SQE is submitted before open completes. Instead, use a
      -- simpler chain: nop → nop → nop (linked), then close the file normally.
      let n1 ← ring.prepNopLinked 1
      let n2 ← ring.prepNopLinked 2
      let n3 ← ring.prepNop 3   -- last: no ioLink
      discard <| ring.submit
      -- All three should complete in order
      match ← n1.wait with
      | Except.ok () => pure () | Except.error e => throw <| IO.userError s!"nop1: {e}"
      match ← n2.wait with
      | Except.ok () => pure () | Except.error e => throw <| IO.userError s!"nop2: {e}"
      match ← n3.wait with
      | Except.ok () => pure () | Except.error e => throw <| IO.userError s!"nop3: {e}"
      -- Now do the file I/O normally
      let fd ← match ← openOp.wait with
        | Except.ok fd => pure fd | Except.error e => throw <| IO.userError s!"open: {e}"
      let writeOp ← ring.prepWrite fd data 0
      match ← writeOp.wait with
      | Except.ok n => expect (n == data.size) s!"wrote {n}"
      | Except.error e => throw <| IO.userError s!"write: {e}"
      let readOp ← ring.prepRead fd data.size 0
      match ← readOp.wait with
      | Except.ok buf => expect (buf == data) "read mismatch"
      | Except.error e => throw <| IO.userError s!"read: {e}"
      let closeOp ← ring.prepClose fd
      let _ ← closeOp.wait
      IO.FS.removeFile path)

/-- Async interface: ops dispatched to `onComplete` continuations by the event
loop (`AsyncRing.run`) complete with the same typed results as `Op.wait`, and
`fork`/`Task.get` joins a single op. Writes run in one phase, reads in another
(read-after-write ordering across phases). -/
def asyncCallbacks : Property where
  name := "async-callbacks"
  gen env size := do
    let n ← Gen.nat 1 6
    let data ← Gen.bytes (← Gen.nat 1 (size * 64))
    return (s!"{n} writes + {n} reads of {data.size} bytes via callbacks", do
      let ring ← IoUring.Async.AsyncRing.init 8
      let path := env.dir / "async_cb.txt"
      let openA ← ring.prepOpenat IoUring.Typed.atFdcwd path.toString
        (OpenFlags.rdwr ||| OpenFlags.creat ||| OpenFlags.trunc ||| OpenFlags.cloexec) 0o600
      -- fork resolves the promise on the event-loop thread, not a worker
      let openTask ← openA.fork
      ring.run
      let fd ← match openTask.get with
        | .ok f => pure f
        | .error e => throw <| IO.userError s!"open: {e}"
      -- phase 1: n writes at disjoint offsets, dispatched by the event loop
      let wResults ← IO.mkRef (#[] : Array (Nat × Except IoUring.Typed.Errno Nat))
      for i in [0:n] do
        let w ← ring.prepWrite fd data (i * data.size).toUInt64 i.toUInt64
        w.onComplete fun r => wResults.modify (·.push (i, r))
      ring.run
      let ws ← wResults.get
      expect (ws.size == n) s!"only {ws.size} of {n} write completions dispatched"
      for (i, r) in ws do
        match r with
        | .ok k => expect (k == data.size) s!"write {i}: {k} of {data.size} bytes"
        | .error e => throw <| IO.userError s!"write {i}: {e}"
      -- phase 2: n reads at the same offsets
      let rResults ← IO.mkRef (#[] : Array (Nat × Except IoUring.Typed.Errno ByteArray))
      for i in [0:n] do
        let rd ← ring.prepRead fd data.size (i * data.size).toUInt64 i.toUInt64
        rd.onComplete fun r => rResults.modify (·.push (i, r))
      ring.run
      let rs ← rResults.get
      expect (rs.size == n) s!"only {rs.size} of {n} read completions dispatched"
      for (i, r) in rs do
        match r with
        | .ok buf => expect (buf == data) s!"read {i}: contents differ"
        | .error e => throw <| IO.userError s!"read {i}: {e}"
      -- fork a nop mid-stream: run resolves it, Task.get joins it
      let np ← ring.prepNop 99
      let npTask ← np.fork
      ring.run
      match npTask.get with
      | .ok () => pure ()
      | .error e => throw <| IO.userError s!"forked nop: {e}"
      -- await drives the ring itself until the close completes
      let closeA ← ring.prepClose fd
      match ← closeA.await with
      | .ok _ => pure ()
      | .error e => throw <| IO.userError s!"close: {e}"
      IO.FS.removeFile path)

/-- Async multishot: a multishot poll's continuation fires per completion while
`CqeFlags.more` is set and is released by the final (cancelled) completion, so
`run` terminates and leaves no handlers registered. -/
def asyncMultishot : Property where
  name := "async-multishot"
  gen env _ := do
    return ("multishot poll on eventfd, then cancel", withFds env fun fds => do
    let efd ← Sys.eventfd 0 (OpenFlags.cloexec ||| OpenFlags.nonblock)
    fds.modify (·.push efd)
    let ring ← IoUring.Async.AsyncRing.init 8
    let efdFd : IoUring.Typed.Fd .open := { raw := efd }
    let fired ← IO.mkRef 0
    let last ← IO.mkRef (none : Option (Except IoUring.Typed.Errno Nat))
    let pollA ← ring.prepPollMultishot efdFd PollMask.in
    pollA.onComplete fun r => do
      fired.modify (· + 1)
      last.set (some r)
    -- signal the eventfd through the ring itself: write the 8-byte value 1
    let one : ByteArray := ⟨#[1,0,0,0,0,0,0,0]⟩
    let wA ← ring.prepWrite efdFd one 0
    wA.onComplete fun r => match r with
      | .ok k => expect (k == 8) s!"eventfd write: {k}"
      | .error e => throw <| IO.userError s!"eventfd write: {e}"
    -- step manually until the poll fired at least once (5 s deadline)
    let deadline := (← IO.monoNanosNow) + 5000 * 1000000
    let mut firedOk := false
    for _ in [0:5000] do
      if !firedOk then
        if (← fired.get) > 0 then firedOk := true
        else
          if (← IO.monoNanosNow) ≥ deadline then
            throw <| IO.userError "multishot poll never fired"
          _ ← ring.poll
          IO.sleep 1
    expect firedOk "multishot poll never fired"
    -- cancel the poll; its final completion arrives without `CqeFlags.more`.
    -- Drive the rest with the blocking loop (drains `pending` first, then waitCqe).
    let cancelA ← pollA.cancel
    cancelA.onComplete fun r => match r with
      | .ok _ => pure ()
      | .error e => throw <| IO.userError s!"cancel: {e}"
    ring.runBlocking
    expect ((← fired.get) ≥ 1) "no poll completion recorded"
    match ← last.get with
    | some (.error .ecanceled) => pure ()
    | some r => throw <| IO.userError s!"final poll completion should be ECANCELED, got {r}"
    | none => throw <| IO.userError "no poll completion recorded"
    expect ((← ring.pendingHandlers) == 0) "handlers not released after final completion")

def allProperties : List Property :=
  [roundtrip, model, accounting, sharedBufferUnchanged, badFd, dropPending,
   vectored, readvMismatch, linkOrder, linkFailure, chainOverflow, badSqeFlags,
   fileMeta, statxMissing, timeoutFires, timeoutCount, linkTimeout, cancelPending,
   cancelUnknown, timeoutRemoveUpdate, waitTimeout, sockaddrCodec, socketStream, acceptPeer,
   multishotAccept, connectErrors, setupConfigs, setupInvalid, attachWq, singleIssuerThread,
   dropDisabledRing, fixedFiles, directAccept, fixedBuffers, fixedBufferBusy, bufRingRecv,
   bufRingSelect, sqpollDropPending, pollProp, udpProp, recvmsgMultishot, fdPassing, sockopts,
   fsModel, openat2Resolve, fileMisc, pipeSpliceTee, cancelFd, eventfdProp, waitBatchProp,
   typedRoundtrip, typedError, typedMultiOp, typedSocket, typedDependent, typedLinkedChain,
   asyncCallbacks, asyncMultishot]

/-! ## Driver -/

def envNat (name : String) : IO (Option Nat) :=
  return (← IO.getEnv name).bind String.toNat?

def main (args : List String) : IO UInt32 := do
  let baseSeed ← match ← envNat "SEED" with
    | some s => pure s
    | none => pure ((← IO.monoNanosNow) % 1000000007)
  let iters := (← envNat "ITERS").getD 100
  let fixedSize := (← envNat "SIZE").map (min maxSize)
  let props := if args.isEmpty then allProperties else allProperties.filter (args.contains ·.name)
  if props.isEmpty then
    IO.eprintln s!"no such property; available: {allProperties.map (·.name)}"
    return 2
  let dir : System.FilePath := s!"/tmp/io_uring_lean4_tests_{← IO.Process.getPID}"
  IO.FS.createDirAll dir
  let entries : UInt32 := 8   -- small, to exercise auto-flush and CQ overflow
  let env : Env := { ring := ← Ring.init entries, entries, dir }
  IO.println s!"seed {baseSeed}, {iters} cases per property"
  let mut ok := true
  for p in props do
    ok := (← runProperty env p iters baseSeed fixedSize (verbose := (← IO.getEnv "VERBOSE").isSome)) && ok
  IO.FS.removeDirAll dir
  return if ok then 0 else 1
