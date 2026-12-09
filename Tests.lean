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

def maxSize : Nat := 100

def expect (cond : Bool) (msg : String) : IO Unit :=
  unless cond do throw <| IO.userError msg

def showBytes (b : ByteArray) : String :=
  if b.size ≤ 16 then toString b.toList else s!"<{b.size} bytes>"

def runProperty (env : Env) (p : Property) (iters baseSeed : Nat) (fixedSize : Option Nat) :
    IO Bool := do
  for i in [0:iters] do
    let seed := baseSeed + i
    let size := fixedSize.getD (1 + i * (maxSize - 1) / max 1 (iters - 1))
    let (desc, check) := Gen.run (p.gen env size) seed
    match ← check.toBaseIO with
    | .ok () => pure ()
    | .error e =>
      IO.eprintln s!"✗ {p.name}: {e}\n    case: {desc}\n    replay: SEED={seed} ITERS=1 SIZE={size} lake test -- {p.name}"
      return false
  IO.println s!"✓ {p.name} ({iters} cases)"
  return true

/-! ## Helpers -/

def openFile (env : Env) (name : String) (flags : UInt32 := OpenFlags.rdwr ||| OpenFlags.creat ||| OpenFlags.trunc) :
    IO Int32 := do
  env.ring.prepOpenat atFdcwd (env.dir / name).toString (flags ||| OpenFlags.cloexec) 0o600 0
  return (← (← env.ring.run1).check).toInt32

def closeFd (env : Env) (fd : Int32) : IO Unit := do
  env.ring.prepClose fd 0
  discard (← env.ring.run1).check

def withFile (env : Env) (name : String) (k : Int32 → IO Unit) : IO Unit := do
  let fd ← openFile env name
  try k fd finally closeFd env fd

/-- Submit and reap exactly `n` completions. -/
def submitReap (ring : Ring) (n : Nat) : IO (Array Cqe) := do
  discard <| ring.submitAndWait n.toUInt32
  let mut out := #[]
  for _ in [0:n] do out := out.push (← ring.waitCqe)
  return out

def writeAll (env : Env) (fd : Int32) (off : Nat) (data : ByteArray) : IO Unit := do
  env.ring.prepWrite fd data off.toUInt64 0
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
      env.ring.prepRead fd (← spec.make data.size) data.size.toUInt32 off.toUInt64 7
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
          env.ring.prepWrite fd d off.toUInt64 i.toUInt64
        for c in ← submitReap env.ring writes.size do
          let n ← c.check
          let (off, d) := writes[c.userData.toNat]!
          expect (n.toNat == d.size) s!"write@{off}: {n} of {d.size}"
        for h : i in [0:reads.size] do
          let (off, len, spec, _) := reads[i]
          env.ring.prepRead fd (← spec.make len) len.toUInt32 off.toUInt64 i.toUInt64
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
      for (isRead, ud) in ops do
        if isRead then env.ring.prepRead fd .empty 16 0 ud else env.ring.prepNop ud
      let cs ← submitReap env.ring n
      for c in cs do discard c.check
      let sort (a : Array UInt64) := a.qsort (· < ·)
      expect (sort (cs.map (·.userData)) == sort (ops.map (·.2))) "userData multiset differs"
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
        env.ring.prepRead fd buf buf.size.toUInt32 0 0   -- `buf` is still used below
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
      if isRead then env.ring.prepRead fd .empty len.toUInt32 0 1
      else env.ring.prepWrite fd (ByteArray.mk (Array.replicate len 0)) 0 1
      let c ← env.ring.run1
      expect (c.res < 0) s!"res = {c.res}"
      expect ((← c.check.toBaseIO) matches .error _) "check did not throw"
      env.ring.prepNop 2
      expect ((← env.ring.run1).res == 0) "ring unusable after error")

/-- Opens a fresh ring, leaves `k` reads pending on an empty FIFO, and drops it. -/
@[noinline] def dropRingWithPending (fifo : String) (k : Nat) : IO Unit := do
  let ring ← Ring.init 4
  ring.prepOpenat atFdcwd fifo (OpenFlags.rdwr ||| OpenFlags.cloexec) 0 0
  let fd := (← (← ring.run1).check).toInt32
  for i in [0:k] do ring.prepRead fd (ByteArray.emptyWithCapacity 64) 64 currentPos i.toUInt64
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
      env.ring.prepWritev fd segs woff.toUInt64 1
      let c ← env.ring.run1
      expect ((← c.check).toNat == (concatAll segs).size) s!"writev res {c.res}"
      expect (c.buffers.map (·.size) == segs.map (·.size)) "writev buffers not returned"
      let mut bufs := #[]
      for h : i in [0:lens.size] do bufs := bufs.push (← specs[i]!.make lens[i])
      let kept := if shareInput then bufs else #[]   -- an extra reference to the array
      env.ring.prepReadv fd bufs (lens.map (·.toUInt32)) roff.toUInt64 2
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
        ring.prepReadv 0 (Array.replicate nb .empty) (Array.replicate nl 1) 0 0).toBaseIO
      expect (r matches .error _) "expected EINVAL")

/-! ### SQE flags and links -/

def ecanceled : Int32 := -125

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
        env.ring.prepWrite fd d off.toUInt64 (2 * i).toUInt64 (SqeFlags.ioLink ||| SqeFlags.async)
        env.ring.prepRead fd (ByteArray.emptyWithCapacity d.size) d.size.toUInt32 off.toUInt64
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
      env.ring.prepRead (-1) .empty 8 0 0 flag
      for i in [1:len + 1] do
        env.ring.prepNop i.toUInt64 (if i < len then flag else 0)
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
      ring.prepNop 99
      expect ((← ring.run1).userData == 99) "ring unusable after overflow")

/-- Unsupported SQE flags are rejected without queueing anything. -/
def badSqeFlags : Property where
  name := "bad-sqe-flags"
  gen _ _ := do
    let bad : Array UInt8 := #[0x01, 0x20, 0x40, 0x80]
    let f := bad[← Gen.nat 0 3]! ||| (← Gen.nat 0 0x1f).toUInt8
    let isRead ← Gen.bool
    return (s!"flags {f}, {if isRead then "read" else "nop"}", do
      let ring ← Ring.init 4
      let r ← (if isRead then ring.prepRead 0 (ByteArray.emptyWithCapacity 8) 8 0 0 f
               else ring.prepNop 0 f).toBaseIO
      expect (r matches .error _) "accepted"
      expect ((← ring.inflight) == 0) "something was queued")

/-! ### fsync, fallocate, statx -/

def statxOf (env : Env) (name : String) : IO Statx := do
  env.ring.prepStatx atFdcwd (env.dir / name).toString 0 StatxMask.basicStats 0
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
      env.ring.prepFsync fd (if datasync then FsyncFlags.datasync else 0) 0
      discard (← env.ring.run1).check
      let st ← statxOf env "meta"
      expect (st.size.toNat == data.size) s!"statx size {st.size}, expected {data.size}"
      expect (st.mode &&& 0o170000 == 0o100000) s!"not a regular file: mode {st.mode}"
      expect (st.mode &&& 0o777 == 0o600) s!"perms {st.mode &&& 0o777}"
      expect (st.mask &&& StatxMask.basicStats == StatxMask.basicStats) s!"mask {st.mask}"
      let fmode := #[0, FallocateMode.keepSize, FallocateMode.punchHole ||| FallocateMode.keepSize][mode]!
      env.ring.prepFallocate fd fmode off.toUInt64 len.toUInt64 0
      discard (← env.ring.run1).check
      let st ← statxOf env "meta"
      let wantSize := if mode == 0 then max data.size (off + len) else data.size
      expect (st.size.toNat == wantSize) s!"after fallocate: size {st.size}, expected {wantSize}"
      if mode == 2 then
        let hole := min len (data.size - min off data.size)
        let m := modelWrite data off ⟨Array.replicate hole 0⟩
        env.ring.prepRead fd (ByteArray.emptyWithCapacity m.size) m.size.toUInt32 0 0
        let c ← env.ring.run1
        expect (c.buffer?.map (·.data) == some m.data) "punched hole not zeroed as modelled")

/-- `statx` on a missing path fails with `-ENOENT` and returns no decodable stat. -/
def statxMissing : Property where
  name := "statx-missing"
  gen env _ := do
    let n ← Gen.u64
    return (s!"missing-{n}", do
      env.ring.prepStatx atFdcwd (env.dir / s!"missing-{n}").toString 0 StatxMask.basicStats 0
      let c ← env.ring.run1
      expect (c.res == -2) s!"res {c.res}"
      expect ((c.buffer?.bind Statx.ofBytes?).isNone) "decoded a stat for a missing file")

def allProperties : List Property :=
  [roundtrip, model, accounting, sharedBufferUnchanged, badFd, dropPending,
   vectored, readvMismatch, linkOrder, linkFailure, chainOverflow, badSqeFlags,
   fileMeta, statxMissing]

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
    ok := (← runProperty env p iters baseSeed fixedSize) && ok
  IO.FS.removeDirAll dir
  return if ok then 0 else 1
