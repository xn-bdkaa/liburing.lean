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

/-- Pure model of a file write: extend with zeros as needed, then overwrite. -/
def modelWrite (m : ByteArray) (off : Nat) (d : ByteArray) : ByteArray :=
  let m := if m.size < off + d.size then m ++ ⟨Array.replicate (off + d.size - m.size) 0⟩ else m
  d.copySlice 0 m off d.size

def modelRead (m : ByteArray) (off len : Nat) : ByteArray :=
  if off ≥ m.size then .empty else m.extract off (min m.size (off + len))

/-- A buffer to read into: an empty one, or an unshared one that is either
large enough to be reused or too small. -/
def genReadBuf (nbytes : Nat) : Gen ByteArray := do
  match ← Gen.nat 0 2 with
  | 0 => return .empty
  | 1 => return ByteArray.emptyWithCapacity (nbytes + (← Gen.nat 0 64))
  | _ => Gen.bytes (← Gen.nat 0 (nbytes / 2))

/-! ## Properties -/

/-- Writing bytes at an offset and reading them back returns the same bytes. -/
def roundtrip : Property where
  name := "roundtrip"
  gen env size := do
    let data ← Gen.bytes (← Gen.nat 0 (size * 1024))
    let off ← Gen.nat 0 (size * 64)
    let buf ← genReadBuf data.size
    return (s!"off={off} data={showBytes data} bufCap={buf.size}", withFile env "roundtrip" fun fd => do
      writeAll env fd off data
      env.ring.prepRead fd buf data.size.toUInt32 off.toUInt64 7
      let c ← env.ring.run1
      expect (c.userData == 7) s!"userData {c.userData}"
      let n ← c.check
      expect (n.toNat == data.size) s!"read {n} of {data.size}"
      let some got := c.buffer | throw <| IO.userError "no buffer"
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
    let mut script : Array (Array (Nat × ByteArray) × Array (Nat × Nat × ByteArray × ByteArray)) := #[]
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
        reads := reads.push (off, len, ← genReadBuf len, modelRead m off len)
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
          let (off, len, buf, _) := reads[i]
          env.ring.prepRead fd buf len.toUInt32 off.toUInt64 i.toUInt64
        for c in ← submitReap env.ring reads.size do
          let n ← c.check
          let (off, len, _, expected) := reads[c.userData.toNat]!
          let some got := c.buffer | throw <| IO.userError "no buffer"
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
        let some got := c.buffer | throw <| IO.userError "no buffer"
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

def allProperties : List Property :=
  [roundtrip, model, accounting, sharedBufferUnchanged, badFd, dropPending]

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
