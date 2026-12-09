import IoUring

open IoUring.Raw

def expect (cond : Bool) (msg : String) : IO Unit :=
  unless cond do throw <| IO.userError s!"assertion failed: {msg}"

/-- Drop a ring while a read on an empty FIFO is still pending: the finalizer
must cancel it and wait for the kernel before freeing the buffer. -/
def dropWithPendingRead : IO Unit := do
  let fifo := "/tmp/io_uring_lean4_test.fifo"
  if ← System.FilePath.pathExists fifo then IO.FS.removeFile fifo
  discard <| IO.Process.run { cmd := "mkfifo", args := #[fifo] }
  let used ← do
    let ring ← Ring.init 4
    -- O_RDWR so the open doesn't block waiting for a writer
    discard <| ring.prepOpenat atFdcwd fifo (OpenFlags.rdwr ||| OpenFlags.cloexec) 0 0
    let fd := (← (← ring.run1).check).toInt32
    discard <| ring.prepRead fd (ByteArray.emptyWithCapacity 4096) 4096 currentPos 1
    discard ring.submit
    let n ← ring.inflight
    IO.println s!"pending read on fifo, inflight={n}"
    pure n
  -- `ring` is unreferenced here, so its finalizer has run
  IO.println s!"dropped ring with {used} op(s) in flight: ok"
  IO.FS.removeFile fifo

def main : IO Unit := do
  IO.println s!"liburing {majorVersion ()}.{minorVersion ()}"
  let ring ← Ring.init 4

  -- NOPs, more than the queue size to exercise the auto-flush
  for i in [0:6] do discard <| ring.prepNop (i.toUInt64 + 100)
  discard <| ring.submitAndWait 6
  for _ in [0:6] do
    let c ← ring.waitCqe
    expect (c.res == 0) "nop res"
  IO.println "nop: ok"

  -- open / write / read / close a temp file
  let path := "/tmp/io_uring_lean4_test.txt"
  discard <| ring.prepOpenat atFdcwd path
    (OpenFlags.rdwr ||| OpenFlags.creat ||| OpenFlags.trunc ||| OpenFlags.cloexec) 0o644 1
  let fd := (← (← ring.run1).check).toInt32
  IO.println s!"openat: fd={fd}"

  let msg := "hello from io_uring\n".toUTF8
  discard <| ring.prepWrite fd msg 0 2
  let c ← ring.run1
  expect ((← c.check) == msg.size.toUInt32) "write length"
  expect (c.buffer?.map (·.size) == some msg.size) "write buffer returned"
  IO.println s!"write: {c.res} bytes"

  -- two reads in flight at once, at different offsets
  discard <| ring.prepRead fd .empty 5 0 3
  discard <| ring.prepRead fd (ByteArray.emptyWithCapacity 64) 64 6 4
  discard <| ring.submitAndWait 2
  let mut parts : Array (UInt64 × String) := #[]
  for _ in [0:2] do
    let c ← ring.waitCqe
    discard c.check
    let some b := c.buffer? | throw <| IO.userError "read: no buffer"
    parts := parts.push (c.userData, String.fromUTF8! b)
  parts := parts.qsort (·.1 < ·.1)
  IO.println s!"reads: {parts}"
  expect (parts.map (·.2) == #["hello", "from io_uring\n"]) "read contents"

  discard <| ring.prepClose fd 5
  discard (← ring.run1).check
  IO.println "close: ok"

  -- errors: read from a closed fd
  discard <| ring.prepRead fd .empty 8 0 6
  let c ← ring.run1
  IO.println s!"read after close: res={c.res}"
  match ← c.check.toBaseIO with
  | .ok _ => throw <| IO.userError "expected EBADF"
  | .error e => IO.println s!"  check → {e}"

  IO.FS.removeFile path
  dropWithPendingRead
  IO.println "all ok"
