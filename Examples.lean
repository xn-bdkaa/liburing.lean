import IoUring

/-!
# Examples for the dependently-typed IoUring API

Run with: `lake exe examples`
-/

open IoUring.Typed
open IoUring.Raw

/-- Extract the value from an Except, throwing on error. -/
def Except.getOrThrow {ε α : Type} [ToString ε] (e : Except ε α) : IO α :=
  match e with
  | .ok a => pure a
  | .error err => throw <| IO.userError s!"error: {err}"

/-! ## Example 1: Basic file I/O with typed results -/

def example1_fileIO : IO Unit := do
  let ring ← IoUring.Typed.Ring.init 8
  let path := "/tmp/io_uring_example1.txt"

  -- Open: Op cap (Fd .open) — the result type tells us we get an open Fd
  let openOp ← ring.prepOpenat atFdcwd path
    (OpenFlags.rdwr ||| OpenFlags.creat ||| OpenFlags.trunc ||| OpenFlags.cloexec) 0o600
  let fd ← (← openOp.wait).getOrThrow
  IO.println s!"opened {fd}"

  -- Write: Op cap Nat — result is bytes written
  let data := "hello, io_uring!\n".toUTF8
  let writeOp ← ring.prepWrite fd data 0
  let n ← (← writeOp.wait).getOrThrow
  IO.println s!"wrote {n} bytes"

  -- Read: Op cap ByteArray — result is the data
  let readOp ← ring.prepRead fd data.size 0
  let buf ← (← readOp.wait).getOrThrow
  IO.println s!"read back: {String.fromUTF8! buf}"

  -- Close: Op cap (Fd .closed) — the phantom state changes to .closed
  let closeOp ← ring.prepClose fd
  let _closed ← (← closeOp.wait).getOrThrow
  -- _closed : Fd .closed — if we rebound fd := _closed, further I/O would be a type error

  IO.FS.removeFile path
  IO.println "example1: ok"

/-! ## Example 2: Typed error handling — no raw errno integers -/

def example2_errors : IO Unit := do
  let ring ← IoUring.Typed.Ring.init 4
  let path := "/tmp/io_uring_example2.txt"
  let openOp ← ring.prepOpenat atFdcwd path (OpenFlags.rdwr ||| OpenFlags.creat) 0o600
  let fd ← (← openOp.wait).getOrThrow
  let closeOp ← ring.prepClose fd
  let _ ← closeOp.wait
  -- Read from closed fd: kernel returns EBADF, we get Except.error .ebadf
  let readOp ← ring.prepRead fd 16 0
  match ← readOp.wait with
  | Except.error .ebadf => IO.println "got EBADF as a typed constructor"
  | Except.error e => IO.println s!"got unexpected error: {e}"
  | Except.ok _ => IO.println "unexpected success"
  IO.FS.removeFile path
  IO.println "example2: ok"

/-! ## Example 3: Multiple ops in flight, waited out of order -/

def example3_multiOp : IO Unit := do
  let ring ← IoUring.Typed.Ring.init 16
  let mut ops : Array (Op 16 Unit) := Array.empty
  for i in [0:5] do
    ops := ops.push (← ring.prepNop i.toUInt64)
  discard <| ring.submit
  -- Wait in reverse order — the pending buffer handles this
  for idx in [4,3,2,1,0] do
    let some op := ops[idx]? | throw <| IO.userError "missing"
    match ← op.wait with
    | Except.ok () => IO.println s!"nop {idx} completed"
    | Except.error e => throw <| IO.userError s!"nop {idx}: {e}"
  IO.println "example3: ok"

/-! ## Example 4: Pinned buffers with type-level capacity -/

def example4_pinned : IO Unit := do
  let ring ← IoUring.Typed.Ring.init 8
  let path := "/tmp/io_uring_example4.txt"
  let openOp ← ring.prepOpenat atFdcwd path
    (OpenFlags.rdwr ||| OpenFlags.creat ||| OpenFlags.trunc) 0o600
  let fd ← (← openOp.wait).getOrThrow

  let msg := "pinned buffer test".toUTF8
  let writeOp ← ring.prepWrite fd msg 0
  let _ ← writeOp.wait

  -- PinnedBuffer 64 .owned — capacity 64 is in the type
  let buf : PinnedBuffer 64 .owned := PinnedBuffer.alloc 64
  let readOp ← ring.prepReadPinned fd buf 0
  match ← readOp.wait with
  | Except.ok r =>
    IO.println s!"read {r.bytesRead.val} bytes: {String.fromUTF8! r.buf.data}"
  | Except.error e => throw <| IO.userError s!"read: {e}"

  let closeOp ← ring.prepClose fd
  let _ ← closeOp.wait
  IO.FS.removeFile path
  IO.println "example4: ok"

/-! ## Example 5: Fin-indexed registered files -/

def example5_fixedFiles : IO Unit := do
  let ring ← IoUring.Typed.Ring.init 8
  let path := "/tmp/io_uring_example5.txt"
  let openOp ← ring.prepOpenat atFdcwd path
    (OpenFlags.rdwr ||| OpenFlags.creat ||| OpenFlags.trunc) 0o600
  let fd ← (← openOp.wait).getOrThrow

  let msg := "via fixed file".toUTF8
  let writeOp ← ring.prepWrite fd msg 0
  let _ ← writeOp.wait

  -- Register the fd as slot 0 in the fixed-file table
  let ft ← ring.registerFiles #[fd.raw]
  -- FixedFile 1 = Fin 1 — only slot 0 is valid, out-of-range is a compile error
  let slot : FixedFile 1 := ⟨0, by decide⟩
  let readOp ← ring.prepReadFixedFile ft slot msg.size 0
  let buf ← (← readOp.wait).getOrThrow
  IO.println s!"fixed-file read: {String.fromUTF8! buf}"

  let closeOp ← ring.prepClose fd
  let _ ← closeOp.wait
  let _ ← ring.unregisterFiles
  IO.FS.removeFile path
  IO.println "example5: ok"

/-! ## Example 6: TCP echo with typed sockets -/

def example6_tcp : IO Unit := do
  let ring ← IoUring.Typed.Ring.init 8
  let msg := "echo me".toUTF8

  let srvOp ← ring.prepSocket AddressFamily.inet SockType.stream 0
  let srv ← (← srvOp.wait).getOrThrow
  let bindOp ← ring.prepBind srv (.inet SockAddr.loopback 0)
  let _ ← bindOp.wait
  let listenOp ← ring.prepListen srv 4
  let _ ← listenOp.wait

  let cliOp ← ring.prepSocket AddressFamily.inet SockType.stream 0
  let cli ← (← cliOp.wait).getOrThrow
  let addr ← Sys.getsockname srv.raw
  let connectOp ← ring.prepConnect cli addr
  let acceptOp ← ring.prepAccept srv
  discard <| ring.submit

  let conn ← (← acceptOp.wait).getOrThrow
  let _ ← connectOp.wait
  let sendOp ← ring.prepSend cli msg
  let sent ← (← sendOp.wait).getOrThrow
  IO.println s!"sent {sent} bytes"
  let recvOp ← ring.prepRecv conn msg.size
  let buf ← (← recvOp.wait).getOrThrow
  IO.println s!"received: {String.fromUTF8! buf}"
  IO.println "example6: ok"

/-! ## Example 7: Proof-carrying bridge operations -/

def example7_bridge : IO Unit := do
  let r ← IoUring.Bridge.init 8
  -- VRing s is ghost-indexed: s = RingState.init 8, with erased Reachable proof
  -- Invariants hold automatically: vring_capacity r, vring_cq r
  IO.println "VRing is ghost-indexed by RingState — zero runtime overhead"
  IO.println "Any VRing s in scope satisfies capacity_invariant s r.reachable"
  IO.println "Bridge ops (prepNopV, submitV): VRing s → IO (VRing s' ×' Step s a s')"
  IO.println "See IoUring/Bridge.lean for the verified API"
  IO.println "example7: ok"

/-! ## Example 8: Async interface — callbacks, event loop, and Tasks -/

def example8_async : IO Unit := do
  let ring ← IoUring.Async.AsyncRing.init 8
  let path := "/tmp/io_uring_example8.txt"

  -- Open with the blocking wait, then drive everything else async
  let openA ← ring.prepOpenat atFdcwd path
    (OpenFlags.rdwr ||| OpenFlags.creat ||| OpenFlags.trunc ||| OpenFlags.cloexec) 0o600
  let fd ← (← openA.wait).getOrThrow
  IO.println s!"opened {fd}"

  let msg := "hello async!\n".toUTF8
  -- Phase 1: fork the write (event loop resolves its promise), plus nop callbacks
  let w ← ring.prepWrite fd msg 0
  let wTask ← w.fork
  let results ← IO.mkRef ([] : List String)
  let n1 ← ring.prepNop 1
  n1.onComplete fun r => results.modify (s!"nop1 → {r}" :: ·)
  ring.run   -- dispatches until the write's promise and nop1's handler fired
  match wTask.get with
  | .ok n => IO.println s!"write → ok: {n} bytes (forked, resolved by run)"
  | .error e => IO.println s!"write → error: {e}"

  -- Phase 2: read back via callback
  let rd ← ring.prepRead fd msg.size 0
  rd.onComplete fun r => results.modify (s!"read → {r.map String.fromUTF8!}" :: ·)
  ring.run
  for line in (← results.get).reverse do IO.println line

  -- await drives the ring itself until this op completes (ring-thread only)
  let closeA ← ring.prepClose fd
  let _ ← (← closeA.await).getOrThrow
  IO.FS.removeFile path
  IO.println "example8: ok"

/-! ## Main -/

def main : IO Unit := do
  IO.println "=== IoUring typed API examples ===\n"
  example1_fileIO
  IO.println ""
  example2_errors
  IO.println ""
  example3_multiOp
  IO.println ""
  example4_pinned
  IO.println ""
  example5_fixedFiles
  IO.println ""
  example6_tcp
  IO.println ""
  example7_bridge
  IO.println ""
  example8_async
  IO.println "\n=== all examples passed ==="
