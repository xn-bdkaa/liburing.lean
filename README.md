# liburing.lean

Lean 4 bindings for [liburing](https://github.com/axboe/liburing) — Linux's
`io_uring` async I/O interface — with a dependently-typed API on top and a
proof-carrying layer that verifies ring operations against an abstract model.

liburing itself is vendored under `vendor/liburing` and built from source.

## Layers

| Module | What it provides |
|---|---|
| `IoUring.Raw` | Thin FFI bindings, close to 1:1 with liburing (C shim in `c/iouring_shim.c`). |
| `IoUring.Typed` | Dependently-typed API: `Op cap α` (result type fixed per op), `Fd .open` / `Fd .closed` (no I/O on closed fds), `PinnedBuffer n s`, `Fin`-indexed registered files/buffers, typed `Errno`. |
| `IoUring.Model` | Pure abstract transition system: `RingState`, `Action`, `Step` — no FFI, no IO. |
| `IoUring.Proofs` | Invariant proofs over the model: capacity, CQ bounds, buffer-ID monotonicity (`BufIdMonotone`) and uniqueness (`AllBufsNodup`), no steps from a closed ring. |
| `IoUring.Bridge` | Proof-carrying operations: each verified op returns `VRing s' cap × Op cap α ×' Step s a s'`, threading a ghost-indexed `RingState` through `IO`. Buffer IDs come from the ghost counter `s.nextBufId`, so disjointness is proved, not assumed. |

## Example

```lean
import IoUring
open IoUring.Typed
open IoUring.Raw

def Except.getOrThrow {ε α : Type} [ToString ε] (e : Except ε α) : IO α :=
  match e with
  | .ok a => pure a
  | .error err => throw <| IO.userError s!"error: {err}"

def main : IO Unit := do
  let ring ← IoUring.Typed.Ring.init 8
  let openOp ← ring.prepOpenat atFdcwd "/tmp/x" (OpenFlags.rdwr ||| OpenFlags.creat) 0o600
  let fd ← (← openOp.wait).getOrThrow          -- Fd .open; typed Errno on failure
  let writeOp ← ring.prepWrite fd "hi\n".toUTF8 0
  let n ← (← writeOp.wait).getOrThrow           -- Nat: bytes written
  IO.println s!"wrote {n} bytes to {fd}"
```

See `Examples.lean` for more (sockets, fixed files/buffers, linked SQEs, bridge ops).

## Build & test

Requires Lean 4 (see `lean-toolchain`) and a C compiler.

```sh
lake build            # build the library
lake exe io_uring-lean4   # run the smoke binary (Main.lean)
lake exe examples     # run the typed-API examples
lake test             # property tests (Tests.lean)
```
