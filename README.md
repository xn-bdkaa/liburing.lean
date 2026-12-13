# liburing.lean

Lean 4 bindings for [liburing](https://github.com/axboe/liburing) — Linux's
`io_uring` async I/O interface — with a dependently-typed API on top and a
proof-carrying layer that verifies ring operations against an abstract model.

liburing itself is vendored under `vendor/liburing` and built from source.

## Layers

| Module | What it provides |
|---|---|
| `IoUring.Raw` | Thin FFI bindings, close to 1:1 with liburing (C shim in `c/iouring_shim.c`). The shim rejects paths with embedded NULs (`EINVAL`), returns `EBADF` on any op after an explicit `Ring.close`, and its finalizer drains in-flight ops before teardown (leaking the mapping rather than risking a kernel write into freed memory if draining fails). |
| `IoUring.Typed` | Dependently-typed API: `Op cap α` (result type fixed per op), `Fd .open` / `Fd .closed` (closed fds carry `raw = -1`, no I/O on closed fds), `PinnedBuffer n s` / `PinnedReadResult n` (read results carry a proof `bytesRead ≤ n`), `FileTable n` / `BufferTable n size` tokens tying `Fin` indices to actually-registered tables, power-of-two-enforced `Ring.init`, typed `Errno`. |
| `IoUring.Model` | Pure abstract transition system: `RingState`, `Action`, `Step` — no FFI, no IO. |
| `IoUring.Proofs` | Invariant proofs over the model: capacity, CQ bound (`inFlight + pendingCQEs ≤ 2*cap`, backed by `pendingCQEs ≤ cap`), buffer-ID monotonicity (`BufIdMonotone`) and uniqueness (`AllBufsNodup`), no steps from a closed ring, plus step-projection lemmas (`submit_state`, `prep_sqPending`, …). |
| `IoUring.Bridge` | Proof-carrying operations: each verified op returns `VRing s' cap × Op cap α ×' Step s a s'`, threading a ghost-indexed `RingState` through `IO`. Buffer IDs come from the ghost counter `s.nextBufId` (disjointness is proved, not assumed) and are tied to ops via `LeasedOp cap bufId α`, released by the opId-matched `waitReadV`. Covers the full model: `prep*V`, `prep*LinkedV`, `readvV`/`writevV`, `submitV`, `waitCQEV`, `reapV`, `closeRingV` (which really calls `io_uring_queue_exit`), plus `readFileAtV`/`writeFileAtV` combinators and `withRing`/`bracketRing` session runners. |
| `IoUring.Async` | Asynchronous callback interface on top of `Typed`: `AsyncRing cap` + `AsyncOp cap α`. Handlers live in a `Std.HashMap` keyed by `OpId` (O(1) dispatch, re-registering replaces). Register a continuation per op with `onComplete` (multishot ops keep firing while `CqeFlags.more` is set), drive the ring non-blockingly with `poll` or an event loop with `run` (configurable idle sleep) / `runBlocking`, or `fork` an op — an `IO.Promise` resolved by the event-loop thread, joined with `Task.get`, so no background thread ever touches the ring. Completions of untracked ops fall back to the typed ring's pending buffer, so `.wait` still works for them. |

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

See `Examples.lean` for more (sockets, fixed files/buffers, linked SQEs, bridge ops, async callbacks/event loop).

## Build & test

Requires Lean 4 (see `lean-toolchain`) and a C compiler.

```sh
lake build            # build the library
lake exe io_uring-lean4   # run the smoke binary (Main.lean)
lake exe examples     # run the typed-API examples
lake test             # property tests (Tests.lean)
```
