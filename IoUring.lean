import IoUring.Raw
import IoUring.Model
import IoUring.Typed
import IoUring.Proofs
import IoUring.Bridge

/-!
# IoUring

Lean bindings to liburing.

* `IoUring.Raw`: thin layer, close to 1:1 with liburing.
* `IoUring.Model`: abstract transition system (`RingState`, `Step`) shared by
  the typed layer and proofs.
* `IoUring.Typed`: dependently-typed layer — `Op cap α`, `Fd s`, `PinnedBuffer n s`.
* `IoUring.Proofs`: invariant proofs over `Model` (capacity, CQ, deadlock, teardown).
* `IoUring.Bridge`: proof-carrying operations that update `Ring.state` and return
  `Step` proofs, linking the IO API to the verified model.
-/
