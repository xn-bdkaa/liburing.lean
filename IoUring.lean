import IoUring.Raw
import IoUring.Typed

/-!
# IoUring

Lean bindings to liburing.

* `IoUring.Raw`: thin layer, close to 1:1 with liburing.
* `IoUring.Typed`: dependently-typed layer on top of `Raw` — `Op α` yields
  `Except Errno α`, `Fd` wraps descriptors, errors are an inductive type.
-/
