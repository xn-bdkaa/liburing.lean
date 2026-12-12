import Init.Tactics
import IoUring.Raw
import IoUring.Model
import IoUring.Typed
import IoUring.Proofs

/-!
# IoUring.Bridge — Full Verified API

`VRing s cap` wraps a `Typed.Ring cap` with a ghost-indexed `RingState s`
and an erased `Reachable s` proof. Every verified operation:
1. Computes the abstract transition (pure, via spec functions) → `Step s a s'`
2. Calls the corresponding Typed prep → `Op cap α`
3. Returns `VRing s' cap × Op cap α ×' Step s a s'`

Buffer IDs come from the ghost-state counter `s.nextBufId` (see
`BufIdMonotone`): prep leases `[s.nextBufId]` and bumps the counter, so
disjointness is proved from `bufId_monotone` — no runtime `IO.Ref` needed.
-/

namespace IoUring.Bridge

open IoUring.Model
open IoUring.Typed
open IoUring.Proofs

/-! ## Sealed ghost-indexed ring wrapping a Typed.Ring -/

structure VRing (s : RingState) (cap : Nat) where
  private mk ::
  private typed : Typed.Ring cap
  reachable : Reachable s

/-- An `Op` paired with the ghost buffer ID it leased. `bufId` is a phantom index:
releasing the buffer via `waitReadV` is tied to this op at the type level, so the
leased ID can't be forgotten or swapped for another. -/
structure LeasedOp (cap : Nat) (bufId : Nat) (α : Type) where
  op : Op cap α

def init (entries : UInt32) (flags : UInt32 := 0)
    (_hpow2 : Typed.isPow2 entries.toNat = true := by decide) :
    IO (VRing (RingState.init entries.toNat) entries.toNat) := do
  let typed ← Typed.Ring.wrap entries.toNat (← Raw.Ring.init entries flags)
  return { typed, reachable := .init entries.toNat }

/-! ## Pure spec functions -/

-- Buffer IDs come from the ghost-state counter `s.nextBufId`: `prepReadV`
-- leases `[s.nextBufId]` and `specPrep` bumps the counter.

def specPrep (s : RingState) (n : Nat) (bufIds : List Nat)
    (hphase : s.phase = .open) (hcap : s.sqPending + n + s.inFlight ≤ s.cap)
    (hnodup : bufIds.Nodup) (hbufs : List.Disjoint bufIds (s.pendingBufs ++ s.inFlightBufs))
    (hnew : ∀ b ∈ bufIds, b < s.nextBufId + bufIds.length) :
    { s' : RingState // Step s (.prep n bufIds) s' } :=
  Subtype.mk
    { s with sqPending := s.sqPending + n, pendingBufs := s.pendingBufs ++ bufIds, nextBufId := s.nextBufId + bufIds.length, chainOpen := false }
    (.prep s n bufIds hphase hcap hnodup hbufs hnew)

def specPrepLinked (s : RingState) (n : Nat) (bufIds : List Nat)
    (hphase : s.phase = .open) (hcap : s.sqPending + n + s.inFlight ≤ s.cap)
    (hnodup : bufIds.Nodup) (hbufs : List.Disjoint bufIds (s.pendingBufs ++ s.inFlightBufs))
    (hn : n > 0) (hnew : ∀ b ∈ bufIds, b < s.nextBufId + bufIds.length) :
    { s' : RingState // Step s (.prepLinked n bufIds) s' } :=
  Subtype.mk
    { s with sqPending := s.sqPending + n, pendingBufs := s.pendingBufs ++ bufIds, nextBufId := s.nextBufId + bufIds.length, chainOpen := true }
    (.prepLinked s n bufIds hphase hcap hnodup hbufs hn hnew)

def specReap (s : RingState) (n : Nat) (bufIds : List Nat)
    (hphase : s.phase = .open) (h : n ≤ s.inFlight)
    (hbufs : ∀ b, b ∈ bufIds → b ∈ s.inFlightBufs) :
    { s' : RingState // Step s (.reap n bufIds) s' } :=
  Subtype.mk
    { s with inFlight := s.inFlight - n, inFlightBufs := s.inFlightBufs.filter (· ∉ bufIds) }
    (.reap s n bufIds hphase h hbufs)

def specPrepMultishot (s : RingState) (extra : Nat)
    (hphase : s.phase = .open) (hcap : s.sqPending + 1 + s.inFlight ≤ s.cap)
    (hextra : s.pendingCQEs + extra ≤ s.cap) :
    { s' : RingState // Step s (.prepMultishot extra) s' } :=
  Subtype.mk
    { s with sqPending := s.sqPending + 1, pendingCQEs := s.pendingCQEs + extra, chainOpen := false }
    (.prepMultishot s extra hphase hcap hextra)

def specSubmit (s : RingState) (hphase : s.phase = .open) (hcap : s.sqPending + s.inFlight ≤ s.cap) :
    { s' : RingState // Step s .submit s' } :=
  Subtype.mk
    { s with sqPending := 0, inFlight := s.inFlight + s.sqPending,
             pendingBufs := [], inFlightBufs := s.inFlightBufs ++ s.pendingBufs, chainOpen := false }
    (.submit s hphase hcap)

def specWaitCQE (s : RingState) (bufIds : List Nat)
    (hphase : s.phase = .open) (hwork : s.inFlight + s.pendingCQEs > 0 ∨ s.sqPending > 0)
    (hbufs : ∀ b, b ∈ bufIds → b ∈ s.inFlightBufs ++ s.pendingBufs) :
    { s' : RingState // Step s (.waitCQE bufIds) s' } :=
  Subtype.mk
    { s with sqPending := 0,
             inFlight := if s.pendingCQEs > 0 then s.inFlight + s.sqPending else s.inFlight + s.sqPending - 1,
             pendingBufs := [], pendingCQEs := if s.pendingCQEs > 0 then s.pendingCQEs - 1 else s.pendingCQEs,
             chainOpen := false,
             inFlightBufs := (s.inFlightBufs ++ s.pendingBufs).filter (· ∉ bufIds) }
    (.waitCQE s bufIds hphase hwork hbufs)

def specCloseRing (s : RingState)
    (h : s.sqPending = 0 ∧ s.inFlight = 0 ∧ s.pendingCQEs = 0 ∧ s.phase = .open ∧ s.chainOpen = false) :
    { s' : RingState // Step s .closeRing s' } :=
  Subtype.mk { s with phase := .closed } (.closeRing s h)

/-! ## Verified IO operations -/

/-- Verified read: leases a buffer, preps the read, returns VRing s' + Op + Step proof.
The buffer ID is `s.nextBufId` from the ghost state; disjointness from all
leased buffers follows from `bufId_monotone`. -/
def prepReadV {s : RingState} {cap : Nat} (r : VRing s cap) (fd : Fd .open) (len : Nat) (offset : UInt64)
    (hphase : s.phase = .open := by rfl)
    (hcap : s.sqPending + 1 + s.inFlight ≤ s.cap := by first | decide | omega) :
    IO (Σ' (s' : RingState), Σ' (bufId : Nat), VRing s' cap × LeasedOp cap bufId ByteArray ×' Step s (.prep 1 [bufId]) s') := do
  let bufId := s.nextBufId
  have hnew : ∀ b ∈ [bufId], b < s.nextBufId + [bufId].length := by
    intro b hb
    simp only [List.mem_singleton] at hb
    subst hb
    simp only [List.length_cons, List.length_nil, Nat.zero_add]
    omega
  have hdisj : List.Disjoint [bufId] (s.pendingBufs ++ s.inFlightBufs) := by
    intro x hx hmem
    simp only [List.mem_singleton] at hx
    subst hx
    have hlt := bufId_monotone s r.reachable bufId hmem
    omega
  let ⟨s', hstep⟩ := specPrep s 1 [bufId] hphase hcap (by simp) hdisj hnew
  let op ← r.typed.prepRead fd len offset
  -- Sync the runtime state ref
  r.typed.state.set s'
  return ⟨s', bufId, { typed := r.typed, reachable := .step r.reachable hstep }, { op }, hstep⟩

/-- Shared body for verified preps that lease no buffer: prep one SQE, run the
typed prep, sync the ghost state. -/
private def prepNoBufV {s : RingState} {cap : Nat} {α : Type} (r : VRing s cap)
    (prep : Typed.Ring cap → IO (Op cap α))
    (hphase : s.phase = .open)
    (hcap : s.sqPending + 1 + s.inFlight ≤ s.cap) :
    IO (Σ' (s' : RingState), VRing s' cap × Op cap α ×' Step s (.prep 1 []) s') := do
  let ⟨s', hstep⟩ := specPrep s 1 [] hphase hcap (by simp) (by intro x hx; simp at hx)
    (by intro x hx; simp at hx)
  let op ← prep r.typed
  r.typed.state.set s'
  return ⟨s', { typed := r.typed, reachable := .step r.reachable hstep }, op, hstep⟩

/-- Verified write. -/
def prepWriteV {s : RingState} {cap : Nat} (r : VRing s cap) (fd : Fd .open) (data : ByteArray) (offset : UInt64)
    (hphase : s.phase = .open := by rfl)
    (hcap : s.sqPending + 1 + s.inFlight ≤ s.cap := by first | decide | omega) :
    IO (Σ' (s' : RingState), VRing s' cap × Op cap Nat ×' Step s (.prep 1 []) s') :=
  prepNoBufV r (fun t => t.prepWrite fd data offset) hphase hcap

/-- Verified openat. -/
def prepOpenatV {s : RingState} {cap : Nat} (r : VRing s cap) (dirFd : Fd .open) (path : String)
    (flags mode : UInt32)
    (hphase : s.phase = .open := by rfl)
    (hcap : s.sqPending + 1 + s.inFlight ≤ s.cap := by first | decide | omega) :
    IO (Σ' (s' : RingState), VRing s' cap × Op cap (Fd .open) ×' Step s (.prep 1 []) s') :=
  prepNoBufV r (fun t => t.prepOpenat dirFd path flags mode) hphase hcap

/-- Verified close of an fd. -/
def prepCloseFdV {s : RingState} {cap : Nat} (r : VRing s cap) (fd : Fd .open)
    (hphase : s.phase = .open := by rfl)
    (hcap : s.sqPending + 1 + s.inFlight ≤ s.cap := by first | decide | omega) :
    IO (Σ' (s' : RingState), VRing s' cap × Op cap (Fd .closed) ×' Step s (.prep 1 []) s') :=
  prepNoBufV r (fun t => t.prepClose fd) hphase hcap

def prepNopV {s : RingState} {cap : Nat} (r : VRing s cap) (userData : UInt64 := 0)
    (hphase : s.phase = .open := by rfl)
    (hcap : s.sqPending + 1 + s.inFlight ≤ s.cap := by first | decide | omega) :
    IO (Σ' (s' : RingState), VRing s' cap × Op cap Unit ×' Step s (.prep 1 []) s') :=
  prepNoBufV r (fun t => t.prepNop userData) hphase hcap

/-! ### Linked preps (`prepLinked`, chain stays open) -/

/-- Shared body for verified linked preps that lease no buffer (chainOpen := true). -/
private def prepLinkedNoBufV {s : RingState} {cap : Nat} {α : Type} (r : VRing s cap)
    (prep : Typed.Ring cap → IO (Op cap α))
    (hphase : s.phase = .open)
    (hcap : s.sqPending + 1 + s.inFlight ≤ s.cap) :
    IO (Σ' (s' : RingState), VRing s' cap × Op cap α ×' Step s (.prepLinked 1 []) s') := do
  let ⟨s', hstep⟩ := specPrepLinked s 1 [] hphase hcap (by simp) (by intro x hx; simp at hx)
    (by omega) (by intro x hx; simp at hx)
  let op ← prep r.typed
  r.typed.state.set s'
  return ⟨s', { typed := r.typed, reachable := .step r.reachable hstep }, op, hstep⟩

/-- Verified linked nop (IOSQE_IO_LINK; the chain closes on the next plain prep/submit). -/
def prepNopLinkedV {s : RingState} {cap : Nat} (r : VRing s cap) (userData : UInt64 := 0)
    (hphase : s.phase = .open := by rfl)
    (hcap : s.sqPending + 1 + s.inFlight ≤ s.cap := by first | decide | omega) :
    IO (Σ' (s' : RingState), VRing s' cap × Op cap Unit ×' Step s (.prepLinked 1 []) s') :=
  prepLinkedNoBufV r (fun t => t.prepNopLinked userData) hphase hcap

/-- Verified linked write. -/
def prepWriteLinkedV {s : RingState} {cap : Nat} (r : VRing s cap) (fd : Fd .open)
    (data : ByteArray) (offset : UInt64)
    (hphase : s.phase = .open := by rfl)
    (hcap : s.sqPending + 1 + s.inFlight ≤ s.cap := by first | decide | omega) :
    IO (Σ' (s' : RingState), VRing s' cap × Op cap Nat ×' Step s (.prepLinked 1 []) s') :=
  prepLinkedNoBufV r (fun t => t.prepWriteLinked fd data offset) hphase hcap

/-- Verified linked close of an fd. -/
def prepCloseFdLinkedV {s : RingState} {cap : Nat} (r : VRing s cap) (fd : Fd .open)
    (hphase : s.phase = .open := by rfl)
    (hcap : s.sqPending + 1 + s.inFlight ≤ s.cap := by first | decide | omega) :
    IO (Σ' (s' : RingState), VRing s' cap × Op cap (Fd .closed) ×' Step s (.prepLinked 1 []) s') :=
  prepLinkedNoBufV r (fun t => t.prepCloseLinked fd) hphase hcap

/-! ### Vectored I/O (readv / writev) — one ghost buffer lease per iovec -/

/-- Verified `readv`: leases `List.range' s.nextBufId n` (one buffer per iovec),
preps a vectored read. -/
def readvV {s : RingState} {cap : Nat} (r : VRing s cap) (fd : Fd .open) (lens : Array UInt32)
    (offset : UInt64)
    (hphase : s.phase = .open := by rfl)
    (hcap : s.sqPending + lens.size + s.inFlight ≤ s.cap := by first | decide | omega) :
    IO (Σ' (s' : RingState), Σ' (bufIds : List Nat), VRing s' cap × Op cap (Array ByteArray) ×'
        Step s (.prep lens.size bufIds) s') := do
  let n := lens.size
  let bufIds := List.range' s.nextBufId n
  have hlen : bufIds.length = n := List.length_range'
  have hnodup : bufIds.Nodup := List.nodup_range'
  have hnew : ∀ b ∈ bufIds, b < s.nextBufId + bufIds.length := by
    intro b hb
    rw [List.mem_range'_1] at hb
    rw [hlen]
    omega
  have hdisj : List.Disjoint bufIds (s.pendingBufs ++ s.inFlightBufs) := by
    intro x hx hmem
    rw [List.mem_range'_1] at hx
    have hlt := bufId_monotone s r.reachable x hmem
    omega
  let ⟨s', hstep⟩ := specPrep s n bufIds hphase hcap hnodup hdisj hnew
  let op ← r.typed.prepReadv fd lens offset
  r.typed.state.set s'
  return ⟨s', bufIds, { typed := r.typed, reachable := .step r.reachable hstep }, op, hstep⟩

/-- Verified `writev`: vectored write, no buffer leases. -/
def writevV {s : RingState} {cap : Nat} (r : VRing s cap) (fd : Fd .open) (bufs : Array ByteArray)
    (offset : UInt64)
    (hphase : s.phase = .open := by rfl)
    (hcap : s.sqPending + bufs.size + s.inFlight ≤ s.cap := by first | decide | omega) :
    IO (Σ' (s' : RingState), VRing s' cap × Op cap Nat ×' Step s (.prep bufs.size []) s') := do
  let ⟨s', hstep⟩ := specPrep s bufs.size [] hphase hcap (by simp) (by intro x hx; simp at hx)
    (by intro x hx; simp at hx)
  let op ← r.typed.prepWritev fd bufs offset
  r.typed.state.set s'
  return ⟨s', { typed := r.typed, reachable := .step r.reachable hstep }, op, hstep⟩

/-! ### Reap -/

/-- Verified reap of `n` completions, releasing `bufIds` from the in-flight set. -/
def reapV {s : RingState} {cap : Nat} (r : VRing s cap) (n : Nat) (bufIds : List Nat := [])
    (hphase : s.phase = .open := by rfl)
    (h : n ≤ s.inFlight)
    (hbufs : ∀ b, b ∈ bufIds → b ∈ s.inFlightBufs := by simp) :
    IO (Σ' (s' : RingState), VRing s' cap ×' Step s (.reap n bufIds) s') := do
  let ⟨s', hstep⟩ := specReap s n bufIds hphase h hbufs
  r.typed.state.set s'
  return ⟨s', { typed := r.typed, reachable := .step r.reachable hstep }, hstep⟩

def submitV {s : RingState} {cap : Nat} (r : VRing s cap) (hphase : s.phase = .open := by rfl) :
    IO (Σ' (s' : RingState), VRing s' cap ×' Step s .submit s') := do
  have hcap : s.sqPending + s.inFlight ≤ s.cap := capacity_invariant s r.reachable
  let ⟨s', hstep⟩ := specSubmit s hphase hcap
  let _ ← r.typed.submit
  r.typed.state.set s'
  return ⟨s', { typed := r.typed, reachable := .step r.reachable hstep }, hstep⟩

/-- Verified waitCQE: releases the given buffer IDs back to owned. -/
def waitCQEV {s : RingState} {cap : Nat} (r : VRing s cap) (bufIds : List Nat := [])
    (hphase : s.phase = .open := by rfl)
    (hwork : s.inFlight + s.pendingCQEs > 0 ∨ s.sqPending > 0 := by omega)
    (hbufs : ∀ b, b ∈ bufIds → b ∈ s.inFlightBufs ++ s.pendingBufs := by simp) :
    IO (Σ' (s' : RingState), Raw.Cqe × VRing s' cap ×' Step s (.waitCQE bufIds) s') := do
  let ⟨s', hstep⟩ := specWaitCQE s bufIds hphase hwork hbufs
  -- Step.waitCQE is submit-and-wait: flush pending SQEs, then reap one CQE.
  -- io_uring_wait_cqe alone would never see unsubmitted SQEs (deadlock).
  let cqe ← r.typed.raw.run1
  r.typed.state.set s'
  return ⟨s', cqe, { typed := r.typed, reachable := .step r.reachable hstep }, hstep⟩

/-- Verified wait that releases the buffer leased by a `LeasedOp`: waits for *this*
op's completion — `Op.wait` loops until a CQE with `cqe.opId == lop.op.opId` arrives,
buffering out-of-order completions in the ring's pending queue, so a mismatched CQE
can never release the lease — then releases `[bufId]` in the ghost state. The
precondition `bufId ∈ s.inFlightBufs ++ s.pendingBufs` ties the release to the lease. -/
def waitReadV {s : RingState} {cap : Nat} {bufId : Nat} (r : VRing s cap)
    (lop : LeasedOp cap bufId ByteArray)
    (hphase : s.phase = .open := by rfl)
    (hwork : s.inFlight + s.pendingCQEs > 0 ∨ s.sqPending > 0 := by omega)
    (hbuf : bufId ∈ s.inFlightBufs ++ s.pendingBufs) :
    IO (Σ' (s' : RingState), Except Errno ByteArray × VRing s' cap ×' Step s (.waitCQE [bufId]) s') := do
  let ⟨s', hstep⟩ := specWaitCQE s [bufId] hphase hwork (fun b hb => by
    simp only [List.mem_singleton] at hb; subst hb; exact hbuf)
  let res ← lop.op.wait
  r.typed.state.set s'
  return ⟨s', res, { typed := r.typed, reachable := .step r.reachable hstep }, hstep⟩

def closeRingV {s : RingState} {cap : Nat} (r : VRing s cap)
    (h : s.sqPending = 0 ∧ s.inFlight = 0 ∧ s.pendingCQEs = 0 ∧ s.phase = .open ∧ s.chainOpen = false := by
      simp [RingState.init]) :
    IO (Σ' (s' : RingState), VRing s' cap ×' Step s .closeRing s') := do
  let ⟨s', hstep⟩ := specCloseRing s h
  -- Actually tear down the kernel ring (fd + mmap'd rings), not just the ghost state.
  let _ ← r.typed.raw.close
  r.typed.state.set s'
  return ⟨s', { typed := r.typed, reachable := .step r.reachable hstep }, hstep⟩

/-! ## Invariants -/

theorem vring_capacity {s : RingState} {cap : Nat} (r : VRing s cap) : CapacityInvariant s :=
  capacity_invariant s r.reachable

theorem vring_cq {s : RingState} {cap : Nat} (r : VRing s cap) : CQInvariant s :=
  cq_invariant s r.reachable

/-! ## Indexed monad -/

def RingM (s s' : RingState) (cap : Nat) (α : Type) : Type :=
  VRing s cap → IO (α × VRing s' cap)

namespace RingM

def pure {s : RingState} {cap : Nat} (a : α) : RingM s s cap α := fun r => return ⟨a, r⟩

def bind {s₁ s₂ s₃ : RingState} {cap : Nat} (m : RingM s₁ s₂ cap α) (f : α → RingM s₂ s₃ cap β) :
    RingM s₁ s₃ cap β :=
  fun r₁ => do let ⟨a, r₂⟩ ← m r₁; f a r₂

scoped infixl:55 " >>= " => RingM.bind

/-- Heterogeneous sequencing (indexed bind): `m : RingM s₁ s₂` then `f : α → RingM s₂ s₃`
gives `RingM s₁ s₃`, so `m >>= fun a => ... >>= ...` chains sessions whose ghost state
changes at every step (init → prepped → submitted → reaped → closed). Core Lean has no
indexed `do`/`let!`, so multi-step sessions are written with `>>=` chains. -/
def seq {s₁ s₂ s₃ : RingState} {cap : Nat} {α β : Type}
    (m : RingM s₁ s₂ cap α) (f : α → RingM s₂ s₃ cap β) : RingM s₁ s₃ cap β := bind m f

/-- Fixed-index `RingM s s cap` is a plain monad, so `do`-notation works for
programs that return to the same ghost state. -/
instance instFunctor {s : RingState} {cap : Nat} : Functor (RingM s s cap) where
  map f m := RingM.bind m (fun a => RingM.pure (f a))
instance instApplicative {s : RingState} {cap : Nat} : Applicative (RingM s s cap) where
  pure := RingM.pure
  seq f g := RingM.bind f (fun h => RingM.bind (g ()) (fun a => RingM.pure (h a)))
instance instBind {s : RingState} {cap : Nat} : Bind (RingM s s cap) where
  bind m f := RingM.bind m (fun a => f a)
instance {s : RingState} {cap : Nat} : Monad (RingM s s cap) :=
  { toApplicative := instApplicative, toBind := instBind }

/-- Run a verified session ending in a closed ring. -/
def withRing (entries : UInt32) (flags : UInt32 := 0)
    (_hpow2 : Typed.isPow2 entries.toNat = true := by decide)
    (sEnd : RingState) (hclosed : sEnd.phase = .closed)
    (prog : RingM (RingState.init entries.toNat) sEnd entries.toNat α) : IO α := do
  let r₀ ← init entries flags _hpow2
  let ⟨res, _⟩ ← prog r₀
  return res

/-- Like `withRing`, but closes the kernel ring immediately on error (and as an
idempotent no-op on success if the session already ran `closeRingV`) instead of
waiting for the GC finalizer. -/
def bracketRing (entries : UInt32) (flags : UInt32 := 0)
    (_hpow2 : Typed.isPow2 entries.toNat = true := by decide)
    (sEnd : RingState) (hclosed : sEnd.phase = .closed)
    (prog : RingM (RingState.init entries.toNat) sEnd entries.toNat α) : IO α := do
  let r₀ ← init entries flags _hpow2
  try
    let ⟨res, _⟩ ← prog r₀
    let _ ← r₀.typed.raw.close
    return res
  catch e =>
    let _ ← r₀.typed.raw.close
    throw e

end RingM

/-! ## Verified session combinators -/

/-- Verified read of `len` bytes at `offset`: `prepReadV → submitV → waitCQEV [bufId]`
in one call, returning the final state, the leased `bufId`, the final ring, the raw
CQE, and all three step proofs. -/
def readFileAtV {s : RingState} {cap : Nat} (r : VRing s cap) (fd : Fd .open) (len : Nat)
    (offset : UInt64)
    (hphase : s.phase = .open := by rfl)
    (hcap : s.sqPending + 1 + s.inFlight ≤ s.cap := by first | decide | omega) :
    IO (Σ' (s₃ : RingState), Σ' (bufId : Nat), VRing s₃ cap × Except Errno ByteArray ×
        Σ' (s₁ : RingState), Σ' (s₂ : RingState),
          Step s (.prep 1 [bufId]) s₁ ×' Step s₁ .submit s₂ ×' Step s₂ (.waitCQE [bufId]) s₃) := do
  let ⟨s₁, bufId, r₁, lop, st₁⟩ ← prepReadV r fd len offset hphase hcap
  have hp₁ : s₁.phase = .open := step_target_open st₁ (by simp)
  let ⟨s₂, r₂, st₂⟩ ← submitV r₁ hp₁
  have hp₂ : s₂.phase = .open := step_target_open st₂ (by simp)
  have ⟨_hsq0, hfl, hpb, hib⟩ := submit_state st₂
  have hsq₁ := prep_sqPending st₁
  have hw : s₂.inFlight + s₂.pendingCQEs > 0 ∨ s₂.sqPending > 0 := by left; omega
  have hb : bufId ∈ s₂.inFlightBufs ++ s₂.pendingBufs := by
    simp only [hpb, hib, prep_pendingBufs st₁]; simp
  let ⟨s₃, res, r₃, st₃⟩ ← waitReadV r₂ lop hp₂ hw hb
  return ⟨s₃, bufId, r₃, res, s₁, s₂, st₁, st₂, st₃⟩

/-- Verified write of `data` at `offset`: `prepWriteV → submitV → waitCQEV []` in one call. -/
def writeFileAtV {s : RingState} {cap : Nat} (r : VRing s cap) (fd : Fd .open) (data : ByteArray)
    (offset : UInt64)
    (hphase : s.phase = .open := by rfl)
    (hcap : s.sqPending + 1 + s.inFlight ≤ s.cap := by first | decide | omega) :
    IO (Σ' (s₃ : RingState), VRing s₃ cap × Raw.Cqe ×
        Σ' (s₁ : RingState), Σ' (s₂ : RingState),
          Step s (.prep 1 []) s₁ ×' Step s₁ .submit s₂ ×' Step s₂ (.waitCQE []) s₃) := do
  let ⟨s₁, r₁, _op, st₁⟩ ← prepWriteV r fd data offset hphase hcap
  have hp₁ : s₁.phase = .open := step_target_open st₁ (by simp)
  let ⟨s₂, r₂, st₂⟩ ← submitV r₁ hp₁
  have hp₂ : s₂.phase = .open := step_target_open st₂ (by simp)
  have ⟨_hsq0, hfl, _hpb, _hib⟩ := submit_state st₂
  have hsq₁ := prep_sqPending st₁
  have hw : s₂.inFlight + s₂.pendingCQEs > 0 ∨ s₂.sqPending > 0 := by left; omega
  let ⟨s₃, cqe, r₃, st₃⟩ ← waitCQEV r₂ [] hp₂ hw (by simp)
  return ⟨s₃, r₃, cqe, s₁, s₂, st₁, st₂, st₃⟩

end IoUring.Bridge
