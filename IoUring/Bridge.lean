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

def init (entries : UInt32) (flags : UInt32 := 0) :
    IO (VRing (RingState.init entries.toNat) entries.toNat) := do
  let typed ← Typed.Ring.wrap entries.toNat (← Raw.Ring.init entries flags)
  return { typed, reachable := .init entries.toNat }

/-! ## Pure spec functions -/

-- Buffer IDs come from the ghost-state counter `s.nextBufId`: `prepReadV`
-- leases `[s.nextBufId]` and `specPrep` bumps the counter.

def specPrep (s : RingState) (n : Nat) (bufIds : List Nat)
    (hphase : s.phase = .open) (hcap : s.sqPending + n + s.inFlight ≤ s.cap)
    (hnodup : bufIds.Nodup) (hbufs : List.Disjoint bufIds (s.pendingBufs ++ s.inFlightBufs))
    (hchain : s.chainOpen = false)
    (hnew : ∀ b ∈ bufIds, b < s.nextBufId + bufIds.length) :
    { s' : RingState // Step s (.prep n bufIds) s' } :=
  Subtype.mk
    { s with sqPending := s.sqPending + n, pendingBufs := s.pendingBufs ++ bufIds, nextBufId := s.nextBufId + bufIds.length, chainOpen := false }
    (.prep s n bufIds hphase hcap hnodup hbufs hchain hnew)

def specSubmit (s : RingState) (hphase : s.phase = .open) (hcap : s.sqPending + s.inFlight ≤ s.cap) :
    { s' : RingState // Step s .submit s' } :=
  Subtype.mk
    { s with sqPending := 0, inFlight := s.inFlight + s.sqPending,
             pendingBufs := [], inFlightBufs := s.inFlightBufs ++ s.pendingBufs, chainOpen := false }
    (.submit s hphase hcap)

def specWaitCQE (s : RingState) (bufIds : List Nat)
    (hphase : s.phase = .open) (hwork : s.inFlight + s.pendingCQEs > 0 ∨ s.sqPending > 0)
    (hbufs : ∀ b, b ∈ bufIds → b ∈ s.inFlightBufs) :
    { s' : RingState // Step s (.waitCQE bufIds) s' } :=
  Subtype.mk
    { s with sqPending := 0, inFlight := s.inFlight + s.sqPending - 1,
             pendingBufs := [], chainOpen := false,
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
    (hchain : s.chainOpen = false := by rfl)
    (hcap : s.sqPending + 1 + s.inFlight ≤ s.cap := by
      have h := capacity_invariant s r.reachable; omega) :
    IO (Σ' (s' : RingState), Σ' (bufId : Nat), VRing s' cap × Op cap ByteArray ×' Step s (.prep 1 [bufId]) s') := do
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
  let ⟨s', hstep⟩ := specPrep s 1 [bufId] hphase hcap (by simp) hdisj hchain hnew
  let op ← r.typed.prepRead fd len offset
  -- Sync the runtime state ref
  r.typed.state.set s'
  return ⟨s', bufId, { typed := r.typed, reachable := .step r.reachable hstep }, op, hstep⟩

/-- Verified write. -/
def prepWriteV {s : RingState} {cap : Nat} (r : VRing s cap) (fd : Fd .open) (data : ByteArray) (offset : UInt64)
    (hphase : s.phase = .open := by rfl)
    (hchain : s.chainOpen = false := by rfl)
    (hcap : s.sqPending + 1 + s.inFlight ≤ s.cap := by
      have h := capacity_invariant s r.reachable; omega) :
    IO (Σ' (s' : RingState), VRing s' cap × Op cap Nat ×' Step s (.prep 1 []) s') := do
  let ⟨s', hstep⟩ := specPrep s 1 [] hphase hcap (by simp) (by intro x hx; simp at hx) hchain
    (by intro x hx; simp at hx)
  let op ← r.typed.prepWrite fd data offset
  r.typed.state.set s'
  return ⟨s', { typed := r.typed, reachable := .step r.reachable hstep }, op, hstep⟩

/-- Verified openat. -/
def prepOpenatV {s : RingState} {cap : Nat} (r : VRing s cap) (dirFd : Fd .open) (path : String)
    (flags mode : UInt32)
    (hphase : s.phase = .open := by rfl)
    (hchain : s.chainOpen = false := by rfl)
    (hcap : s.sqPending + 1 + s.inFlight ≤ s.cap := by
      have h := capacity_invariant s r.reachable; omega) :
    IO (Σ' (s' : RingState), VRing s' cap × Op cap (Fd .open) ×' Step s (.prep 1 []) s') := do
  let ⟨s', hstep⟩ := specPrep s 1 [] hphase hcap (by simp) (by intro x hx; simp at hx) hchain
    (by intro x hx; simp at hx)
  let op ← r.typed.prepOpenat dirFd path flags mode
  r.typed.state.set s'
  return ⟨s', { typed := r.typed, reachable := .step r.reachable hstep }, op, hstep⟩

/-- Verified close of an fd. -/
def prepCloseFdV {s : RingState} {cap : Nat} (r : VRing s cap) (fd : Fd .open)
    (hphase : s.phase = .open := by rfl)
    (hchain : s.chainOpen = false := by rfl)
    (hcap : s.sqPending + 1 + s.inFlight ≤ s.cap := by
      have h := capacity_invariant s r.reachable; omega) :
    IO (Σ' (s' : RingState), VRing s' cap × Op cap (Fd .closed) ×' Step s (.prep 1 []) s') := do
  let ⟨s', hstep⟩ := specPrep s 1 [] hphase hcap (by simp) (by intro x hx; simp at hx) hchain
    (by intro x hx; simp at hx)
  let op ← r.typed.prepClose fd
  r.typed.state.set s'
  return ⟨s', { typed := r.typed, reachable := .step r.reachable hstep }, op, hstep⟩

def prepNopV {s : RingState} {cap : Nat} (r : VRing s cap) (userData : UInt64 := 0)
    (hphase : s.phase = .open := by rfl)
    (hchain : s.chainOpen = false := by rfl)
    (hcap : s.sqPending + 1 + s.inFlight ≤ s.cap := by
      have h := capacity_invariant s r.reachable; omega) :
    IO (Σ' (s' : RingState), VRing s' cap × Op cap Unit ×' Step s (.prep 1 []) s') := do
  let ⟨s', hstep⟩ := specPrep s 1 [] hphase hcap (by simp) (by intro x hx; simp at hx) hchain
    (by intro x hx; simp at hx)
  let op ← r.typed.prepNop userData
  r.typed.state.set s'
  return ⟨s', { typed := r.typed, reachable := .step r.reachable hstep }, op, hstep⟩

def submitV {s : RingState} {cap : Nat} (r : VRing s cap) (hphase : s.phase = .open) :
    IO (Σ' (s' : RingState), VRing s' cap ×' Step s .submit s') := do
  have hcap : s.sqPending + s.inFlight ≤ s.cap := capacity_invariant s r.reachable
  let ⟨s', hstep⟩ := specSubmit s hphase hcap
  let _ ← r.typed.submit
  r.typed.state.set s'
  return ⟨s', { typed := r.typed, reachable := .step r.reachable hstep }, hstep⟩

/-- Verified waitCQE: releases the given buffer IDs back to owned. -/
def waitCQEV {s : RingState} {cap : Nat} (r : VRing s cap) (bufIds : List Nat := [])
    (hphase : s.phase = .open)
    (hwork : s.inFlight + s.pendingCQEs > 0 ∨ s.sqPending > 0 := by omega)
    (hbufs : ∀ b, b ∈ bufIds → b ∈ s.inFlightBufs := by simp) :
    IO (Σ' (s' : RingState), Raw.Cqe × VRing s' cap ×' Step s (.waitCQE bufIds) s') := do
  let ⟨s', hstep⟩ := specWaitCQE s bufIds hphase hwork hbufs
  let cqe ← r.typed.raw.waitCqe
  r.typed.state.set s'
  return ⟨s', cqe, { typed := r.typed, reachable := .step r.reachable hstep }, hstep⟩

def closeRingV {s : RingState} {cap : Nat} (r : VRing s cap)
    (h : s.sqPending = 0 ∧ s.inFlight = 0 ∧ s.pendingCQEs = 0 ∧ s.phase = .open ∧ s.chainOpen = false) :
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

/-- Run a verified session ending in a closed ring. -/
def withRing (entries : UInt32) (flags : UInt32 := 0)
    (sEnd : RingState) (hclosed : sEnd.phase = .closed)
    (prog : RingM (RingState.init entries.toNat) sEnd entries.toNat α) : IO α := do
  let r₀ ← init entries flags
  let ⟨res, _⟩ ← prog r₀
  return res

end RingM

end IoUring.Bridge
