import Init.Tactics
import IoUring.Raw

/-!
# IoUring.Model

Abstract model of an io_uring ring, shared by `IoUring.Typed` (runtime state
tracking) and `IoUring.Proofs` (invariant proofs). Pure `Prop` — no FFI, no IO.

## Actions

* `prep n bufIds` — queue n SQEs with buffer leases
* `prepLinked n bufIds` — queue n SQEs with IOSQE_IO_LINK on all of them (chain stays
  open: `chainOpen := true`, closed by a subsequent `prep` or `submit`)
* `submit` — submit all pending
* `reap n bufIds` — reap n completions, release their buffers
* `waitCQE bufIds` — submit-and-wait for one CQE
* `prepMultishot extra` — one SQE producing 1+extra completions
* `closeRing` — destroy the ring (requires idle)
-/

namespace IoUring.Model

def List.Disjoint (l₁ l₂ : List Nat) : Prop := ∀ x, x ∈ l₁ → x ∉ l₂

inductive Phase where
  | open | closed
  deriving Repr, BEq, Inhabited

structure RingState where
  cap : Nat
  sqPending : Nat
  inFlight : Nat
  pendingCQEs : Nat
  pendingBufs : List Nat
  inFlightBufs : List Nat
  nextBufId : Nat         -- fresh buffer IDs: all leased IDs are < nextBufId
  chainOpen : Bool       -- last prep had ioLink set
  phase : Phase
  deriving Repr

def RingState.init (cap : Nat) : RingState :=
  { cap, sqPending := 0, inFlight := 0, pendingCQEs := 0,
    pendingBufs := [], inFlightBufs := [], nextBufId := 0,
    chainOpen := false, phase := .open }

inductive Action where
  | prep (n : Nat) (bufIds : List Nat := [])
  | prepLinked (n : Nat) (bufIds : List Nat := [])
  | submit
  | reap (n : Nat) (bufIds : List Nat := [])
  | waitCQE (bufIds : List Nat := [])
  | prepMultishot (extraCQEs : Nat)
  | closeRing
  deriving Repr

inductive Step : RingState → Action → RingState → Prop where
  -- `n` is the number of SQEs queued; `bufIds` the leased buffer IDs. Their lengths
  -- are deliberately unlinked: vectored ops (readv/writev) lease one buffer per
  -- SQE, single-buffer ops lease one per call. A plain `prep` closes any open
  -- chain (chainOpen := false), matching the shim's chain_open = last SQE had LINK.
  | prep (s : RingState) (n : Nat) (bufIds : List Nat)
      (hphase : s.phase = .open)
      (hcap : s.sqPending + n + s.inFlight ≤ s.cap)
      (hnodup : bufIds.Nodup)
      (hbufs : List.Disjoint bufIds (s.pendingBufs ++ s.inFlightBufs))
      (hnew : ∀ b ∈ bufIds, b < s.nextBufId + bufIds.length) :
      Step s (.prep n bufIds) { s with
        sqPending := s.sqPending + n
        pendingBufs := s.pendingBufs ++ bufIds
        nextBufId := s.nextBufId + bufIds.length
        chainOpen := false }
  | prepLinked (s : RingState) (n : Nat) (bufIds : List Nat)
      (hphase : s.phase = .open)
      (hcap : s.sqPending + n + s.inFlight ≤ s.cap)
      (hnodup : bufIds.Nodup)
      (hbufs : List.Disjoint bufIds (s.pendingBufs ++ s.inFlightBufs))
      (hn : n > 0)
      (hnew : ∀ b ∈ bufIds, b < s.nextBufId + bufIds.length) :
      Step s (.prepLinked n bufIds) { s with
        sqPending := s.sqPending + n
        pendingBufs := s.pendingBufs ++ bufIds
        nextBufId := s.nextBufId + bufIds.length
        chainOpen := true }
  | submit (s : RingState)
      (hphase : s.phase = .open)
      (hcap : s.sqPending + s.inFlight ≤ s.cap) :
      Step s .submit { s with
        sqPending := 0
        inFlight := s.inFlight + s.sqPending
        pendingBufs := []
        inFlightBufs := s.inFlightBufs ++ s.pendingBufs
        chainOpen := false }
  | reap (s : RingState) (n : Nat) (bufIds : List Nat)
      (hphase : s.phase = .open)
      (h : n ≤ s.inFlight)
      (hbufs : ∀ b, b ∈ bufIds → b ∈ s.inFlightBufs) :
      Step s (.reap n bufIds) { s with
        inFlight := s.inFlight - n
        inFlightBufs := s.inFlightBufs.filter (· ∉ bufIds) }
  | waitCQE (s : RingState) (bufIds : List Nat)
      (hphase : s.phase = .open)
      (h : s.inFlight + s.pendingCQEs > 0 ∨ s.sqPending > 0)
      -- waitCQE flushes pendingBufs too, so leased buffers may come from either list
      (hbufs : ∀ b, b ∈ bufIds → b ∈ s.inFlightBufs ++ s.pendingBufs) :
      Step s (.waitCQE bufIds) { s with
        sqPending := 0
        -- Reaping an already-posted multishot CQE (pendingCQEs > 0) retires that
        -- completion only; otherwise one of the just-submitted SQEs completes.
        inFlight := if s.pendingCQEs > 0 then s.inFlight + s.sqPending
                    else s.inFlight + s.sqPending - 1
        pendingBufs := []
        pendingCQEs := if s.pendingCQEs > 0 then s.pendingCQEs - 1 else s.pendingCQEs
        inFlightBufs := (s.inFlightBufs ++ s.pendingBufs).filter (· ∉ bufIds)
        chainOpen := false }
  | prepMultishot (s : RingState) (extra : Nat)
      (hphase : s.phase = .open)
      (hcap : s.sqPending + 1 + s.inFlight ≤ s.cap)
      -- Keep pendingCQEs ≤ cap so that inFlight + pendingCQEs ≤ 2*cap (CQ ring size)
      (hextra : s.pendingCQEs + extra ≤ s.cap) :
      Step s (.prepMultishot extra) { s with
        sqPending := s.sqPending + 1
        pendingCQEs := s.pendingCQEs + extra
        chainOpen := false }
  | closeRing (s : RingState)
      (h : s.sqPending = 0 ∧ s.inFlight = 0 ∧ s.pendingCQEs = 0 ∧ s.phase = .open ∧ s.chainOpen = false) :
      Step s .closeRing { s with phase := .closed }

/-- Every leased buffer ID is below the ring's `nextBufId` counter. -/
def BufIdMonotone (s : RingState) : Prop :=
  ∀ b ∈ s.pendingBufs ++ s.inFlightBufs, b < s.nextBufId

/-- No two leased buffers in the ring share an ID. -/
def AllBufsNodup (s : RingState) : Prop := (s.pendingBufs ++ s.inFlightBufs).Nodup

inductive Reachable : RingState → Prop where
  | init (cap : Nat) : Reachable (RingState.init cap)
  | step {s a s'} : Reachable s → Step s a s' → Reachable s'

end IoUring.Model
