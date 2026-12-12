import Init.Tactics
import IoUring.Model

/-!
# IoUring.Proofs

Invariant proofs over `IoUring.Model`. All arithmetic discharged with `omega`.
-/

namespace IoUring.Proofs

open IoUring.Model

def CapacityInvariant (s : RingState) : Prop :=
  s.sqPending + s.inFlight ≤ s.cap

theorem capacity_preserved {s a s'} (hstep : Step s a s') (hinv : CapacityInvariant s) :
    CapacityInvariant s' := by
  induction hstep with
  | prep _ _ _ hcap _ _ _ => simp [CapacityInvariant]; omega
  | prepLinked _ _ _ hcap _ _ _ _ => simp [CapacityInvariant]; omega
  | submit _ hcap => simp [CapacityInvariant] at hinv ⊢; omega
  | reap _ _ _ hle _ => simp [CapacityInvariant] at hinv ⊢; omega
  | waitCQE _ _ _ _ => simp only [CapacityInvariant] at hinv ⊢; split <;> omega
  | prepMultishot _ _ hcap _ => simp [CapacityInvariant] at hinv ⊢; omega
  | closeRing h => simp [CapacityInvariant] at hinv ⊢; exact hinv

theorem capacity_invariant (s : RingState) (hr : Reachable s) : CapacityInvariant s := by
  induction hr with
  | init cap => simp [CapacityInvariant, RingState.init]
  | step _ hstep ih => exact capacity_preserved hstep ih

/-- CQ ring bound: outstanding completions (in-flight SQEs plus already-posted
multishot CQEs) never exceed the default CQ size `2 * cap`. -/
def CQInvariant (s : RingState) : Prop :=
  s.inFlight + s.pendingCQEs ≤ 2 * s.cap

/-- Posted multishot completions alone never exceed the SQ size. -/
theorem pendingCQEs_bound_preserved {s a s'} (hstep : Step s a s') (h : s.pendingCQEs ≤ s.cap) :
    s'.pendingCQEs ≤ s'.cap := by
  induction hstep with
  | prepMultishot _ _ _ hextra => simpa using hextra
  | waitCQE _ _ _ _ => by_cases h' : s.pendingCQEs > 0 <;> simp [h'] <;> omega
  | prep _ _ _ _ _ _ _ => simpa using h
  | prepLinked _ _ _ _ _ _ _ => simpa using h
  | submit _ _ => simpa using h
  | reap _ _ _ _ => simpa using h
  | closeRing _ => simpa using h

theorem pendingCQEs_bound (s : RingState) (hr : Reachable s) : s.pendingCQEs ≤ s.cap := by
  induction hr with
  | init cap => simp [RingState.init]
  | step _ hstep ih => exact pendingCQEs_bound_preserved hstep ih

theorem cq_invariant (s : RingState) (hr : Reachable s) : CQInvariant s := by
  have hcap : s.sqPending + s.inFlight ≤ s.cap := capacity_invariant s hr
  have hbound : s.pendingCQEs ≤ s.cap := pendingCQEs_bound s hr
  unfold CQInvariant; omega

theorem bufId_monotone_preserved {s a s'} (hstep : Step s a s') (hmono : BufIdMonotone s) :
    BufIdMonotone s' := by
  induction hstep with
  | prep _ bufIds _ _ _ _ hnew =>
      intro b hb
      simp only [BufIdMonotone] at hmono ⊢
      simp only [List.mem_append] at hb
      rcases hb with hb | hb
      · rcases hb with hb | hb
        · have hlt := hmono b (List.mem_append.mpr (Or.inl hb)); omega
        · exact hnew b hb
      · have hlt := hmono b (List.mem_append.mpr (Or.inr hb)); omega
  | prepLinked _ bufIds _ _ _ _ _ hnew =>
      intro b hb
      simp only [BufIdMonotone] at hmono ⊢
      simp only [List.mem_append] at hb
      rcases hb with hb | hb
      · rcases hb with hb | hb
        · have hlt := hmono b (List.mem_append.mpr (Or.inl hb)); omega
        · exact hnew b hb
      · have hlt := hmono b (List.mem_append.mpr (Or.inr hb)); omega
  | submit _ _ =>
      intro b hb
      simp only [BufIdMonotone] at hmono ⊢
      simp only [List.mem_append, List.nil_append] at hb
      rcases hb with hb | hb
      · exact hmono b (List.mem_append.mpr (Or.inr hb))
      · exact hmono b (List.mem_append.mpr (Or.inl hb))
  | reap _ _ _ _ =>
      intro b hb
      simp only [BufIdMonotone] at hmono ⊢
      simp only [List.mem_append] at hb
      rcases hb with hb | hb
      · exact hmono b (List.mem_append.mpr (Or.inl hb))
      · rw [List.mem_filter] at hb
        rcases hb with ⟨hb, _⟩
        exact hmono b (List.mem_append.mpr (Or.inr hb))
  | waitCQE _ _ _ _ =>
      intro b hb
      simp only [BufIdMonotone] at hmono ⊢
      simp only [List.nil_append] at hb
      rw [List.mem_filter] at hb
      rcases hb with ⟨hb, _⟩
      rcases List.mem_append.mp hb with hb | hb
      · exact hmono b (List.mem_append.mpr (Or.inr hb))
      · exact hmono b (List.mem_append.mpr (Or.inl hb))
  | prepMultishot _ _ _ _ => intro b hb; exact hmono b hb
  | closeRing _ => intro b hb; exact hmono b hb

theorem bufId_monotone (s : RingState) (hr : Reachable s) : BufIdMonotone s := by
  induction hr with
  | init cap => simp [BufIdMonotone, RingState.init]
  | step _ hstep ih => exact bufId_monotone_preserved hstep ih

theorem allBufsNodup_preserved {s a s'} (hstep : Step s a s') (hnd : AllBufsNodup s) :
    AllBufsNodup s' := by
  induction hstep with
  | prep _ bufIds _ _ hnodup hbufs _ =>
      simp only [AllBufsNodup] at hnd ⊢
      rw [List.nodup_append] at hnd
      obtain ⟨hA, hC, hAC⟩ := hnd
      rw [List.append_assoc, List.nodup_append]
      refine ⟨hA, ?_, ?_⟩
      · rw [List.nodup_append]
        refine ⟨hnodup, hC, fun a ha b hb hab => hbufs a ha (hab.symm ▸ List.mem_append.mpr (Or.inr hb))⟩
      · intro a ha b hb hab
        rw [List.mem_append] at hb
        rcases hb with hb | hb
        · exact hbufs b hb (hab ▸ List.mem_append.mpr (Or.inl ha))
        · exact hAC a ha b hb hab
  | prepLinked _ bufIds _ _ hnodup hbufs _ _ =>
      simp only [AllBufsNodup] at hnd ⊢
      rw [List.nodup_append] at hnd
      obtain ⟨hA, hC, hAC⟩ := hnd
      rw [List.append_assoc, List.nodup_append]
      refine ⟨hA, ?_, ?_⟩
      · rw [List.nodup_append]
        refine ⟨hnodup, hC, fun a ha b hb hab => hbufs a ha (hab.symm ▸ List.mem_append.mpr (Or.inr hb))⟩
      · intro a ha b hb hab
        rw [List.mem_append] at hb
        rcases hb with hb | hb
        · exact hbufs b hb (hab ▸ List.mem_append.mpr (Or.inl ha))
        · exact hAC a ha b hb hab
  | submit _ _ =>
      simp only [AllBufsNodup] at hnd ⊢
      simp only [List.nil_append]
      rw [List.nodup_append] at hnd ⊢
      obtain ⟨hA, hC, hAC⟩ := hnd
      exact ⟨hC, hA, fun a ha b hb hab => hAC b hb a ha hab.symm⟩
  | reap _ _ _ _ =>
      simp only [AllBufsNodup] at hnd ⊢
      exact List.Nodup.sublist (List.Sublist.append_left List.filter_sublist _) hnd
  | waitCQE _ _ _ _ =>
      simp only [AllBufsNodup] at hnd ⊢
      simp only [List.nil_append]
      exact List.Nodup.sublist List.filter_sublist (List.Perm.nodup List.perm_append_comm hnd)
  | prepMultishot _ _ _ _ => exact hnd
  | closeRing _ => exact hnd

theorem allBufsNodup (s : RingState) (hr : Reachable s) : AllBufsNodup s := by
  induction hr with
  | init cap => simp [AllBufsNodup, RingState.init]
  | step _ hstep ih => exact allBufsNodup_preserved hstep ih

theorem waitCQE_requires_work {s s' : RingState} {bufIds : List Nat}
    (h : Step s (.waitCQE bufIds) s') :
    s.inFlight + s.pendingCQEs > 0 ∨ s.sqPending > 0 := by
  cases h with
  | waitCQE _ _ h _ => exact h

theorem closeRing_requires_empty {s s' : RingState} (h : Step s .closeRing s') :
    s.sqPending = 0 ∧ s.inFlight = 0 ∧ s.phase = .open := by
  cases h with
  | closeRing hcond => exact ⟨hcond.1, hcond.2.1, hcond.2.2.2.1⟩

theorem no_step_from_closed {s s' : RingState} {a : Action} (hphase : s.phase = .closed)
    (hstep : Step s a s') : False := by
  cases hstep with
  | prep n bufIds hphase' hcap hnodup hbufs _ =>
      rw [hphase] at hphase'; exact Phase.noConfusion hphase'
  | prepLinked n bufIds hphase' hcap hnodup hbufs hn _ =>
      rw [hphase] at hphase'; exact Phase.noConfusion hphase'
  | submit hphase' hcap => rw [hphase] at hphase'; exact Phase.noConfusion hphase'
  | reap n bufIds hphase' h hbufs => rw [hphase] at hphase'; exact Phase.noConfusion hphase'
  | waitCQE bufIds hphase' h hbufs => rw [hphase] at hphase'; exact Phase.noConfusion hphase'
  | prepMultishot extra hphase' hcap hextra => rw [hphase] at hphase'; exact Phase.noConfusion hphase'
  | closeRing h => rw [hphase] at h; exact Phase.noConfusion h.2.2.2.1

def BufferSafe (s : RingState) : Prop :=
  ∀ n bufIds s', Step s (.prep n bufIds) s' →
    bufIds.Nodup ∧ List.Disjoint bufIds (s.pendingBufs ++ s.inFlightBufs)

theorem buffer_disjointness (s : RingState) (_hr : Reachable s) : BufferSafe s := by
  intro n bufIds s' hstep
  cases hstep with
  | prep _ _ _ _ hnodup hbufs _ => exact ⟨hnodup, hbufs⟩

/-- After submit, no chain is left open (the linked batch was submitted together). -/
theorem submit_clears_chain {s s' : RingState} (h : Step s .submit s') : s'.chainOpen = false := by
  cases h with
  | submit _ _ => simp

/-- closeRing requires no open chain (would link into a dead ring). -/
theorem closeRing_requires_no_chain {s s' : RingState} (h : Step s .closeRing s') :
    s.chainOpen = false := by
  cases h with
  | closeRing hcond => exact hcond.2.2.2.2

theorem bridge_invariants (s : RingState) (hr : Reachable s) :
    CapacityInvariant s ∧ CQInvariant s :=
  ⟨capacity_invariant s hr, cq_invariant s hr⟩

/-- Field projections of the `prep` transition. -/
theorem prep_sqPending {s s' : RingState} {n : Nat} {bufIds : List Nat}
    (h : Step s (.prep n bufIds) s') : s'.sqPending = s.sqPending + n := by
  cases h with | prep _ _ _ _ _ _ _ => rfl

theorem prep_pendingBufs {s s' : RingState} {n : Nat} {bufIds : List Nat}
    (h : Step s (.prep n bufIds) s') : s'.pendingBufs = s.pendingBufs ++ bufIds := by
  cases h with | prep _ _ _ _ _ _ _ => rfl

theorem prep_inFlight_cap {s s' : RingState} {n : Nat} {bufIds : List Nat}
    (h : Step s (.prep n bufIds) s') : s'.inFlight = s.inFlight ∧ s'.cap = s.cap := by
  cases h with | prep _ _ _ _ _ _ _ => simp

/-- Field projections of the `submit` transition. -/
theorem submit_state {s s' : RingState} (h : Step s .submit s') :
    s'.sqPending = 0 ∧ s'.inFlight = s.inFlight + s.sqPending ∧ s'.pendingBufs = [] ∧
      s'.inFlightBufs = s.inFlightBufs ++ s.pendingBufs := by
  cases h with | submit _ _ => simp

/-- Every non-close step preserves `phase = .open`, so the *target* state is open. -/
theorem step_target_open {s s' : RingState} {a : Action} (hstep : Step s a s') (hne : a ≠ .closeRing) :
    s'.phase = .open := by
  cases hstep with
  | prep _ _ hphase _ _ _ _ => exact hphase
  | prepLinked _ _ hphase _ _ _ _ _ => exact hphase
  | submit hphase _ => exact hphase
  | reap _ _ hphase _ _ => exact hphase
  | waitCQE _ hphase _ _ => exact hphase
  | prepMultishot _ hphase _ _ => exact hphase
  | closeRing _ => exact absurd rfl hne

theorem reachable_open_of_step {s s' : RingState} {a : Action} (_hr : Reachable s)
    (hstep : Step s a s') (hne : a ≠ .closeRing) : s.phase = .open := by
  cases hstep with
  | prep _ _ hphase _ _ _ _ => exact hphase
  | prepLinked _ _ hphase _ _ _ _ _ => exact hphase
  | submit hphase _ => exact hphase
  | reap _ _ hphase _ _ => exact hphase
  | waitCQE _ hphase _ => exact hphase
  | prepMultishot _ hphase _ _ => exact hphase
  | closeRing _ => exact absurd rfl hne

end IoUring.Proofs
