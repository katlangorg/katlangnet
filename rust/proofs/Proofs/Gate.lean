import Proofs.Count
import Relations.Gate

namespace RustBinder

open Aeneas.Std
open katlang_kernel.binder
open KatLang (NeedPattern needAcceptsCardinality needMinimumSuppliedSlots
  needCardinalityGate EvalM EvalState)

theorem allocate_eq {l : Layout} {ps : List NeedPattern}
    (hl : Describes l ps) (n : Usize) (mode : CallContext) :
    ∃ d, Layout.allocate l n mode = .ok d ∧ Decides d ps n.val mode := by
  unfold Layout.allocate
  rw [accepts_eq hl]
  simp only [bind_ok]
  cases ha : needAcceptsCardinality ps n.val with
  | false =>
    cases mode with
    | Ordinary =>
      refine ⟨_, rfl, ?_⟩
      rw [Decides, ite_eq_right (by simp [ha])]
      exact ⟨_, _, rfl, hl.minimum, rfl⟩
    | FamilyAttempt => exact ⟨_, rfl, by simp [Decides, ha]⟩
  | true =>
    have hmin : l.fixed.val ≤ n.val := by
      rw [hl.minimum]
      exact of_decide_eq_true (Bool.and_eq_true_iff.mp ha).1
    obtain ⟨width, hsub, hw, _⟩ := total (Usize.sub_spec (x := n) (y := l.fixed) hmin)
    let p : Plan := ⟨l.positions, l.collector, width⟩
    refine ⟨.Accepted p, ?_, ?_⟩
    · simp [hsub, p]
    · rw [Decides.eq_def, ite_eq_left ha]
      exact ⟨p, rfl, hl.valid, ha, hl.positions, hl.collector, by simpa [p, hl.minimum] using hw⟩

/-- The combined operation validates before either rejection mode. -/
theorem plan_checked (s : Slice PatternKind) (ps : List NeedPattern)
    (hs : s.val = ps.map classify) (n : Usize) (mode : CallContext) :
    if Valid ps then
      ∃ d, plan_level s n mode = .ok (.Ok d) ∧ Decides d ps n.val mode
    else plan_level s n mode = .ok (.Err .MultipleCollectors) := by
  have h := validate s ps hs
  unfold Validation at h
  unfold plan_level
  split
  next hv =>
    rw [ite_eq_left hv] at h
    obtain ⟨l, hnew, hl⟩ := h
    obtain ⟨d, halloc, hd⟩ := allocate_eq hl n mode
    exact ⟨d, by simp [hnew, halloc], hd⟩
  next hv =>
    rw [ite_eq_right hv] at h
    simp [h]

/-- No input premise, even for malformed Rust tag slices. -/
theorem plan_total (s : Slice PatternKind) (n : Usize) (mode : CallContext) :
    ∃ r, plan_level s n mode = .ok r := by
  obtain ⟨ps, hs, _⟩ := every_slice s
  have h := plan_checked s ps hs n mode
  split at h
  · obtain ⟨d, hr, _⟩ := h
    exact ⟨_, hr⟩
  · exact ⟨_, h⟩

theorem plan_valid (s : Slice PatternKind) (ps : List NeedPattern)
    (hs : s.val = ps.map classify) (hv : Valid ps) (n : Usize) (mode : CallContext) :
    ∃ d, plan_level s n mode = .ok (.Ok d) ∧ Decides d ps n.val mode := by
  simpa only [ite_eq_left hv] using plan_checked s ps hs n mode

/-- Interpret a decision in any instance of the live binder's gate. -/
theorem gate_eq {m : Type → Type} [Monad m] [MonadExceptOf KatLang.Error m] {β : Type}
    {d : Decision} {ps : List NeedPattern} {n : Nat} {mode : CallContext}
    (hd : Decides d ps n mode) (accepted : m (Option β))
    (k : Plan → Result (m (Option β)))
    (hk : ∀ p, Allocates p ps n → k p = .ok accepted) :
    interpret d k =
      .ok (KatLang.NeedBinder.cardinalityGate ps n (family mode) accepted) := by
  unfold Decides at hd
  cases ha : needAcceptsCardinality ps n with
  | true =>
    rw [ite_eq_left ha] at hd
    obtain ⟨p, rfl, hp⟩ := hd
    simpa [interpret, KatLang.NeedBinder.cardinalityGate, ha] using hk p hp
  | false =>
    rw [ite_eq_right (by simp [ha])] at hd
    cases mode with
    | Ordinary =>
      obtain ⟨lo, actual, rfl, hlo, hactual⟩ := hd
      simp [interpret, hlo, hactual, KatLang.NeedBinder.cardinalityGate, ha, family]
    | FamilyAttempt =>
      change d = .NoMatch at hd
      subst d
      simp [interpret, KatLang.NeedBinder.cardinalityGate, ha, family]

theorem production_gate {β : Type} (s : Slice PatternKind) (ps : List NeedPattern)
    (hs : s.val = ps.map classify) (hv : Valid ps) (n : Usize) (mode : CallContext)
    (accepted : EvalM (Option β)) :
    ∃ d, plan_level s n mode = .ok (.Ok d) ∧
      interpret d (fun _ => .ok accepted) =
        .ok (needCardinalityGate ps n.val (family mode) accepted) := by
  obtain ⟨d, hr, hd⟩ := plan_valid s ps hs hv n mode
  exact ⟨d, hr, gate_eq hd accepted _ (fun _ _ => rfl)⟩

/-- Even an arbitrary plan-dependent continuation cannot affect the result
or state on rejection. -/
theorem rejected {β : Type} (s : Slice PatternKind) (ps : List NeedPattern)
    (hs : s.val = ps.map classify) (hv : Valid ps) (n : Usize) (mode : CallContext)
    (ha : needAcceptsCardinality ps n.val = false) :
    ∃ d, plan_level s n mode = .ok (.Ok d) ∧
      ∀ (k : Plan → Result (EvalM (Option β))) (state : EvalState),
        (do let action ← interpret d k
            Result.ok (action.runState state)) =
          .ok (if family mode then (.ok none, state)
            else (.error (.arityMismatch (needMinimumSuppliedSlots ps) n.val), state)) := by
  obtain ⟨d, hr, hd⟩ := plan_valid s ps hs hv n mode
  refine ⟨d, hr, ?_⟩
  intro k state
  have hg := gate_eq hd (pure none) k (fun _ hp => by
    have := hp.accepted
    simp [ha] at this)
  rw [hg]
  simp only [bind_tc_eq, bind_ok, KatLang.NeedBinder.cardinalityGate, ha, Bool.not_false, ↓reduceIte]
  split <;> rfl

end RustBinder
