import Proofs.M4.ExposureRoute
import Proofs.M4.Route
import Proofs.M4.NoticeOrder

namespace RustM4.Applied

open Aeneas.Std katlang_kernel

theorem limits_clean {a b} (call : check_limits a = .ok b) (clean : b.meter.failure = none) :
    b = a := by
  rw [check_limits] at call
  cases bad : a.meter.failure with
  | none =>
    simp [bad,core.option.Option.is_some] at call
    exact call.symm
  | some stop =>
    cases stop <;>
      simp only [bad,core.option.Option.is_some,bind_ok] at call
    all_goals
      first
      | cases Result.ok_injective call; cases clean
      | obtain ⟨_,_,call⟩ := returned call; cases Result.ok_injective call; cases clean

/-- The selected region is checked only after all earlier reporting is
clear. A resource limit preserves earlier denials. Cancellation suppresses them. -/
def ReadGate (a : Analysis) (e : exposure.Exposure) (m : budget.Meter)
    (r : reports.Reports) (t : budget.Meter) : Prop :=
  if a.reports.errors = 0#usize ∧ a.selection.finished = true ∧ e.complete = true then
    match a.root with
    | none => r = a.reports ∧ t = m
    | some i => ∃ denied, exposure.checks.Exposure.check e a.program
        ⟨a.scopes,a.facts,a.map⟩ a.selection i m = .ok (denied,t) ∧
        (if Access.keepDenials t.failure then
          reports.Reports.denials a.reports a.program (alloc.vec.Vec.deref denied) = .ok r
         else r = a.reports)
  else r = a.reports ∧ t = m

private theorem fixed {a b : Analysis} {e m id} (call : check_reads {a with exposure := e, meter := m} id = .ok b)
    (clear : a.reports.errors = 0#usize) (finished : a.selection.finished = true)
    (full : e.complete = true) (root : a.root = some id) :
    ∃ r t, b = {a with reports := r, exposure := e, meter := t} ∧ ReadGate a e m r t := by
  rw [check_reads] at call
  obtain ⟨⟨denied,t⟩,check,call⟩ := returned call
  simp only [uncurry_apply_pair,Access.permits,bind_ok] at call
  simp only [ReadGate,clear,finished,full,true_and,↓reduceIte,root]
  rw [←root]
  split at call
  · rename_i yes
    obtain ⟨_,reported,call⟩ := returned call
    cases Result.ok_injective call
    exact ⟨_,_,rfl,denied,check,by rw [ite_eq_left yes]; exact reported⟩
  rename_i no
  cases Result.ok_injective call
  exact ⟨_,_,rfl,denied,check,by rw [ite_eq_right no]⟩

/-- Only the reporter and budget can change while checking published reads. -/
theorem classified {a b flag} (call : classify a flag = .ok b) :
    ∃ e m r t, exposure.derive a.program a.scopes a.facts a.map a.root
      (if flag then core.option.Option.is_none a.structural else false) a.meter = .ok (e,m) ∧
      b = {a with reports := r, exposure := e, meter := t} ∧ ReadGate a e m r t := by
  have splitFlag :
      (if flag then Result.ok (core.option.Option.is_none a.structural) else .ok false) =
        .ok (if flag then core.option.Option.is_none a.structural else false) := by
    cases flag <;> rfl
  rw [classify,splitFlag,bind_ok] at call
  obtain ⟨⟨e,m⟩,derive,call⟩ := returned call
  refine ⟨e,m,?_⟩
  simp only [uncurry_apply_pair] at call
  suffices tail : ∃ r t, b = {a with reports := r, exposure := e, meter := t} ∧ ReadGate a e m r t by
    obtain ⟨r,t,same⟩ := tail
    exact ⟨r,t,derive,same⟩
  split at call
  · rename_i clear
    split at call
    · rename_i finished
      split at call
      · rename_i full
        cases root : a.root with
        | none =>
          rw [root] at call
          cases Result.ok_injective call
          exact ⟨_,_,rfl,by simp [ReadGate,root]⟩
        | some i =>
          simp only [root] at call
          rw [←root] at call
          simpa only [root] using fixed call clear finished full root
      rename_i incomplete
      cases Result.ok_injective call
      exact ⟨_,_,rfl,by simp [ReadGate,incomplete]⟩
    rename_i unfinished
    cases Result.ok_injective call
    exact ⟨_,_,rfl,by simp [ReadGate,unfinished]⟩
  rename_i errors
  cases Result.ok_injective call
  exact ⟨_,_,rfl,by simp [ReadGate,errors]⟩

end RustM4.Applied
