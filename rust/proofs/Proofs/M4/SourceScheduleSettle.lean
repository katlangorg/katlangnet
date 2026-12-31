import Proofs.M4.SourceScheduleSolver

/-! A failed solver meter ends settlement at the precise state it
returned. Only a clean result orders inputs, then checks openings
if any regions are present. -/

namespace RustM4.Configured.Schedule

open Aeneas.Std katlang_kernel SourceAdmission.SourceBranches

def AfterSolver : Prop :=
  ∀ l, Input l → ∀ a old, katlang_kernel.begin l = .ok (a,old,l.root) →
    ∀ v, «structure».Facts.extend a.facts a.program a.scopes = .ok v →
    ∀ s f k b, «structure».solve.run a.program a.scopes v a.deferred.layers a.meter =
      .ok (s,f,k,b) → b.failure = none →
    ∃ h u, «structure».order.Facts.order_inputs f a.program s = .ok (h,u) ∧
      (u.regions.val ≠ [] → ∃ w,
        «structure».deferred.Facts.opened_verdicts h a.program u = .ok w)

theorem settled (actions : Expansion.ParserJobs.Actions) (sweeps : Sweeps)
    (after : AfterSolver) {l : Loaded} (input : Input l) {a : Analysis} {old}
    (start : katlang_kernel.begin l = .ok (a,old,l.root)) :
    ∃ z, «structure».settle a.program a.scopes a.facts a.deferred.layers a.meter = .ok z := by
  obtain ⟨v,⟨s,f,k,b⟩,extend,run⟩ := solver actions sweeps input start
  simp only [«structure».settle,extend,run,bind_ok,uncurry_apply_pair,
    core.option.Option.is_none]
  cases failed : b.failure with
  | some _ => exact ⟨_,rfl⟩
  | none =>
    obtain ⟨h,u,order,later⟩ := after l input a old start v extend s f k b run failed
    simp only [Option.isNone,ite_true,order,bind_ok,uncurry_apply_pair]
    by_cases empty : u.regions.val = []
    · exact ⟨(u,h,k,b),by simp [alloc.vec.Vec.is_empty,empty]⟩
    obtain ⟨w,opened⟩ := later empty
    exact ⟨(w,h,k,b),by simp [alloc.vec.Vec.is_empty,empty,opened]⟩

end RustM4.Configured.Schedule
