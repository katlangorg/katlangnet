import Proofs.M4.IdleResolve

/-! No scheduled bodies. The seal still covers every allocated
expression, and neither a discarded call nor a native declaration
may add a plan. -/

namespace RustM4.Configured.Idle

open Aeneas.Std katlang_kernel

variable {a b : Analysis} {s : signature.Selection} {g : graph.Graph} {env : scope.Scopes}

theorem plans (start : Seed s) (empty : Unused s) :
    Lifting.Ready (selected s) g env ∧
    Lifting.Plans (selected s) g env (selected s).system.equations.val
      (selected s).answers.val (selected s).plans.val := by
  have eqs : (selected s).system.equations.val = [] := by
    change s.system.equations.val = []
    rw [start.equations]
    rfl
  have ps : (selected s).plans.val = [] := by
    change s.plans.val = []
    rw [start.plans]
    rfl
  have ans : (selected s).answers.val = [] := by
    change s.answers.val = []
    rw [start.answers]
    rfl
  refine ⟨⟨by simp [ps],?_,by simp [eqs],by simp [eqs,ans],by simp [eqs]⟩,?_⟩
  · intro i lt
    exact ⟨_,empty _ lt,fun _ h => nomatch h⟩
  rw [eqs,ans,ps]
  exact .empty

theorem Resolved.survey (ready : Resolved a b) (order : b.scopes.order.val = [])
    (inputs : Roles.Inputs) :
    Lifting.Ready b.selection b.program b.scopes ∧
    Lifting.Plans b.selection b.program b.scopes b.selection.system.equations.val
      b.selection.answers.val b.selection.plans.val ∧
    Completion.Survey b.selection b.program ⟨b.scopes,b.facts,b.map⟩ inputs ∧
    Completion.WrittenSurvey b.selection b.program ⟨b.scopes,b.facts,b.map⟩ inputs := by
  obtain ⟨s,_,sel,init,quiet⟩ := ready.choices
  rw [sel]
  obtain ⟨ok,chosen⟩ := plans (g := b.program) (env := b.scopes) init quiet
  refine ⟨ok,chosen,?_,?_⟩
  · intro k eq hit
    change s.system.equations.val[k.val]? = some eq at hit
    simp [init.equations] at hit
  intro id _ _ _ _ _ seen
  simp [order] at seen

end RustM4.Configured.Idle
