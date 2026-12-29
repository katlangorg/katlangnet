import Proofs.M4.ActiveNetwork
import Proofs.M4.Priority
import Proofs.M4.ParentGraph

/-! Composition across the three declaration checks. A comparison refusal
ends the trace. In particular neither a duplicate verdict nor a validation
run is demanded beyond it. The recorded duplicate is compared with the
first duplicate in the filtered encounter order. -/

namespace RustM4.SourceAdmission

open Aeneas.Std katlang_kernel Structural Completion ParentGraph

structure Stages (g : graph.Graph) (i : graph.Node) (acc : Slice host.Access)
    (r : Network) : Prop where
  inventory : ∀ s, admission.order.declarations g (.Expr i) = .ok s →
    ∀ c, admission.declarations.conflict g acc s = .ok c →
      Written.Keys.FirstConflict g acc (selected g r) (.Expr i) c
  order : ∀ s, admission.order.declarations g (.Expr i) = .ok s →
    ∃ xs, Tour (stopped g r) [] [.Expr i] xs ∧
      Admit.Walk.ResultOf g (xs.filter (available g)) s
  rules : ∀ s, admission.order.declarations g (.Expr i) = .ok s →
    admission.declarations.conflict g acc s = .ok none → s.duplicate = none →
    ∀ v, admission.validation.check g s (.Expr i) = .ok v →
      HostRules.Stopped g (.Expression i) v ∨ HostRules.Validated g (selected g r) (.Expression i) v

variable {g : graph.Graph} {i : graph.Node} {acc : Slice host.Access} {r : Network}

theorem Stages.duplicate (stages : Stages g i acc r) {s}
    (read : admission.order.declarations g (.Expr i) = .ok s)
    {ys} (path : Tour (selected g r) [] [.Expr i] ys) :
    ys.findSome? (Admit.Walk.sameLevel g) = s.duplicate := by
  obtain ⟨xs,tour,order⟩ := stages.order _ read
  have kept : Tour (selected g r) [] [.Expr i] (xs.filter (available g)) := retain_tour tour
  rw [← kept.unique path]
  exact order.duplicate.symm

theorem Stages.verdict {v ps} (stages : Stages g i acc r)
    (clean : admission.provenance.verify g ps = .ok none)
    (trace : Admit.Checked g acc (.Expression i) ps v) :
    FirstVerdict g i acc (selected g r) v := by
  cases trace with
  | provenance bad => cases Result.ok_injective (clean.symm.trans bad)
  | declaration _ read conflict site =>
    exact ⟨_,stages.inventory _ read _ conflict,_,site,rfl⟩
  | duplicate _ read conflict found item =>
    refine ⟨none,stages.inventory _ read _ conflict,?_⟩
    intro ys path
    rw [stages.duplicate read path,found]
    exact ⟨_,item,rfl⟩
  | validation _ read conflict noneAt run =>
    refine ⟨none,stages.inventory _ read _ conflict,?_⟩
    intro ys path
    rw [stages.duplicate read path,noneAt]
    exact stages.rules _ read conflict noneAt _ run

end RustM4.SourceAdmission
