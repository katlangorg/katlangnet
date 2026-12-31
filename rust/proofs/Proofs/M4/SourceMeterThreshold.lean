import Proofs.M4.SourcePendingLimits

/-! A concrete source-size test at the final validation boundary.
The counts include the last Block added by check_root. The prior
preflight and both naming checks must already have passed. -/

namespace RustM4.SourceAdmission

open Aeneas.Std katlang_kernel Structural Completion ParentGraph HostRules

variable {g : graph.Graph} {id : graph.Instance} {v : admission.Verdict}
    {i : graph.Node} {acc : Slice host.Access} {d : Diagram} {r : Network}
    {s : admission.order.Order}

theorem Wrapper.after_preflight (facts : Wrapper g id v i acc)
    (passed : ∃ height, preflight.check g (.Expr i) preflight.MAX_DEPTH .Evaluation =
      .ok (.Ok height))
    (scan : admission.order.declarations g (.Expr i) = .ok s)
    (distinct : admission.declarations.conflict g acc s = .ok none)
    (unique : s.duplicate = none) : admission.validation.check g s (.Expr i) = .ok v := by
  obtain ⟨_,success⟩ := passed
  rcases no_parents facts.parents facts.check with ⟨_,err,_⟩|⟨_,ps,_,_,clean,trace⟩
  · cases Result.ok_injective (success.symm.trans err)
  cases trace with
  | provenance bad => cases Result.ok_injective (clean.symm.trans bad)
  | declaration _ read conflict _ =>
    cases Result.ok_injective (read.symm.trans scan)
    cases Result.ok_injective (conflict.symm.trans distinct)
  | duplicate _ read _ found _ =>
    cases Result.ok_injective (read.symm.trans scan)
    rw [found] at unique
    contradiction
  | validation _ read _ _ run =>
    cases Result.ok_injective (read.symm.trans scan)
    exact run

theorem Wrapper.after_declarations (facts : Wrapper g id v i acc)
    (layout : Layout g .Evaluation d) (start : .Expr i ∈ d.nodes)
    (depth : Below d (.Expr i) 300)
    (scan : admission.order.declarations g (.Expr i) = .ok s)
    (distinct : admission.declarations.conflict g acc s = .ok none)
    (unique : s.duplicate = none) : admission.validation.check g s (.Expr i) = .ok v := by
  obtain ⟨_,passed⟩ := (check_iff layout start standard.2.2.1).mpr (by rwa [standard.1])
  exact facts.after_preflight ⟨_,passed⟩ scan distinct unique

theorem validation_threshold
    (reads : ∀ p ∈ s.after.val, ∃ es, Children g true p es ∧ es.length ≤ Usize.max)
    (check : admission.validation.check g s (.Expr i) = .ok v)
    (high : 33554432 < nodeUnits g ∨ 134217728 < linkUnits g) :
    v = .Limit .Source ∧ Measured g s (.Expr i) v := by
  obtain ⟨clock,_,m,initial,_,adv,stop⟩ := SourceMeter.start reads check
  have fail : clock.failure = some .Source := initial.source.trans (ite_eq_left high)
  have later : m.failure = some .Source := (adv.sticky (by simp [fail])).trans fail
  obtain ⟨hit,_,measured⟩ := stop .Source later
  exact ⟨hit,measured⟩

theorem source_threshold (facts : Wrapper g id v i acc) (bounds : Remaining g)
    (layout : Layout g .Evaluation d) (start : .Expr i ∈ d.nodes)
    (depth : Below d (.Expr i) 300) (active : Active g i (selected g r))
    (nodes : r.nodes = d.nodes)
    (edges : ∀ p ∈ r.nodes, Children g true p (r.children p) ∧
      (r.children p).Perm (d.edges p))
    (scan : admission.order.declarations g (.Expr i) = .ok s)
    (distinct : admission.declarations.conflict g acc s = .ok none)
    (unique : s.duplicate = none)
    (high : 33554432 < nodeUnits g ∨ 134217728 < linkUnits g) :
    v = .Limit .Source ∧ Measured g s (.Expr i) v ∧
      (SourceDecision g id v → ∀ a ∈ g.bodies.val, a.pending = false) := by
  have check := facts.after_declarations layout start depth scan distinct unique
  have reads := source_reads facts.toPrepared bounds layout start depth active nodes edges scan
  obtain ⟨hit,measured⟩ := validation_threshold reads check high
  exact ⟨hit,measured,fun dec => limit_direct (reason := .Source) (hit ▸ dec)⟩

end RustM4.SourceAdmission
