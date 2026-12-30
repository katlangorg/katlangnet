import Proofs.M4.SourceAliasIndex
import Proofs.M4.SourceScanBound

/-! The validator keeps the marks that the declaration scan actually
returned. The index supplies the selection equivalence. The judgment
of the validation walk is a separate premise on the same marks. -/

namespace RustM4.SourceAdmission

open Aeneas.Std katlang_kernel Structural Completion ParentGraph

variable {g : graph.Graph} {id : graph.Instance} {v : admission.Verdict}
    {i : graph.Node} {acc : Slice host.Access} {d : Diagram} {r : Network}
    (facts : Wrapper g id v i acc) (bounds : Remaining g)
    (layout : Layout g .Evaluation d) (start : .Expr i ∈ d.nodes)
    (depth : Below d (.Expr i) 300) (active : Active g i (selected g r))
    (nodes : r.nodes = d.nodes)
    (edges : ∀ p ∈ r.nodes, Children g true p (r.children p) ∧
      (r.children p).Perm (d.edges p))

include facts bounds layout start depth active nodes edges

theorem source_alias_get {s : admission.order.Order}
    (scan : admission.order.declarations g (.Expr i) = .ok s) (j : graph.Instance) :
    ∃ answer, scope.Index.get s.active j 0#usize = .ok answer ∧
      (answer = some () ↔ HostRules.Listed g (selected g r) (.Expr i) j) := by
  obtain ⟨aligned,listed⟩ := source_alias_index g id v i acc facts bounds d r layout start
    depth active nodes edges s scan
  obtain ⟨answer,call,spec⟩ := Ownership.indexed aligned j 0#usize
  exact ⟨answer,call,(spec ()).trans (listed j)⟩

/-- A single choice of marks witnesses the production lookup at
every handle, including all negative lookups. -/
theorem source_listing {s : admission.order.Order}
    (scan : admission.order.declarations g (.Expr i) = .ok s) :
    ∃ keep, HostRules.Listing s keep ∧
      ∀ j, scope.Index.get s.active j 0#usize = .ok (if keep j then some () else none) := by
  obtain ⟨aligned,listed⟩ := source_alias_index g id v i acc facts bounds d r layout start
    depth active nodes edges s scan
  classical
  let keep := fun j => decide (HostRules.Listed g (selected g r) (.Expr i) j)
  refine ⟨keep,⟨aligned,fun j => by simp [keep,listed]⟩,?_⟩
  intro j
  obtain ⟨answer,get,test⟩ := source_alias_get facts bounds layout start depth active nodes edges scan j
  rw [get]
  simp only [keep,decide_eq_true_eq,← test]
  cases answer <;> simp

theorem source_selection {s : admission.order.Order}
    (scan : admission.order.declarations g (.Expr i) = .ok s)
    (keep : graph.Instance → Bool)
    (marks : ∀ j, keep j = true ↔ Ownership.Entry s.active j 0#usize ()) :
    ∀ j, keep j = true ↔ HostRules.Listed g (selected g r) (.Expr i) j := by
  obtain ⟨_,listed⟩ := source_alias_index g id v i acc facts bounds d r layout start
    depth active nodes edges s scan
  exact fun j => (marks j).trans (listed j)

theorem validated_by_index {s : admission.order.Order}
    (scan : admission.order.declarations g (.Expr i) = .ok s)
    {keep : graph.Instance → Bool} {out : admission.Verdict}
    (marks : ∀ j, keep j = true ↔ Ownership.Entry s.active j 0#usize ())
    (judged : HostRules.Judges g keep [⟨.Expr i,[],none⟩] out) :
    HostRules.Validated g (selected g r) (.Expression i) out :=
  ⟨keep,source_selection facts bounds layout start depth active nodes edges scan keep marks,judged⟩

/-- Every witness for Validated agrees pointwise with the marks,
including at handles that the scan never inserted. -/
theorem validated_iff_judges {s : admission.order.Order}
    (scan : admission.order.declarations g (.Expr i) = .ok s)
    {keep : graph.Instance → Bool} {out : admission.Verdict}
    (marks : ∀ j, keep j = true ↔ Ownership.Entry s.active j 0#usize ()) :
    HostRules.Validated g (selected g r) (.Expression i) out ↔
      HostRules.Judges g keep [⟨.Expr i,[],none⟩] out := by
  refine ⟨?_,validated_by_index facts bounds layout start depth active nodes edges scan marks⟩
  rintro ⟨other,yes,judged⟩
  have taken := source_selection facts bounds layout start depth active nodes edges scan keep marks
  have same : other = keep :=
    funext fun j => Bool.eq_iff_iff.mpr ((yes j).trans (taken j).symm)
  exact same ▸ judged

/-- The outstanding validator obligation uses the actual active index.
No assumption of a correct alias selection is needed from the caller. -/
theorem checks_by_index
    (judge : ∀ s, admission.order.declarations g (.Expr i) = .ok s →
      admission.declarations.conflict g acc s = .ok none → s.duplicate = none →
      Ownership.Aligned s.active →
      ∀ out, admission.validation.check g s (.Expr i) = .ok out → Decision g i s out) :
    Checks g i acc r := by
  apply checked facts bounds layout start depth active nodes edges
  intro s scan distinct clear out call
  have aligned := (source_alias_index g id v i acc facts bounds d r layout start
    depth active nodes edges s scan).1
  rcases judge s scan distinct clear aligned out call with stop|⟨keep,marks,judged⟩
  · exact .inl stop
  exact .inr (validated_by_index facts bounds layout start depth active nodes edges scan marks judged)

theorem direct_checks
    (direct : ∀ a ∈ g.bodies.val, a.pending = false) (space : DirectSpace g) :
    Checks g i acc r := by
  apply checks_by_index facts bounds layout start depth active nodes edges
  intro s scan _ _ _ out call
  exact decide_direct facts bounds direct space layout start depth active nodes edges scan call

end RustM4.SourceAdmission
