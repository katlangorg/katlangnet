import Proofs.M4.SourceAlgorithmField

/-! On a fresh visit, the unfiltered structural order supplies every
pattern and output needed for the heads, even for an arm whose body
waits for loading. Alias checks use only the selected declaration rows
and the known empty rows of skipped bodies. -/

namespace RustM4.SourceAdmission

open Aeneas.Std katlang_kernel Completion ParentGraph HostRules
open Structural (Diagram Layout Children)

variable {g : graph.Graph} {id : graph.Instance} {v : admission.Verdict}
    {i : graph.Node} {acc : Slice host.Access} {d : Diagram} {r : Network}
    (facts : Wrapper g id v i acc) (bounds : Remaining g)
    (layout : Layout g .Evaluation d) (start : .Expr i ∈ d.nodes)
    (depth : Structural.Below d (.Expr i) 300) (active : Active g i (selected g r))
    (nodes : r.nodes = d.nodes)
    (edges : ∀ p ∈ r.nodes, Children g true p (r.children p) ∧
      (r.children p).Perm (d.edges p))

private theorem source_stock (b : Remaining g) (words : g.names.words.val.length < Usize.max) :
    Stocked g g.names.words.val.length := by
  refine ⟨⟨words,?_⟩,fun a h => (b.bodies a h).2.1,?_⟩
  · have slots := b.room.slots
    unfold Host.Storage.cells at slots
    omega
  intro ps there q mem a eq
  have ok := (b.patterns ps there q mem).1
  unfold HeadRules.capture at eq
  cases kind : q.kind <;> simp only [kind,reduceCtorEq,Option.some.injEq] at eq
  subst eq
  rw [kind] at ok
  exact ok

include facts bounds layout start depth active nodes edges

theorem algorithm_checks
    (words : g.names.words.val.length < Usize.max)
    (targets : ∀ j t, target g j = some t → available g (.Body j) = true)
    {s : admission.order.Order} (scan : admission.order.declarations g (.Expr i) = .ok s)
    {keep : graph.Instance → Bool} (marks : Listing s keep)
    {state : Validation} (entry : SourceMeter.Entered g s (.Expr i) keep state) :
    AlgorithmChecks g i r s keep state.regions := by
  have seq := source_sequence facts bounds layout start depth active nodes edges scan
  have rows := source_region_collectors g id v i acc facts bounds d r layout start depth
    active nodes edges s scan
  have step := region_step facts bounds layout start depth active nodes edges scan rows
  obtain ⟨reg,needs⟩ := entry_regions active seq step entry
  have vis := visit_names facts bounds layout start depth active nodes edges scan marks reg needs
  have field := algorithm_field facts bounds layout start depth active nodes edges scan marks vis targets
  obtain ⟨xs,fin,within,_,all⟩ := physical_order layout start depth nodes edges
  intro j path title k label z here _ kept tag live code
  exact algorithm_at (d := r) (x := ⟨.Body j,k,label,0#usize⟩)
    (fun p mem => (edges p mem).1) (source_stock bounds words) fin within (all _ here.2)
    field (chain_start active here kept) tag code live

theorem walk_with_targets
    (words : g.names.words.val.length < Usize.max)
    (targets : ∀ j t, target g j = some t → available g (.Body j) = true) :
    WalkChecks g i acc := by
  apply walk_with_algorithms facts bounds layout start depth active nodes edges targets
  intro s scan _ _ keep marks state entry _
  exact algorithm_checks facts bounds layout start depth active nodes edges words targets scan marks entry

end RustM4.SourceAdmission
