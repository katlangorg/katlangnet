import Proofs.M4.SourceAlgorithmChecks

/-! The validator returns from every start of the selected walk, also
while clauses still wait for their modules. The scan bounds the height
of the root. The loop then stops below it or empties its stack. -/

namespace RustM4.SourceAdmission

open Aeneas.Std katlang_kernel Completion ParentGraph HostRules
open Structural (Diagram Layout Children)

theorem walk_returns {g : graph.Graph} {id : graph.Instance} {i : graph.Node}
    {acc : Slice host.Access} {d : Diagram} {r : Network} {s : admission.order.Order}
    {keep : graph.Instance → Bool} {state : Validation}
    (facts : Prepared g id i acc) (bounds : Remaining g)
    (layout : Layout g .Evaluation d) (start : .Expr i ∈ d.nodes)
    (depth : Structural.Below d (.Expr i) 300) (active : Active g i (selected g r))
    (nodes : r.nodes = d.nodes)
    (edges : ∀ p ∈ r.nodes, Children g true p (r.children p) ∧
      (r.children p).Perm (d.edges p))
    (words : g.names.words.val.length < Usize.max)
    (targets : ∀ j t, target g j = some t → available g (.Body j) = true)
    (scan : admission.order.declarations g (.Expr i) = .ok s) (marks : Listing s keep)
    (entry : SourceMeter.Entered g s (.Expr i) keep state) :
    ∃ result, admission.validation.check_loop g s state = .ok result := by
  have seq := source_sequence facts bounds layout start depth active nodes edges scan
  have step := region_step facts bounds layout start depth active nodes edges scan
    (source_region_collectors g id i acc facts bounds d r layout start depth active nodes edges s scan)
  obtain ⟨reg,needs⟩ := entry_regions active seq step entry
  have vis := visit_names facts bounds layout start depth active nodes edges scan marks reg needs
  have checks : AlgorithmChecks g i r s keep state.regions :=
    algorithm_checks facts bounds layout start depth active nodes edges words targets scan marks entry
  obtain ⟨xs,tour,one,_⟩ := seq.visit
  have same := seq.same _ tour
  have tall := finishes_tall seq.post _ (same.mem_iff.mp ((tour.exact _).mpr .here))
  have cover : xs ⊆ d.nodes :=
    fun _ h => nodes ▸ (List.mem_filter.mp (Labels.included active tour h)).1
  have room : s.after.val.length + 1 ≤ Usize.max := by
    have len := same.length_eq
    have bound := one.length_le_of_subset cover
    have cap := layout.capacity
    omega
  rcases visit_levels facts bounds layout start depth active nodes edges scan marks reg vis checks
      targets _ ⟨.Expr i,[],none⟩ .root (fun _ => tall) .nil .none entry.live
      (fun q k hit => (entry.unseen q k hit).elim) entry.stack (by simpa using room) with
    ⟨_,_,run,_⟩|⟨z,calm,_⟩
  · exact ⟨_,run⟩
  obtain ⟨b,t,run,_⟩ := charged z.clock 1#usize
  refine ⟨(t,none),?_⟩
  rw [calm.run,admission.validation.check_loop]
  cases b <;> simp [calm.live.calm,core.option.Option.is_none,run,Stack.nil calm.stack]

end RustM4.SourceAdmission
