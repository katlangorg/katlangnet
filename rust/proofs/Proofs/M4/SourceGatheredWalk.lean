import Proofs.M4.SourceRegionGather
import Proofs.M4.SourceWalkLocal

/-! Discharge the collector argument for the walk reductions. The
first keeps the continuation at the original More frame. The second
also handles the wrapper and pending root. Finally discharge the
ordered traversal given the two remaining local contracts. -/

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

include facts bounds layout start depth active nodes edges

theorem walk_with_collectors
    (rest : ∀ s, admission.order.declarations g (.Expr i) = .ok s →
      admission.declarations.conflict g acc s = .ok none → s.duplicate = none →
      ∀ keep, Listing s keep →
        ∀ state t out, SourceMeter.Entered g s (.Expr i) keep state →
          admission.validation.check_loop g s state = .ok (t,out) → t.failure = none →
          admission.validation.check g s (.Expr i) = .ok (out.getD .Admitted) →
          Regions.Storage g (selected g r) (.Expr i) state.regions s.after.val →
          (∀ q, Reached (selected g r) (.Expr i) q → ∀ a,
            Regions.Free state.regions q a ↔ Regions.External g (selected g r) a q) →
          ∀ z, admission.validation.check_loop g s z = .ok (t,out) →
            Live g keep state.regions z → Stack z.todo [.More ⟨.Expr i,0#usize,none,0#usize⟩] →
            z.chains = state.chains → z.heads = state.heads →
            Saved g (selected g r) (.Expr i) (.Expr i) [] z.chains.slots.val z.visited →
            Judges g keep [⟨.Expr i,[],none⟩] (out.getD .Admitted)) :
    WalkChecks g i acc := by
  exact walk_after_wrapper facts bounds layout start depth active nodes edges
    (source_region_collectors g id v i acc facts bounds d r layout start depth active nodes edges) rest

theorem walk_with_body
    (bodies : ∀ s, admission.order.declarations g (.Expr i) = .ok s →
      admission.declarations.conflict g acc s = .ok none → s.duplicate = none →
      ∀ keep, Listing s keep →
        ∀ state, SourceMeter.Entered g s (.Expr i) keep state →
          Regions.Storage g (selected g r) (.Expr i) state.regions s.after.val →
          (∀ q, Reached (selected g r) (.Expr i) q → ∀ a,
            Regions.Free state.regions q a ↔ Regions.External g (selected g r) a q) →
          BodyVisit g id i r s keep state.regions) :
    WalkChecks g i acc := by
  exact walk_from_body facts bounds layout start depth active nodes edges
    (source_region_collectors g id v i acc facts bounds d r layout start depth active nodes edges) bodies

theorem walk_with_algorithms
    (targets : ∀ j t, HostRules.target g j = some t → available g (.Body j) = true)
    (checks : ∀ s, admission.order.declarations g (.Expr i) = .ok s →
      admission.declarations.conflict g acc s = .ok none → s.duplicate = none →
      ∀ keep, Listing s keep →
        ∀ state, SourceMeter.Entered g s (.Expr i) keep state →
          Regions.Storage g (selected g r) (.Expr i) state.regions s.after.val →
          AlgorithmChecks g i r s keep state.regions) :
    WalkChecks g i acc := by
  exact walk_from_algorithms facts bounds layout start depth active nodes edges
    (source_region_collectors g id v i acc facts bounds d r layout start depth active nodes edges) targets checks

end RustM4.SourceAdmission
