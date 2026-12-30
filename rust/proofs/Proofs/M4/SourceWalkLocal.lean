import Proofs.M4.SourceVisitAll

/-! The validation continuation uses local head and alias checks.
The ordered descent, pending visits and reuse of passing entries
are consequences of the loop, with no global survey assumption. -/

namespace RustM4.SourceAdmission

open Aeneas.Std katlang_kernel Completion ParentGraph HostRules
open Structural (Diagram Layout Children Part)

variable {g : graph.Graph} {id : graph.Instance} {v : admission.Verdict}
    {i : graph.Node} {acc : Slice host.Access} {d : Diagram} {r : Network}
    (facts : Wrapper g id v i acc) (bounds : Remaining g)
    (layout : Layout g .Evaluation d) (start : .Expr i ∈ d.nodes)
    (depth : Structural.Below d (.Expr i) 300) (active : Active g i (selected g r))
    (nodes : r.nodes = d.nodes)
    (edges : ∀ p ∈ r.nodes, Children g true p (r.children p) ∧
      (r.children p).Perm (d.edges p))

include facts bounds layout start depth active nodes edges

theorem walk_from_algorithms
    (rows : ∀ s, admission.order.declarations g (.Expr i) = .ok s → RegionCollectors g r i s)
    (targets : ∀ j t, HostRules.target g j = some t → available g (.Body j) = true)
    (checks : ∀ s, admission.order.declarations g (.Expr i) = .ok s →
      admission.declarations.conflict g acc s = .ok none → s.duplicate = none →
      ∀ keep, Listing s keep →
        ∀ state, SourceMeter.Entered g s (.Expr i) keep state →
          Regions.Storage g (selected g r) (.Expr i) state.regions s.after.val →
          AlgorithmChecks g i r s keep state.regions) :
    WalkChecks g i acc := by
  apply walk_from_body facts bounds layout start depth active nodes edges rows
  intro s scan distinct clear keep marks state entry reg needs
  exact visit_root facts bounds layout start depth active nodes edges scan marks reg needs
    (checks s scan distinct clear keep marks state entry reg) targets

end RustM4.SourceAdmission
