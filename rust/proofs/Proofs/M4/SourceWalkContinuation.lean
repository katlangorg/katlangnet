import Proofs.M4.SourceWrapperTurn
import Proofs.M4.SourceRegionCollectors

/-! Reduce a clean validation to the proofs for the region
collectors and the continuation from the first More frame. The
continuation receives the actual region information at every reached
part, the live state and its catalog entry. -/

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

theorem walk_after_wrapper
    (rows : ∀ s, admission.order.declarations g (.Expr i) = .ok s → RegionCollectors g r i s)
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
  intro s scan distinct clear keep marks state t out entry loop ok check
  have seq := source_sequence facts bounds layout start depth active nodes edges scan
  have step := region_step facts bounds layout start depth active nodes edges scan (rows s scan)
  obtain ⟨reg,needs⟩ := entry_regions active seq step entry
  obtain ⟨z,run,live,stack,chains,heads,saved⟩ :=
    wrapper_turn facts bounds layout start depth active nodes edges scan marks entry loop ok reg (needs _ .here)
  exact rest s scan distinct clear keep marks state t out entry loop ok check reg needs z run
    live stack chains heads saved

end RustM4.SourceAdmission
