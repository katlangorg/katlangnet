import Proofs.M4.SourceClauseArrivalTrail

/-! Locality of the bodies appended while loading dependencies. A family
is a generated declaration, so the blank output row applies. -/

namespace RustM4.Configured.SourceClauseArrival

open Aeneas.Std katlang_kernel RustM2 Lowering SourceAdmission SourceEntering
open SourceImage SourceAdmission.SourceBranches

theorem fresh_append {g h : graph.Graph} {unit t cap profile d}
    (read : parser.parse t cap profile = .ok d) (access : GraphAccess g) (stored : Stored g)
    (index : Words.Indexed g.names) (fit : Lowering.Budget unit g t d)
    (call : lower.append unit t d g = .ok (Lowering.baseOf unit g,h))
    (i : graph.Instance) (x : graph.Algorithm) (low : g.bodies.val.length ≤ i.val)
    (hit : h.bodies.val[i.val]? = some x) : LocalBody g h x := by
  have kinds := source_scope_kind index fit call
  have direct := (lowered_wiring read access.edges.groups access.edges.members index fit call).1
  obtain ⟨mid,prior,data,_,_,_,count,_,_,all,unused,_,sizes,run⟩ :=
    initial_keep index fit.tables fit.slots
  rw [run] at call
  obtain ⟨_,pass,done⟩ := returned call
  rw [(Prod.mk.inj (Result.ok_injective done)).2] at pass
  have first := (prior% SourceFreshBodies SourceAdmission.SourceFreshBodies.shells)
    (ParserRoom.Extent.indices read) stored.empty prior data sizes count all unused
  have rest : Rest (enumerated d.tree.bodies).iter d.tree.bodies.val := iterates _
  have final := (prior% SourceFreshBodies SourceAdmission.SourceFreshBodies.owners)
    rest (by simp [enumerated]) pass le_rfl first
  obtain ⟨_,_,arms,props⟩ := final.2.2.2 i x low hit
  refine ⟨?_,(direct i.val x low hit).head,props,arms⟩
  intro kind v row
  by_cases extra : g.bodies.val.length + d.tree.bodies.val.length ≤ i.val
  · have bare := (prior% SourceScheduledResolutionBare Configured.SourceScheduledResolution.owners)
      rest (by simp [enumerated]) pass
      ((prior% SourceScheduledResolutionBare Configured.SourceScheduledResolution.Bare.mk)
        sizes.nodes.ge count.ge (by
          intro j e far at_
          have := (List.getElem?_eq_some_iff.mp at_).choose
          rw [sizes.nodes] at this
          omega) (by
          intro j b far at_
          have := (List.getElem?_eq_some_iff.mp at_).choose
          rw [count] at this
          omega))
    have blank := ((prior% SourceScheduledResolutionBare Configured.SourceScheduledResolution.Bare.rows)
      bare i x extra hit).2 kind
    obtain ⟨u,at_,nil⟩ := stored.empty
    have adds := (Absent.Growth.owners rest (by simp [enumerated]) pass).adds
    rw [blank] at row
    cases Option.some.inj (row.symm.trans (adds.original _ _ (prior.rows _ _ at_)))
    exact nil
  have inside : i.val - g.bodies.val.length < d.tree.bodies.val.length := by omega
  obtain ⟨w,eq⟩ := (prior% SourceScheduledResolutionBare Configured.SourceScheduledResolution.numbered)
    (inside.le.trans d.tree.bodies.property)
  obtain ⟨c,at_,other⟩ := kinds w _ (List.getElem?_eq_getElem (by rw [eq]; exact inside)) i (by
    change i.val = g.bodies.val.length + w.val
    omega)
  cases Option.some.inj (at_.symm.trans hit)
  exact (other kind).elim

end RustM4.Configured.SourceClauseArrival
