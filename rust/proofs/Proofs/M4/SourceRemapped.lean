import Proofs.M4.SourceRenewalInputs
import Proofs.M4.SourceClauseRemap

/-! Complete the production renewal after copying the selected roots
and recording their origins. Apply the same two maps to the original
source and pending tables, including all shared occurrences. -/

namespace RustM4.Clauses

open Aeneas.Std katlang_kernel RustM2 modules.source materialization.copy

structure Remapped (a b : Analysis) (c : Copies) : Prop where
  rows : ∃ (body : graph.Instance → graph.Instance) (node : graph.Node → graph.Node),
    (∀ i, Copies.body c i = .ok (body i)) ∧ (∀ j, Copies.node c j = .ok (node j)) ∧
    b.modules.sources.val = a.modules.sources.val.map (fun x => {x with root := x.root.map body}) ∧
    b.modules.deferred.val = a.modules.deferred.val.map (fun x =>
      {x with body := body x.body, directive := node x.directive})
  admission : b.admission = a.admission

theorem renew_after_copy {a : Analysis}
    (ready : ∀ roots, SelectedRoots a roots →
      ∃ c g o, Copies.of a.program (alloc.vec.Vec.deref a.deferred.text)
        (alloc.vec.Vec.deref roots) = .ok (c,g) ∧
        Ownership.Aligned c.bodies ∧ Ownership.Aligned c.nodes ∧
        Origins.record a.deferred.origins (alloc.vec.Vec.deref c.pairs) = .ok o) :
    ∃ b, materialization.renew a = .ok b ∧
      ∃ roots c, SelectedRoots a roots ∧ Copies.of a.program
        (alloc.vec.Vec.deref a.deferred.text) (alloc.vec.Vec.deref roots) = .ok (c,b.program) ∧
        Origins.record a.deferred.origins (alloc.vec.Vec.deref c.pairs) = .ok b.deferred.origins ∧
        Remapped a b c := by
  obtain ⟨roots,chosen,run⟩ := at_renewal a
  obtain ⟨c,g,o,make,bodies,nodes,record⟩ := ready roots chosen
  obtain ⟨body,node,s,back,t,save,first,second,read,mapped,write,pending⟩ :=
    source_clause_remap bodies nodes a.modules.sources a.modules.deferred
  simp only [materialization.renew,core.slice.Slice.iter,bind_ok,run,make,
    uncurry_apply_pair,record,read,write]
  exact ⟨_,rfl,roots,c,chosen,make,record,⟨⟨body,node,first,second,mapped,pending⟩,rfl⟩⟩

end RustM4.Clauses
