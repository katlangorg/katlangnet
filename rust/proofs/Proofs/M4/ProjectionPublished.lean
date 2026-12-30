import Proofs.M4.ProjectionApplication

/-! Check the projection of the retained root under the same
conditions that protect every other entry in the graph. The root
may be pending, require arguments, or lie outside the fragment. -/

namespace RustM4.DeliveryProof

open Aeneas.Std katlang_kernel RustM2

variable {a : Analysis} {id : graph.Instance}

theorem Reads.published (h : Reads a) (atId : id.val < a.program.bodies.val.length)
    (shape : syntax.Worksheet) : ∃ r, projection.published a id shape = .ok r := by
  obtain ⟨root,get,valid,props⟩ := body h.table atId
  obtain ⟨opens,bundle,_⟩ := rows h.table valid.1
  obtain ⟨ps,items⟩ := patterns valid.2.2.1
  obtain ⟨o,single,good⟩ := one h.table valid.2.1
  simp only [projection.published,get,bundle,items,single,core.slice.Slice.is_empty,bind_ok]
  split
  · exact ⟨_,rfl⟩
  split
  case isFalse => exact ⟨_,rfl⟩
  split
  case isFalse => exact ⟨_,rfl⟩
  cases o with
  | none => exact ⟨_,rfl⟩
  | some row =>
    have atRow := good row rfl
    cases shape with
    | Literal v =>
      obtain ⟨e,expr,_⟩ := node h.table atRow
      obtain ⟨r,test⟩ := constant e.term v
      simp only [alloc.vec.Vec.is_empty,expr,test,bind_ok]
      split
      · cases r <;> exact ⟨_,rfl⟩
      exact ⟨_,rfl⟩
    | Application w =>
      simp only [fetch,deref_val,bind_ok]
      split
      · cases first : root.properties.val[(0#usize).val]? with
        | none => exact ⟨_,rfl⟩
        | some m => exact h.application (props _ (List.mem_of_getElem? first)) atRow w
      exact ⟨_,rfl⟩

end RustM4.DeliveryProof
