import Relations.M4.WrittenRows
import Proofs.M4.Iteration
import Proofs.M4.Priority

namespace RustM4.Ownership

open Aeneas.Std katlang_kernel RustM2

variable {g : graph.Graph} {l : scope.Level} {id : graph.Instance}
variable {a : graph.Algorithm} {xs : List graph.Node} {it : Iter graph.Node}

theorem source_rows {id : graph.Rows} (contents : containsRows g id xs) :
    ∃ values, graph.Graph.bundle_items g id = .ok values ∧ values.val = xs := by
  obtain ⟨v,get,rfl⟩ := contents
  exact ⟨alloc.vec.Vec.deref v,by simp [graph.Graph.bundle_items,fetch,get],by simp⟩

theorem rhs_loop (id : graph.Instance) (tail : Rest it xs)
    (room : l.written.val.length + xs.length ≤ Usize.max) :
    ∃ v, scope.Level.rhs_loop it l id = .ok {l with written := v} ∧
      v.val = l.written.val ++ xs.map (assignment id) := by
  induction xs generalizing it l with
  | nil => exact ⟨l.written,by rw [scope.Level.rhs_loop,exhausted tail];simp,by simp⟩
  | cons x xs ih =>
    obtain ⟨j,get,rest⟩ := more tail
    simp only [List.length_cons] at room
    obtain ⟨v,put,size⟩ := RustM2.push l.written (assignment id x) (by omega)
    obtain ⟨w,run,eq⟩ := ih (l := {l with written := v}) rest (by simp [size];omega)
    refine ⟨w,?_,by simp [eq,size]⟩
    unfold assignment at put
    rw [scope.Level.rhs_loop,get,bind_ok]
    simp [put]
    exact run

theorem right_side (read : g.bodies.val[id.val]? = some a)
    (source : containsRows g a.output xs) (room : l.written.val.length + xs.length ≤ Usize.max) :
    ∃ v, scope.Level.rhs l g id = .ok {l with written := v} ∧
      v.val = l.written.val ++ xs.map (assignment id) := by
  obtain ⟨values,bundle,rfl⟩ := source_rows source
  have rest : Rest ⟨values,0⟩ values.val := by simp [Rest]
  obtain ⟨v,run,eq⟩ := rhs_loop id rest room
  refine ⟨v,?_,eq⟩
  simp [scope.Level.rhs,(Admit.body_iff g _ _).mpr read,bundle,
    SharedSlice.Insts.CoreIterTraitsCollectIntoIteratorSharedIter.into_iter]
  exact run

end RustM4.Ownership
