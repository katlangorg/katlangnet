import Proofs.M4.Interleave

namespace RustM4.Ownership

open Aeneas.Std katlang_kernel RustM2

variable {g : graph.Graph} {l : scope.Level} {id : graph.Instance}
variable {a : graph.Algorithm} {nodes : List graph.Node} {counts : List Nat}

theorem written_rows (read : g.bodies.val[id.val]? = some a)
    (output : containsRows g a.output nodes)
    (holders : List.Forall₂ (HolderCost g) a.properties.val counts)
    (room : l.written.val.length + nodes.length + counts.sum ≤ Usize.max) :
    ∃ v rows, scope.Level.rows l g id = .ok {l with written := v} ∧
      v.val = l.written.val ++ rows ∧ Written g id rows := by
  obtain ⟨values,body,rfl⟩ := source_rows output
  have rest : Rest ⟨alloc.vec.Vec.deref a.properties,0⟩ a.properties.val := by simp [Rest]
  obtain ⟨v,j,rs,left,part,cert,space⟩ :=
    interleave (l := l) (values := values) (i := 0#usize) id rest holders (by simp)
      (by simpa using room)
  obtain ⟨w,ys,right,total,seq⟩ := suffix (l := {l with written := v})
    (values := values) (i := j) id rfl (by simpa using space)
  refine ⟨w,rs ++ ys,?_,by simp [total,part],a,values.val,j.val,rs,ys,read,output,cert,seq,rfl⟩
  simp [scope.Level.rows,(Admit.body_iff g _ _).mpr read,body,core.slice.Slice.iter,left]
  exact right

end RustM4.Ownership
