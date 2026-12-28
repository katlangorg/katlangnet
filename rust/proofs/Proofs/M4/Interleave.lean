import Proofs.M4.OutputPositions

namespace RustM4.Ownership

open Aeneas.Std katlang_kernel RustM2

variable {l : scope.Level} {g : graph.Graph} {it : Iter graph.Member}
variable {values : Slice graph.Node} {i : Usize} {ms : List graph.Member} {counts : List Nat}

theorem interleave (id : graph.Instance) (tail : Rest it ms)
    (holders : List.Forall₂ (HolderCost g) ms counts)
    (inside : i.val ≤ values.val.length)
    (room : l.written.val.length + (values.val.length-i.val) + counts.sum ≤ Usize.max) :
    ∃ v j rs, scope.Level.rows_loop0 it l g id values i = .ok ({l with written := v},j) ∧
      v.val = l.written.val ++ rs ∧ Woven g id values.val ms i.val j.val rs ∧
      v.val.length + (values.val.length-j.val) ≤ Usize.max := by
  induction holders generalizing it i l with
  | nil =>
    exact ⟨l.written,i,[],by rw [scope.Level.rows_loop0,exhausted tail];simp,
      by simp,.nil,by simpa using room⟩
  | @cons m k ms counts h _ ih =>
    obtain ⟨j,get,rest⟩ := more tail
    obtain ⟨p,a,atM,atBody,cost⟩ := h
    have property : graph.Graph.property g m = .ok p := by simp [graph.Graph.property,fetch,atM]
    have body := (Admit.body_iff g _ _).mpr atBody
    rw [scope.Level.rows_loop0,get,bind_ok]
    simp only [List.sum_cons] at room
    cases stamp : beforeAssignment a with
    | none =>
      obtain ⟨v,u,rs,run,out,written,len⟩ := ih (l := l) (i := i) rest inside (by omega)
      refine ⟨v,u,rs,?_,out,.skip atM atBody stamp written,len⟩
      cases eq : a.assignment with
      | none => simp [property,body,eq,run]
      | some x =>
        cases x <;> simp [beforeAssignment,eq] at stamp <;> simp [property,body,eq,run]
    | some n =>
      rw [stamp] at cost
      obtain ⟨rhs,source,sz⟩ := cost
      have holder : a.assignment = some (.Holder n) := by
        cases eq : a.assignment with
        | none => simp [beforeAssignment,eq] at stamp
        | some x =>
          cases x <;> simp [beforeAssignment,eq] at stamp
          subst n
          rfl
      obtain ⟨v,u,first,part,left,cs,cut,use⟩ := until_holder (l := l) (values := values)
        (i := i) id n rfl (by rw [List.length_drop];omega)
      have inRange : u.val ≤ values.val.length := by omega
      obtain ⟨w,assign,right⟩ := right_side (l := {l with written := v}) atBody source
        (by simp [left];omega)
      obtain ⟨z,r,rs,run,out,written,len⟩ := ih (l := {l with written := w}) rest inRange
        (by simp [right,left];omega)
      rw [cut] at written
      refine ⟨z,r,first ++ rhs.map (assignment p.body) ++ rs,?_,by simp [out,right,left],
        .holder atM atBody stamp source cs written,len⟩
      simp [property,body,holder,part,assign]
      exact run

end RustM4.Ownership
