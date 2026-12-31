import Proofs.M4.Index

/-! When `close` rebuilds a clause body, two of its parts name other bodies
directly: the arms and the holder of a projection. Both go through one map
from bodies to their copies. A body without a copy keeps its handle, and
neither operation asks whether that handle is stored. Arms keep their
order, their repetitions and every field but the body. -/

namespace RustM4.Clauses

open Aeneas.Std katlang_kernel RustM2 materialization.copy

/-- An aligned index answers for every handle. -/
private theorem answered {c : Copies} (aligned : Ownership.Aligned c.bodies)
    (i : graph.Instance) : ∃ j, Copies.body c i = .ok j := by
  obtain ⟨out,get,_⟩ := Ownership.indexed aligned i 0#usize
  rw [Copies.body,get,bind_ok]
  cases out with
  | none => exact ⟨i,rfl⟩
  | some j => exact ⟨j,rfl⟩

/-- The loop appends one arm for each arm that remains. The new vector never
outgrows the one that is read, so no push can fail. -/
private theorem rebuilt {c : Copies} (aligned : Ownership.Aligned c.bodies)
    {it : Iter graph.Arm} {xs : List graph.Arm} {done : Vec graph.Arm}
    (tail : Rest it xs) (space : done.val.length + xs.length ≤ Usize.max) :
    ∃ out ys, Copies.arms_loop it c done = .ok out ∧ out.val = done.val ++ ys ∧
      List.Forall₂ (fun x y : graph.Arm =>
        y = {x with body := y.body} ∧ Copies.body c x.body = .ok y.body) xs ys := by
  induction xs generalizing it done with
  | nil =>
    rw [Copies.arms_loop,exhausted tail,bind_ok]
    exact ⟨done,[],rfl,by simp,.nil⟩
  | cons x xs ih =>
    obtain ⟨next,step,rest⟩ := more tail
    obtain ⟨j,copy⟩ := answered aligned x.body
    simp only [List.length_cons] at space
    obtain ⟨grown,put,eq⟩ := RustM2.push done {x with body := j} (by omega)
    obtain ⟨out,ys,run,shape,each⟩ := ih rest (done := grown) (by simp [eq]; omega)
    refine ⟨out,{x with body := j} :: ys,?_,by simp [shape,eq],.cons ⟨rfl,copy⟩ each⟩
    rw [Copies.arms_loop,step,bind_ok]
    simp only [uncurry_apply_pair,copy,put,bind_ok,run]

/-- Both operations return for any body that can be read. Among the
assignments only a projection changes, and it keeps its ordinal. -/
theorem source_copy_arms {g : graph.Graph} {i : graph.Instance} {a : graph.Algorithm}
    {c : Copies} (aligned : Ownership.Aligned c.bodies)
    (read : g.bodies.val[i.val]? = some a) :
    ∃ arms assignment, Copies.arms c g i = .ok arms ∧
      List.Forall₂ (fun x y : graph.Arm =>
        y = {x with body := y.body} ∧ Copies.body c x.body = .ok y.body)
        a.arms.val arms.val ∧
      Copies.assignment c a.assignment = .ok assignment ∧
      (match a.assignment with
       | some (.Projection holder k) =>
         ∃ j, Copies.body c holder = .ok j ∧ assignment = some (.Projection j k)
       | _ => assignment = a.assignment) := by
  have start := rest_start (alloc.vec.Vec.deref a.arms)
  rw [deref_val] at start
  obtain ⟨arms,ys,run,shape,each⟩ :=
    rebuilt aligned start (done := alloc.vec.Vec.new _) (by simp)
  rw [new_val,List.nil_append] at shape
  subst shape
  have made : Copies.arms c g i = .ok arms := by
    simpa [Copies.arms,graph.Graph.body,fetch,read,core.slice.Slice.iter] using run
  cases a.assignment with
  | none => exact ⟨arms,_,made,each,rfl,rfl⟩
  | some d =>
    cases d with
    | Projection holder k =>
      obtain ⟨j,copy⟩ := answered aligned holder
      exact ⟨arms,_,made,each,by rw [Copies.assignment,copy,bind_ok],j,copy,rfl⟩
    | Holder | Helper => exact ⟨arms,_,made,each,rfl,rfl⟩

end RustM4.Clauses
