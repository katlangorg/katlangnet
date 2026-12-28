import Proofs.M4.ParentMarks

namespace RustM4.ParentGraph

open Aeneas.Std katlang_kernel Structural Ownership

variable {g : graph.Graph} {d : Network} {p : Part} {seen : List Part}

abbrev Task := admission.order.Task
abbrev Work := walk.Pending Task

def walkFrom (g : graph.Graph) (w : Work) (v : Found) (i : Marks) :=
  admission.order.parents_loop w g.levels g.next_identity g.names g.nodes g.rows g.links
    g.patterns g.bodies g.members v i

variable {i j : Marks} {v : Found} {w : Work} {xs : List Task}

theorem finished (stack : Stack w []) (g : graph.Graph) (v : Found) (i : Marks) :
    walkFrom g w v i = .ok v := by
  rw [walkFrom,admission.order.parents_loop,Stack.nil stack,bind_ok]
  rfl

theorem skip (stack : Stack w (.Enter p::xs))
    (old : admission.order.fresh i p = .ok (false,i)) (g : graph.Graph) (v : Found) :
    ∃ t, walkFrom g w v i = walkFrom g t v i ∧ Stack t xs := by
  obtain ⟨t,take,tail⟩ := Stack.pop stack
  refine ⟨t,?_,tail⟩
  rw [walkFrom,admission.order.parents_loop,take,bind_ok]
  simp [old,walkFrom]

def write (p : Part) (v : Found) : Result Found :=
  match p with
  | .Level k => alloc.vec.Vec.push v k
  | _ => .ok v

theorem written (eq : v.val = seen.filterMap parent) (room : seen.length < Usize.max) (p : Part) :
    ∃ u, write p v = .ok u ∧ u.val = (seen ++ [p]).filterMap parent := by
  have capacity : v.val.length < Usize.max := by
    rw [eq]
    exact lt_of_le_of_lt (List.length_filterMap_le _ _) room
  cases p with
  | Level k =>
    obtain ⟨u,put,append⟩ := RustM2.push v k capacity
    exact ⟨u,put,by simp [append,eq,parent]⟩
  | _ => exact ⟨v,rfl,by simp [parent,eq]⟩

theorem enter (stack : Stack w (.Enter p::xs))
    (new : admission.order.fresh i p = .ok (true,j))
    (width : xs.length ≤ seen.length) (eq : v.val = seen.filterMap parent)
    (room : seen.length < Usize.max) (g : graph.Graph) :
    ∃ t u, walkFrom g w v i = walkFrom g t u j ∧ Stack t (.More p 0#usize::xs) ∧
      u.val = (seen ++ [p]).filterMap parent := by
  obtain ⟨s,take,tail⟩ := Stack.pop stack
  obtain ⟨t,push,more⟩ := Stack.push tail (.More p 0#usize) (by omega)
  obtain ⟨u,put,append⟩ := written eq room p
  refine ⟨t,u,?_,more,append⟩
  rw [walkFrom,admission.order.parents_loop,take,bind_ok]
  cases p <;> simp only [write] at put <;>
    simp [new,put,push,walkFrom]

end RustM4.ParentGraph
