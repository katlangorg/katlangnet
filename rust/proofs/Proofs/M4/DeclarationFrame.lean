import Proofs.M4.RecordEntry

namespace RustM4.Admit.Walk

open Aeneas.Std katlang_kernel RustM2 Structural Ownership ParentGraph

variable {g : graph.Graph} {d : Network} {xs : List Part} {s : Order} {p : Part}
    {w : Work} {todo : List Task} {i j : Marks} {k : Usize}

def visit (g : graph.Graph) (w : Work) (s : Order) (i : Marks) :=
  admission.order.traverse_loop w g false s i

theorem done (stack : Stack w []) (g : graph.Graph) (s : Order) (i : Marks) :
    visit g w s i = .ok s := by
  rw [visit,admission.order.traverse_loop,Stack.nil stack,bind_ok]
  rfl

theorem again (stack : Stack w (.Enter p::todo))
    (seen : admission.order.fresh i p = .ok (false,i)) (table : Table g d)
    (here : p ∈ d.nodes) (log : Tally g d xs s) :
    ∃ t j, visit g w s i = visit g t {s with shared := j} i ∧ Stack t todo ∧
      Tally g d xs {s with shared := j} ∧ (∀ q, Marked j q ↔ Marked s.shared q ∨ q = p) := by
  obtain ⟨t,take,tail⟩ := Stack.pop stack
  obtain ⟨_,j,put,recorded,marked⟩ := shared_part table here log
  exact ⟨t,j,by rw [visit,admission.order.traverse_loop,take,bind_ok]; simp [seen,put,visit],
    tail,recorded,marked⟩

theorem add (stack : Stack w (.Enter p::todo))
    (fresh : admission.order.fresh i p = .ok (true,j))
    (extended : Tracked d j (xs ++ [p])) (table : Table g d) (t : Tally g d xs s)
    (size : todo.length + s.after.val.length = xs.length) :
    ∃ y r, visit g w s i = visit g y r j ∧ Stack y (.More p 0#usize::todo) ∧
      Tally g d (xs ++ [p]) r ∧ r.after = s.after ∧ r.shared = s.shared := by
  obtain ⟨u,take,tail⟩ := Stack.pop stack
  obtain ⟨r,y,put,ok,jobs,eq,marks⟩ := insert_task table t extended.unique extended.inside tail size
  refine ⟨y,r,?_,jobs,ok,eq,marks⟩
  rw [visit,admission.order.traverse_loop,take,bind_ok]
  simp [fresh,put,visit]

end RustM4.Admit.Walk
