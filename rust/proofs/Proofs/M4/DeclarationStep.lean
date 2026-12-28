import Proofs.M4.DeclarationFrame

namespace RustM4.Admit.Walk

open Aeneas.Std katlang_kernel RustM2 Structural Ownership ParentGraph

variable {g : graph.Graph} {d : Network} {xs : List Part} {s : Order} {p : Part}
    {w : Work} {todo : List Task} {i : Marks} {k : Usize}

theorem close (stack : Stack w (.More p k::todo))
    (read : preflight.edges.child g p k true = .ok none)
    (table : Table g d) (t : Tally g d xs s)
    (len : xs.length ≤ d.nodes.length) (left : s.after.val.length < xs.length) (first : p ∈ xs)
    (settled : ∀ e ∈ d.children p, e.part ∈ s.after.val) (i : Marks) :
    ∃ y r, visit g w s i = visit g y r i ∧ Stack y todo ∧ Tally g d xs r ∧
      r.after.val = s.after.val ++ [p] ∧ r.shared = s.shared := by
  obtain ⟨y,take,jobs⟩ := Stack.pop stack
  obtain ⟨v,finish,ok,eq⟩ := complete_part table t len left first settled
  refine ⟨y,{s with after := v},?_,jobs,ok,eq,rfl⟩
  rw [visit,admission.order.traverse_loop,take,bind_ok]
  simp [read,finish,visit]

theorem follow {e : Arc} (stack : Stack w (.More p k::todo))
    (edge : preflight.edges.child g p k true = .ok (some e))
    (s : Order) (i : Marks) (space : todo.length + 1 < Usize.max) :
    ∃ y, visit g w s i = visit g y s i ∧ Stack y (.Enter e.part:: .More p (inc k)::todo) := by
  obtain ⟨t,take,tail⟩ := Stack.pop stack
  obtain ⟨a,again,more⟩ := Stack.push tail (.More p (inc k)) (by omega)
  obtain ⟨y,add,all⟩ := Stack.push more (.Enter e.part) (by simpa)
  refine ⟨y,?_,all⟩
  rw [visit,admission.order.traverse_loop,take,bind_ok]
  unfold inc at again
  simp [edge,lift,again,add,visit]

end RustM4.Admit.Walk
