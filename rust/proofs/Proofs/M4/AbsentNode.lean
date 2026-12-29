import Proofs.M4.AbsentCursors

/-! A visited expression contributes no work. A fresh one hands
the directive check its valid address and schedules one continuation. -/

namespace RustM4.Configured.Absent

open Aeneas.Std katlang_kernel RustM2 modules

variable {g : graph.Graph} {s u : Walk} {xs ys : List Visit} {x : Visit}
  {i : Usize} {n : graph.Node} {b : graph.Instance} {o : Option graph.Node}

def follow (n : graph.Node) : graph.Term → Visit
  | .Block b => .Body b
  | _ => .Children n 0#usize

theorem node_step {e : graph.Expression} {v : Slice Bool} {a : walk.Pending Visit}
    (set : modules.first s.nodes.slice n = .ok (true,v))
    (read : g.nodes.val[n.val]? = some e)
    (push : walk.Pending.push s.work (follow n e.term) = .ok a) :
    Walk.step s g (.Expression n) = .ok (some n,{s with work := a,nodes := ⟨v⟩}) := by
  have item : graph.Graph.expr g n = .ok e := by simp [graph.Graph.expr,fetch,read]
  simp only [Walk.step,lift,alloc.vec.Vec.deref_mut,set,item,bind_ok,uncurry_apply_pair,ite_true]
  cases term : e.term <;> simp only [term,follow] at push <;> simp only [push,bind_ok]

theorem Next.expression (ok : Next g s (.Expression n) xs) :
    Returns g s (.Expression n) xs := by
  obtain ⟨flag,v,test,h⟩ := marked s.nodes n
  cases flag with
  | false =>
    refine ⟨none,s,xs,?_,by simp,ok.rest⟩
    simp [Walk.step,lift,alloc.vec.Vec.deref_mut,test,h.same]
  | true =>
    obtain ⟨inside,len,one⟩ := h.exact
    rw [ok.nodes] at inside
    obtain ⟨e,read⟩ := element inside
    have allowed : Valid g (follow n e.term) := by
      cases e.term <;> trivial
    have cap := ok.room
    obtain ⟨a,push,stack⟩ := ok.stack.push (follow n e.term) (by omega)
    have diff : cost {s with work := a,nodes := ⟨v⟩} + 1 = cost s := by
      change 3 * unseen s.bodies + unseen ⟨v⟩ + 1 = _
      rw [Nat.add_assoc,one]
      rfl
    refine ⟨_,_,_,node_step test read push,?_,
      ⟨stack,ok.bodies,len.trans ok.nodes,?_,?_⟩,.inl (by omega)⟩
    · intro m eq
      cases Option.some.inj eq
      exact inside
    · intro j hit
      rcases List.mem_cons.mp hit with rfl|mem
      · exact allowed
      exact ok.tail _ mem
    · rw [bound]
      have := spare_small (follow n e.term)
      omega

end RustM4.Configured.Absent
