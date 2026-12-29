import Proofs.M4.AbsentWork

/-! Advancing a cursor installs its successor before the child.
A successful lookup proves that saturating increment cannot clip
the index, including on the last representable element. -/

namespace RustM4.Configured.Absent

open Aeneas.Std katlang_kernel RustM2 modules

variable {g : graph.Graph} {s u : Walk} {xs ys : List Visit} {x : Visit}
  {i : Usize} {n : graph.Node} {b : graph.Instance} {o : Option graph.Node}

open RustM3.Layout

theorem Next.again {z child : Visit} (ok : Next g s x xs)
    (extra : spare x = 1) (valid : Valid g z) (direct : Valid g child)
    (space : spare child = 0) (pass : effort g child = 1)
    (less : effort g z + 1 < effort g x) :
    ∃ a b, walk.Pending.push s.work z = .ok a ∧
      walk.Pending.push a child = .ok b ∧
      Back g s x xs {s with work := b} (child::z::xs) := by
  have cap := ok.room
  rw [extra] at cap
  obtain ⟨a,push,one⟩ := Stack.push ok.stack z (by omega)
  obtain ⟨b,put,two⟩ := Stack.push one child (by simp;omega)
  refine ⟨a,b,push,put,⟨two,ok.bodies,ok.nodes,?_,?_⟩,.inr ⟨rfl,?_⟩⟩
  · intro j hit
    simp only [List.mem_cons] at hit
    rcases hit with rfl|rfl|mem
    · exact direct
    · exact valid
    exact ok.tail _ mem
  · change (z::xs).length + cost s + 1 + spare child ≤ _
    rw [space,List.length_cons]
    omega
  · simp only [weight,List.map_cons,List.sum_cons,pass]
    omega

theorem moves {length : Nat} (lt : i.val < length) (le : length ≤ Usize.max) :
    siblings length (inc i) + 1 < siblings length i := by
  unfold siblings
  rw [inc_val _ (lt.trans_le le)]
  omega

theorem lower {α : Type} {v : Vec α} {x} (get : v.val[i.val]? = some x) :
    siblings v.val.length (inc i) + 1 < siblings v.val.length i :=
  moves (List.getElem?_eq_some_iff.mp get).choose (by simp)

theorem Ready.take (ready : Ready g s (x::xs)) :
    ∃ a, walk.Pending.pop s.work = .ok (some x,a) ∧ Next g {s with work := a} x xs := by
  obtain ⟨a,pop,tail⟩ := Stack.pop ready.stack
  exact ⟨a,pop,tail,ready.bodies,ready.nodes,
    fun j hit => ready.valid j (.tail _ hit),ready.valid x (.head _),ready.budget⟩

def Returns (g : graph.Graph) (s : Walk) (x : Visit) (xs : List Visit) :=
  ∃ o u ys, Walk.step s g x = .ok (o,u) ∧
    (∀ n, o = some n → n.val < g.nodes.val.length) ∧ Back g s x xs u ys

end RustM4.Configured.Absent
