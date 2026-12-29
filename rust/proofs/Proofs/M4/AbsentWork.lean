import Proofs.M4.AbsentMark
import Proofs.M4.ChildOrder

/-! Account for every live stack slot. The visit of a fresh body
can leave three cursors. A fresh expression creates just one.
A cursor needs one spare slot for the child next to its successor.
The second measure counts the remaining siblings at each cursor. -/

namespace RustM4.Configured.Absent

open Aeneas.Std katlang_kernel RustM2 modules

variable {g : graph.Graph} {s u : Walk} {xs ys : List Visit} {x : Visit}
  {i : Usize} {n : graph.Node} {b : graph.Instance} {o : Option graph.Node}

open Ownership (children Address)

structure Readable (g : graph.Graph) : Prop where
  opens : ∀ a ∈ g.bodies.val, a.opens.val < g.rows.val.length
  outputs : ∀ a ∈ g.bodies.val, a.output.val < g.rows.val.length
  properties : ∀ a ∈ g.bodies.val, ∀ m ∈ a.properties.val, m.val < g.members.val.length
  terms : ∀ e ∈ g.nodes.val, ∃ es, children g e.term = some es ∧ es.length ≤ Usize.max
  callees : ∀ e ∈ g.nodes.val, ∀ f r, e.term = .Call f r → f.val < g.nodes.val.length

def Valid (g : graph.Graph) : Visit → Prop
  | .Body _ | .Expression _ => True
  | .Bundle r _ => r.val < g.rows.val.length
  | .Properties b _ | .Arms b _ => b.val < g.bodies.val.length
  | .Children n _ => n.val < g.nodes.val.length

def spare : Visit → Nat
  | .Body _ | .Expression _ => 0
  | _ => 1

def cost (w : Walk) := 3 * unseen w.bodies + unseen w.nodes

def siblings (len : Nat) (k : Usize) := 2 * (len - k.val) + 1

def effort (g : graph.Graph) : Visit → Nat
  | .Body _ | .Expression _ => 1
  | .Bundle r k => siblings (g.rows.val[r.val]?.map (·.val.length) |>.getD 0) k
  | .Properties b k => siblings (g.bodies.val[b.val]?.map (·.properties.val.length) |>.getD 0) k
  | .Arms b k => siblings (g.bodies.val[b.val]?.map (·.arms.val.length) |>.getD 0) k
  | .Children n k =>
    siblings ((g.nodes.val[n.val]?.bind fun e => children g e.term).map List.length |>.getD 0) k

def bound (w : Walk) : List Visit → Prop
  | [] => True
  | x :: tail => tail.length + cost w + 1 + spare x ≤ Usize.max

structure Ready (g : graph.Graph) (w : Walk) (xs : List Visit) : Prop where
  stack : Stack w.work xs
  bodies : w.bodies.val.length = g.bodies.val.length
  nodes : w.nodes.val.length = g.nodes.val.length
  valid : ∀ x ∈ xs, Valid g x
  budget : bound w xs

def weight (g : graph.Graph) (xs : List Visit) := (xs.map (effort g)).sum

def progress (g : graph.Graph) (s : Walk) (xs : List Visit) (u : Walk) (ys : List Visit) :=
  cost u < cost s ∨ (cost u = cost s ∧ weight g ys < weight g xs)

/-- Conditions at the entry to the extracted step, after the pop. -/
structure Next (g : graph.Graph) (s : Walk) (x : Visit) (xs : List Visit) : Prop where
  stack : Stack s.work xs
  bodies : s.bodies.val.length = g.bodies.val.length
  nodes : s.nodes.val.length = g.nodes.val.length
  tail : ∀ y ∈ xs, Valid g y
  index : Valid g x
  room : xs.length + cost s + 1 + spare x ≤ Usize.max

structure Back (g : graph.Graph) (s : Walk) (x : Visit) (xs : List Visit)
    (u : Walk) (ys : List Visit) : Prop where
  ready : Ready g u ys
  drops : progress g s (x::xs) u ys

theorem spare_small (x : Visit) : spare x ≤ 1 := by cases x <;> simp [spare]

theorem work_pos (g : graph.Graph) (x : Visit) : 0 < effort g x := by
  cases x <;> simp [effort,siblings]

theorem Next.rest (ok : Next g s x xs) : Back g s x xs s xs := by
  refine ⟨⟨ok.stack,ok.bodies,ok.nodes,ok.tail,?_⟩,.inr ⟨rfl,?_⟩⟩
  · have cap := ok.room
    cases xs with
    | nil => trivial
    | cons y ys =>
      simp only [bound,List.length_cons] at cap ⊢
      have := spare_small y
      omega
  · simp only [weight,List.map_cons,List.sum_cons]
    have := work_pos g x
    omega

end RustM4.Configured.Absent
