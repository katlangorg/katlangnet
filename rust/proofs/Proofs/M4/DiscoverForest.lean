import Proofs.M4.DiscoverBody
import Proofs.M4.DiscoverCursor
import Proofs.M4.DiscoverLeaf

/-! Count occurrences at a scan root. Arbitrary graph links need not
form a finite forest. Count repeated occurrences separately and do
not require anything about components outside this scan. The bound
counts cursors, including the final one after the last operand.
A directive may cut off a whole suffix of its syntactic subtree. -/

namespace RustM4.SourceImage.Discovery

open Aeneas.Std katlang_kernel modules.discover Ownership

inductive Forest (g : graph.Graph) : List Job → Nat → Prop where
  | empty : Forest g [] 0
  | body {b : graph.Instance} {a xs k m} :
      g.bodies.val[b.val]? = some a → Forest g (contents g a) k → Forest g xs m →
      Forest g (.body b :: xs) (k + m + 1)
  | row {n : graph.Node} {e xs k m} :
      g.nodes.val[n.val]? = some e → Forest g [nested n e.term] k → Forest g xs m →
      Forest g (.row n :: xs) (k + m + 1)
  | rest {n : graph.Node} {i : Usize} {e es xs k m} :
      g.nodes.val[n.val]? = some e → Ownership.children g e.term = some es →
      Forest g (operands n i es[i.val]?) k → Forest g xs m →
      Forest g (.rest n i :: xs) (k + m + 1)

variable {g : graph.Graph} {xs ys : List Job} {k m : Nat} {s : Scan}

theorem Forest.append (h : Forest g xs k) (t : Forest g ys m) :
    Forest g (xs ++ ys) (k + m) := by
  induction h with
  | empty => simpa using t
  | body read inside _ _ ih =>
    rw [List.cons_append,Nat.add_right_comm _ 1, Nat.add_assoc _ _ m]
    exact .body read inside ih
  | row read inside _ _ ih =>
    rw [List.cons_append,Nat.add_right_comm _ 1, Nat.add_assoc _ _ m]
    exact .row read inside ih
  | rest read order inside _ _ ih =>
    rw [List.cons_append,Nat.add_right_comm _ 1, Nat.add_assoc _ _ m]
    exact .rest read order inside ih

theorem Forest.length (h : Forest g xs k) : xs.length ≤ k := by
  induction h <;> simp only [List.length_cons,List.length_nil] <;> omega

theorem Holds.empty {p : Work} (h : Holds p []) : walk.Pending.pop p = .ok (none,p) := by
  obtain ⟨tasks,stack,eq⟩ := h
  cases tasks
  · exact Stack.nil stack
  contradiction

theorem Holds.take {p : Work} {j} (h : Holds p (j :: xs)) :
    ∃ t q, walk.Pending.pop p = .ok (some t,q) ∧ job t = j ∧ Holds q xs := by
  obtain ⟨tasks,stack,eq⟩ := h
  cases tasks with
  | nil => contradiction
  | cons t tasks =>
    obtain ⟨q,pop,after⟩ := Stack.pop stack
    obtain ⟨rfl,rfl⟩ := List.cons.inj eq
    exact ⟨t,q,pop,rfl,tasks,after,rfl⟩

end RustM4.SourceImage.Discovery
