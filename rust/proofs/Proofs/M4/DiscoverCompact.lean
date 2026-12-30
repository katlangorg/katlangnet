import Proofs.M4.DiscoverForest

/-! The number of iterations may exceed the size of the stack by
a large factor. Count each body and each ordinary row once. A row
hands its slot to its child cursor. That cursor reuses the same
slot until the end of the operand list. A block hands its slot to
the body, so it needs no additional storage. -/

namespace RustM4.SourceImage.Discovery

open Aeneas.Std katlang_kernel Ownership

def terminal (es : List Ownership.Address) (i : Usize) : Nat :=
  if es[i.val]?.isSome then 0 else 1

inductive Compact (g : graph.Graph) : List Job → Nat → Nat → Prop where
  | empty : Compact g [] 0 0
  | body {b : graph.Instance} {a xs k m u v} :
      g.bodies.val[b.val]? = some a → Compact g (contents g a) k u → Compact g xs m v →
      Compact g (.body b :: xs) (k + m + 1) (u + v + 1)
  | row {n : graph.Node} {e xs k m u v} :
      g.nodes.val[n.val]? = some e → Compact g [nested n e.term] k u → Compact g xs m v →
      Compact g (.row n :: xs) (k + m + 1) (u + v)
  | rest {n : graph.Node} {i : Usize} {e es xs k m u v} :
      g.nodes.val[n.val]? = some e → children g e.term = some es →
      Compact g (operands n i es[i.val]?) k u → Compact g xs m v →
      Compact g (.rest n i :: xs) (k + m + 1) (u + v + terminal es i)

variable {g : graph.Graph} {xs ys : List Job} {k m u v : Nat}

theorem Compact.forest (h : Compact g xs k u) : Forest g xs k := by
  induction h with
  | empty => exact .empty
  | body read _ _ inside tail => exact .body read inside tail
  | row read _ _ inside tail => exact .row read inside tail
  | rest read order _ _ inside tail => exact .rest read order inside tail

theorem Compact.length (h : Compact g xs k u) : xs.length ≤ u := by
  induction h with
  | empty => exact le_rfl
  | body => simp only [List.length_cons]; omega
  | row _ _ _ a _ => simp only [List.length_cons,List.length_nil] at a ⊢; omega
  | @rest n i e es xs _ _ a b _ _ _ _ inside tail =>
    have reserve : 1 ≤ a + terminal es i := by
      unfold terminal
      cases eq : es[i.val]? with
      | none => simp
      | some x =>
        rw [eq] at inside
        obtain ⟨_,pos|p⟩ := x
        · simp [operands] at inside
          omega
        cases p <;> simp [operands] at inside <;> omega
    rw [List.length_cons]
    omega

theorem Compact.append (h : Compact g xs k u) (t : Compact g ys m v) :
    Compact g (xs ++ ys) (k + m) (u + v) := by
  induction h with
  | empty => simpa using t
  | body read inside _ _ ih =>
    rw [List.cons_append,Nat.add_right_comm _ 1, Nat.add_assoc _ _ m,
      Nat.add_right_comm _ 1 v, Nat.add_assoc _ _ v]
    exact .body read inside ih
  | row read inside _ _ ih =>
    rw [List.cons_append,Nat.add_right_comm _ 1, Nat.add_assoc _ _ m,Nat.add_assoc _ _ v]
    exact .row read inside ih
  | rest read order inside _ _ ih =>
    rw [List.cons_append,Nat.add_right_comm _ 1, Nat.add_assoc _ _ m,
      Nat.add_right_comm _ _ v, Nat.add_assoc _ _ v]
    exact .rest read order inside ih

theorem Compact.split (h : Compact g (xs ++ ys) k u) :
    ∃ a b c d, Compact g xs a c ∧ Compact g ys b d ∧ k = a + b ∧ u = c + d := by
  induction xs generalizing k u with
  | nil => exact ⟨0,k,0,u,.empty,h,by simp,by simp⟩
  | cons j xs ih =>
    rw [List.cons_append] at h
    cases h with
    | body read inside tail =>
      obtain ⟨_,_,_,_,left,right,_,_⟩ := ih tail
      exact ⟨_,_,_,_,.body read inside left,right,by omega,by omega⟩
    | row read inside tail =>
      obtain ⟨_,_,_,_,left,right,_,_⟩ := ih tail
      exact ⟨_,_,_,_,.row read inside left,right,by omega,by omega⟩
    | rest read order inside tail =>
      obtain ⟨_,_,_,_,left,right,_,_⟩ := ih tail
      exact ⟨_,_,_,_,.rest read order inside left,right,by omega,by omega⟩

end RustM4.SourceImage.Discovery
