import Proofs.M4.DiscoverCompact

/-! A syntax occurrence pays for its own visit and its operand
cursors. Adjacent subtrees may be separated after counting.
No occurrence is charged for traversing a stored fallback. -/

namespace RustM4.SourceImage.Discovery

open Aeneas.Std katlang_kernel Ownership RustM3.Layout

variable {g : graph.Graph} {xs ys : List Job} {k : Nat}
  {n : graph.Node} {e : graph.Expression} {es : List Ownership.Address}

theorem Forest.split (h : Forest g (xs ++ ys) k) :
    ∃ a b, Forest g xs a ∧ Forest g ys b ∧ k = a + b := by
  induction xs generalizing k with
  | nil => exact ⟨0,k,.empty,h,by simp⟩
  | cons j xs ih =>
    rw [List.cons_append] at h
    cases h with
    | body read inside tail =>
      obtain ⟨_,_,left,right,eq⟩ := ih tail
      exact ⟨_,_,.body read inside left,right,by omega⟩
    | row read inside tail =>
      obtain ⟨_,_,left,right,eq⟩ := ih tail
      exact ⟨_,_,.row read inside left,right,by omega⟩
    | rest read order inside tail =>
      obtain ⟨_,_,left,right,eq⟩ := ih tail
      exact ⟨_,_,.rest read order inside left,right,by omega⟩

def target : Ownership.Address → List Job
  | (_, .inr .Fallback) => []
  | (v, _) => [.row v]

private theorem at_edge {x : Ownership.Address} {i : Usize} :
    operands n i (some x) = target x ++ [.rest n (inc i)] := by
  obtain ⟨_,s|p⟩ := x
  · rfl
  cases p <;> rfl

theorem cursors {u : Nat} (read : g.nodes.val[n.val]? = some e)
    (order : children g e.term = some es) (small : es.length ≤ Usize.max)
    {i : Usize} {tail : List Ownership.Address} (fromHere : es.drop i.val = tail)
    (below : Compact g (tail.flatMap target) k u) :
    Compact g [.rest n i] (k + tail.length + 1) (u + 1) := by
  induction tail generalizing i k u with
  | nil =>
    have noneAt : es[i.val]? = none := by
      simpa using congrArg List.head? fromHere
    rw [List.flatMap_nil] at below
    cases below
    have zero : Compact g (operands n i es[i.val]?) 0 0 := by
      rw [noneAt]
      exact .empty
    simpa [terminal,noneAt] using Compact.rest read order zero Compact.empty
  | cons x tail ih =>
    have someAt : es[i.val]? = some x := by
      simpa using congrArg List.head? fromHere
    have low := (List.getElem?_eq_some_iff.mp someAt).choose
    have later : es.drop (inc i).val = tail := by
      rw [inc_val _ (low.trans_le small),← List.drop_drop,fromHere]
      rfl
    rw [List.flatMap_cons] at below
    obtain ⟨a,b,c,d,first,rest,eq,slots⟩ := below.split
    have inside := first.append (ih later rest)
    rw [List.length_cons,show k + (tail.length + 1) + 1 =
        a + (b + tail.length + 1) + 0 + 1 by omega]
    have after : Compact g (operands n i es[i.val]?) (a + (b + tail.length + 1)) (c + (d + 1)) := by
      rwa [someAt,at_edge]
    simpa [terminal,someAt,slots,Nat.add_assoc] using Compact.rest read order after Compact.empty

end RustM4.SourceImage.Discovery
