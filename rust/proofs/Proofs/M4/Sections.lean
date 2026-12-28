import Proofs.M4.Collation

namespace RustM4.Access

open Aeneas.Std katlang_kernel

def sectionOf (xs : List Requirement) (lo hi : Nat) := (xs.take hi).drop lo

theorem size {xs : List Requirement} {i j : Nat} (valid : j ≤ xs.length) :
    (sectionOf xs i j).length = j-i := by simp [sectionOf,Nat.min_eq_left valid]

theorem start {xs : List Requirement} {i j : Nat} (le : i ≤ j) :
    xs.take i ++ sectionOf xs i j = xs.take j := by
  simpa [sectionOf,List.take_take,Nat.min_eq_left le] using List.take_append_drop i (xs.take j)

theorem split_at {xs : List Requirement} {i j k : Nat} (lt : i ≤ j) (gt : j ≤ k) :
    sectionOf xs i j ++ sectionOf xs j k = sectionOf xs i k := by
  suffices eq : xs.take i ++ (sectionOf xs i j ++ sectionOf xs j k) =
      xs.take i ++ sectionOf xs i k from List.append_cancel_left eq
  rw [←List.append_assoc,start lt,start gt,start (lt.trans gt)]

theorem empty (xs : List Requirement) (i : Nat) : sectionOf xs i i = [] := by
  simp [sectionOf]

theorem head {xs : List Requirement} {i j : Nat} (less : i < j) (limit : j ≤ xs.length) :
    sectionOf xs i j = xs[i] :: sectionOf xs (i+1) j := by
  have bound : i < (xs.take j).length := by simp [less,less.trans_le limit]
  unfold sectionOf
  rw [List.drop_eq_getElem_cons bound]
  simp

theorem permute {g : graph.Graph} {xs ys zs} (weave : Interleave g xs ys zs) :
    zs.Perm (xs ++ ys) := by
  induction weave with
  | empty => simp
  | @rightOnly y _ _ _ ih => simpa using ih.cons y
  | @leftOnly x _ _ _ ih => simpa only [List.cons_append] using ih.cons x
  | @left x _ _ _ _ _ _ ih => simpa only [List.cons_append] using ih.cons x
  | @right x xs y ys zs _ _ ih =>
    exact (ih.cons y).trans (List.perm_middle (a := y) (l₁ := x::xs) (l₂ := ys)).symm

end RustM4.Access
