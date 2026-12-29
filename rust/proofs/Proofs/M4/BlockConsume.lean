import Proofs.M4.BlockAppend

/-! Disjoint row destinations prevent one append from giving the
same block to two suspended callbacks. -/

namespace RustM4.ParserRoom.Blocks

open Aeneas.Std katlang_kernel RustM3 parser

variable {a b c : raw.Tree} {xs ys : List Action} {x : Action} {i j : Nat}
  {n : raw.Node} {out : raw.Bundle}

theorem swap (l p r : List Nat) : (l ++ (p ++ r)).Perm (p ++ (l ++ r)) := by
  rw [←List.append_assoc,←List.append_assoc]
  exact List.perm_append_comm.append_right _

private theorem eq_other {f g : Nat → List Nat} (same : ∀ k, i ≠ k → f k = g k)
    {ks : List Nat} (outside : i ∉ ks) : ks.flatMap f = ks.flatMap g := by
  induction ks with
  | nil => rfl
  | cons h t ih =>
    simp only [List.mem_cons,not_or] at outside
    rw [List.flatMap_cons,List.flatMap_cons,same h outside.1,ih outside.2]

private theorem once {f g : Nat → List Nat} {p ks} (same : ∀ k, i ≠ k → f k = g k)
    (append : f i = g i ++ p) (unique : List.Nodup ks) (here : i ∈ ks) :
    (ks.flatMap f).Perm (p ++ ks.flatMap g) := by
  induction ks with
  | nil => cases here
  | cons h t ih =>
    obtain ⟨first,tail⟩ := List.nodup_cons.mp unique
    rw [List.flatMap_cons,List.flatMap_cons]
    rcases List.mem_cons.mp here with rfl | later
    · rw [append,eq_other same first,List.append_assoc]
      exact swap _ _ _
    rw [same h (fun e => first (e ▸ later))]
    exact ((ih tail later).append_left _).trans (swap _ _ _)

theorem Put.insert (push : Put a b i n) (ok : Sound a xs) (active : i ∈ slots a xs) :
    (pool b xs).Perm (direct a n ++ pool a xs) := by
  obtain ⟨add,rest⟩ := push.addresses
  have move : (queued b xs).Perm (direct a n ++ queued a xs) := by
    rw [queued,push.toGrowth.slots_eq ok]
    exact once rest add ok.disjoint active
  have left := rearrange b xs
  rw [push.claims] at left
  refine left.trans ?_
  have front := (move.append_left (xs.flatMap future)).trans (swap _ _ _)
  have both := front.append_right (claimed a)
  rw [List.append_assoc (direct a n)] at both
  exact both.trans ((rearrange a xs).symm.append_left _)

theorem Put.consume (push : Put a b i n) (ok : Sound a xs)
    (value : Available a xs n) : Sound b xs := by
  by_cases active : i ∈ slots a xs
  case neg => exact (push.quiet active).sound ok
  have perm := push.insert ok active
  apply push.toGrowth.finish ok (push.saved ok value.bound)
  · apply perm.nodup_iff.mpr
    refine List.nodup_append.mpr ⟨value.simple,ok.unique,?_⟩
    intro x h y m eq
    exact (value.direct_free h).2 (eq.symm ▸ m)
  intro k mem
  rw [push.unaltered]
  rcases List.mem_append.mp (perm.mem_iff.mp mem) with first | last
  · exact (value.direct_free first).1
  exact ok.inside _ last

end RustM4.ParserRoom.Blocks
