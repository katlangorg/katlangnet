import Relations.M4.SearchSpace
import Proofs.M4.Frontier

namespace RustM4.Support

open Aeneas.Std katlang_kernel

variable {size : Nat} {a b : Assignment} {xs ys : SearchSpace} {p : Goal} {ans : Option Assignment}

theorem smaller (h : holes b.values.val < holes a.values.val) : 3 * weight b ≤ weight a := by
  unfold weight
  rw [Nat.mul_comm,← Nat.pow_succ]
  exact Nat.pow_le_pow_right (by decide) h

theorem positive (a : Assignment) : 0 < weight a := by
  exact Nat.pow_pos (by decide)

theorem cons_mass (a : Assignment) (xs : SearchSpace) : mass (a::xs) = weight a + mass xs :=
  by simp [mass]

theorem reduced_mass (two : ys.length ≤ 2)
    (less : ∀ b ∈ ys, holes b.values.val < holes a.values.val) :
    mass (ys ++ xs) < mass (a::xs) := by
  have pos := positive a
  have bound : 3 * mass ys ≤ 2 * weight a := by
    match ys with
    | [] => simp [mass]
    | [b] =>
      have := smaller (less b (by simp))
      simp [cons_mass,show mass [] = 0 from rfl];omega
    | [b,c] =>
      have := smaller (less b (by simp))
      have := smaller (less c (by simp))
      simp [cons_mass,show mass [] = 0 from rfl];omega
    | _::_::_::_ => simp at two
  rw [cons_mass,show mass (ys ++ xs) = mass ys + mass xs by simp [mass]]
  omega

theorem preserves_shape (start : shape size (a::xs)) (two : ys.length ≤ 2)
    (same : ∀ b ∈ ys, b.values.val.length = a.values.val.length)
    (less : ∀ b ∈ ys, holes b.values.val < holes a.values.val) : shape size (ys ++ xs) := by
  obtain ⟨len,space,rest⟩ := start
  match ys with
  | [] => exact rest
  | [b] =>
    have := less b (by simp)
    exact ⟨(same b (by simp)).trans len,by simp;omega,rest⟩
  | [b,c] =>
    have := less b (by simp)
    have := less c (by simp)
    exact ⟨(same b (by simp)).trans len,by simp;omega,(same c (by simp)).trans len,by simp;omega,rest⟩
  | _::_::_::_ => simp at two

theorem coverage (start : Distinct (a::xs)) (exactly : Exact ys a p) :
    Distinct (ys ++ xs) := by
  obtain ⟨prior,rest⟩ := List.pairwise_cons.mp start
  rw [Distinct,List.pairwise_append]
  exact ⟨exactly.1,rest,fun b hb c hc v fit =>
    prior c hc v ((exactly.2 v).mp ⟨b,hb,fit⟩).1⟩

theorem union (xs ys : SearchSpace) (v : Marking) :
    Contains (xs ++ ys) v ↔ Contains xs v ∨ Contains ys v := by
  simp [Contains,List.mem_append,or_and_right,exists_or]

theorem front_entry (a : Assignment) (xs : SearchSpace) (v : Marking) :
    Contains (a::xs) v ↔ Extends a.values.val v ∨ Contains xs v := by
  simp [Contains]

theorem replacement {goal : Goal} (exactly : Exact ys a p)
    (safe : ∀ v, eligible goal a v → p v) (v : Marking) :
    compatible goal (ys ++ xs) v ↔ compatible goal (a::xs) v := by
  have fit : Contains ys v ↔ Extends a.values.val v ∧ p v := exactly.2 v
  rw [compatible,compatible,union,front_entry,fit]
  exact ⟨fun ⟨ok,h⟩ => ⟨ok,h.imp_left And.left⟩,
    fun ⟨ok,h⟩ => ⟨ok,h.imp_left fun extendsV => ⟨extendsV,safe v ⟨ok,extendsV⟩⟩⟩⟩

theorem start_shape (h : a.values.val.length = size) : shape size [a] :=
  ⟨h,by simpa [holes,h] using List.count_le_length (a := none) (l := a.values.val),trivial⟩

end RustM4.Support
