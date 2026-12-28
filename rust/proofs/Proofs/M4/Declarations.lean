import Relations.M4.Declarations
import Proofs.M4.Index

namespace RustM4.Ownership

open Aeneas.Std katlang_kernel

variable {α : Type} {t u v : scope.Index α} {i : Usize} {xs ys : List (Usize × α)}

theorem Extends.refl (t : scope.Index α) (i : Usize) : Extends t t i [] := by
  intro a b old prior
  cases old <;> exact prior

theorem pick_append (i a b : Usize) (xs ys : List (Usize × α)) :
    pick i a b (xs ++ ys) = (pick i a b xs).or (pick i a b ys) := by
  induction xs with
  | nil => rfl
  | cons p rest ih =>
    obtain ⟨k,x⟩ := p
    simp only [List.cons_append,pick,ih]
    split <;> rfl

theorem Extends.append (h : Extends t u i xs) (j : Extends u v i ys) :
    Extends t v i (xs ++ ys) := by
  intro a b old prior
  have result := j a b _ (h a b old prior)
  rw [pick_append]
  cases old <;> exact result

theorem inserted (aligned : Aligned t) (i k : Usize) (x : α)
    (room : t.entries.val.length < Usize.max) :
    ∃ fresh u, scope.Index.insert t i k x = .ok (fresh,u) ∧ Aligned u ∧
      u.entries.val.length ≤ t.entries.val.length + 1 ∧ Extends t u i [(k,x)] := by
  obtain ⟨fresh,u,run,index,new,post⟩ := insert aligned i k x room
  cases fresh
  · change u = t at post
    subst u
    refine ⟨false,t,run,index,by omega,?_⟩
    intro a b old prior
    cases old with
    | some _ => exact prior
    | none =>
      have diff : ¬(a = i ∧ b = k) := by
        rintro ⟨rfl,rfl⟩
        exact Bool.false_ne_true (new.mpr (by rintro ⟨y,h⟩;cases (prior y).mpr h))
      simpa [pick,diff] using prior
  obtain ⟨len,added⟩ := post
  refine ⟨true,u,run,index,by simp [len],?_⟩
  intro a b old prior y
  rw [added,←prior]
  by_cases same : a = i ∧ b = k
  · obtain ⟨rfl,rfl⟩ := same
    have empty : old = none := by
      cases old with
      | none => rfl
      | some z => exact ((new.mp rfl) ⟨z,(prior z).mp rfl⟩).elim
    simp [empty,pick,eq_comm]
  cases old <;> simp [same,pick]
  all_goals grind

end RustM4.Ownership
