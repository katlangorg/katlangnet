import Proofs.Primitives

/-! Character classes for the production UTF-16 scanner. -/

namespace RustM2

open Aeneas.Std katlang_kernel

private theorem patternValue (n : Nat) :
    (⟨BitVec.ofNat 16 n⟩ : U16).val = n % 65536 := by
  exact BitVec.toNat_ofNat n 16

theorem space (u : U16) :
    ∃ b, source.space u = .ok b ∧ (b = true ↔ horizontal u.val) := by
  unfold source.space
  split
  repeat' split
  all_goals
    refine ⟨_,rfl,?_⟩
    simp [horizontal,eqval,patternValue,UScalar.le_equiv] at *
  all_goals omega

theorem space_separate {n : Nat} (h : horizontal n) : ¬ constituent n := by
  simp [horizontal] at h
  unfold constituent letter
  omega

theorem symbol_separate {n k} (h : Symbol n k) : ¬ constituent n ∧ ¬ horizontal n := by
  cases h <;> simp [constituent,letter,horizontal]

theorem symbol_unique {n k k'} (h : Symbol n k) (h' : Symbol n k') : k = k' := by
  cases h <;> cases h' <;> rfl

end RustM2
