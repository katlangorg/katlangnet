import Relations.Kind

/-! The generated discriminants and the order of the fieldless enum
agree at all constructors. Conversion preserves the eight bits. -/

namespace RustM3.Layout

open Aeneas.Std katlang_kernel lexer

private theorem index (k : Kind) :
    (read_discriminant k).val = k.ctorIdx := by
  cases k <;> rfl

private theorem castId (i : U8) : UScalar.cast .U8 i = i := by
  exact UScalar.eq_of_val_eq ((UScalar.cast_val_eq _ _).trans (Nat.mod_eq_of_lt i.hBounds))

private theorem injective (k l : Kind) : read_discriminant k = read_discriminant l ↔ k = l := by
  refine ⟨fun h => ?_,fun h => congrArg read_discriminant h⟩
  have eq := congrArg UScalar.val h
  rw [index,index] at eq
  have := congrArg Kind.ofNat eq
  rwa [Kind.ofNat_ctorIdx,Kind.ofNat_ctorIdx] at this

theorem sameKind (t : Token) (k : Kind) :
    lexer.Token.is t k = .ok (decide (t.kind = k)) := by
  simp only [Token.is,lift,bind_ok,castId,injective]

end RustM3.Layout
