import Proofs.Driver.RepeatedBindings
import Proofs.Driver.Shape

/-! A shape has unique symbols and coefficients, including both written signs of zero. -/

namespace RustM3.Driver

open Aeneas.Std katlang_kernel RustM2 parser Storage
open diagnostics lexer reader Grammar parser signatures

section

variable {w : SourceFile} {r : Mask} {u : raw.Tree}

variable {x1 : Shape} {a1 a2 b1 b2 : List Nat}

theorem signed_negative {u : Bool} {c q : Nat} (sign : u = true → c ≠ 0) :
    signed u c q < 0 ↔ u = true := by
  cases u with
  | false => simp [signed]
  | true =>
    have pos : 0 < c := Nat.pos_of_ne_zero (sign rfl)
    simp only [signed,ite_true,iff_true]
    have mag : 0 < c * 10^q := Nat.mul_pos pos (Nat.pow_pos (by decide))
    exact Int.neg_neg_of_pos (Int.natCast_pos.mpr mag)

theorem Piece.same (h : Piece x1 a1 b1) (k : Piece x1 a2 b2) : a1 = a2 ∧ b1 = b2 := by
  cases h with
  | number n c q normalized sign =>
    generalize val : some (signed n c q) = w at k
    cases k with
    | number m d r other valid =>
      have eq := Option.some.inj val
      have neg : n = m := by
        apply Bool.eq_iff_iff.mpr
        rw [←signed_negative (q := q) sign,←signed_negative (q := r) valid,eq]
      subst m
      have value : c*10^q = d*10^r := by
        apply Int.ofNat_inj.mp
        cases n <;> simpa [signed] using eq
      obtain ⟨rfl,rfl⟩ := Decimal.unique normalized other value
      exact ⟨rfl,rfl⟩
  | _ => cases k;exact ⟨rfl,rfl⟩

theorem Row.same {xs : List Shape} (h : Row xs a1 b1) (k : Row xs a2 b2) :
    a1 = a2 ∧ b1 = b2 := by
  induction h generalizing a2 b2 with
  | nil => cases k;exact ⟨rfl,rfl⟩
  | cons first _ ih =>
    cases k with
    | cons next rest =>
      obtain ⟨rfl,rfl⟩ := first.same next
      obtain ⟨rfl,rfl⟩ := ih rest
      exact ⟨rfl,rfl⟩

theorem Matrix.same {xss : List (List Shape)} (h : Matrix xss a1 b1) (k : Matrix xss a2 b2) :
    a1 = a2 ∧ b1 = b2 := by
  induction h generalizing a2 b2 with
  | nil => cases k;exact ⟨rfl,rfl⟩
  | cons first _ ih =>
    cases k with
    | cons next rest =>
      obtain ⟨rfl,rfl⟩ := first.same next
      obtain ⟨rfl,rfl⟩ := ih rest
      exact ⟨rfl,rfl⟩

end

/-! Row lengths and tags recover every item and the exact boundary of the next row. -/

section

variable {a : Point}

variable {x : Pat}

variable {x1 x2 : Shape} {a1 a2 b1 b2 c1 c2 d1 d2 : List Nat}

set_option maxHeartbeats 1500000 in
theorem Piece.read (h : Piece x1 a1 b1) (k : Piece x2 a2 b2)
    (symbols : a1++c1 = a2++c2) (coeffs : b1++d1 = b2++d2) :
    x1 = x2 ∧ c1 = c2 ∧ d1 = d2 := by
  cases h <;> cases k <;> simp only [List.cons_append,List.nil_append,List.cons.injEq] at symbols coeffs
  all_goals try solve | simp at symbols
  all_goals try solve | simp at symbols coeffs ⊢; grind
  case text.text xs ys =>
    obtain ⟨_,len,rest⟩ := symbols
    obtain ⟨same,tail⟩ := List.append_inj rest (by simpa [Names.digits] using len)
    exact ⟨congrArg _ (Names.digits_inj same),tail,coeffs⟩

theorem Row.read {xs ys : List Shape} (h : Row xs a1 b1) (k : Row ys a2 b2)
    (len : xs.length = ys.length) (symbols : a1++c1 = a2++c2) (coeffs : b1++d1 = b2++d2) :
    xs = ys ∧ c1 = c2 ∧ d1 = d2 := by
  induction h generalizing ys a2 b2 with
  | nil => cases k <;> simp_all
  | cons head _ ih =>
    cases k with
    | nil => contradiction
    | cons left tail =>
      rw [List.append_assoc,List.append_assoc] at symbols coeffs
      obtain ⟨rfl,sy,co⟩ := head.read left symbols coeffs
      obtain ⟨rfl,sy,co⟩ := ih tail (Nat.succ.inj len) sy co
      exact ⟨rfl,sy,co⟩

theorem Matrix.read {xs ys : List (List Shape)} (h : Matrix xs a1 b1)
    (k : Matrix ys a1 b1) : xs = ys := by
  induction h generalizing ys with
  | nil => cases k;rfl
  | @cons x xs a b c d first rest ih =>
    generalize s : (x.length::(a++c)) = sym at k
    generalize f : (b++d) = co at k
    cases k with
    | nil => contradiction
    | cons left tail =>
      obtain ⟨len,sy⟩ := List.cons.inj s
      obtain ⟨rfl,rfl,rfl⟩ := first.read left len sy f
      exact congrArg _ (ih tail)

end

/-! Physical key equality if and only if the independent source signatures coincide. -/

section

variable {a : Point}

variable {ps qs : List Pat}

variable {s : Source} {k d : catalog.Key}

theorem sourceEquivalence (s : Source) (ps qs : List Pat) :
    tableShape s (classes s ps) 0 (ps::restLevels ps) =
      tableShape s (classes s qs) 0 (qs::restLevels qs) ↔
      signature s ps = signature s qs :=
  sameTable.trans (renumber.trans sameFlattened.symm)

/-- Precisely the grammar's duplicate relation. Literal lexemes may
differ and names may differ, but a change to the equality classes of
names, a grouping boundary, a marker or a literal value is observable. -/
theorem keyAgreement (a : HasKey s ps k) (b : HasKey s qs d) :
    k = d ↔ signature s ps = signature s qs := by
  rw [←sourceEquivalence]
  constructor
  · intro eq
    subst d
    exact Matrix.read a b
  intro eq
  change Matrix (tableShape s (classes s ps) 0 (ps::restLevels ps))
    (Names.digits k.symbols.val) (Names.digits k.coefficients.val) at a
  rw [eq] at a
  obtain ⟨words,coeffs⟩ := a.same b
  exact Names.identical (by rw [Names.rank,Names.rank,words,coeffs])

end

end RustM3.Driver
