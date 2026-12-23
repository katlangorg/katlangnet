import Proofs.Scanner

/-! Numeric runs preserve physical lines. Committed fraction and exponent prefixes consume only their indicated symbols. -/

namespace RustM3.Lex

open Aeneas.Std katlang_kernel RustM2 lexer

/-- No newline or carriage return in a half-open interval. -/
def Straight (xs : List U16) (i j : Nat) : Prop :=
  ∀ k u, i ≤ k → k < j → xs[k]? = some u → u.val ≠ 10 ∧ u.val ≠ 13

variable {xs : List U16} {i j k : Nat} {u : U16}

theorem Straight.join (h : Straight xs i j) (g : Straight xs j k) : Straight xs i k := by
  intro n c left right atN
  rcases Nat.lt_or_ge n j with a|a
  · exact h _ _ left a atN
  exact g _ _ a right atN

theorem point (get : xs[i]? = some u) (ok : u.val ≠ 10 ∧ u.val ≠ 13) :
    Straight xs i (i+1) := by
  intro n c left right atN
  have eq : n = i := by omega
  subst n
  have same := get.symm.trans atN
  simp at same
  exact same ▸ ok

theorem digit_clear (h : decimalDigit u = true) : u.val ≠ 10 ∧ u.val ≠ 13 := by
  by_cases small : u.val < 128
  · simp [decimalDigit,small] at h;omega
  omega

theorem part_clear (h : part u = true) : u.val ≠ 10 ∧ u.val ≠ 13 := by
  simp only [part,Bool.or_eq_true] at h
  rcases h with l|r
  · by_cases small : u.val < 128
    · simp [initial,small] at l;omega
    omega
  exact digit_clear r

theorem digit_here (h : digitAt xs i = true) :
    ∃ c, xs[i]? = some c ∧ decimalDigit c = true := by
  cases hd : xs[i]? <;> simp [digitAt,hd] at h
  exact ⟨_,rfl,h⟩

private theorem continuation_clear (xs : List U16) : Straight xs 0 (continuation xs) := by
  induction xs with
  | nil => intro k _ _ hi; simp [continuation] at hi
  | cons u us ih =>
    rw [continuation]
    split
    next h =>
      intro n c left right get
      cases n with
      | zero =>
        simp at get
        subst c
        simp only [Bool.or_eq_true,Bool.and_eq_true,beq_iff_eq] at h
        rcases h with d|⟨a,_⟩
        · exact digit_clear d
        omega
      | succ n => exact ih n c (by omega) (by omega) get
    next => intro n c _ right;omega

theorem Straight.dropped (h : Straight (xs.drop i) 0 j) : Straight xs i (i+j) := by
  intro n c left right get
  exact h (n-i) c (by omega) (by omega) (by rwa [List.getElem?_drop,Nat.add_sub_of_le left])

theorem digit_run (h : digitAt xs i = true) : Straight xs i (digits xs i) := by
  obtain ⟨c,get,d⟩ := digit_here h
  exact (point get (digit_clear d)).join (continuation_clear _).dropped

theorem fraction_clear (xs : List U16) (i : Nat) :
    Straight xs i (fraction xs i) := by
  rw [fraction]
  split
  next h => exact (point h.1 (by simp)).join (digit_run h.2)
  next => intro n c left right;omega

theorem exponent_clear (xs : List U16) (i : Nat) :
    Straight xs i (exponent xs i) := by
  unfold exponent
  dsimp only
  split
  next sign =>
    split
    next h =>
      have first := point h.1 (by simp)
      rcases sign with pos|neg
      · exact first.join ((point pos (by simp)).join (digit_run h.2))
      exact first.join ((point neg (by simp)).join (digit_run h.2))
    next => intro n c left right;omega
  next =>
    split
    next h => exact (point h.1 (by simp)).join (digit_run h.2)
    next => intro n c left right;omega

theorem number_clear (get : xs[i]? = some u) (d : decimalDigit u = true) :
    Straight xs i (numberEnd xs i) :=
  ((digit_run (by simp [digitAt,get,d] : digitAt xs i = true)).join
    (fraction_clear _ _)).join (exponent_clear _ _)

end RustM3.Lex
