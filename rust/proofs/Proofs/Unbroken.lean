import Proofs.Direct

/-! Symbols, words, comments and quoted runs contain no line feed or carriage return. -/

namespace RustM3.Lex

open Aeneas.Std katlang_kernel RustM2 lexer

variable {xs : List U16} {i j k : Nat} {u : U16}

theorem while_clear (p : U16 → Bool) (h : ∀ c, p c = true → c.val ≠ 10 ∧ c.val ≠ 13)
    (xs : List U16) : Straight xs 0 (xs.takeWhile p).length := by
  induction xs with
  | nil => intro k _ _ hi;simp at hi
  | cons u us ih =>
    cases term : p u with
    | false => intro k _ _ hi; simp [List.takeWhile,term] at hi
    | true =>
      intro n c left right get
      simp only [List.takeWhile,term,List.length_cons] at right
      cases n with
      | zero => simp at get;subst c;exact h _ term
      | succ n => exact ih n c (by omega) (by omega) get

theorem word_clear (get : xs[i]? = some u) (ok : initial u = true) :
    Straight xs i (reservedWord xs i).stop := by
  have first := point get (part_clear (by simp [part,ok]))
  exact first.join (while_clear part (fun _ => part_clear) _).dropped

theorem quote_clear (get : xs[i]? = some u) (c : u.val ≠ 10 ∧ u.val ≠ 13) :
    Straight xs i (quoted xs i u).stop := by
  let body := raw u (xs.drop (i+1))
  have rawOK (v) (good : rawChar u v = true) : v.val ≠ 10 ∧ v.val ≠ 13 := by
    simp [rawChar] at good
    exact ⟨good.1,good.2.1⟩
  have first : Straight xs i (i+1+body.length) :=
    (point get c).join (while_clear (rawChar u) rawOK _).dropped
  change Straight xs i (i+1+body.length + (closed u (xs.drop (i+1))).toNat)
  cases tail : closed u (xs.drop (i+1)) with
  | false => exact first
  | true =>
    have last : xs[i+1+body.length]? = some u := by
      simp only [closed,decide_eq_true_iff,List.getElem?_drop] at tail
      exact tail.2.2.2
    exact first.join (point last c)

theorem symbol_clear (get : xs[i]? = some u) (c : u.val ≠ 10 ∧ u.val ≠ 13) :
    Straight xs i (symbol i u xs[i+1]?).stop := by
  have first := point get c
  have extra : Straight xs i (i+1+(surrogatePair u xs[i+1]?).toNat) := by
    cases pair : surrogatePair u xs[i+1]? with
    | false => exact first
    | true =>
      cases second : xs[i+1]? with
      | none => simp [surrogatePair,second] at pair
      | some v =>
        simp [surrogatePair,second] at pair
        exact first.join (point second (by omega))
  unfold symbol
  split
  next _ hk =>
    by_cases second : xs[i+1]? = some 61#u16
    · exact first.join (point second (by simp))
    simp [second] at hk
  next =>
    dsimp only
    cases one u.val <;> first | exact extra | exact first

theorem straight_piece (get : xs[i]? = some u) (noLF : u.val ≠ 10)
    (noSpace : ¬horizontal u.val) (index : Nat) :
    Straight xs i (classify xs i index u).stop := by
  have ok : u.val ≠ 10 ∧ u.val ≠ 13 :=
    ⟨noLF,fun h => noSpace (by simp [horizontal,h])⟩
  rw [classify]
  split
  · exact quote_clear get ok
  split
  next h => exact number_clear get h
  split
  next h => exact word_clear get h
  exact symbol_clear get ok

end RustM3.Lex
