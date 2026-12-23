import Proofs.Unicode
import Proofs.Spelling

/-! Maximal names and unsigned decimal runs. A read at the end of the
document is precisely absence. A probe that crosses separators does not
commit them until a digit has been reached. -/

namespace RustM3.Lex

open Aeneas.Std katlang_kernel

abbrev Text := Slice U16

theorem atIndex (text : Text) (i : Usize) :
    lexer.at text i = .ok text.val[i.val]? := by
  simp only [lexer.at,RustM2.readAt,bind_ok]
  cases text.val[i.val]? <;> rfl

theorem after (i : Usize) (room : i.val < Usize.max) :
    (core.num.Usize.saturating_add i 1#usize).val = i.val + 1 := by
  rw [add_val _ _ (by simp; omega)]; simp

theorem keyword_exact (word : Text) : lexer.word word = .ok (keyword word.val) := by
  simp only [lexer.word,lift,bind_ok,RustM2.ordinal_ascii,
    Array.to_slice,Slice.from_val,Array.make_val,decide_eq_true_iff]
  have mapIf (p : Prop) [Decidable p] (x y : lexer.Kind) :
      Result.ok (if p then x else y) = if p then Result.ok x else Result.ok y := by split <;> rfl
  simp only [keyword,mapIf]
  rfl

theorem restNext {text : Text} {i : Usize} {u : U16} {xs : List U16}
    (tail : text.val.drop i.val = u :: xs) :
    lexer.at text i = .ok (some u) ∧
    text.val.drop (core.num.Usize.saturating_add i 1#usize).val = xs ∧
    (core.num.Usize.saturating_add i 1#usize).val = i.val + 1 ∧ i.val < text.val.length := by
  have bound : i.val < text.val.length := by
    by_contra! h
    rw [List.drop_eq_nil_of_le h] at tail
    contradiction
  have inc := after i (lt_of_lt_of_le bound text.property)
  rw [List.drop_eq_getElem_cons bound] at tail
  obtain ⟨eq,rest⟩ := List.cons.inj tail
  rw [atIndex,List.getElem?_eq_getElem bound,eq,inc]
  exact ⟨rfl,rest,rfl,bound⟩

private theorem nameLoop (text : Text) (i : Usize) (xs : List U16) (tail : text.val.drop i.val = xs) :
    ∃ j, lexer.name_end_loop i text = .ok j ∧ j.val = i.val + (xs.takeWhile part).length := by
  induction xs generalizing i with
  | nil =>
    have h := List.drop_eq_nil_iff.mp tail
    rw [lexer.name_end_loop,atIndex,List.getElem?_eq_none h]
    exact ⟨i,by simp,rfl⟩
  | cons u xs ih =>
    obtain ⟨get,rest,inc,_⟩ := restNext tail
    obtain ⟨j,move,eq⟩ := ih _ rest
    rw [lexer.name_end_loop,get]
    cases first : initial u <;> cases digit : decimalDigit u <;>
      simp [unicode_start,unicode_digit,first,digit,lexer.after,move,
        part,inc,eq] <;> omega

theorem takeBound {α : Type} (p : α → Bool) (xs : List α) :
    (xs.takeWhile p).length ≤ xs.length := by
  induction xs with
  | nil => simp
  | cons x xs ih => cases h : p x <;> simp [h,ih]

theorem nameEnd (text : Text) (i : Usize) (h : i.val ≤ text.val.length) :
    ∃ j, lexer.name_end text i = .ok j ∧
      j.val = i.val + ((text.val.drop i.val).takeWhile part).length ∧
      i.val ≤ j.val ∧ j.val ≤ text.val.length := by
  obtain ⟨j,run,eq⟩ := nameLoop text i _ rfl
  have bound := takeBound part (text.val.drop i.val)
  rw [List.length_drop] at bound
  exact ⟨j,run,eq,by omega,by omega⟩

theorem digit_at (text : Text) (i : Usize) :
    lexer.digit_at text i = .ok (digitAt text.val i.val) := by
  simp only [lexer.digit_at, atIndex,bind_ok,digitAt]
  cases text.val[i.val]? <;> simp [unicode_digit]

theorem continuation_bound (xs : List U16) : continuation xs ≤ xs.length := by
  induction xs with
  | nil => simp [continuation]
  | cons u xs ih =>
    rw [continuation,List.length_cons]
    split <;> omega

private theorem digitLoop (text : Text) (i saved : Usize) (xs : List U16)
    (tail : text.val.drop i.val = xs) :
    ∃ j, lexer.digits_loop i text saved = .ok j ∧
      j.val = if continuation xs = 0 then saved.val else i.val + continuation xs := by
  induction xs generalizing i saved with
  | nil =>
    have h := List.drop_eq_nil_iff.mp tail
    rw [lexer.digits_loop,atIndex,List.getElem?_eq_none h]
    exact ⟨saved,by simp,by simp [continuation]⟩
  | cons u xs ih =>
    obtain ⟨get,rest,inc,_⟩ := restNext tail
    rw [lexer.digits_loop,get]
    cases digit : decimalDigit u
    · by_cases sep : u = 95#u16
      · obtain ⟨j,run,eq⟩ := ih _ saved rest
        refine ⟨j,by subst u; simp [unicode_digit,lexer.after,digit,run],?_⟩
        rw [continuation,digit]
        by_cases more : continuation xs = 0 <;> simp [sep,more,inc] at * <;> omega
      · have ne : u.val ≠ 95 := by simpa [RustM2.eqval] using sep
        exact ⟨saved,by simp [unicode_digit,digit,bne_iff_ne,ne],by simp [continuation,digit,ne]⟩
    · obtain ⟨j,run,eq⟩ := ih _ (core.num.Usize.saturating_add i 1#usize) rest
      refine ⟨j,by simp [unicode_digit,lexer.after,digit,run],?_⟩
      rw [continuation,digit]
      simp only [inc] at eq
      simp
      split at eq <;> omega

theorem digitsEnd (text : Text) (i : Usize) (h : i.val < text.val.length) :
    ∃ j, lexer.digits text i = .ok j ∧ j.val = digits text.val i.val ∧
      i.val < j.val ∧ j.val ≤ text.val.length := by
  let k := core.num.Usize.saturating_add i 1#usize
  have inc : k.val = i.val + 1 := after _ (lt_of_lt_of_le h text.property)
  obtain ⟨j,run,eq⟩ := digitLoop text k k _ rfl
  have bound := continuation_bound (text.val.drop k.val)
  rw [inc] at eq
  rw [List.length_drop,inc] at bound
  refine ⟨j,by simpa only [lexer.digits,lexer.after,bind_ok] using run,?_⟩
  unfold digits
  split at eq <;> exact ⟨by omega,by omega,by omega⟩

end RustM3.Lex
