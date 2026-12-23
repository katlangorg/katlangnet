import Proofs.Numeral
import Proofs.Symbols

/-! Correctness of one code token on the actual source and cursor, with
no premise about reference tokens. Every alternative advances at least
one unit, including a rejected character, a literal or a comment. -/

namespace RustM3.Lex

open Aeneas.Std katlang_kernel

private theorem delimiter (c : U16) :
    (match c with
     | 35#uscalar => Result.ok true
     | 39#uscalar => Result.ok true
     | 34#uscalar => Result.ok true
     | _ => Result.ok false) = .ok (decide (c.val = 35 ∨ c.val = 39 ∨ c.val = 34)) := by
  split <;> simp_all [RustM2.eqval,patternValue]

theorem token (text : Text) (i line col : Usize) (c : U16)
    (values : alloc.vec.Vec decimal.Magnitude) (lt : i.val < text.val.length)
    (room : text.val.length ≤ 2097152) (space : values.val.length < Usize.max) :
    ∃ t ns, lexer.code text (begun i line col) c values = .ok (t,ns) ∧
      TokenAt t i.val line.val col.val (classify text.val i.val values.val.length c) ∧
      i.val < t.span.end.val ∧ t.span.end.val ≤ text.val.length ∧
      ns.val.map value = values.val.map value ++
        (classify text.val i.val values.val.length c).number.toList ∧
      ∀ m ∈ ns.val, m ∈ values.val ∨ Decimal.Finite m := by
  unfold lexer.code
  conv => enter [1,t,1,ns,1,1,1]; tactic => exact delimiter c
  simp only [bind_ok,decide_eq_true_iff,unicode_digit,unicode_start,classify]
  split
  next raw =>
    obtain ⟨t,run,ok,low,high⟩ := quote_exact text i line col c lt
    exact ⟨t,values,by simp [run],ok,low,high,by simp [quoted],fun _ h => .inl h⟩
  next other =>
    split
    next number => exact number_exact text i line col values lt room space
    next notNumber =>
      split
      next word =>
        let k := core.num.Usize.saturating_add i 1#usize
        have ki : k.val = i.val+1 := after _ (lt_of_lt_of_le lt text.property)
        obtain ⟨j,run,eq,le,high⟩ := nameEnd text k (by omega)
        obtain ⟨w,get,r⟩ := RustM2.readRange text (lo := i) (hi := j) (by omega) high
        rw [ki] at eq
        simp only [k] at run
        simp only [begun,run,get,keyword_exact,bind_ok]
        refine ⟨_,_,rfl,⟨?_,rfl,eq,rfl,rfl,rfl,rfl⟩,by dsimp;omega,high,by simp [reservedWord],fun _ h => .inl h⟩
        simp only [reservedWord,r,eq]
      next glyph =>
        obtain ⟨t,run,ok,low,high⟩ := symbol_exact text i line col c lt room
        refine ⟨t,values,by simp [run],ok,low,high,?_,fun _ h => .inl h⟩
        unfold symbol
        split
        · simp
        · dsimp only
          split <;> simp

end RustM3.Lex
