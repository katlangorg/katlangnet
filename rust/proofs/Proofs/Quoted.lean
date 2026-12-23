import Proofs.Lexemes
import Relations.Partition

/-! Comments and quote runs stop before CR or LF. Brace detection affects
only the single diagnostic for a rejected double-quoted run. -/

namespace RustM3.Lex

open Aeneas.Std katlang_kernel

private theorem runLoop (text : Text) (i : Usize) (xs : List U16)
    (tail : text.val.drop i.val = xs) (c : U16) (seen : Bool) :
    ∃ j, lexer.run_loop i text c (decide (c = 35#u16)) seen =
        .ok (j,seen || brace (raw c xs),closed c xs) ∧
      j.val = i.val + (raw c xs).length := by
  induction xs generalizing i seen with
  | nil =>
    have h := List.drop_eq_nil_iff.mp tail
    rw [lexer.run_loop,atIndex,List.getElem?_eq_none h]
    exact ⟨i,by simp [brace,closed,raw],rfl⟩
  | cons u xs ih =>
    obtain ⟨get,rest,inc,_⟩ := restNext tail
    rw [lexer.run_loop,get]
    by_cases next : rawChar c u = true
    · have step : raw c (u::xs) = u :: raw c xs := by simp [raw,next]
      have closes : closed c (u::xs) = closed c xs := by simp [closed,step]
      have valid := next
      simp only [rawChar,decide_eq_true_iff] at valid
      obtain ⟨lf,cr,test⟩ := valid
      obtain ⟨j,run,eq⟩ := ih _ rest (if u = 123#u16 then true else seen)
      have lf' : u ≠ 10#u16 := by simpa [RustM2.eqval]
      have cr' : u ≠ 13#u16 := by simpa [RustM2.eqval]
      have more : c = 35#u16 ∨ u ≠ c := by simpa [RustM2.eqval] using test
      have braceStep : (seen || brace (raw c (u :: xs))) =
          ((if u = 123#u16 then true else seen) || brace (raw c xs)) := by
        rw [step]
        simp only [brace,List.any_cons, RustM2.eqval,show (123#u16).val = 123 by simp]
        by_cases b : u.val = 123
        · simp [b]
        · simp [b,show (u.val == 123) = false from beq_eq_false_iff_ne.mpr b]
      refine ⟨j,?_,by rw [step,List.length_cons,eq,inc];omega⟩
      rw [closes,braceStep]
      by_cases comment : c = 35#u16
      · by_cases b : u = 123#u16 <;> simpa [lf',cr',lexer.after,comment,b] using run
      · have diff := more.resolve_left comment
        by_cases b : u = 123#u16
        · subst u; simpa [lexer.after,comment,diff] using run
        · simpa [lf',cr',lexer.after,comment,diff,b] using run
    · have step : raw c (u::xs) = [] := by simp [raw,next]
      refine ⟨i,?_,by simp [step]⟩
      simp [rawChar] at next
      simp [closed,step,brace,RustM2.eqval]
      split_ifs <;> simp_all

def begun (i line col : Usize) : lexer.Token :=
  ⟨.EndOfFile,⟨i,core.num.Usize.saturating_add i 1#usize⟩,line,col,.Plain,none⟩

private theorem close_bound (c : U16) (xs : List U16) :
    (raw c xs).length + (closed c xs).toNat ≤ xs.length := by
  by_cases h : closed c xs = true
  · rw [h,Bool.toNat_true]
    simp only [closed,decide_eq_true_iff] at h
    exact (List.getElem?_eq_some_iff.mp h.2.2.2).choose
  · simp [h]; exact takeBound _ _

theorem quote_exact (text : Text) (i line col : Usize) (c : U16) (h : i.val < text.val.length) :
    ∃ t, lexer.run text (begun i line col) c = .ok t ∧
      TokenAt t i.val line.val col.val (quoted text.val i.val c) ∧
      i.val < t.span.end.val ∧ t.span.end.val ≤ text.val.length := by
  let k := core.num.Usize.saturating_add i 1#usize
  have ki : k.val = i.val+1 := after _ (lt_of_lt_of_le h text.property)
  let xs := text.val.drop k.val
  obtain ⟨j,run,eq⟩ := runLoop text k xs rfl c false
  have close := close_bound c xs
  have length : xs.length = text.val.length-k.val := List.length_drop
  have large := text.property
  have moved : (closed c xs = true) →
      (core.num.Usize.saturating_add j 1#usize).val = j.val + 1 := by
    intro ht
    apply after
    rw [ht,Bool.toNat_true] at close
    omega
  have shift : text.val.drop (i.val+1) = xs := by rw [←ki]
  simp only [k,Bool.false_or] at run
  have start : (core.num.Usize.saturating_add i 1#usize).val = i.val+1 := ki
  have stop : j.val = i.val+1+(raw c xs).length := by rw [eq,ki]
  have comment : c = 35#u16 ↔ c.val = 35 := by simp [RustM2.eqval]
  have bad : c = 34#u16 ↔ c.val = 34 := by simp [RustM2.eqval]
  obtain ⟨last,advance,exactLast⟩ :
      ∃ last, (if closed c xs then lexer.after j else .ok j) = .ok last ∧
        last.val = j.val + (closed c xs).toNat := by
    cases hc : closed c xs
    · exact ⟨j,rfl,rfl⟩
    · exact ⟨_,rfl,moved hc⟩
  have limits : i.val < last.val ∧ last.val ≤ text.val.length := by omega
  simp only [lexer.run,begun,run,bind_ok]
  simp [lexer.range,advance,quoted,shift,comment,bad]
  repeat' split
  all_goals
    refine ⟨_,rfl,⟨rfl,rfl,?_,rfl,rfl,?_,rfl⟩,limits⟩
    · rw [exactLast,stop]
    · simp [data,start,stop]

end RustM3.Lex
