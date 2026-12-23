import Proofs.NumberEnd
import Proofs.DecimalComparison
import Proofs.Quoted

/-! The scanner delimits before converting. A rejected number still occupies
one position. The stored zero is the *recovery* value with q = 6176. -/

namespace RustM3.Lex

open Aeneas.Std katlang_kernel

theorem number_exact (text : Text) (i line col : Usize)
    (values : alloc.vec.Vec decimal.Magnitude) (lt : i.val < text.val.length)
    (room : text.val.length ≤ 2097152) (space : values.val.length < Usize.max) :
    ∃ t ns, lexer.number text (begun i line col) values = .ok (t,ns) ∧
      TokenAt t i.val line.val col.val (numeral text.val i.val values.val.length) ∧
      i.val < t.span.end.val ∧ t.span.end.val ≤ text.val.length ∧
      ns.val.map value = values.val.map value ++ (numeral text.val i.val values.val.length).number.toList ∧
      ∀ m ∈ ns.val, m ∈ values.val ∨ Decimal.Finite m := by
  obtain ⟨j,run,eq,low,high⟩ := numberEnd_exact text i lt room
  obtain ⟨slice,get,read⟩ := RustM2.readRange text (le_of_lt low) high
  have fit : slice.val.length ≤ 2097152 := by rw [read,List.length_take]; omega
  obtain ⟨res,convert,meaning⟩ := Decimal.conversion slice fit
  have index : (alloc.vec.Vec.len values).val = values.val.length := by simp
  simp only [lexer.number,begun,run,lexer.magnitude,get,convert,bind_ok]
  simp only [numeral,←eq,←read,←meaning]
  cases res with
  | Ok magnitude =>
    obtain ⟨ns,push,view⟩ := RustM2.push values magnitude space
    have finite := Decimal.admitted fit convert
    simp only [push,bind_ok]
    refine ⟨_,_,rfl,⟨rfl,rfl,rfl,rfl,rfl,?_,rfl⟩,low,high,?_,?_⟩
    · simp [data]
    · simp [view,value,Decimal.observe]
    · intro m h
      rw [view] at h
      rcases List.mem_append.mp h with old|here
      · exact .inl old
      · rw [List.mem_singleton.mp here]; exact .inr finite
  | Err err =>
    let zero : decimal.Magnitude := ⟨0#u128,decimal.BIAS⟩
    obtain ⟨ns,push,view⟩ := RustM2.push values zero space
    simp only [zero] at push
    cases err <;> simp only [decimal.zero,push,bind_ok] <;>
      refine ⟨_,_,rfl,⟨rfl,rfl,rfl,rfl,rfl,?_,rfl⟩,low,high,?_,?_⟩
    all_goals simp [data,value,view,zero,decimal.BIAS,Decimal.observe,Decimal.Finite]
    all_goals grind

end RustM3.Lex
