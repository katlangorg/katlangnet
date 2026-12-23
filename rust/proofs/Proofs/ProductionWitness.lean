import Proofs.SourceWitness
import Proofs.WholeSource

/-! The declaration-free witnesses above are actual production outcomes.
The successful case and the recovered error use the very same parser. -/

namespace RustM3.Witness

open Aeneas.Std katlang_kernel RustM2 lexer Grammar

theorem acceptedList (cap : Usize) :
    ∃ d, parser.parse (unitText "[]") cap .Native = .ok d ∧ d.root.isSome = true ∧
      d.diagnostics.errors.val = 0 :=
  (source_acceptance _ _ _).mp listSource

theorem multipliedFirst (cap : Usize) :
    ∃ d, parser.parse (unitText "[]+[]*[]") cap .Native = .ok d ∧
      d.tokens.val = mixedPage.full ∧ d.numbers.val.map Lex.value = [] ∧
      Storage.Corresponds d (some (singleton mixedTree)) ∧ none = d.first_reserved ∧
      some 4 = d.height.map UScalar.val ∧ Storage.History d [] [] (min cap.val 1000) :=
  source_complete _ _ _ _ _ _ prioritySource.1 prioritySource.2 cap

theorem closerAndRefusal :
    ∃ d r, parser.parse (unitText "([)") MAX_NOTICES .Native = .ok d ∧
      Storage.Corresponds d (some (singleton recoveredList)) ∧
      Storage.History d [] reports 1000 ∧ 0 < d.diagnostics.errors.val ∧
      katlang_kernel.run (unitText "([)") = .ok (.Ok r) ∧ Refusal (refusal d) r := by
  obtain ⟨d,r,read,_,errors,run,noWork⟩ := source_refusal _ rejectedSource
  obtain ⟨a,actual,_,_,terms,_,_,history⟩ :=
    source_complete _ _ _ _ _ _ malformed.1 malformed.2 MAX_NOTICES
  rw [read] at actual
  cases Result.ok_injective actual
  rw [show min MAX_NOTICES.val 1000 = 1000 by rw [MAX_NOTICES];decide] at history
  exact ⟨d,r,read,terms,history,errors,run,noWork⟩

/-- At the line boundary in A* LF B and A space * LF B. -/
theorem starPair :
    layout.postfix (token .Identifier 0 1) (token .Star 1 2)
      ⟨.Identifier,mark 3 4,2#usize,1#usize,.Plain,none⟩ false false = .ok true ∧
    layout.postfix (token .Identifier 0 1) (token .Star 2 3)
      ⟨.Identifier,mark 4 5,2#usize,1#usize,.Plain,none⟩ false false = .ok false := by
  rw [Layout.star,Layout.star]
  exact ⟨rfl,rfl⟩

/-- The two numerals have the same column after '-' and after '-' CR. -/
theorem carriagePair :
    lexer.attached (token .Minus 0 1) ⟨.Number,mark 1 2,1#usize,2#usize,.Number 0#usize,none⟩ = .ok true ∧
    lexer.attached (token .Minus 0 1) ⟨.Number,mark 2 3,1#usize,2#usize,.Number 0#usize,none⟩
      = .ok false := by
  rw [adjacency,adjacency]
  exact ⟨rfl,rfl⟩

end RustM3.Witness
