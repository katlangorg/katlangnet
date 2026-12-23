import Proofs.Driver.Assignment
import Proofs.ExecutionCases
import Proofs.WholeContract

/-! No parser transition is a hypothesis here. The row induction
supplies the mutually recursive calls for both profiles. -/

namespace RustM3

open Aeneas.Std katlang_kernel RustM2 Grammar

/-- All input slices, including those refused before lexing. -/
theorem source_parser : Total language :=
  Driver.fullCoverage
    (fun _ _ slots => Driver.allNamed slots (Driver.joinClause slots))
    (fun _ _ slots => Driver.assignmentLines slots)
    Driver.openLines

/-- The grammar determines all raw observations, including recovered ones. -/
theorem source_complete : Complete language := complete source_parser

theorem source_acceptance : Acceptance language := acceptance source_parser

theorem source_rejection : Rejection language := rejected source_parser

/-- Every rejected native source returns the diagnostic path of the
production kernel, with the original document and zero evaluation work. -/
theorem source_refusal (text : Units) (bad : ¬Accepts language text .Native) :
    ∃ d r, parser.parse text lexer.MAX_NOTICES .Native = .ok d ∧
      Spec language text lexer.MAX_NOTICES .Native d ∧
      0 < d.diagnostics.errors.val ∧
      katlang_kernel.run text = .ok (.Ok r) ∧ Refusal (refusal d) r := by
  obtain ⟨d,run,ok,err⟩ := source_rejection text lexer.MAX_NOTICES .Native bad
  obtain ⟨r,stopped,facts⟩ := no_execution text d run err
  exact ⟨d,r,run,ok,err,stopped,facts⟩

/-- Every returned execution outcome uses the unique raw observation.
Execution coverage outside the old input judgement is a separate issue. -/
theorem source_execution (text : Units) {result} (run : katlang_kernel.run text = .ok result) :
    ∃ d, parser.parse text lexer.MAX_NOTICES .Native = .ok d ∧
      Spec language text lexer.MAX_NOTICES .Native d ∧ Projection.Case text d result := by
  obtain ⟨d,actual,observed⟩ := Projection.classification text result run
  obtain ⟨u,parse,spec⟩ := source_parser text lexer.MAX_NOTICES .Native
  rw [actual] at parse
  cases Result.ok_injective parse
  exact ⟨d,actual,spec,observed⟩

end RustM3
