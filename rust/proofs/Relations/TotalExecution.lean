import Relations.Reports
import Relations.SyntaxLanguage

/-! The projection has a result on every slice. The new production
verdict is related to the very same document, including rejection after
syntax. Its existence is a distinct front-end safety obligation. -/

namespace RustM3

open Aeneas.Std katlang_kernel Grammar

def RunCoverage : Prop :=
  ∀ text : Units, ∃ d result,
    parser.parse text lexer.MAX_NOTICES .Native = .ok d ∧
    Spec language text lexer.MAX_NOTICES .Native d ∧
    RustM2.Projected text result ∧ result ≠ .Err .Invariant ∧
    Projection.Measured text d result ∧
    ∀ out, katlang_kernel.run text = .ok out → Projection.Case text d out

end RustM3
