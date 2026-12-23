import Relations.Reports
import Relations.SyntaxLanguage

/-! The enlarged domain is every unit slice. No input can break
an arena lookup or escape through an internal invariant failure.
A real execution beyond M2 still requires the source projection and
the named program, without claiming full evaluation coverage. -/

namespace RustM3

open Aeneas.Std katlang_kernel Grammar

def RunCoverage : Prop :=
  ∀ text : Units, ∃ d result,
    parser.parse text lexer.MAX_NOTICES .Native = .ok d ∧
    Spec language text lexer.MAX_NOTICES .Native d ∧
    katlang_kernel.run text = .ok result ∧ result ≠ .Err .Invariant ∧
    Projection.Case text d result

end RustM3
