import Relations.Projection
import Relations.Notices

/-! The observable partition of the enlarged execution domain.
The old Input judgement names original worksheets. An extension
has no such derivation. Classify successful and failing execution
separately from a diagnosed source or a returned limit. -/

namespace RustM3.Projection

open Aeneas.Std katlang_kernel RustM2

def Ran (w : syntax.Worksheet) (program : elaboration.Program) : Prop :=
  match w, program with
  | .Literal v, .Literal y => v = y
  | .Application a, .Call p site args =>
    p.name = a.name ∧ p.parameters = a.parameters ∧ site = a.site ∧ args = a.arguments
  | _, _ => False

inductive Case (t : Text) (d : raw.Document) :
    core.result.Result evaluation.Report source.Limit → Prop where
  | diagnosed {r} : 0 < d.diagnostics.errors.val → Refusal (RustM3.refusal d) r → Case t d (.Ok r)
  | limit {l} : d.diagnostics.errors.val = 0 →
    (¬∃ p, Input t p) → Case t d (.Err l)
  | execution {r program w} : d.diagnostics.errors.val = 0 →
    t.val.length ≤ 4096 → View d w → Ran w program →
    evaluation.execute program = .ok (.Ok r) → (∀ e, r.answer ≠ .Malformed e) →
    ((∃ p, Input t p ∧ p.worksheet = w ∧ Live t w r) ∨ (¬ ∃ p, Input t p)) →
    Case t d (.Ok r)

def Classified : Prop :=
  ∀ t result, katlang_kernel.run t = .ok result →
    ∃ d, parser.parse t lexer.MAX_NOTICES .Native = .ok d ∧ Case t d result

end RustM3.Projection
