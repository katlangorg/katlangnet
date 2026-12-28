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

inductive Measured (t : Text) (d : raw.Document) :
    core.result.Result evaluation.Report source.Limit → Prop where
  | diagnosed {r} : 0 < d.diagnostics.errors.val → Refusal (RustM3.refusal d) r → Measured t d (.Ok r)
  | limit {l} : d.diagnostics.errors.val = 0 →
    (¬∃ p, Input t p) → Measured t d (.Err l)
  | execution {r program w} : d.diagnostics.errors.val = 0 →
    t.val.length ≤ 4096 → View d w → Ran w program →
    evaluation.execute program = .ok (.Ok r) → (∀ e, r.answer ≠ .Malformed e) →
    ((∃ p, Input t p ∧ p.worksheet = w ∧ Live t w r) ∨ (¬ ∃ p, Input t p)) →
    Measured t d (.Ok r)

def Comparison : Prop :=
  ∀ t result, Projected t result →
    ∃ d, parser.parse t lexer.MAX_NOTICES .Native = .ok d ∧ Measured t d result

/-- Eligibility is computed after all user diagnostics and both structural
checks. A deferred branch is not itself a cause for withholding admission. -/
def Eligible (a : Analysis) : Prop :=
  a.document.diagnostics.errors.val = 0 ∧ a.provisional = false ∧
  a.reports.errors.val = 0 ∧ a.structural = none ∧ a.meter.failure = none ∧
  a.rewrites.complete = true ∧ a.exposure.complete = true

/-- An eligible source with a root is checked as a block expression. -/
def Admissible (a : Analysis) : Prop := Eligible a ∧ a.root.isSome = true

/-- In particular, both error counters are independent of stored prefixes.
An analysis rejection on clean syntax, including one caused by an
unavailable module, must leave no execution result. -/
inductive Case (t : Text) (d : raw.Document) (out : Delivery) : Prop where
  | diagnosed : out.input.document = d → 0 < d.diagnostics.errors.val →
    out.input.admission = none → out.execution = none → Case t d out
  | later : out.input.document = d → d.diagnostics.errors.val = 0 →
    ¬ Admissible out.input → out.input.admission = none →
    out.execution = none → Case t d out
  | refused {why} : out.input.document = d → Admissible out.input →
    out.input.admission = some why → why ≠ .Admitted → out.execution = none → Case t d out
  | limited {l} : out.input.document = d → Admissible out.input →
    out.input.admission = some .Admitted → out.execution = some (.Err l) →
    Case t d out
  | execution {r program w} : out.input.document = d → Admissible out.input →
    out.input.admission = some .Admitted → out.execution = some (.Ok r) →
    t.val.length ≤ 4096 → View d w → Ran w program →
    evaluation.execute program = .ok (.Ok r) → (∀ e, r.answer ≠ .Malformed e) →
    ((∃ p, Input t p ∧ p.worksheet = w ∧ Live t w r) ∨ (¬ ∃ p, Input t p)) →
    Case t d out

def Classified : Prop :=
  ∀ t result, katlang_kernel.run t = .ok result →
    ∃ d, parser.parse t lexer.MAX_NOTICES .Native = .ok d ∧ Case t d result

end RustM3.Projection
