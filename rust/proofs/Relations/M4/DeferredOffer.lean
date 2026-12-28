import Relations.M4.Loading

/-! Initial analysis with a loader. Pending bodies do not themselves
block the caller. A blocking report may still come from a fixed verdict
inside such a body. Every count here is prior to rendering. -/

namespace RustM4.Loading

open Aeneas.Std katlang_kernel

def NoImports (s : State) (blocked : Bool) : Prop :=
  Skipped s blocked ∧ s.enabled = true ∧ s.missing = false

def Clear (a : Analysis) : Prop :=
  a.document.diagnostics.errors.val = 0 ∧ a.reports.errors.val = 0 ∧
  a.structural = none ∧ a.meter.failure = none ∧
  a.rewrites.complete = true ∧ a.exposure.complete = true

structure Offer (a : Analysis) (blocked : Bool) : Prop where
  quiet : NoImports a.modules blocked
  definite : a.provisional = false
  published : a.modules.published = true ↔ Clear a
  submitted : a.admission.isSome = true ↔ Clear a ∧ a.document.root.isSome = true

end RustM4.Loading
