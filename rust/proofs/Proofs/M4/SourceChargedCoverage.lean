import Proofs.M4.SourceAliasCharges
import Proofs.M4.SourceTargetCoverage

/-! Plug the return trace of the alias chase into the validator. A
failure in that chase retains the actual first failing charge. -/

namespace RustM4.SourceAdmission

open Aeneas.Std katlang_kernel Completion

theorem alias_charges (g : graph.Graph) (s : admission.order.Order) :
    SourceMeter.AliasCharges g s := by
  intro c k i m out d t call
  exact source_alias_charges call

theorem coverage_from_selection (total : Configured.Total)
    (rest : ∀ t cap profile ops policy inputs, CallerTables.Fits ops inputs →
      ∀ a, with_modules t cap profile ops policy inputs = .ok a →
      ∀ id v, a.document.root = some id → a.root = some id → a.admission = some v →
      ∀ i acc, Wrapper a.program id v i acc →
        Remaining a.program ∧
        ((∀ b ∈ a.program.bodies.val, b.pending = false) → DirectSpace a.program) ∧
        ((∃ b ∈ a.program.bodies.val, b.pending = true) →
          a.program.names.words.val.length < Usize.max ∧
          ∀ l, katlang_kernel.acquire t a.document profile ops policy inputs = .ok l →
            BeforeRewrite l)) :
    Completion.SourceVerdict :=
  coverage_from_rewrite total alias_charges rest

end RustM4.SourceAdmission
