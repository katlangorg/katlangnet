import Proofs.M4.SourceSettledRewrite
import Proofs.M4.SourceChargedCoverage

/-! The acquisition must only mark clauses as pending. Detection,
selection and the solver now account for the rest of the rewrite
precondition. The storage and totality requirements are unchanged. -/

namespace RustM4.SourceAdmission

open Aeneas.Std katlang_kernel Completion

theorem coverage_from_acquisition (total : Configured.Total)
    (rest : ∀ t cap profile ops policy inputs, CallerTables.Fits ops inputs →
      ∀ a, with_modules t cap profile ops policy inputs = .ok a →
      ∀ id v, a.document.root = some id → a.root = some id → a.admission = some v →
      ∀ i acc, Wrapper a.program id v i acc →
        Remaining a.program ∧
        ((∀ b ∈ a.program.bodies.val, b.pending = false) → DirectSpace a.program) ∧
        ((∃ b ∈ a.program.bodies.val, b.pending = true) →
          a.program.names.words.val.length < Usize.max ∧
          ∀ l, katlang_kernel.acquire t a.document profile ops policy inputs = .ok l →
            SourceBranches.Waiting l.program)) :
    Completion.SourceVerdict := by
  apply coverage_from_selection total
  intro t cap profile ops policy inputs fits a call id v first root verdict i acc wrapper
  obtain ⟨bounds,space,waiting⟩ :=
    rest t cap profile ops policy inputs fits a call id v first root verdict i acc wrapper
  refine ⟨bounds,space,?_⟩
  intro pending
  obtain ⟨words,branches⟩ := waiting pending
  exact ⟨words,fun l run => before_rewrite (branches l run)⟩

end RustM4.SourceAdmission
