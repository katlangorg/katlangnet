import Proofs.M4.SourceBranchLoad
import Proofs.M4.SourceWaitingCoverage

/-! A returned source verdict requires the actual eligibility gate.
This rules out aggregate refusal and a syntax-blocked input. A module
may still be pending in an eligible program. -/

namespace RustM4.SourceAdmission

open Aeneas.Std katlang_kernel Completion

theorem coverage_from_loads (total : Configured.Total) (supplied : SourceBranches.Supplied)
    (rest : ∀ t cap profile ops policy inputs, CallerTables.Fits ops inputs →
      ∀ a, with_modules t cap profile ops policy inputs = .ok a →
      ∀ id v, a.document.root = some id → a.root = some id → a.admission = some v →
      ∀ i acc, Wrapper a.program id v i acc →
        Remaining a.program ∧
        ((∀ b ∈ a.program.bodies.val, b.pending = false) → DirectSpace a.program) ∧
        ((∃ b ∈ a.program.bodies.val, b.pending = true) →
          a.program.names.words.val.length < Usize.max)) :
    Completion.SourceVerdict := by
  apply coverage_from_acquisition total
  intro t cap profile ops policy inputs fit a call id v first root verdict i acc wrapper
  obtain ⟨bounds,space,words⟩ :=
    rest t cap profile ops policy inputs fit a call id v first root verdict i acc wrapper
  refine ⟨bounds,space,fun pending => ⟨words pending,?_⟩⟩
  intro l run
  have within : ¬ Loading.Over t inputs := by
    intro over
    have early := (Route.refused_root call over).stopped
    rw [verdict] at early
    contradiction
  obtain ⟨_,_,_,_,_,_,_,_,_,ready,pub,entry,_⟩ := Access.source_entry call verdict
  obtain ⟨_,_,_,_,same,_⟩ := Route.on_root pub ready entry
  have clean : a.document.diagnostics.errors.val = 0 := by rw [same]; exact ready.1
  exact (SourceBranches.on_acquire supplied fit within (Route.entry call within).1 clean run).waiting

end RustM4.SourceAdmission
