import Proofs.M4.SourceAlgorithmChecks
import Proofs.M4.SourcePendingVerdict
import Proofs.M4.SourceRewriteWalk

/-! Compose the source decision without assuming that validation
succeeds on a pending program. A stopped clock requires its trace.
A clean clock uses the selected walk and the same declaration marks. -/

namespace RustM4.SourceAdmission

open Aeneas.Std katlang_kernel Completion ParentGraph Structural

theorem coverage_from_targets (total : Configured.Total)
    (bills : ∀ g s, SourceMeter.AliasCharges g s)
    (rest : ∀ t cap profile ops policy inputs, CallerTables.Fits ops inputs →
      ∀ a, with_modules t cap profile ops policy inputs = .ok a →
      ∀ id v, a.document.root = some id → a.root = some id → a.admission = some v →
      ∀ i acc, Wrapper a.program id v i acc →
        Remaining a.program ∧
        ((∀ b ∈ a.program.bodies.val, b.pending = false) → DirectSpace a.program) ∧
        ((∃ b ∈ a.program.bodies.val, b.pending = true) →
          a.program.names.words.val.length < Usize.max ∧
          ∀ j t, HostRules.target a.program j = some t → available a.program (.Body j) = true)) :
    Completion.SourceVerdict := by
  apply outcomes total
  intro t cap profile ops policy inputs fit a call id v parsed root verdict i acc facts
  obtain ⟨bounds,space,produce⟩ :=
    rest t cap profile ops policy inputs fit a call id v parsed root verdict i acc facts
  by_cases wait : ∃ b ∈ a.program.bodies.val, b.pending = true
  · obtain ⟨words,targets⟩ := produce wait
    by_cases stopped : ∃ why, v = .Limit why
    · obtain ⟨why,rfl⟩ := stopped
      right
      apply facts.pending_limit bounds wait (bills _)
      intro d r layout start depth active nodes edges
      exact walk_with_targets facts.toPrepared bounds layout start depth active nodes edges words targets
    left
    apply facts.decision bounds
    intro d r layout start depth active nodes edges
    have clean := (facts.clean_iff layout start depth).mpr (fun why h => stopped ⟨why,h⟩)
    have walk := walk_with_targets facts.toPrepared bounds layout start depth active nodes edges words targets
    have checks := checked_from_walk facts.toPrepared bounds layout start depth active nodes edges clean walk
    exact ⟨checks.inventory,source_declaration_order _ _ _ _ facts.toPrepared bounds d r
      layout start depth active nodes edges,checks.rules⟩
  have direct : ∀ b ∈ a.program.bodies.val, b.pending = false :=
    fun b h => Bool.eq_false_iff.mpr (fun bad => wait ⟨b,h,bad⟩)
  left
  apply facts.decision bounds
  intro d r layout start depth active nodes edges
  have checks := direct_checks facts.toPrepared bounds layout start depth active nodes edges direct (space direct)
  exact ⟨checks.inventory,source_declaration_order _ _ _ _ facts.toPrepared bounds d r
    layout start depth active nodes edges,checks.rules⟩

/-- All storage assumptions refer to the graph actually published. The
remaining branch and summary conditions refer to the acquisition and
selection that precede the production rewrite. -/
theorem coverage_from_rewrite (total : Configured.Total)
    (bills : ∀ g s, SourceMeter.AliasCharges g s)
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
    Completion.SourceVerdict := by
  apply coverage_from_targets total bills
  intro t cap profile ops policy inputs fit a call id v parsed root verdict i acc facts
  obtain ⟨bounds,space,produce⟩ :=
    rest t cap profile ops policy inputs fit a call id v parsed root verdict i acc facts
  refine ⟨bounds,space,?_⟩
  intro wait
  obtain ⟨words,before⟩ := produce wait
  exact ⟨words,targets_from_rewrite call verdict before⟩

end RustM4.SourceAdmission
