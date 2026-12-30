import Proofs.M4.RequestedClause
import Proofs.M4.ActiveProgress

/-! No future request is required for a refused, provisional or
unpublished document. Keep both the selected-source and host-join
obligations on every arm which the caller can actually request. -/

namespace RustM4.Configured

open Aeneas.Std katlang_kernel RustM3.Projection

def ArmProgress : Prop :=
  ∀ t cap profile ops policy table, CallerTables.Fits ops (some table) →
    ¬Loading.Over t (some table) → ∀ a,
      with_modules t cap profile ops policy (some table) = .ok a →
      a.admission = some .Admitted → a.modules.published = true → Admissible a →
      ∀ body r, Clauses.EnteredArm a body r →
        ∃ b, materialization.select a r table = .ok b ∧
          (b.admission = some .Admitted → ∀ changes host, admission.joining.submit a changes = .ok host →
            host.result = .Admitted → ∃ after,
              admission.joining.Submitted.join host b body r.«import» = .ok after)

theorem arm_progress : Requests ↔ ArmProgress := by
  constructor
  · intro all t cap profile ops policy table fit within a run passed _ _ body r entered
    have yes := (Clauses.Permission.permission run within).mpr passed
    exact all t cap profile ops policy table fit within a run body r (Clauses.entered_arm.mpr ⟨yes,entered⟩)
  intro arms t cap profile ops policy table fit within a run body r hit
  obtain ⟨_,passed,published,ready,entered⟩ := Clauses.request_ready run hit
  exact arms t cap profile ops policy table fit within a run passed published ready body r entered

theorem source_progress : Completion.SourceProgress ↔
    Supports ∧ (ActiveSource ∧ WithTable) ∧ ArmProgress := by
  rw [outstanding,arm_progress]

end RustM4.Configured
