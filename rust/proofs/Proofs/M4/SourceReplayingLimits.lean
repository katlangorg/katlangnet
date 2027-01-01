import Proofs.M4.SourceReplayingRewrite
import Proofs.M4.SourceScheduledReadingsLimitSettlement

/-! A settlement keeps the limits of its meter. So only one fact about the budget of a selection is
left: seven times its work limit fits into a machine word. -/

namespace RustM4.Configured.SourceReplaying

open Aeneas Aeneas.Std Result katlang_kernel SourceAdmission.SourceBranches

/-- **A settlement keeps the limits of its meter.** -/
theorem source_settled_limits : ∀ l a s f k m, Schedule.Settled l a s f k m →
    m.max_storage = a.meter.max_storage ∧ m.max_work = a.meter.max_work := by
  intro l a s f k m state
  have x := (SourceScheduledReadings.Limit.structure_settle ..).run _ state.run
  exact ⟨x.storage,x.work⟩

/-- The premise about the budget of a selection, from its one open part. -/
theorem source_selection_supplied (work : ∀ l a old, Schedule.Input l →
    katlang_kernel.begin l = .ok (a,old,l.root) → 7 * a.meter.max_work.val < Usize.max) : Supplied :=
  ⟨source_settled_limits,work⟩

end RustM4.Configured.SourceReplaying
