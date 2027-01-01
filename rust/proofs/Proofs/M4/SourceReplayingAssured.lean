import Proofs.M4.SourceRooting
import Proofs.M4.SourceExposing
import Proofs.M4.SourceReplayingSuffices
import Proofs.M4.SourceReplayingLimits

/-! The premises of the planned selection. The planned limit of the work supplies all of them but one. -/

namespace RustM4.Configured.SourceReplaying

open Aeneas Aeneas.Std Result katlang_kernel SourceAdmission.SourceBranches
open SourceScheduledResolution (NarrowRoom FallbackRoom)
open SourceReachedSettlement (allocated_work recorded_work)
open SourceExposing (Capped)

/-- **The planned limit of the work leaves the room for the waits.** -/
theorem source_narrow_room (cap : Capped) : NarrowRoom := by
  intro l input a old start v extend m x t q admitted paid made tight
  have limit := cap l a old input start
  rw [allocated_work paid,recorded_work admitted] at tight
  have wide : 4294967295 ≤ Usize.max := RustM3.Driver.platform
  omega

/-- **The planned selection stands on the limit of the work and on the count of shared fallbacks.** -/
theorem source_choice_assured (cap : Capped) (few : FallbackRoom) : Assured where
  narrow := source_narrow_room cap
  few := few
  supplied := source_selection_supplied fun l a old input start => by
    have limit := cap l a old input start
    have wide : 4294967295 ≤ Usize.max := RustM3.Driver.platform
    omega
  grouping := SourceRooting.source_grouping

end RustM4.Configured.SourceReplaying
