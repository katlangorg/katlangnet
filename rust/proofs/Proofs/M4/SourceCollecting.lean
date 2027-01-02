import Proofs.M4.SourceCollectingGrow
import Proofs.M4.SourceCollectingPaths
import Proofs.M4.SourceCollectingWalk
import Proofs.M4.SourceCollectingRefused
import Proofs.M4.SourceCollectingBodies
import Proofs.M4.SourceCollectingDerive
import Proofs.M4.SourceCollectingKept
import Proofs.M4.SourceCollectingEmit
import Proofs.M4.SourceCollectingMoves
import Proofs.M4.SourceCollectingClause
import Proofs.M4.SourceCollectingRows
import Proofs.M4.SourceCollectingReader
import Proofs.M4.SourceCollectingReadings
import Proofs.M4.SourceCollectingWalks
import Proofs.M4.SourceCollectingSteps
import Proofs.M4.SourceCollectingChecking

/-! Exposure on the generated kernel. The source work bound supplies
capacity on both word sizes. Checking the resulting reads also requires
termination of the receiver chains of the completed rewrite. -/

namespace RustM4.Configured

open Aeneas.Std katlang_kernel

/-- The outstanding alias fact is specific to complete rewritten programs. -/
def FinishedAliases : Prop := ∀ l a b, SourceScheduledChecks.Stood l a b →
  b.rewrites.complete = true → SourceScheduledReadings.Ending b.program

/-- The source operation supplies the work bound on both platforms. -/
theorem source_metered_derivation : SourceScheduledChecks.Deriving :=
  SourceCollecting.source_planned_derivation SourceExposing.source_meter_capped

theorem source_metered_checking (ends : FinishedAliases) : SourceScheduledChecks.Checking :=
  fun l a b d g s r e m i h =>
    SourceCollecting.source_planned_checking SourceExposing.source_meter_capped l a b d g s r e m i
      ⟨h.toJudged,h.derived,h.whole,h.clean,h.finished,h.entry⟩
      (ends l a b h.toStood h.complete)

theorem source_metered_classification (facts : SourceScheduledChecks.Standings)
    (ends : FinishedAliases) : Schedule.Classification :=
  SourceScheduledChecks.classification source_metered_derivation
    (SourceScheduledChecks.inspecting (source_metered_checking ends)) facts

end RustM4.Configured
