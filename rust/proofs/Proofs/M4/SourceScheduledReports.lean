import Proofs.M4.SourceScheduledReportsCompose
import Proofs.M4.SourceScheduledReportsListed

/-! # The reports of a resolution return

Saving the headers of the waiting clauses, the detection reports, the reports
of a stopped selection, the reports after the rewrite and the recovery of an
interrupted selection return on every state that the earlier calls leave.

For the detection reports two facts stay open: what a settlement records
(`Located`) and the answers of the evidence (`Evidenced`). -/

namespace RustM4.Configured

open Aeneas.Std katlang_kernel SourceScheduledReports
open SourceScheduledResolution (NarrowRoom FallbackRoom)

/-- Saving the headers of the waiting clauses returns after every settlement,
also after one that a limit stopped. Neither premise is needed. -/
theorem source_scheduled_retention (_ : NarrowRoom) (_ : FallbackRoom) : Schedule.Retention :=
  fun _ _ _ _ _ _ state => retention state

/-- The detection reports return after every settlement within its limits. -/
theorem source_scheduled_detecting_from (narrow : NarrowRoom) (few : FallbackRoom)
    (print : Printing) (located : Located) (evidence : Evidenced) : Schedule.Detecting :=
  detecting_of narrow few print located listed evidence

end RustM4.Configured
