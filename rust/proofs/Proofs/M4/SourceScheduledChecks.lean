import Proofs.M4.SourceScheduledChecksPaths
import Proofs.M4.SourceScheduledChecksDepth
import Proofs.M4.SourceScheduledChecksCalls
import Proofs.M4.SourceScheduledChecksMeasure
import Proofs.M4.SourceScheduledChecksCover
import Proofs.M4.SourceScheduledChecksReads
import Proofs.M4.SourceScheduledChecksVerdicts
import Proofs.M4.SourceScheduledChecksTargets
import Proofs.M4.SourceScheduledChecksFixed
import Proofs.M4.SourceScheduledChecksLevels
import Proofs.M4.SourceScheduledChecksTargeting
import Proofs.M4.SourceScheduledChecksNoted
import Proofs.M4.SourceScheduledChecksInside
import Proofs.M4.SourceScheduledChecksEntered
import Proofs.M4.SourceScheduledChecksArms
import Proofs.M4.SourceScheduledChecksJudge
import Proofs.M4.SourceScheduledChecksIdentify
import Proofs.M4.SourceScheduledChecksFlow
import Proofs.M4.SourceScheduledChecksSaved
import Proofs.M4.SourceScheduledChecksGrow
import Proofs.M4.SourceScheduledChecksQuery
import Proofs.M4.SourceScheduledChecksGather
import Proofs.M4.SourceScheduledChecksTrail
import Proofs.M4.SourceScheduledChecksShared
import Proofs.M4.SourceScheduledChecksExpression
import Proofs.M4.SourceScheduledChecksRefused
import Proofs.M4.SourceScheduledChecksOpens
import Proofs.M4.SourceScheduledChecksBodies
import Proofs.M4.SourceScheduledChecksCollect
import Proofs.M4.SourceScheduledChecksRoom
import Proofs.M4.SourceScheduledChecksDerive
import Proofs.M4.SourceScheduledChecksInspect
import Proofs.M4.SourceScheduledChecksOffered

/-! The two analyzer stages after resolution, on every state that resolution
leaves. The premise `Standings` says what resolution still has to deliver.

The validation stage is complete except for the second identification of a
program that still holds deferred clauses (`Reidentifying`). In the
classification stage the exposure derivation is complete, with one premise
about room (`Roomy`), because the collector grows some of its vectors
without a charge. The check of the reads is prepared and reported here. Two
of its parts are open: reading the deferred clauses (`Reading`) and its loop
over the reads (`Walking`). -/

namespace RustM4.Configured

/-- The validation stage returns, once the deferred clauses of a program
with regions can be identified a second time. -/
theorem source_scheduled_validation_from (again : SourceScheduledChecks.Reidentifying)
    (facts : SourceScheduledChecks.Standings) : Schedule.Validation :=
  SourceScheduledChecks.validation (SourceScheduledChecks.identifying again)
    SourceScheduledChecks.measuring SourceScheduledChecks.covering
    SourceScheduledChecks.judging facts

/-- The classification stage returns, once the collector has room and the
check reads its clauses and leaves its loop. -/
theorem source_scheduled_classification_from (room : SourceScheduledChecks.Roomy)
    (read : SourceScheduledChecks.Reading) (loops : SourceScheduledChecks.Walking)
    (facts : SourceScheduledChecks.Standings) : Schedule.Classification :=
  SourceScheduledChecks.classification (SourceScheduledChecks.derives room)
    (SourceScheduledChecks.inspecting (SourceScheduledChecks.checking read loops)) facts

end RustM4.Configured
