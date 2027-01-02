import Proofs.M4.SourceGainingStates
import Proofs.M4.SourceGainingMeter
import Proofs.M4.SourceGainingPath
import Proofs.M4.SourceGainingUses
import Proofs.M4.SourceGainingIndex
import Proofs.M4.SourceGainingBacked
import Proofs.M4.SourceGainingSupport
import Proofs.M4.SourceGainingPropagate
import Proofs.M4.SourceGainingOffers
import Proofs.M4.SourceGainingChecks
import Proofs.M4.SourceGainingSettle
import Proofs.M4.SourceGainingEvidence
import Proofs.M4.SourceGainingReason
import Proofs.M4.SourceGainingMark
import Proofs.M4.SourceGainingMarker
import Proofs.M4.SourceGainingClosed
import Proofs.M4.SourceGainingPile
import Proofs.M4.SourceGainingCourse
import Proofs.M4.SourceGainingTrip
import Proofs.M4.SourceGainingAdvance
import Proofs.M4.SourceGainingPatrol
import Proofs.M4.SourceGainingPatrolled
import Proofs.M4.SourceGainingReports
import Proofs.M4.SourceGainingFixedGain
import Proofs.M4.SourceGainingGainAnswer
import Proofs.M4.SourceGainingGraceReason
import Proofs.M4.SourceGainingFirstUse
import Proofs.M4.SourceGainingFirstNotices
import Proofs.M4.SourceGainingIdleReports
import Proofs.M4.SourceGainingNoticeDetection

/-! Detection reports on both supported word sizes.

The evidence meter pays for claims, reasons, dependencies and queries. A stopped
walk cannot establish a fixed answer. The operation retains its first failure.
`source_gained_evidence` supplies the bounds for `detects_runs`, and
`source_gained_reports` applies the walk to the initial analysis.

The names in `RustM4.Planned` refer to the first-use and evidence proofs on
the generated kernel. They are retained for existing imports. -/
