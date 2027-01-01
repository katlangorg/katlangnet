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

/-! The reports of the detection for the code with the planned changes, on 32 and on 64 bits.

The evidence pays for every claim, every reason, every dependent claim and every question from a meter
of its own. So the storage limit bounds all its lists, and its searches end. `source_gained_evidence`
says that it answers every question about stored bodies and names, and that it can only stop at the
limits of the operation. After a stop it answers that a module can still decide (`source_gained_stop`).
`detects_runs` proves that the detection walk returns. Its premise `Course` holds everything that the
walk reads and says nothing about the first pass. `source_gained_reports` is the result for that pass.

The modules in `RustM4.Planned` say what the answers of the evidence mean. At the new extraction they
replace the published modules with the same theorems. -/
