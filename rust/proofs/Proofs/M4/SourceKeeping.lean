import Proofs.M4.SourceKeepingStates
import Proofs.M4.SourceKeepingStages
import Proofs.M4.SourceKeepingBuilder
import Proofs.M4.SourceKeepingCalls
import Proofs.M4.SourceKeepingForward
import Proofs.M4.SourceKeepingLoop
import Proofs.M4.SourceKeepingSteps
import Proofs.M4.SourceKeepingFrames
import Proofs.M4.SourceKeepingBodies
import Proofs.M4.SourceKeepingRows
import Proofs.M4.SourceKeepingStanding
import Proofs.M4.SourceKeepingCarried
import Proofs.M4.SourceKeepingDepth
import Proofs.M4.SourceKeepingLists
import Proofs.M4.SourceKeepingIdentify
import Proofs.M4.SourceKeepingPublished
import Proofs.M4.SourceKeepingPlans
import Proofs.M4.SourceKeepingDetect
import Proofs.M4.SourceKeepingBooks
import Proofs.M4.SourceKeepingMeters
import Proofs.M4.SourceKeepingNoted
import Proofs.M4.SourceKeepingCaptures
import Proofs.M4.SourceKeepingNames
import Proofs.M4.SourceKeepingCovering

/-! Validation and publication on both word sizes under the stated
resolution and capacity hypotheses. The `Carries` induction preserves facts
about the map, open rows, body parts, lifted names and meter.

`source_kept_standing` collects the facts that validation needs.
`source_kept_ends` and `source_kept_depth` concern receiver chains and the
structural order. `source_kept_identity` and `source_kept_addresses` concern
identification and publication. The list-length bound in `source_kept_lists`
requires 64 bits. On both widths `source_kept_names` accounts for the names
needed by `source_kept_covering`. -/
