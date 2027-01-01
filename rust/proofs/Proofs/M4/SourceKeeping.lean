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

/-! What a resolution with the planned selection and the planned rewrite gives to validation,
classification and publication, on 32 and on 64 bits.

A clean meter at the end was clean at every stage, so a resolved program has at most 1518338048
cells. `Carries` is the one induction over the loops of the planned rewrite: a property that every
step keeps holds at the end. The map, the open rows, the parts below the bodies, the lifted names and
the meter all use it.

`source_kept_standing` collects what the later stages read. `source_kept_ends` and
`source_kept_depth` say that receiver chains end and that no part lies below itself.
`source_kept_identity` is the second identification, and `source_kept_addresses` gives the addresses
of the publication. `source_kept_lists` bounds the lengths of all parameter lists on 64 bits only. On
both widths `source_kept_names` counts each name of a list once: a list of a loaded or a detected body
is used once at most, and the rewrite paid for the names of every other list. Room for these names is
enough to complete the scopes, which gives `source_kept_covering`. By `named_covers` and
`named_heads` the field `lists` of `Standing` can become `Named`. -/
