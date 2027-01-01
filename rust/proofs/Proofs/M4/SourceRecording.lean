import Proofs.M4.SourceRecordingSolved
import Proofs.M4.SourceRecordingBase
import Proofs.M4.SourceRecordingFiling
import Proofs.M4.SourceRecordingImports
import Proofs.M4.SourceRecordingGood
import Proofs.M4.SourceRecordingCopies
import Proofs.M4.SourceRecordingBuilder
import Proofs.M4.SourceRecordingCalls
import Proofs.M4.SourceRecordingOccur
import Proofs.M4.SourceRecordingForward
import Proofs.M4.SourceRecordingBodies
import Proofs.M4.SourceRecordingDetect
import Proofs.M4.SourceRecordingGrounded
import Proofs.M4.SourceRecordingCarried
import Proofs.M4.SourceRecordingDepth
import Proofs.M4.SourceRecordingLists
import Proofs.M4.SourceRecordingWidth
import Proofs.M4.SourceRecordingKept
import Proofs.M4.SourceRecordingStamp
import Proofs.M4.SourceRecordingIdentify
import Proofs.M4.SourceRecordingPasses
import Proofs.M4.SourceRecordingAddresses
import Proofs.M4.SourceRecordingLone
import Proofs.M4.SourceRecordingSingle
import Proofs.M4.SourceRecordingPublished

/-! What a resolved program gives to validation, classification and
publication.

`source_counted_imports` bounds the import counts of its reports, and
`source_weighed_lists` the lengths of its parameter lists. By
`source_resolved_depth` no part of it lies below itself: every expression
that detection or rewriting makes leads to loaded parts of the same body, to
earlier new expressions or to a short list. The second identification,
`source_reidentified`, and the addresses of the publication,
`source_scheduled_addresses`, walk below these parts.

Two facts about the signature selection stay premises, next to `Elections`:
`Shortened` for the lengths of the parameter lists, and `Declined` for the
refusals. -/
