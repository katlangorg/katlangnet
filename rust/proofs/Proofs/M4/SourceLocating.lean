import Proofs.M4.SourceLocatingLog
import Proofs.M4.SourceLocatingVotes
import Proofs.M4.SourceLocatingLow
import Proofs.M4.SourceLocatingSeats
import Proofs.M4.SourceLocatingAgree
import Proofs.M4.SourceLocatingSteps
import Proofs.M4.SourceLocatingRounds
import Proofs.M4.SourceLocatingOrder
import Proofs.M4.SourceLocatingFresh
import Proofs.M4.SourceLocatingSettled
import Proofs.M4.SourceLocatingSpans
import Proofs.M4.SourceLocatingStock
import Proofs.M4.SourceLocatingAloof
import Proofs.M4.SourceLocatingLoaded
import Proofs.M4.SourceLocatingNames
import Proofs.M4.SourceLocatingDetected
import Proofs.M4.SourceLocatingInferred
import Proofs.M4.SourceLocatingCopies
import Proofs.M4.SourceLocatingKeeping
import Proofs.M4.SourceLocatingFinal
import Proofs.M4.SourceLocatingRewrite
import Proofs.M4.SourceLocatingArea
import Proofs.M4.SourceLocatingApart
import Proofs.M4.SourceLocatingDepth
import Proofs.M4.SourceLocatingFree
import Proofs.M4.SourceLocatingTargets

/-! What a loaded program stores, what the settlement records, and what a
rewrite leaves of the open rows.

`source_loaded_patterns` and `source_settled_names` are the two facts about the
parameter lists that `detected_arena_of` asks for, and `source_detected_arena`
puts them together. `source_inferred_lists` gives the flat lists of the inferred
bodies. `source_located` is the premise of the detection reports.

`source_open_targets` proves `Targets`, the depth and the sources of the open
rows after a rewrite. With it, `source_resolved_standings` gives everything that
validation and classification read of a resolution. Both take `Rowing`, the
promise of the selection about the rows that it keeps. `source_free_world`,
`source_free_rows` and `source_free_bodies` are its premises for the recorded
expressions that are no open target. -/
