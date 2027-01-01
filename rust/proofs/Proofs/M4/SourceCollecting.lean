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

/-! The classification stage on the planned declarations, for both address
widths. The collection of the reads returns a state that keeps its
invariant. The derivation returns, and a complete exposure has the facts
that the check reads. The reader of the clauses returns an aligned table.
The check returns, and it denies stored reads. The limit of the work bounds
every table, because each entry is paid before it is stored. -/
