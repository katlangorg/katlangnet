import Proofs.M4.SourceRunsAccess
import Proofs.M4.SourceRunsAmbiguity
import Proofs.M4.SourceRunsAmbiguityFixed
import Proofs.M4.SourceRunsAmbiguityOpen
import Proofs.M4.SourceRunsBase
import Proofs.M4.SourceRunsChecks
import Proofs.M4.SourceRunsChosen
import Proofs.M4.SourceRunsCommand
import Proofs.M4.SourceRunsComplete
import Proofs.M4.SourceRunsCopies
import Proofs.M4.SourceRunsEarly
import Proofs.M4.SourceRunsGrace
import Proofs.M4.SourceRunsImports
import Proofs.M4.SourceRunsIntrinsic
import Proofs.M4.SourceRunsLook
import Proofs.M4.SourceRunsNames
import Proofs.M4.SourceRunsNesting
import Proofs.M4.SourceRunsNumbers
import Proofs.M4.SourceRunsOpenHere
import Proofs.M4.SourceRunsOwner
import Proofs.M4.SourceRunsPathChecks
import Proofs.M4.SourceRunsPaths
import Proofs.M4.SourceRunsRefused
import Proofs.M4.SourceRunsReports
import Proofs.M4.SourceRunsStable
import Proofs.M4.SourceRunsSupport
import Proofs.M4.SourceRunsSupportGroups
import Proofs.M4.SourceRunsSupportGuards
import Proofs.M4.SourceRunsSupportLast
import Proofs.M4.SourceRunsSupportLinks
import Proofs.M4.SourceRunsTexts
import Proofs.M4.SourceRunsTiming
import Proofs.M4.SourceRunsTrees
import Proofs.M4.SourceRunsWritten

/-! Runs of the extracted analyzer inside the Lean kernel.

`copy_runs f` writes a runnable copy `KernelRuns.f` of an extracted function `f`, for every
function that `f` reaches, and proves that a result of the copy is a result of `f`. The copy
carries numbers as `Nat`, vectors as trees, and the two diagnostic histories in full, with the
capacity beside them. One run therefore covers every capacity, because no step looks at it.
A run without a resource table can also leave the profile open, as long as it allows the 13
nesting units that the support programs need.

A check is an ordinary function on the real `Analysis`. Its copy runs on the copied result, and
its lemma turns an accepted check into the required statement. To add a run, write the text with
`copy_text`, the check with its lemma, and close the run with `by_running`. -/
