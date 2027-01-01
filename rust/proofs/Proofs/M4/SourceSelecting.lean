import Proofs.M4.SourceSelectingAsking
import Proofs.M4.SourceSelectingBase
import Proofs.M4.SourceSelectingBorders
import Proofs.M4.SourceSelectingClauses
import Proofs.M4.SourceSelectingCounts
import Proofs.M4.SourceSelectingDeclaring
import Proofs.M4.SourceSelectingFamilies
import Proofs.M4.SourceSelectingGuards
import Proofs.M4.SourceSelectingJoint
import Proofs.M4.SourceSelectingLocal
import Proofs.M4.SourceSelectingOpened
import Proofs.M4.SourceSelectingOrdering
import Proofs.M4.SourceSelectingRegistering
import Proofs.M4.SourceSelectingRoles
import Proofs.M4.SourceSelectingSearch
import Proofs.M4.SourceSelectingStarting
import Proofs.M4.SourceSelectingTree
import Proofs.M4.SourceSelectingTurns
import Proofs.M4.SourceSelectingUnit
import Proofs.M4.SourceSelectingVisits

/-! The signature selection from the start of an operation to its last chosen
unit. `source_selection_begins` opens the tables, pays and gives each inferred
body its equation. Its premise `Counted` bounds the votes of a clause family,
and `counted_first` proves it for the first operation. `source_selected` chooses
all units and returns for every meter. `source_scope_tree` shows that the child
lists of a settled program form a tree, so that the registration meets each body
at most once. -/
