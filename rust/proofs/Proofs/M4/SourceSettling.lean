import Proofs.M4.SourceSettlingFacts
import Proofs.M4.SourceSettlingMembers
import Proofs.M4.SourceSettlingRegion
import Proofs.M4.SourceSettlingSole
import Proofs.M4.SourceSettlingQuiet
import Proofs.M4.SourceSettlingWalk
import Proofs.M4.SourceSettlingPlacing
import Proofs.M4.SourceSettlingWeight
import Proofs.M4.SourceSettlingTrees
import Proofs.M4.SourceSettlingDetected
import Proofs.M4.SourceSettlingRows
import Proofs.M4.SourceSettlingBodies
import Proofs.M4.SourceSettlingMisses
import Proofs.M4.SourceSettlingFresh
import Proofs.M4.SourceSettlingOffers
import Proofs.M4.SourceSettlingTables
import Proofs.M4.SourceSettlingNesting
import Proofs.M4.SourceSettlingOrder
import Proofs.M4.SourceSettlingLists
import Proofs.M4.SourceSettlingSettled
import Proofs.M4.SourceSettlingWidths
import Proofs.M4.SourceSettlingArena
import Proofs.M4.SourceSettlingFalling
import Proofs.M4.SourceSettlingHalting
import Proofs.M4.SourceSettlingStages
import Proofs.M4.SourceSettlingStanding

/-! What a settled and a detected program give to all later stages.

`source_settled_facts` collects the facts after a clean settlement. From them
follow the sizes of the detected parameter lists, the trees of the detected
expressions, and the three premises of the signature selection, `World`,
`Planted` and `Furnished`, with the recorded expressions as its sources.

Two parts need facts that are still open. `detected_arena_of` takes the two
facts about names in parameter lists as arguments. `standings_of_targets`
takes `Targets`, the depth of the open rows after a rewrite. Everything else
that validation and classification read of a resolution is proved there. -/
