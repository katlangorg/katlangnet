import Proofs.M4.SourceSealingBegun
import Proofs.M4.SourceSealingChoice
import Proofs.M4.SourceSealingClosing
import Proofs.M4.SourceSealingConcluded
import Proofs.M4.SourceSealingDemands
import Proofs.M4.SourceSealingFlags
import Proofs.M4.SourceSealingGrowth
import Proofs.M4.SourceSealingMarkers
import Proofs.M4.SourceSealingPlans
import Proofs.M4.SourceSealingPotential
import Proofs.M4.SourceSealingRegisters
import Proofs.M4.SourceSealingRuns
import Proofs.M4.SourceSealingSearches
import Proofs.M4.SourceSealingSelected
import Proofs.M4.SourceSealingShapes
import Proofs.M4.SourceSealingSteady
import Proofs.M4.SourceSealingSurvey
import Proofs.M4.SourceSealingWalks

/-! The signature selection between the replay and the bundles. `source_concluded`
closes the bodies that select nothing, seals the plans and marks the positions.
It returns for every meter. Its premise `listed` says that every algorithm in the
order of the scopes has a level, because the marking reads all these levels first.
`source_closed_uses`, `source_selected_uses` and `source_begun_uses` keep the
markers, the demands and the plans stored, and `source_sealed_demands` says where
the list of a demand comes from. These four start from a run that has returned. -/
