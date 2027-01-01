import Proofs.M4.SourceAnsweringBase
import Proofs.M4.SourceAnsweringHeads
import Proofs.M4.SourceAnsweringPaths
import Proofs.M4.SourceAnsweringTargets
import Proofs.M4.SourceAnsweringProviders
import Proofs.M4.SourceAnsweringVotes
import Proofs.M4.SourceAnsweringAway
import Proofs.M4.SourceAnsweringLanes
import Proofs.M4.SourceAnsweringLog
import Proofs.M4.SourceAnsweringCalm
import Proofs.M4.SourceAnsweringStock
import Proofs.M4.SourceAnsweringReads
import Proofs.M4.SourceAnsweringSound
import Proofs.M4.SourceAnsweringDetect
import Proofs.M4.SourceAnsweringDirect
import Proofs.M4.SourceAnsweringTurn
import Proofs.M4.SourceAnsweringStep
import Proofs.M4.SourceAnsweringProcess
import Proofs.M4.SourceAnsweringCycles
import Proofs.M4.SourceAnsweringWork
import Proofs.M4.SourceAnsweringSets
import Proofs.M4.SourceAnsweringReach
import Proofs.M4.SourceAnsweringRefine
import Proofs.M4.SourceAnsweringClose
import Proofs.M4.SourceAnsweringObserve
import Proofs.M4.SourceAnsweringRounds
import Proofs.M4.SourceAnsweringFinish
import Proofs.M4.SourceAnsweringStart
import Proofs.M4.SourceAnsweringSettled
import Proofs.M4.SourceAnsweringRuns

/-! The saved answers of opened names are those of the final facts, so lookup and
access of a loaded source follow from totality alone. `source_provider_answers`
states the first part. `source_signature_total`, `source_identity_above` and
`source_report_history` reduce three more goals to what is left of them. -/

namespace RustM4.Configured.SourceAnswering

/-- Lookup of a loaded source, when every run ends. -/
theorem source_lookup_total (total : Total) : Completion.SourceLookup :=
  lookup_total source_provider_answers total

/-- Access of a loaded source, when every run ends. -/
theorem source_access_total (total : Total) : Completion.AccessConstruction :=
  access_total (source_lookup_total total)

end RustM4.Configured.SourceAnswering
