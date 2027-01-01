import Proofs.M4.SourceEnteringLoaded
import Proofs.M4.SourceEnteringFallbacks
import Proofs.M4.SourceEnteringSelection
import Proofs.M4.SourceEnteringTables
import Proofs.M4.SourceEnteringArms
import Proofs.M4.SourceEnteringStored
import Proofs.M4.SourceEnteringCatalog
import Proofs.M4.SourceEnteringPaid
import Proofs.M4.SourceEnteringWork
import Proofs.M4.SourceEnteringSteps
import Proofs.M4.SourceEnteringStock
import Proofs.M4.SourceEnteringWalk
import Proofs.M4.SourceEnteringFirst
import Proofs.M4.SourceEnteringVolume
import Proofs.M4.SourceEnteringKey
import Proofs.M4.SourceEnteringLoads
import Proofs.M4.SourceEnteringImage
import Proofs.M4.SourceEnteringClones
import Proofs.M4.SourceEnteringClosed
import Proofs.M4.SourceEnteringGrowth
import Proofs.M4.SourceEnteringCopy
import Proofs.M4.SourceEnteringResult
import Proofs.M4.SourceEnteringSound
import Proofs.M4.SourceEnteringStanding
import Proofs.M4.SourceEnteringCopied
import Proofs.M4.SourceEnteringTrees
import Proofs.M4.SourceEnteringGroves
import Proofs.M4.SourceEnteringClauses
import Proofs.M4.SourceEnteringReserve
import Proofs.M4.SourceEnteringInspected
import Proofs.M4.SourceEnteringReopened
import Proofs.M4.SourceEnteringFollowed
import Proofs.M4.SourceEnteringRegion
import Proofs.M4.SourceEnteringScopes
import Proofs.M4.SourceEnteringRested
import Proofs.M4.SourceEnteringSeats
import Proofs.M4.SourceEnteringOrigins
import Proofs.M4.SourceEnteringTallied
import Proofs.M4.SourceEnteringIndex

/-! The second way into the kernel: a caller selects one clause of an
accepted program, and the clause imports modules. -/

namespace RustM4.Configured.SourceEntering

/-- The second load returns, from one fact about the first analysis: what the passes leave of
an accepted program. -/
theorem request_loads_of (room : Roomy) (sound : Sound) : Required :=
  request_loads (copied_of room sound waiting_trees)

/-- The work of a selected clause, from the same fact and the passes over that clause. -/
theorem request_work_of (room : Roomy) (sound : Sound) (compile : Compiled) : RequestWork :=
  request_work room (request_loads_of room sound) compile

/-- The scopes of a selected clause, from the same fact, from the index of the parameter lists at
the end of the first analysis, and from what a clean second load leaves. -/
theorem request_scopes_of (room : Roomy) (sound : Sound) (left : Tallies) (arrives : Arrives) :
    Resumed :=
  request_scopes (request_loads_of room sound)
    (prepares_of (request_lands (copied_of room sound waiting_trees)) (rests_of left) arrives)

/-- The second load returns, from the facts that the stages state about a clean resolution. -/
theorem request_loads_from (room : Roomy) (facts : SourceScheduledChecks.Standings) (slim : Slim) :
    Required :=
  request_loads_of room (sound_of facts slim)

/-- The work of a selected clause, from the facts of the stages. -/
theorem request_work_from (room : Roomy) (facts : SourceScheduledChecks.Standings) (slim : Slim)
    (compile : Compiled) : RequestWork :=
  request_work_of room (sound_of facts slim) compile

/-- The scopes of a selected clause, from the facts of the stages and from what a clean second load
leaves. -/
theorem request_scopes_from (room : Roomy) (facts : SourceScheduledChecks.Standings) (slim : Slim)
    (arrives : Arrives) : Resumed :=
  request_scopes_of room (sound_of facts slim) (tallies_of facts) arrives

end RustM4.Configured.SourceEntering
