import Proofs.M4.SourceScheduleResolve
import Proofs.M4.SourceScheduledResolutionAfter
import Proofs.M4.SourceScheduledResolutionAgree
import Proofs.M4.SourceScheduledResolutionArrange
import Proofs.M4.SourceScheduledResolutionAsideCalls
import Proofs.M4.SourceScheduledResolutionAsideDeclarations
import Proofs.M4.SourceScheduledResolutionAsideExpressions
import Proofs.M4.SourceScheduledResolutionAsideNames
import Proofs.M4.SourceScheduledResolutionAsideOpens
import Proofs.M4.SourceScheduledResolutionAsidePatterns
import Proofs.M4.SourceScheduledResolutionAsideReached
import Proofs.M4.SourceScheduledResolutionAsideTree
import Proofs.M4.SourceScheduledResolutionBare
import Proofs.M4.SourceScheduledResolutionBegun
import Proofs.M4.SourceScheduledResolutionCarried
import Proofs.M4.SourceScheduledResolutionCounts
import Proofs.M4.SourceScheduledResolutionFits
import Proofs.M4.SourceScheduledResolutionFlags
import Proofs.M4.SourceScheduledResolutionHomes
import Proofs.M4.SourceScheduledResolutionLead
import Proofs.M4.SourceScheduledResolutionLeaves
import Proofs.M4.SourceScheduledResolutionLook
import Proofs.M4.SourceScheduledResolutionNative
import Proofs.M4.SourceScheduledResolutionOpening
import Proofs.M4.SourceScheduledResolutionOrder
import Proofs.M4.SourceScheduledResolutionOwners
import Proofs.M4.SourceScheduledResolutionParts
import Proofs.M4.SourceScheduledResolutionRounds
import Proofs.M4.SourceScheduledResolutionSeek
import Proofs.M4.SourceScheduledResolutionSettle
import Proofs.M4.SourceScheduledResolutionShape
import Proofs.M4.SourceScheduledResolutionTurns
import Proofs.M4.SourceScheduledResolutionVerdict

/-! The settlement of a scheduled document on the states that the
analyzer reaches. With 64 bit addresses nothing stays open. With 32 bit
addresses two bounds on the work of the solver are premises. -/

namespace RustM4.Configured.SourceScheduledResolution

open Aeneas Aeneas.Std katlang_kernel SourceAdmission.SourceBranches

/-- The open targets of every admitted program are recorded places of their level. -/
theorem open_targets : OpenTargets :=
  fun _ input _ _ start =>
    input_opened Expansion.ParserJobs.source_parser_actions (shape_of_names open_names) input start

/-- The solver sweeps of every admitted program return. -/
theorem sweeps (narrow : NarrowRoom) : Schedule.Sweeps :=
  sweeps_of Expansion.ParserJobs.source_parser_actions open_targets narrow

/-- The settlement returns for every admitted program. -/
theorem settlement (narrow : NarrowRoom) (few : FallbackRoom) : Schedule.Settlement :=
  settlement_of open_targets narrow few

/-- With 64 bit addresses the settlement returns without a premise. -/
theorem settlement_wide (wide : Usize.max ≠ 4294967295) : Schedule.Settlement :=
  settlement (narrow_room wide) (fallback_room wide)

/-- The facts that later stages read from a settled state with a clean meter. -/
theorem settled_state (narrow : NarrowRoom) (few : FallbackRoom)
    {l : Loaded} {a : Analysis} {s : scope.Scopes} {f : «structure».Facts}
    {k : «structure».solve.Layers} {m : budget.Meter}
    (state : Schedule.Settled l a s f k m) (clean : m.failure = none) :
    SourceScheduledSettlement.Ground a.program s 302 ∧
      SourceScheduledSettlement.Held a.program f :=
  settled_state_of open_targets narrow few state clean

/-- With 64 bit addresses these facts hold without a premise. -/
theorem settled_state_wide (wide : Usize.max ≠ 4294967295)
    {l : Loaded} {a : Analysis} {s : scope.Scopes} {f : «structure».Facts}
    {k : «structure».solve.Layers} {m : budget.Meter}
    (state : Schedule.Settled l a s f k m) (clean : m.failure = none) :
    SourceScheduledSettlement.Ground a.program s 302 ∧
      SourceScheduledSettlement.Held a.program f :=
  settled_state (narrow_room wide) (fallback_room wide) state clean

/-- The resolution stage with the settlement in place. The other calls are premises. -/
theorem resolution_of (narrow : NarrowRoom) (few : FallbackRoom) (retain : Schedule.Retention)
    (detect : Schedule.Detection) (choose : Schedule.Choosing) (rewriting : Schedule.Rewriting)
    (detecting : Schedule.Detecting) (announcing : Schedule.Announcing)
    (forming : Schedule.Forming) (recovering : Schedule.Recovering) : Schedule.Resolution :=
  Schedule.resolution Expansion.ParserJobs.source_parser_actions (settlement narrow few) retain
    detect choose rewriting detecting announcing forming recovering

end RustM4.Configured.SourceScheduledResolution
