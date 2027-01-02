import Proofs.M4.SourceScheduledResolutionSettle
import Proofs.M4.SourceSettlingSole
import Proofs.M4.SourceSharedFallbacksDeclarations
import Proofs.M4.SourceSharedFallbacksEdits
import Proofs.M4.SourceSharedFallbacksExpressions
import Proofs.M4.SourceSharedFallbacksLevels
import Proofs.M4.SourceSharedFallbacksLoaded
import Proofs.M4.SourceSharedFallbacksParser
import Proofs.M4.SourceSharedFallbacksRules
import Proofs.M4.SourceSharedFallbacksTable
import Proofs.M4.SourceSharedFallbacksTargets

/-! On a narrow target the dots of one ordered level that lead to the same
fallback name fit the bound. In fact there is at most one. The corrected open
targets and the copies of a dot all have the receiver of the parsed dot, and
each expression that is in use has one holder. -/

namespace RustM4.Configured.SourceSharedFallbacks

open Aeneas.Std katlang_kernel

/-- At most six dots of an ordered level lead to the same name. The bound is
the one that a narrow target needs, but it holds on every target. -/
theorem source_fallback_room : SourceScheduledResolution.FallbackRoom := by
  intro _ l input a old start
  have actions := SourceAdmission.SourceBranches.Expansion.ParserJobs.source_parser_actions
  obtain ⟨_,_,call,first,_⟩ := Schedule.initial_lookup actions input
  cases Result.ok_injective (call.symm.trans start)
  rw [(SourceScheduledSettlement.opened start).1]
  obtain ⟨_,_,_,_,_,part,here⟩ := SourceSettling.input_sole actions input
  obtain ⟨_,fine⟩ := input_fine actions input
  exact shared part fine here first.owners

end RustM4.Configured.SourceSharedFallbacks
