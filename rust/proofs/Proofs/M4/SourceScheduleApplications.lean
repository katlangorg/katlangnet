import Proofs.M4.SourceScheduleFinal
import Proofs.M4.EntryProof
import Proofs.M4.SourceLoadedLookup
import Proofs.M4.SourceSchedulePending
import Proofs.M4.SourceScheduleSegment
import Proofs.M4.ProductionEntry
import Proofs.M4.SourceScheduledChecksCalls

/-! The same pre-publication graph bounds suffice for returning an
analysis, justifying the resulting verdict, and reading the root at
the public entry. Execution still needs its separate projection proof
and witnesses on both sides of the length cutoff. -/

namespace RustM4.Configured.Schedule

open Aeneas.Std katlang_kernel SourceAdmission.SourceBranches

theorem outcomes (actions : Expansion.ParserJobs.Actions) (solve : Resolution)
    (check : Validation) (expose : Classification) (rewritten : Rewritten) (read : Addresses) :
    ScheduledRoots ∧ Total ∧ Completion.SourceVerdict := by
  have data := arenas actions rewritten
  obtain ⟨clean,blocked,live⟩ := actions.documents
  have work := roots actions solve check expose (admission_space actions data)
    (validators actions data (waiting actions)) read
  have returns := (total_from_load (Expansion.start clean blocked live)).mpr work
  exact ⟨work,returns,verdict returns actions data⟩

theorem production (actions : Expansion.ParserJobs.Actions) (rewritten : Rewritten)
    (work : ScheduledRoots) (fragment : Completion.FragmentAgreement)
    (written : ∀ t a id, analyze t lexer.MAX_NOTICES .Native = .ok a →
      a.admission = some .Admitted → a.root = some id →
      exposure.rows.Exposure.gate a.exposure a.program id = .ok .Ready →
      t.val.length ≤ 4096 → DeliveryProof.Places a) :
    Completion.ProductionCoverage ↔ IdentityInput.Above := by
  have data := arenas actions rewritten
  obtain ⟨clean,blocked,live⟩ := actions.documents
  have scheduledAt := ((starts (Expansion.start clean blocked live)).mpr work).1
  refine DeliveryProof.production scheduledAt fragment ?_ written
  intro t a run admitted
  let ops := Array.to_slice (Aeneas.Std.Array.empty prelude.Operation)
  have empty : ops.val = [] := rfl
  have fit : CallerTables.Fits ops none := by simp [CallerTables.Fits,CallerTables.resources,empty]
  rw [standard t lexer.MAX_NOTICES .Native empty] at run
  exact (published_bounds actions data fit run admitted).1

end RustM4.Configured.Schedule

namespace RustM4.Configured.SourceScheduledChecks

theorem rewritten (facts : Standings) : Schedule.Rewritten :=
  fun l input _ a old start b run trace _ => (facts l input a old start b run trace.clear).arena

end RustM4.Configured.SourceScheduledChecks
