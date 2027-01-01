import Proofs.M4.SourceSheetSignatureCostAnalysis
import Proofs.M4.SourceSheetSignatureCostOrder
import Proofs.M4.SourceSheetSignatureCostDeclare
import Proofs.M4.SourceSheetSignatureCostRoles
import Proofs.M4.SourceSheetSignatureCostReferences
import Proofs.M4.SourceSheetSignatureCostDomain
import Proofs.M4.SourceSheetSignatureCostRound
import Proofs.M4.SourceSheetSignatureCostLocal
import Proofs.M4.SourceSheetSignatureCostUnit
import Proofs.M4.SourceSheetSignatureCostSelect
import Proofs.M4.SourceSheetSignatureCostReplay
import Proofs.M4.SourceSheetSignatureCostTrace
import Proofs.M4.SourceSheetSignatureCostFlag
import Proofs.M4.SourceSheetSignatureCostVotes
import Proofs.M4.SourceSheetSignatureCostInputs
import Proofs.M4.SourceSheetSignatureCostTables
import Proofs.M4.SourceSheetSignatureCostCopies
import Proofs.M4.SourceSheetSignatureCostDetector
import Proofs.M4.SourceSheetSignatureCostVisits
import Proofs.M4.SourceSheetSignatureCostDetect
import Proofs.M4.SourceSheetSignatureCostRows

/-! The signature quarter of the historical worksheet reserve.

With N nodes at the opening, analysis and selection use at most N + 2
work and N + 8 + N storage. The replay has no lifted target or marked
declaration. Its only possible charge is the unit of storage for sealing.
These bounds count attempts, so the trace need not finish with a clean
meter. The claim is conditional on the extracted Aeneas runs in `Picked`
and uses neither of the neighboring estimates. -/

namespace RustM4.Sheet.SourceSheetSignatureCost

open Aeneas.Std katlang_kernel RustM2 SourceSheetPrograms SourceSheetResolution

open SourceSheetAnswers (source_sheet_summaries source_sheet_projection)

/-- Work and storage on the signature trace, including failed attempts. -/
theorem signature_charges {o : Opening} (q : Picked o) (ready : Share o q.a 2) :
    Bill q.a q.b (size o + 2) (size o + 8 + size o + 1) := by
  obtain ⟨_,copies,body⟩ := detect q.toDetected ready
  obtain ⟨_,decl,width⟩ := heads o copies.graph
  have answers := (q.toSettled.answered source_sheet_summaries source_sheet_projection ready).2
  have written := rows copies answers body
  exact trace q ready decl width written (inputs q.toSettled ready).1

/-- The signature field of `SourceSheetResolution.Prices` on either word size. -/
theorem source_sheet_signature_cost {o : Opening} (q : Picked o) (ready : Share o q.a 2) :
    Quarter o q.a q.b :=
  quarter (signature_charges q ready)

end RustM4.Sheet.SourceSheetSignatureCost
