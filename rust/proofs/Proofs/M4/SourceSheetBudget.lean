import Proofs.M4.SourceSheetWidths
import Proofs.M4.SourceSheetSpace
import Proofs.M4.SourceSheetPrograms

/-! Discharge the size premise of the worksheet proof. Both bounds
use the same returned document, including all its scratch vectors.
Keep the separate cell and member estimates for the source checks. -/

namespace RustM4.Sheet.SourceSheetBudget

open Aeneas.Std katlang_kernel RustM2 SourceSheetPrograms

theorem source_sheet_acquired {t p g l x row c} (entered : Entered t p g l x row c) :
    HostRules.nodeUnits l.program ≤ 33554432 ∧ HostRules.linkUnits l.program ≤ 134217728 ∧
    Host.Storage.cells l.program ≤ 268435456 ∧ l.program.members.val.length ≤ 268435456 := by
  obtain ⟨d,read,got,_⟩ := entered.acquired
  have width := SourceSheetWidths.source_sheet_widths entered.input entered.clean read
  exact SourceSheetSpace.source_sheet_space entered.input entered.clean read width got

theorem source_sheet_budget : Size := by
  intro t p g l x row c entered
  obtain ⟨nodes,links,cells,members⟩ := source_sheet_acquired entered
  refine Configured.Absent.clear_iff.mpr ⟨by simp [ordinary],?_,?_⟩
  · have limit : Configured.bytes ordinary = 1073741824 := by
      simp [Configured.bytes,ordinary]
    unfold Configured.Excess
    rw [limit]
    omega
  · simpa [Configured.SourceGraphRoom.Fits,Configured.SourceGraphRoom.quarter,ordinary] using
      And.intro cells members

/-- Only resolution and exposure remain after the opening on a
clean worksheet. Totality supplies a return for every input. -/
theorem source_sheet_programs (solve : Resolving) (check : Exposing)
    (total : Configured.Total) : Programs :=
  source_sheet_programs_of source_sheet_budget solve check total

end RustM4.Sheet.SourceSheetBudget
