import Proofs.M4.SourceChildCredit

/-! Structural preflight needs the second position for each row and
pattern list. The parser footprint includes these positions, apart
from the fixed allowance at the first scope. -/

namespace RustM4.SourceAdmission.SourceBranches

open Aeneas.Std katlang_kernel Configured.Absent ParserRoom RustM3

theorem slot_price : SlotPrice := by
  intro t cap profile d read
  have decl := Blocks.declarations read
  have arms := arm_count read
  have names := targets read
  have cost := Meter.document_footprint read
  unfold Targets.declarations at decl
  unfold Registry.assigned Registry.published at arms
  unfold Targets.assigned Targets.written at names
  unfold Meter.footprint Meter.cells TablesUsed at cost
  unfold additions laterSlots
  omega

end RustM4.SourceAdmission.SourceBranches
