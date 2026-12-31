import Proofs.M4.SourceAppendClaims
import Proofs.M4.SourceRowCarry

/-! Shift the document's reference charges to their installed
addresses before combining them with the earlier graph. -/

namespace RustM4.SourceAdmission.SourceBranches.LoadedRows

open Aeneas.Std katlang_kernel Lowering Configured.Absent

theorem Paid.append {unit g h t d cap profile} (prior : Paid g)
    (read : parser.parse t cap profile = .ok d)
    (index : Words.Indexed g.names) (fit : Lowering.Budget unit g t d)
    (sound : Wiring.Sound g) (stay : SourceImage.Preserved g h)
    (call : lower.append unit t d g = .ok (baseOf unit g,h)) :
    Paid h := by
  obtain ⟨v,existing,_,_,_,_,len,_,same,bs,unused,keep,sizes,run⟩ :=
    initial_keep index fit.tables fit.slots
  rw [run] at call
  obtain ⟨_,pass,done⟩ := returned call
  obtain ⟨_,rfl⟩ := Prod.mk.inj (Result.ok_injective done)
  exact carry read prior sound stay.2.2.1 existing len same bs unused keep sizes
    (source_append_claims read fit.slots.addresses pass)

end RustM4.SourceAdmission.SourceBranches.LoadedRows
