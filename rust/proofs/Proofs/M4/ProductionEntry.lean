import Proofs.M4.FragmentEntrance
import Proofs.M4.IdentityBoundary

/-! Composition at the public entry. Only admitted, ready roots
within the projection limit can ask for a source place. Retain the
actual admission and root gate above the limit. -/

namespace RustM4.DeliveryProof

open Aeneas.Std katlang_kernel

theorem production (scheduled : Configured.Scheduled) (fragment : Completion.FragmentAgreement)
    (bounds : ∀ t a, analyze t lexer.MAX_NOTICES .Native = .ok a →
      a.admission = some .Admitted → SourceAdmission.Remaining a.program)
    (written : ∀ t a id, analyze t lexer.MAX_NOTICES .Native = .ok a →
      a.admission = some .Admitted → a.root = some id →
      exposure.rows.Exposure.gate a.exposure a.program id = .ok .Ready →
      t.val.length ≤ 4096 → Places a) :
    Completion.ProductionCoverage ↔ IdentityInput.Above := by
  constructor
  · exact fun all => (IdentityInput.boundary fragment).mp all.2
  intro long
  refine coverage.mpr ⟨?_,(IdentityInput.boundary fragment).mpr long⟩
  intro t
  obtain ⟨a,analysis⟩ := native_analysis scheduled t lexer.MAX_NOTICES .Native
  refine ⟨a,analysis,?_⟩
  intro accepted id root
  obtain ⟨i,b,actual,stored,_⟩ := Access.native_head analysis accepted
  cases Option.some.inj (actual.symm.trans root)
  have room := bounds t a analysis accepted
  have atPs := (room.bodies _ (List.mem_of_getElem? stored)).2.2.1
  obtain ⟨gate,get,_⟩ := Rows.gate a.exposure stored (List.getElem?_eq_getElem atPs)
  cases gate with
  | Whole | Before => exact ⟨.Err .Binding,by simp [project_execution,get]⟩
  | Ready =>
    apply ready analysis accepted get
    intro short
    have places := written t a _ analysis accepted root get short
    have reads := returned_reads analysis accepted room places
    obtain ⟨read,active⟩ := Route.process analysis
    have clean := (active.mp (by rw [accepted];rfl)).1.1
    exact reads.elaborate (List.getElem?_eq_some_iff.mp stored).choose read clean short

end RustM4.DeliveryProof
