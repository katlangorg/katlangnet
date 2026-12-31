import Proofs.M4.SourceJoinCapacity
import Proofs.M4.SourceRegionStart
import Proofs.M4.SourceOrderLength

/-! Host copies are not limited by the number of requested edits.
Once admitted, their own validation meter bounds the whole arena,
including appended blocks that a later edit may have superseded. -/

namespace RustM4.Clauses

open Aeneas.Std katlang_kernel HostRules

variable {a : Analysis} {host : admission.joining.Submitted}

theorem admitted_validation {g h : graph.Graph} {root}
    (check : admission.check_root g root = .ok (.Admitted,h)) :
    ∃ i s, admission.order.declarations h (.Expr i) = .ok s ∧
      admission.validation.check h s (.Expr i) = .ok .Admitted := by
  rw [admission.check_root] at check
  obtain ⟨⟨i,u⟩,_,check⟩ := returned check
  obtain ⟨_,_,check⟩ := returned check
  rw [admission.check_program] at check
  obtain ⟨_,_,check⟩ := returned check
  obtain ⟨result,_,check⟩ := returned check
  cases result with
  | Err => cases (Prod.mk.inj (Result.ok_injective check)).1
  | Ok =>
    obtain ⟨_,_,check⟩ := returned check
    obtain ⟨incoming,_,check⟩ := returned check
    cases incoming with
    | true => cases (Prod.mk.inj (Result.ok_injective check)).1
    | false =>
      obtain ⟨_,_,check⟩ := returned check
      obtain ⟨_,identified,check⟩ := returned check
      obtain ⟨rfl,rfl⟩ := Prod.mk.inj (Result.ok_injective check)
      cases Admit.traced identified with
      | validation _ scan _ _ valid => exact ⟨i,_,scan,valid⟩

theorem InitialCopy.validation (submitted : InitialCopy a host) :
    ∃ i s, admission.order.declarations host.program (.Expr i) = .ok s ∧
      admission.validation.check host.program s (.Expr i) = .ok .Admitted := by
  obtain ⟨_,_,_,_,_,_,check,_⟩ := submitted
  exact admitted_validation check

theorem InitialCopy.size (submitted : InitialCopy a host) :
    nodeUnits host.program ≤ 33554432 ∧ linkUnits host.program ≤ 134217728 := by
  obtain ⟨_,_,_,check⟩ := submitted.validation
  exact SourceAdmission.SourceMeter.admitted_size check

theorem InitialCopy.room (submitted : InitialCopy a host) :
    host.compared.first.entries.val.length + host.program.bodies.val.length ≤ Usize.max := by
  have bound := submitted.size.1
  unfold nodeUnits at bound
  obtain ⟨_,_,_,_,_,_,_,new,scan,add⟩ := submitted
  have first := (comparison_length new add).trans (order_length scan)
  have floor : 67108864 ≤ Usize.max := by
    rcases Usize.bounds_eq with h|h <;> rw [h] <;> simp [U32.max,U64.max,U32.numBits,U64.numBits]
  omega

end RustM4.Clauses
