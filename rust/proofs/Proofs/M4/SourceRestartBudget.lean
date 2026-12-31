import Proofs.M4.SourceSlotSteps
import Proofs.M4.SourceRestartSource

/-! The submitted resources are registered once before loading and
again on selection. Reserve a second copy of the spelling budget.
Both registrations and the operation catalogue together cost at
most a quarter of the caller address bound. -/

namespace RustM4.SourceAdmission.SourceBranches

open Aeneas.Std katlang_kernel SourceImage SourceImage.Imported SourceImage.Discovery
open modules.acquire

private theorem reserve_names {t cap profile d table ops}
    (fit : CallerTables.Fits ops (some table))
    (legal : ¬Loading.Over t (some table)) (read : parser.parse t cap profile = .ok d)
    (clean : d.diagnostics.errors.val = 0) :
    Lowering.allocationCount d + ((358 + Allocation.cost ops.val : Nat) +
      (2 * Resources.count table.resources.val + allowance 380 table t + 1 : Nat) : Nat) + 1 ≤ Usize.max ∧
    d.tree.links.val.length + (allowance 380 table t + 1 +
      Resources.count table.resources.val) ≤ Usize.max := by
  have bound := (credit read clean legal allocation_rate (Imported.narrow table)).1
  have total : d.tree.links.val.length + allowance 380 table t ≤
      (380 * 8388608 + 296 * (256 + 1) : Nat) := by
    have valid : t.val.length ≤ 2097152 := by
      by_contra long
      obtain ⟨_,again,_,_,_,_,_,_,error⟩ := RustM3.source_limit t cap profile (by omega)
      cases Result.ok_injective (read.symm.trans again)
      omega
    have within : t.val.length ≤ ceiling table := by
      apply le_min _ (by omega)
      exact Nat.le_of_not_gt fun over => legal ⟨table,rfl,valid,over⟩
    have := (allocation_rate _ _ _ _ read clean).2
    have hi : ceiling table ≤ 8388608 := Nat.min_le_right _ _
    have small : Imported.requests table ≤ 256 := Nat.min_le_right _ _
    unfold allowance
    omega
  have := RustM3.Driver.platform
  simp only [CallerTables.Fits,CallerTables.resources] at fit
  simp only [Allocation.cost,Resources.count,SourceImage.Resource]
  omega

theorem Departure.second_index {o l g n tasks} (first : Departure 380 o l g n tasks) :
    Capacity g (spare 380 l + Resources.count o.table.resources.val) := by
  cases first with
  | @start t cap empty lowered root a reports prior names xs fit legal read clean stage _
      _ _ _ _ built _ _ w _ =>
    obtain ⟨total,links⟩ := reserve_names fit legal read clean
    obtain ⟨_,budget⟩ := root_budget read stage.first
    obtain ⟨_,_,_,again,ready⟩ := initial_more
      (left := 2 * Resources.count o.table.resources.val + allowance 380 o.table t)
      (ops := o.ops) stage.first budget total
    have step := Result.ok_injective (again.appended.symm.trans stage.appended)
    rw [(Prod.mk.inj step).2] at again ready
    have output := Result.ok_injective (again.install.symm.trans stage.install)
    have namesRoom := ready.room.space.words
    have pay := Imported.balance (t := t) built rfl 380
    change Capacity {o.graph with names} (spare 380 prior + Resources.count o.table.resources.val)
    rw [pay]
    refine ⟨?_,?_⟩
    · have words := built.words
      have fixed := (Prod.mk.inj output).2
      rw [fixed] at ready namesRoom
      exact (ready.room.table built.targets.names built.names (by omega) (by omega) 0#usize).after
    change o.graph.links.val.length + _ ≤ Usize.max
    rwa [root_links stage read]

end RustM4.SourceAdmission.SourceBranches
