import Proofs.M4.Synchronous
import Proofs.M4.Meter

namespace RustM4.Rounds

open Aeneas.Std katlang_kernel

structure SameWork (a b : budget.Meter) : Prop where
  count : b.work = a.work
  cap : b.max_work = a.max_work

theorem SameWork.trans {a b d} (ab : SameWork a b) (bd : SameWork b d) :
    SameWork a d := ⟨bd.count.trans ab.count,bd.cap.trans ab.cap⟩

theorem read_cost {a b cost} (run : budget.Meter.read a cost = .ok (true,b)) :
    SameWork a b := by
  cases h : a.failure <;>
    simp [budget.Meter.read,core.option.Option.is_none,budget.Meter.stop,lift,h] at run <;>
    split at run <;> simp [h] at run
  subst b
  exact ⟨rfl,rfl⟩

theorem allocation_cost {a b cost} (run : budget.Meter.allocate a cost = .ok (true,b)) :
    SameWork a b := by
  cases h : a.failure <;>
    simp [budget.Meter.allocate,core.option.Option.is_none,budget.Meter.stop,lift,h] at run <;>
    split at run <;> simp [h] at run
  subst b
  exact ⟨rfl,rfl⟩

theorem positive (x : Usize) :
    0 < (core.num.Usize.saturating_add x 1#usize).val := by
  simp only [core.num.Usize.saturating_add,UScalar.saturating_add,UScalar.val,UScalar.max,
    BitVec.toNat_ofNat]
  have room := RustM3.spaceForSource
  simp only [Usize.max,Usize.numBits] at room
  rw [Nat.mod_eq_of_lt (by omega)]
  have one : (1#usize).val = 1 := rfl
  unfold UScalar.val at one
  omega

structure Progress (a b : budget.Meter) : Prop where
  increases : a.work.val < b.work.val
  bounded : b.work.val ≤ a.max_work.val
  fixed : b.max_work = a.max_work

theorem paid {a b cost} (run : budget.Meter.spend a cost = .ok (true,b)) (pos : 0 < cost.val) :
    Progress a b := by
  have room : a.work.val + cost.val ≤ a.max_work.val := by
    by_contra insufficient
    have no : a.max_work.val - a.work.val < cost.val := by omega
    cases h : a.failure <;>
      simp [budget.Meter.spend,lift,RustM3.sub_val,no,budget.Meter.stop,
        core.option.Option.is_none,h] at run
  have limit : a.max_work.val ≤ Usize.max := by
    simp only [Usize.max,Usize.numBits]
    exact Nat.le_sub_one_of_lt a.max_work.hBounds
  have fits := RustM3.add_val a.work cost (room.trans limit)
  have no : ¬ a.max_work.val - a.work.val < cost.val := by omega
  have same : b.work = core.num.Usize.saturating_add a.work cost ∧ b.max_work = a.max_work := by
    cases h : a.failure <;> cases v : a.cancel_at <;>
      simp [budget.Meter.spend,lift,RustM3.sub_val,no,v,h,budget.Meter.stop,
        core.option.Option.is_none] at run
    all_goals try split at run
    all_goals try simp at run
    all_goals subst b; exact ⟨rfl,rfl⟩
  exact ⟨by rw [same.1,fits];omega,by rw [same.1,fits];omega,same.2⟩

end RustM4.Rounds
