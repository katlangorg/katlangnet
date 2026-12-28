import Proofs.M4.Weights

/-! Charges have a value-independent interpretation. Exhaustion is a
terminal host result. It cannot turn a missing fact into a classification. -/

namespace RustM4.Resources

open Aeneas.Std katlang_kernel

variable {m : budget.Meter} {amount : Usize}

theorem fits (clean : m.failure = none)
    (room : m.storage.val + amount.val ≤ m.max_storage.val) :
    ∃ t, budget.Meter.allocate m amount = .ok (true,t) ∧ t.failure = none ∧
      t.storage.val = m.storage.val + amount.val ∧ t.max_storage = m.max_storage ∧
      t = {m with storage := t.storage} := by
  have limit : m.max_storage.val ≤ Usize.max := by
    simp only [Usize.max,Usize.numBits]
    exact Nat.le_sub_one_of_lt m.max_storage.hBounds
  refine ⟨{m with storage := core.num.Usize.saturating_add m.storage amount},?_,clean,
    RustM3.add_val _ _ (by omega),rfl,rfl⟩
  have test : ¬ amount.val > m.max_storage.val - m.storage.val := by omega
  simp [budget.Meter.allocate,lift,RustM3.sub_val,test,core.option.Option.is_none,clean]

theorem over (clean : m.failure = none)
    (room : m.storage.val ≤ m.max_storage.val)
    (exceeds : m.max_storage.val < m.storage.val + amount.val) :
    budget.Meter.allocate m amount =
      .ok (false,{m with failure := some (.Storage m.max_storage)}) := by
  have test : m.max_storage.val - m.storage.val < amount.val := by omega
  simp [budget.Meter.allocate,lift,RustM3.sub_val,test,budget.Meter.stop,clean,
    core.option.Option.is_none]

theorem unchanged (m : budget.Meter) (amount : Usize) (failed : m.failure ≠ none) :
    ∃ t, budget.Meter.allocate m amount = .ok (false,t) ∧ t.failure = m.failure := by
  cases eq : m.failure with
  | none => exact (failed eq).elim
  | some stop =>
    simp [budget.Meter.allocate,lift,budget.Meter.stop,core.option.Option.is_none,eq]
    split <;> simp [eq]

theorem move (clean : m.failure = none)
    (room : m.work.val + amount.val ≤ m.max_work.val) :
    ∃ t, budget.Meter.spend m amount =
        .ok (t.failure.isNone,t) ∧ t.work.val = m.work.val + amount.val ∧
      t.failure = (if (m.cancel_at.any fun cap => cap.val ≤ m.work.val + amount.val)
        then some .Cancelled else none) := by
  have limit : m.max_work.val ≤ Usize.max := by
    simp only [Usize.max,Usize.numBits]
    exact Nat.le_sub_one_of_lt m.max_work.hBounds
  have cost := RustM3.add_val m.work amount (room.trans limit)
  have enough : ¬ m.max_work.val - m.work.val < amount.val := by omega
  cases h : m.cancel_at with
  | none =>
    exact ⟨{m with work := core.num.Usize.saturating_add m.work amount},
      by simp [budget.Meter.spend,lift,RustM3.sub_val,enough,core.option.Option.is_none,clean,h],
      cost,by simp [clean]⟩
  | some cap =>
    by_cases stop : cap.val ≤ m.work.val + amount.val
    · exact ⟨{m with work := core.num.Usize.saturating_add m.work amount, failure := some .Cancelled},
        by simp [budget.Meter.spend,lift,RustM3.sub_val,enough,core.option.Option.is_none,clean,h,
          cost,stop,budget.Meter.stop],
        cost,by simp [stop]⟩
    exact ⟨{m with work := core.num.Usize.saturating_add m.work amount},
      by simp [budget.Meter.spend,lift,RustM3.sub_val,enough,core.option.Option.is_none,clean,h,
        cost,stop],
      cost,by simp [stop,clean]⟩

end RustM4.Resources
