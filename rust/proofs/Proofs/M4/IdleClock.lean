import Proofs.M4.SourceStops

/-! No scheduled entries. The generated structure solver still
polls cancellation on a zero work charge. Prove that poll safe
from the actual state returned by the source meter. -/

namespace RustM4.Configured.Idle

open Aeneas.Std katlang_kernel RustM2

variable {g : graph.Graph} {s : scope.Scopes} {f v : «structure».Facts}
  {l : «structure».solve.Layers} {m : budget.Meter}

structure Clear (m : budget.Meter) : Prop where
  active : m.failure = none
  work : m.work = 0#usize
  later : m.cancel_at ≠ some 0#usize

theorem clear {p : budget.Policy} (start : budget.Meter.new g p = .ok m)
    (active : m.failure = none) : Clear m := by
  have later : p.cancel_at ≠ some 0#usize := by
    intro cancelled
    have result := initial_stop start
    simp [active,cancelled] at result
  rw [budget.Meter.new] at start
  obtain ⟨_,_,start⟩ := returned start
  rw [budget.Meter.sized] at start
  obtain ⟨_,_,start⟩ := returned start
  simp only [lift,bind_ok] at start
  obtain ⟨⟨o,_⟩,test,start⟩ := returned start
  simp only [Aeneas.Std.uncurry] at start
  obtain ⟨_,_,start⟩ := returned start
  obtain ⟨_,_,start⟩ := returned start
  obtain ⟨_,_,start⟩ := returned start
  obtain ⟨_,_,start⟩ := returned start
  obtain ⟨_,_,start⟩ := returned start
  obtain ⟨_,_,start⟩ := returned start
  cases Result.ok_injective start
  refine ⟨active,rfl,?_⟩
  change o ≠ some 0#usize
  cases h : p.cancel_at with
  | none =>
    rw [h] at test
    obtain ⟨_,_,test⟩ := returned test
    obtain ⟨_,_,test⟩ := returned test
    cases Result.ok_injective test
    simp
  | some i =>
    rw [h] at test
    obtain ⟨_,_,test⟩ := returned test
    cases Result.ok_injective test
    rwa [h] at later

/-- The extra source-only checks keep work and cancellation settings. -/
theorem source_clear {p : budget.Policy} (start : RootClock g p false m)
    (active : m.failure = none) : Clear m := by
  refine ⟨active,start.result.2.1,?_⟩
  rw [start.result.2.2.1]
  exact (start.clear.mp active).1

theorem plus_zero (i : Usize) : core.num.Usize.saturating_add i 0#usize = i := by
  apply UScalar.eq_of_val_eq
  rw [RustM3.add_val _ _ (by
    simp [Usize.max,Usize.numBits]
    exact Nat.le_sub_one_of_lt i.hBounds)]
  simp

theorem Clear.record (ok : Clear m) : budget.Meter.record m 0#usize = .ok (true,m) := by
  simp [budget.Meter.record,lift,plus_zero,ok.active,core.option.Option.is_none]
  rw [←ok.active]

theorem Clear.allocate (ok : Clear m) : budget.Meter.allocate m 0#usize = .ok (true,m) := by
  simp [budget.Meter.allocate,lift,plus_zero,ok.active,core.option.Option.is_none]
  rw [←ok.active]

theorem Clear.poll (ok : Clear m) : budget.Meter.spend m 0#usize = .ok (true,m) := by
  cases h : m.cancel_at with
  | none =>
    simp [budget.Meter.spend,lift,plus_zero,ok.active,h,core.option.Option.is_none]
    rw [←ok.active,←h]
  | some n =>
    have pos : ¬ n.val ≤ m.work.val := by
      rw [ok.work]
      intro le
      have zero : n = 0#usize := UScalar.eq_of_val_eq (Nat.eq_zero_of_le_zero le)
      exact ok.later (h.trans (congrArg some zero))
    simp [budget.Meter.spend,lift,plus_zero,ok.active,h,core.option.Option.is_none,pos]
    rw [←ok.active,←h]

end RustM4.Configured.Idle
