import Proofs.M4.SourceGainingStates
import Proofs.M4.SourceRenewingRoom

/-! The meter of the evidence. A charge that does not fit stops it at a limit
of the operation, and nothing can cancel it. -/

namespace RustM4.Configured.SourceGaining

open Aeneas Aeneas.Std Result katlang_kernel SourceScheduledSettlement

/-- A meter of the evidence of an operation with the meter `z`. -/
structure Clocked (z m : budget.Meter) : Prop where
  work : m.max_work = z.max_work
  storage : m.max_storage = z.max_storage
  free : m.cancel_at = none
  paid : m.storage.val ≤ z.max_storage.val
  stops : ∀ stop, m.failure = some stop → stop = .Work z.max_work ∨ stop = .Storage z.max_storage

variable {z m : budget.Meter}

theorem Clocked.apart (z : budget.Meter) : ∃ m, budget.Meter.apart z = .ok m ∧ Clocked z m ∧
    m.storage.val = 0 :=
  ⟨_,rfl,⟨rfl,rfl,rfl,by simp,by simp⟩,rfl⟩

private theorem halted (h : Clocked z m) {stop : budget.Stop}
    (one : stop = .Work z.max_work ∨ stop = .Storage z.max_storage) :
    ∃ t, budget.Meter.stop m stop = .ok t ∧ Clocked z t ∧ t.storage = m.storage ∧
      core.option.Option.is_none t.failure = false := by
  unfold budget.Meter.stop
  cases old : m.failure with
  | none =>
    exact ⟨{m with failure := some stop},by simp,⟨h.work,h.storage,h.free,h.paid,
      fun r eq => by cases eq; exact one⟩,rfl,rfl⟩
  | some r => exact ⟨m,by simp,h,rfl,by simp [old]⟩

/-- A sum under a limit is exact. -/
private theorem adds {a b c : Usize} (h : ¬b > core.num.Usize.saturating_sub c a) (low : a.val ≤ c.val) :
    (core.num.Usize.saturating_add a b).val = a.val + b.val ∧ a.val + b.val ≤ c.val := by
  have fits : b.val ≤ c.val - a.val := by simpa [UScalar.lt_equiv,RustM3.sub_val] using h
  have top := Nat.le_sub_one_of_lt c.hBounds
  refine ⟨RustM3.add_val _ _ ?_,by omega⟩
  simp only [Usize.max,Usize.numBits]
  omega

/-- One step of a search leaves the paid storage as it is. -/
theorem Clocked.spend (h : Clocked z m) :
    budget.Meter.spend m 1#usize ⦃ r => Clocked z r.2 ∧ r.2.storage = m.storage ⦄ := by
  simp only [budget.Meter.spend,lift,bind_ok]
  split
  · obtain ⟨t,run,ok,same,_⟩ := halted h (stop := .Work m.max_work) (.inl (by rw [h.work]))
    rw [run,bind_ok]
    exact returns rfl ⟨ok,same⟩
  · rw [h.free,bind_ok]
    exact returns (x := (core.option.Option.is_none m.failure,
      {m with work := core.num.Usize.saturating_add m.work 1#usize, cancel_at := none})) rfl
      ⟨⟨h.work,h.storage,rfl,h.paid,h.stops⟩,rfl⟩

/-- A paid amount is part of the storage, and the storage never falls. -/
theorem Clocked.allocate (h : Clocked z m) (n : Usize) :
    budget.Meter.allocate m n ⦃ r => Clocked z r.2 ∧ m.storage.val ≤ r.2.storage.val ∧
      (r.1 = true → r.2.storage.val = m.storage.val + n.val) ⦄ := by
  simp only [budget.Meter.allocate,lift,bind_ok]
  split
  · obtain ⟨t,run,ok,same,no⟩ := halted h (stop := .Storage m.max_storage) (.inr (by rw [h.storage]))
    rw [run,bind_ok]
    exact returns rfl ⟨ok,by rw [same],fun yes => absurd (no.symm.trans yes) Bool.false_ne_true⟩
  · rename_i fits
    rw [h.storage] at fits
    obtain ⟨sum,low⟩ := adds fits h.paid
    rw [bind_ok]
    refine returns (x := (core.option.Option.is_none m.failure,
      {m with storage := core.num.Usize.saturating_add m.storage n})) rfl
      ⟨⟨h.work,h.storage,h.free,?_,h.stops⟩,?_,fun _ => sum⟩
    · exact sum.trans_le low
    · exact (Nat.le_add_right _ _).trans_eq sum.symm

end RustM4.Configured.SourceGaining
