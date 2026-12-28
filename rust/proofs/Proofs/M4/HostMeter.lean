import Relations.M4.HostCost
import Proofs.M4.Iteration
import Proofs.Unicode

/-! Host validation accounts for retained entries separately from edge
visits. An earlier resource stop always wins, including during an alias
chase that finishes the current step before returning to the outer loop. -/

namespace RustM4.HostRules

open Aeneas.Std katlang_kernel

theorem Account.standard {g : graph.Graph} {m : Meter} (h : Account g m) :
    m.cancel_at = none := by
  induction h with
  | start start => exact start.scope
  | spend _ _ _ _ ih | store _ _ _ _ ih | workStop _ _ _ _ ih | storageStop _ _ _ _ ih => exact ih

structure Advances (m t : Meter) : Prop where
  size : m.storage.val ≤ t.storage.val
  sticky : m.failure ≠ none → t.failure = m.failure
  charge : ∀ {g}, Account g m → Account g t

variable {m t u : Meter}

theorem Advances.refl (m : Meter) : Advances m m := ⟨le_rfl,fun _ => rfl,fun h => h⟩

theorem Advances.clean (a : Advances m t) (h : t.failure = none) : m.failure = none := by
  by_contra bad
  exact bad ((a.sticky bad).symm.trans h)

theorem Advances.failed (a : Advances m t) (h : m.failure ≠ none) : t.failure ≠ none :=
  fun ok => h (a.clean ok)

theorem Advances.trans (a : Advances m t) (b : Advances t u) : Advances m u :=
  ⟨a.size.trans b.size,fun h => (b.sticky (a.failed h)).trans (a.sticky h),
    fun h => b.charge (a.charge h)⟩

theorem charged (m : Meter) (amount : Usize) :
    ∃ b t, budget.Meter.spend m amount = .ok (b,t) ∧ Advances m t ∧
      t.storage = m.storage ∧ (b = true ↔ t.failure = none) := by
  have finish (t : Meter) (same : t.storage = m.storage)
      (sticky : m.failure ≠ none → t.failure = m.failure)
      (pay : ∀ {g}, Account g m → Account g t) :
      ∃ b u, Result.ok (core.option.Option.is_none t.failure,t) = .ok (b,u) ∧
        Advances m u ∧ u.storage = m.storage ∧ (b = true ↔ u.failure = none) :=
    ⟨_,_,rfl,⟨by rw [same],sticky,pay⟩,same,by cases t.failure <;> simp [core.option.Option.is_none]⟩
  simp only [budget.Meter.spend,lift,bind_ok]
  split
  next above =>
    have over : m.max_work.val - m.work.val < amount.val := by
      simpa [UScalar.lt_equiv,RustM3.sub_val] using above
    cases h : m.failure with
    | none =>
      have run : budget.Meter.stop m (.Work m.max_work) =
          .ok {m with failure := some (.Work m.max_work)} := by simp [budget.Meter.stop,h]
      rw [run,bind_ok]
      exact finish _ rfl (by simp [h]) (fun a => .workStop amount a h over)
    | some reason =>
      have run : budget.Meter.stop m (.Work m.max_work) = .ok m := by simp [budget.Meter.stop,h]
      rw [run,bind_ok]
      exact finish m rfl (fun _ => rfl) (fun a => a)
  next within =>
    let curr := {m with work := core.num.Usize.saturating_add m.work amount}
    have fits : amount.val ≤ m.max_work.val - m.work.val := by
      simpa [UScalar.lt_equiv,RustM3.sub_val] using within
    have low : m.work.val + amount.val ≤ Usize.max := by
      have := Nat.le_sub_one_of_lt m.max_work.hBounds
      have := Nat.le_sub_one_of_lt m.work.hBounds
      simp only [Usize.max,Usize.numBits]
      omega
    split
    · rw [bind_ok]
      exact finish curr rfl (fun _ => rfl) (fun a =>
        .spend amount a fits (RustM3.add_val _ _ low))
    next limit h =>
      have impossible {g : graph.Graph} (a : Account g m) : False := by
        have := a.standard
        rw [h] at this
        cases this
      have cancelled : ∃ t, budget.Meter.stop curr .Cancelled = .ok t ∧
          t.storage = m.storage ∧ (m.failure ≠ none → t.failure = m.failure) := by
        cases old : m.failure with
        | none =>
          exact ⟨{curr with failure := some .Cancelled},by simp [budget.Meter.stop,curr,old],
            rfl,by simp⟩
        | some reason =>
          exact ⟨curr,by simp [budget.Meter.stop,curr,old],rfl,fun _ => old⟩
      split
      · obtain ⟨t,run,same,keep⟩ := cancelled
        rw [run,bind_ok]
        exact finish t same keep (fun a => (impossible a).elim)
      rw [bind_ok]
      exact finish curr rfl (fun _ => rfl) (fun a => (impossible a).elim)

theorem allocated (m : Meter) (amount : Usize) :
    ∃ b t, budget.Meter.allocate m amount = .ok (b,t) ∧ Advances m t ∧
      (b = true ↔ t.failure = none) ∧ (b = true → t.storage.val = m.storage.val + amount.val) := by
  let k := core.num.Usize.saturating_add m.storage amount
  have limit : m.max_storage.val ≤ Usize.max := by
    simp only [Usize.max,Usize.numBits]
    exact Nat.le_sub_one_of_lt m.max_storage.hBounds
  simp only [budget.Meter.allocate,lift,bind_ok]
  split
  next above =>
    have over : m.max_storage.val - m.storage.val < amount.val := by
      simpa [UScalar.lt_equiv,RustM3.sub_val] using above
    cases h : m.failure with
    | none =>
      exact ⟨false,{m with failure := some (.Storage m.max_storage)},
        by simp [budget.Meter.stop,h],⟨le_rfl,by simp [h],
          fun a => .storageStop amount a h over⟩,by simp,by simp⟩
    | some stop =>
      exact ⟨false,m,by simp [budget.Meter.stop,h],.refl m,by simp [h],by simp⟩
  next ok =>
   have fits : k.val = m.storage.val + amount.val := by
    simp [UScalar.lt_equiv,RustM3.sub_val] at ok
    by_cases small : m.storage.val ≤ m.max_storage.val
    · exact RustM3.add_val _ _ (by omega)
    have zero : amount.val = 0 := by omega
    exact RustM3.add_val _ _ (by
      have := Nat.le_sub_one_of_lt m.storage.hBounds
      simp only [Usize.max,Usize.numBits]
      omega)
   rw [bind_ok]
   refine ⟨core.option.Option.is_none m.failure,{m with storage := k},rfl,⟨by simp [fits],fun _ => rfl,
     fun a => .store amount a (by simpa [UScalar.lt_equiv,RustM3.sub_val] using ok) fits⟩,?_,fun _ => fits⟩
   cases m.failure <;> simp [core.option.Option.is_none]

theorem storage_bound (m : Meter) : m.storage.val ≤ Usize.max := by
  simp only [Usize.max,Usize.numBits]
  exact Nat.le_sub_one_of_lt m.storage.hBounds

theorem entry_room {m t : Meter} (h : t.storage.val = m.storage.val + budget.ENTRY.val) :
    m.storage.val + 1 ≤ t.storage.val := by
  have : budget.ENTRY.val = 3 := by simp [budget.ENTRY]
  omega

end RustM4.HostRules
