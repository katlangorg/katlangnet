import Proofs.M4.HostMeter

/-! A charge leaves the unused allowance available to the rest of
the actual admission loop. Work and retained storage are separate
and a successful charge preserves both ceilings. -/

namespace RustM4.HostRules.Allowance

open Aeneas.Std katlang_kernel

structure Room (m : Meter) (work storage : Nat) : Prop where
  clean : m.failure = none
  standard : m.cancel_at = none
  time : m.work.val + work ≤ m.max_work.val
  space : m.storage.val + storage ≤ m.max_storage.val

def Pays (m t : Meter) (work storage : Nat) :=
  ∀ w b, Room m (work + w) (storage + b) → Room t w b

variable {m t u : Meter} {a : Usize} {flag : Bool} {w b x y : Nat}

theorem Room.smaller (prior : Room m w b) (work : x ≤ w) (storage : y ≤ b) :
    Room m x y :=
  ⟨prior.clean,prior.standard,(Nat.add_le_add_left work _).trans prior.time,
    (Nat.add_le_add_left storage _).trans prior.space⟩

theorem Pays.zero (m) : Pays m m 0 0 := by
  intro w b before
  simpa using before

theorem Pays.trans (first : Pays m t w b) (next : Pays t u x y) :
    Pays m u (w + x) (b + y) := by
  intro work storage before
  rw [Nat.add_assoc,Nat.add_assoc] at before
  exact next _ _ (first _ _ before)

theorem Pays.increase (pay : Pays m t w b) (work : w ≤ x) (storage : b ≤ y) :
    Pays m t x y :=
  fun _ _ prior => pay _ _ (prior.smaller (Nat.add_le_add_right work _) (Nat.add_le_add_right storage _))

theorem Pays.finish (pay : Pays m t w b) (enough : Room m w b) : t.failure = none :=
  (pay 0 0 (by simpa using enough)).clean

theorem spend (run : budget.Meter.spend m a = .ok (flag,t)) : Pays m t a.val 0 := by
  intro w b before
  have fit : a.val ≤ m.max_work.val - m.work.val := by have := before.time; omega
  have no : ¬ a > core.num.Usize.saturating_sub m.max_work m.work := by
    simpa [UScalar.lt_equiv,RustM3.sub_val] using fit
  have max : m.max_work.val ≤ Usize.max := by
    simp only [Usize.max,Usize.numBits]
    exact Nat.le_sub_one_of_lt m.max_work.hBounds
  have precise := RustM3.add_val m.work a (by have := before.time; omega)
  simp only [budget.Meter.spend,lift,bind_ok,ite_eq_right no,before.standard] at run
  cases Result.ok_injective run
  refine ⟨before.clean,rfl,?_,by simpa using before.space⟩
  change (core.num.Usize.saturating_add m.work a).val + w ≤ m.max_work.val
  rw [precise,Nat.add_assoc]
  exact before.time

theorem allocate (run : budget.Meter.allocate m a = .ok (flag,t)) : Pays m t 0 a.val := by
  intro w b before
  have fit : a.val ≤ m.max_storage.val - m.storage.val := by have := before.space; omega
  have no : ¬ a > core.num.Usize.saturating_sub m.max_storage m.storage := by
    simpa [UScalar.lt_equiv,RustM3.sub_val] using fit
  have max : m.max_storage.val ≤ Usize.max := by
    simp only [Usize.max,Usize.numBits]
    exact Nat.le_sub_one_of_lt m.max_storage.hBounds
  have precise := RustM3.add_val m.storage a (by have := before.space; omega)
  simp only [budget.Meter.allocate,lift,bind_ok,ite_eq_right no] at run
  cases Result.ok_injective run
  refine ⟨before.clean,before.standard,by simpa using before.time,?_⟩
  change (core.num.Usize.saturating_add m.storage a).val + b ≤ m.max_storage.val
  rw [precise,Nat.add_assoc]
  exact before.space

end RustM4.HostRules.Allowance
