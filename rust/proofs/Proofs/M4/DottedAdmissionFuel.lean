import Proofs.M4.DottedAdmissionGraph

/-! Upper bounds for actual meter transitions, with a residual budget
for their continuation. No converse is inferred from Account alone. -/

namespace RustM4.HostRules.DottedAdmission

open Aeneas.Std katlang_kernel Host.Input
open Host.Input.Dotted (Write matchesWrite row scopeOf heads entry)

structure Fuel (m : Meter) (w b : Nat) : Prop where
  clean : m.failure = none
  cancel : m.cancel_at = none
  work : m.work.val + w ≤ m.max_work.val
  storage : m.storage.val + b ≤ m.max_storage.val

def Costs (m t : Meter) (w b : Nat) : Prop :=
  ∀ x y, Fuel m (w+x) (b+y) → Fuel t x y

variable {m t u : Meter} {w b x y : Nat}

theorem Fuel.weaken (h : Fuel m w b) (le : x ≤ w) (lt : y ≤ b) : Fuel m x y :=
  ⟨h.clean,h.cancel,le_trans (Nat.add_le_add_left le _) h.work,
    le_trans (Nat.add_le_add_left lt _) h.storage⟩

theorem Costs.same (m : Meter) : Costs m m 0 0 := by
  intro x y h
  simpa only [Nat.zero_add] using h

theorem Costs.more (h : Costs m t w b) (le : w ≤ x) (lt : b ≤ y) : Costs m t x y :=
  fun _ _ f => h _ _ (f.weaken (by omega) (by omega))

theorem Costs.thenPay (h : Costs m t w b) (next : Costs t u x y) :
    Costs m u (w+x) (b+y) := by
  intro i j f
  rw [Nat.add_assoc,Nat.add_assoc] at f
  exact next _ _ (h _ _ f)

theorem Costs.paid (h : Costs m t w b) (f : Fuel m w b) : t.failure = none :=
  (h 0 0 f).clean

private theorem bounded (k : Usize) : k.val ≤ Usize.max := by
  simp only [Usize.max,Usize.numBits]
  exact Nat.le_sub_one_of_lt k.hBounds

theorem spend {a : Usize} {yes} (run : budget.Meter.spend m a = .ok (yes,t)) :
    Costs m t a.val 0 := by
  intro i j f
  have within : ¬ a > core.num.Usize.saturating_sub m.max_work m.work := by
    have := f.work
    simp only [GT.gt,UScalar.lt_equiv,RustM3.sub_val]
    omega
  have add := RustM3.add_val m.work a (by
    have := bounded m.max_work
    have := f.work
    omega)
  simp only [budget.Meter.spend,lift,bind_ok,ite_eq_right within,f.cancel] at run
  cases Result.ok_injective run
  refine ⟨f.clean,rfl,?_,by simpa only [Nat.zero_add] using f.storage⟩
  simp only [add,Nat.add_assoc]
  exact f.work

theorem retain {a : Usize} {yes} (run : budget.Meter.allocate m a = .ok (yes,t)) :
    Costs m t 0 a.val := by
  intro i j f
  have within : ¬ a > core.num.Usize.saturating_sub m.max_storage m.storage := by
    have := f.storage
    simp only [GT.gt,UScalar.lt_equiv,RustM3.sub_val]
    omega
  have add := RustM3.add_val m.storage a (by
    have := bounded m.max_storage
    have := f.storage
    omega)
  simp only [budget.Meter.allocate,lift,bind_ok,ite_eq_right within] at run
  cases Result.ok_injective run
  refine ⟨f.clean,f.cancel,by simpa only [Nat.zero_add] using f.work,?_⟩
  simp only [add,Nat.add_assoc]
  exact f.storage

/-- Count a charge even on an execution that would have failed it. -/
theorem join_cost {names : Slice graph.Name} {u v : admission.regions.Union}
    {st : admission.order.Order}
    (run : admission.regions.Union.join u st names m = .ok (v,t)) :
    Costs m t names.val.length 0 := by
  obtain ⟨b,w,go,_⟩ := charged m (Slice.len names)
  have pay : Costs m w names.val.length 0 := by simpa using spend go
  rw [admission.regions.Union.join,go,bind_ok] at run
  cases b with
  | false => cases Result.ok_injective run; exact pay
  | true =>
    simp only [uncurry_apply_pair,↓reduceIte] at run
    obtain ⟨_,_,run⟩ := RustM4.returned run
    obtain ⟨_,_,run⟩ := RustM4.returned run
    cases Result.ok_injective run
    exact pay

theorem seed_cost {g st links l u v}
    (run : Regions.seed u g st links m l = .ok (t,v)) : Costs m t 1 0 := by
  cases l with
  | none => cases Result.ok_injective run; exact (Costs.same _).more (by decide) le_rfl
  | some i =>
    simp only [Regions.seed] at run
    obtain ⟨o,_,run⟩ := RustM4.returned run
    cases o with
    | none => cases Result.ok_injective run; exact (Costs.same _).more (by decide) le_rfl
    | some a =>
      obtain ⟨⟨b,w⟩,pay,run⟩ := RustM4.returned run
      obtain ⟨_,_,run⟩ := RustM4.returned run
      cases Result.ok_injective run
      exact spend pay

end RustM4.HostRules.DottedAdmission
