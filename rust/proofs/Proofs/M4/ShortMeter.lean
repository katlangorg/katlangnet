import Proofs.M4.HostValidation
import Proofs.M4.ShortRegions

/-! Follow a single debit through the actual meter. A failed charge
wins immediately. A later attempted spend preserves its reason. -/

namespace RustM4.HostRules.Short

open Aeneas.Std katlang_kernel RustM2 Structural ParentGraph

variable {v : Validation} {m : Meter} {s : admission.order.Order}
  {g : graph.Graph} {d : Network} {root : Part} {seen : List Part}

structure Ready (d : Network) (root : Part) (seen : List Part) (v : Validation) : Prop where
  blank : Regions.Vacant v.regions
  memo : Memo v.visited v.clock
  calm : v.error = none
  cancel : v.clock.cancel_at = none
  saved : ∀ q, Visited v.visited q 0#usize ↔ Multiple d root q ∧ q ∈ seen

def Ends (g : graph.Graph) (s : admission.order.Order) (v : Validation)
    (want : admission.Verdict) : Prop :=
  ∃ result, admission.validation.check_loop g s v = .ok result ∧ answer result = want

def due (m : Meter) (bit : Bool) (bs : List Bool) : admission.Verdict :=
  if bit then
    if m.max_storage.val - m.storage.val < 3 then .Limit (.Storage m.max_storage)
    else debit m.max_work m.max_storage (m.max_work.val - m.work.val)
      (m.max_storage.val - m.storage.val - 3) bs
  else forecast m bs

theorem advance (cancel : m.cancel_at = none) (ok : m.failure = none)
    (room : m.work.val + 1 ≤ m.max_work.val) :
    budget.Meter.spend m 1#usize =
      .ok (true,{m with work := core.num.Usize.saturating_add m.work 1#usize}) := by
  have within : ¬ 1#usize > core.num.Usize.saturating_sub m.max_work m.work := by
    simp [UScalar.lt_equiv,RustM3.sub_val]
    omega
  simp [UScalar.lt_equiv] at within
  simp [budget.Meter.spend,lift,within,cancel,core.option.Option.is_none,ok]

theorem stopped (calm : v.error = none) (bad : v.clock.failure ≠ none) (bs : List Bool) :
    Ends g s v (forecast v.clock bs) := by
  obtain ⟨b,t,run,adv,_,clean⟩ := charged v.clock 1#usize
  have bit := Bool.eq_false_iff.mpr (fun yes => adv.failed bad (clean.mp yes))
  refine ⟨(t,none),?_,?_⟩
  · rw [admission.validation.check_loop]
    simp [calm,core.option.Option.is_none,run,bit]
  cases h : v.clock.failure with
  | none => exact (bad h).elim
  | some stop => simp [answer,forecast,adv.sticky bad,h]

theorem tick (ready : Ready d root seen v) (bit : Bool) (bs : List Bool)
    (next : ∀ t, budget.Meter.spend v.clock 1#usize = .ok (true,t) →
      t.failure = none → Ready d root seen {v with clock := t} →
      Ends g s v (due t bit bs)) : Ends g s v (forecast v.clock (bit::bs)) := by
  by_cases ok : v.clock.failure = none
  · by_cases room : v.clock.work.val + 1 ≤ v.clock.max_work.val
    · let k := core.num.Usize.saturating_add v.clock.work 1#usize
      have eq : k.val = v.clock.work.val + 1 := by
        have lim : v.clock.max_work.val ≤ Usize.max := by scalar_tac
        simp [k,saturated]
        omega
      have rem : v.clock.max_work.val - v.clock.work.val =
          (v.clock.max_work.val - k.val) + 1 := by omega
      have run := next {v.clock with work := k} (advance ready.cancel ok room) ok
        ⟨ready.blank,⟨ready.memo.names,ready.memo.size⟩,ready.calm,ready.cancel,ready.saved⟩
      cases bit <;> simpa [forecast,ok,rem,debit,due] using run
    have zero : v.clock.max_work.val - v.clock.work.val = 0 := by omega
    let reason := budget.Stop.Work v.clock.max_work
    have fail : budget.Meter.spend v.clock 1#usize =
        .ok (false,{v.clock with failure := some reason}) := by
      simp [budget.Meter.spend,budget.Meter.stop,lift,core.option.Option.is_none,
        UScalar.lt_equiv,RustM3.sub_val,zero,ok,reason]
    refine ⟨({v.clock with failure := some reason},none),?_,?_⟩
    · rw [admission.validation.check_loop]
      simp [ready.calm,core.option.Option.is_none,fail]
    simp [answer,forecast,ok,zero,debit,reason]
  exact stopped ready.calm ok _

theorem reserve (clean : m.failure = none) (room : m.storage.val + 3 ≤ m.max_storage.val)
    (bs : List Bool) :
    ∃ w, budget.Meter.allocate m budget.ENTRY = .ok (true,w) ∧
      w.cancel_at = m.cancel_at ∧ m.storage.val + 1 ≤ w.storage.val ∧
      forecast w bs = due m true bs := by
  let k := core.num.Usize.saturating_add m.storage budget.ENTRY
  have cost : budget.ENTRY.val = 3 := by simp [budget.ENTRY]
  have ok : ¬ budget.ENTRY > core.num.Usize.saturating_sub m.max_storage m.storage := by
    simp [UScalar.lt_equiv,RustM3.sub_val,cost]
    omega
  have lim : m.max_storage.val ≤ Usize.max := by scalar_tac
  have eq : k.val = m.storage.val + 3 := by simp [k,saturated,cost];omega
  refine ⟨{m with storage := k},?_,rfl,?_,?_⟩
  · simp [UScalar.lt_equiv] at ok
    simp [budget.Meter.allocate,lift,Nat.not_lt.mpr ok,core.option.Option.is_none,clean,k]
  · change _ ≤ k.val
    omega
  have fits : ¬ m.max_storage.val - m.storage.val < 3 := by omega
  have same : m.max_storage.val - k.val = m.max_storage.val - m.storage.val - 3 := by omega
  simp [due,forecast,clean,fits,same]

theorem no_space (clean : m.failure = none) (room : ¬m.storage.val + 3 ≤ m.max_storage.val) :
    budget.Meter.allocate m budget.ENTRY =
      .ok (false,{m with failure := some (.Storage m.max_storage)}) := by
  have lt : (core.num.Usize.saturating_sub m.max_storage m.storage).val < budget.ENTRY.val := by
    simp [RustM3.sub_val,budget.ENTRY]
    omega
  simp [budget.Meter.allocate,budget.Meter.stop,lift,lt,core.option.Option.is_none,clean]

end RustM4.HostRules.Short
