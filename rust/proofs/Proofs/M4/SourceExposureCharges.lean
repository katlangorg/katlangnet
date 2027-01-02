import Proofs.M4.SourceScheduledChecksAllowance

/-! Exposure debits check the work limit before testing cancellation.
A failed charge preserves the first refusal. A charge that fits can still
advance work on a clock that already carries a failure. -/

namespace RustM4.Configured.SourceScheduledChecks

open Aeneas Aeneas.Std Result katlang_kernel
open SourceScheduledSettlement (returns finishes)

def workRefusal (m : budget.Meter) (amount : Usize) : Option budget.Stop :=
  if left m < amount.val then some (.Work m.max_work)
  else match m.cancel_at with
    | none => none
    | some limit => if limit.val ≤ m.work.val + amount.val then some .Cancelled else none

/-- Exact debit, including zero work and work on a stopped meter. -/
structure WorkCharge (m : budget.Meter) (amount : Usize) (paid : Bool) (t : budget.Meter) : Prop where
  run : budget.Meter.spend m amount = .ok (paid,t)
  flag : paid = true ↔ t.failure = none
  result : t = {m with work := t.work, failure := t.failure} ∧
    t.work.val = (if left m < amount.val then m.work.val else m.work.val + amount.val) ∧
    t.failure = m.failure.orElse (fun _ => workRefusal m amount)

variable {m t : budget.Meter} {amount : Usize} {paid : Bool}

theorem WorkCharge.sticky (h : WorkCharge m amount paid t) (bad : m.failure ≠ none) :
    t.failure = m.failure := by
  rw [h.result.2.2]
  cases eq : m.failure with
  | none => exact (bad eq).elim
  | some => rfl

theorem WorkCharge.later (h : WorkCharge m amount paid t) : Later m t := by
  have cap := congrArg budget.Meter.max_work h.result.1
  change t.max_work = m.max_work at cap
  refine ⟨?_,?_,?_,?_⟩
  · intro clear
    by_contra bad
    exact bad ((h.sticky bad).symm.trans clear)
  · have eq := congrArg (fun u : budget.Meter => u.storage.val) h.result.1
    exact eq.ge
  · have le : m.work.val ≤ t.work.val := by rw [h.result.2.1]; split <;> omega
    unfold left
    rw [cap]
    omega
  · have eq := congrArg unread h.result.1
    exact eq.le

theorem work_charge (m : budget.Meter) (amount : Usize) :
    budget.Meter.spend m amount ⦃ paid t => WorkCharge m amount paid t ⦄ := by
  obtain ⟨paid,t,run,_,_,flag⟩ := HostRules.charged m amount
  refine returns run ⟨run,flag,?_⟩
  simp only [budget.Meter.spend,lift,bind_ok] at run
  split at run
  · rename_i refused
    have short : left m < amount.val := by
      simpa [left,UScalar.lt_equiv,RustM3.sub_val] using refused
    cases prev : m.failure <;>
      simp only [budget.Meter.stop,prev,core.option.Option.is_none,Option.isNone_none,
        Option.isNone_some,Bool.false_eq_true,↓reduceIte,bind_ok] at run <;>
      cases Result.ok_injective run <;> simp [workRefusal,short]
    exact prev
  rename_i fits
  have enough : ¬ left m < amount.val := by
    simpa [left,UScalar.lt_equiv,RustM3.sub_val] using fits
  have sum : (core.num.Usize.saturating_add m.work amount).val = m.work.val + amount.val := by
    apply RustM3.add_val
    have cap : m.max_work.val ≤ Usize.max := by scalar_tac
    have start : m.work.val ≤ Usize.max := by scalar_tac
    unfold left at enough
    omega
  cases limit : m.cancel_at with
  | none =>
    rw [limit,bind_ok] at run
    cases Result.ok_injective run
    simp [workRefusal,enough,limit,sum]
  | some n =>
    rw [limit] at run
    dsimp only at run
    split at run
    · rename_i cancel
      have due : n.val ≤ m.work.val + amount.val := by rw [← sum]; scalar_tac
      cases prev : m.failure <;>
        simp only [budget.Meter.stop,prev,core.option.Option.is_none,Option.isNone_none,
          Option.isNone_some,Bool.false_eq_true,↓reduceIte,bind_ok] at run <;>
        cases Result.ok_injective run <;> simp [workRefusal,enough,limit,sum,due]
    rename_i active
    have notYet : ¬n.val ≤ m.work.val + amount.val := by rw [← sum]; scalar_tac
    rw [bind_ok] at run
    cases Result.ok_injective run
    simp [workRefusal,enough,limit,sum,notYet]

end RustM4.Configured.SourceScheduledChecks
