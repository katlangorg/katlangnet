import Proofs.M4.IdleLayout

/-! A completed resolution began with a clear meter. Recover the
actual size test even for sources which loaded a resource table.
Cancellation by the loader cannot clear a prior failure. -/

namespace RustM4.Configured

open Aeneas.Std katlang_kernel

theorem entry_failure {l a original root}
    (call : katlang_kernel.begin l = .ok (a,original,root))
    (clear : a.meter.failure = none) :
    Absent.initialFailure l.program l.deferred.policy = none ∧
    l.modules.cancelled = false := by
  rw [katlang_kernel.begin] at call
  obtain ⟨⟨_,_,_⟩,_,call⟩ := returned call
  obtain ⟨m,start,call⟩ := returned call
  obtain ⟨clock,stop,call⟩ := returned call
  obtain ⟨_,_,call⟩ := returned call
  obtain ⟨⟨final,_⟩,enter,call⟩ := returned call
  obtain ⟨_,_,call⟩ := returned call
  obtain ⟨_,_,call⟩ := returned call
  obtain ⟨_,_,call⟩ := returned call
  obtain ⟨_,_,call⟩ := returned call
  obtain ⟨_,_,call⟩ := returned call
  obtain ⟨_,_,call⟩ := returned call
  cases Result.ok_injective call
  change final.failure = none at clear
  have same : clock = final := by
    split at enter
    · exact (Prod.mk.inj (Result.ok_injective enter)).1
    obtain ⟨_,_,enter⟩ := returned enter
    exact (Prod.mk.inj (Result.ok_injective enter)).1
  subst final
  cases flag : l.modules.cancelled with
  | false =>
    rw [flag,ite_eq_right Bool.false_ne_true] at stop
    cases Result.ok_injective stop
    exact ⟨(initial_stop start).symm.trans clear,rfl⟩
  | true =>
    rw [flag,ite_eq_left rfl,budget.Meter.stop] at stop
    cases failure : m.failure <;>
      simp only [failure,core.option.Option.is_none] at stop
    all_goals cases Result.ok_injective stop
    · cases clear
    cases failure.symm.trans clear

theorem starting_room {l a original root}
    (call : katlang_kernel.begin l = .ok (a,original,root))
    (clear : a.meter.failure = none) : l.program.bodies.val.length < Usize.max := by
  have slots := Idle.exposure_room (entry_failure call clear).1
  have := RustM3.Driver.platform
  omega

end RustM4.Configured
