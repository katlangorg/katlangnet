import Proofs.M4.SourceRootMeter

/-! A clear opening keeps all the fields of the standard meter except
the work limit. Read and storage limits are set from the original
counts. In particular a 32-bit work cap does not reduce the read cap. -/

namespace RustM4.Configured

open Aeneas.Std katlang_kernel

theorem opening_budget {l : Loaded} {a : Analysis} {old root}
    (call : katlang_kernel.begin l = .ok (a,old,root)) (clean : a.meter.failure = none) :
    ∃ z base, budget.Size.of l.program = .ok z ∧
      budget.Meter.sized z l.deferred.policy = .ok base ∧ base.failure = none ∧
      a.meter = {base with max_work := a.meter.max_work} ∧
      a.meter.max_work.val = min base.max_work.val (Usize.max / 16) := by
  have clock := RootClock.from_begin call
  obtain ⟨_,_,quiet,fit⟩ := clock.clear.mp clean
  obtain ⟨base,b,c,large,start,cap,load,guard,stopped⟩ := clock
  obtain ⟨t,test,eq⟩ := SourceGraphRoom.source_guard l.program l.deferred.policy
  have same := Result.ok_injective (test.symm.trans guard)
  subst t
  rw [quiet,ite_eq_right Bool.false_ne_true] at load
  rw [eq.mpr fit,ite_eq_right Bool.false_ne_true] at stopped
  cases Result.ok_injective load
  have idem := Result.ok_injective stopped
  subst b
  rw [budget.Meter.new] at start
  obtain ⟨z,read,sized⟩ := returned start
  obtain ⟨x,run,failure,_,top⟩ := SourceGraphRoom.source_cap base
  have same := Result.ok_injective (run.symm.trans cap)
  subst x
  refine ⟨z,base,read,sized,failure.symm.trans clean,?_,top⟩
  rw [budget.Meter.for_source] at cap
  obtain ⟨_,_,cap⟩ := returned cap
  obtain ⟨_,_,cap⟩ := returned cap
  have frame := Result.ok_injective cap
  rw [← frame]

end RustM4.Configured
