import Proofs.M4.ExposureState

namespace RustM4.Access.Judgment.Witness

open Aeneas.Std katlang_kernel RustM2

/-- A turn in which the pending capture is charged. With no readers it
has no children. The lookup, pop and expenditure all use the extracted code. -/
theorem one_turn (cap : Usize) :
    ∃ codes f t, Routed (one codes).network ∧ Frontier (one codes).network f [(1#usize,binding)] ∧
        exposure.settle.Flow.solve f = .ok t ∧
        t.clock.failure = (if cap.val = 0 then some (.Work cap) else none) ∧
        Holds t.sets.val 1#usize binding ∧
        (t.clock.failure = none → Fixed (one codes).network t) := by
  obtain ⟨codes,f,rules,ready,clock⟩ := pending cap
  obtain ⟨w,pop,done⟩ := ready.stack.pop
  obtain ⟨t,run,rec⟩ := solve rules ready
  have source := ready.tasks 1#usize binding (by simp)
  have proof : t.clock.failure = (if cap.val = 0 then some (.Work cap) else none) ∧
      t.sets = f.sets := by
    obtain ⟨q,read,_,same⟩ := ready.address 1#usize params (by simp [one])
    rw [exposure.settle.Flow.solve,exposure.settle.Flow.solve_loop,pop,bind_ok] at run
    by_cases zero : cap.val = 0
    · have spent : budget.Meter.spend f.clock 1#usize =
          .ok (false,{f.clock with failure := some (.Work cap)}) := by
        simp [clock,budget.Meter.spend,lift,RustM3.sub_val,budget.Meter.stop,meter,zero]
      simp [spent] at run
      subst t
      simp [zero]
    have spent : budget.Meter.spend f.clock 1#usize =
        .ok (true,{f.clock with work := 1#usize}) := by
      simp [clock,budget.Meter.spend,lift,RustM3.sub_val,meter,zero]
      apply UScalar.eq_of_val_eq
      rw [RustM3.add_val _ _ (by simp;have := room;omega)]
      rfl
    let current : Flow := {f with clock := {f.clock with work := 1#usize},work := w}
    have finish : exposure.settle.Flow.propagate current 1#usize binding = .ok current := by
      have stored : current.sets.val[(1#usize).val]? = some q := read
      rw [exposure.settle.Flow.propagate,exposure.settle.Flow.propagate_loop,at_slot stored]
      simp [fetch,same,params]
    have last : exposure.settle.Flow.solve_loop current = .ok (fields current) := by
      rw [exposure.settle.Flow.solve_loop]
      have stopped : walk.Pending.pop current.work = .ok (none,current.work) := done.nil
      simp [stopped,fields]
    unfold current at finish last
    simp [spent,finish,last,fields] at run
    subst t
    simp [zero,clock,meter]
  exact ⟨codes,f,t,rules,ready,run,proof.1,by rwa [proof.2],fun h => (rec h).2⟩

theorem unserved :
    ∃ f t, exposure.settle.Flow.solve f = .ok t ∧ t.clock.failure = some (.Work 0#usize) := by
  obtain ⟨_,f,t,_,_,run,fail,_⟩ := one_turn 0#usize
  exact ⟨f,t,run,by simpa using fail⟩

theorem served :
    ∃ codes t r c f, KatLang.deriveExposure plain [] = .complete c r ∧
      exposure.settle.Flow.solve f = .ok t ∧ t.clock.failure = none ∧
      Holds t.sets.val 1#usize binding ∧ reported (one codes) c 1#usize binding ∧
      Fixed (one codes).network t := by
  obtain ⟨codes,f,t,_,_,run,ok,seen,solved⟩ := one_turn 1#usize
  obtain ⟨c,r,complete,_,hit⟩ := attained codes
  have clear : t.clock.failure = none := by simpa using ok
  exact ⟨codes,t,r,c,f,complete,run,clear,seen,hit,solved clear⟩

end RustM4.Access.Judgment.Witness
