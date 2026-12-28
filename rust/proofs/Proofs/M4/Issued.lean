import Proofs.M4.Tickets

namespace RustM4.Access

open Aeneas.Std katlang_kernel Ownership RustM2

variable {f z : Flow} {i : Slot} {p : Port} {n : Need}

/-- A clean collection cannot follow a failed charge. -/
private theorem before {m t : budget.Meter} {b : Bool} {a : Usize}
    (charged : budget.Meter.allocate m a = .ok (b,t)) (clear : t.failure = none) :
    m.failure = none := by
  by_contra bad
  obtain ⟨u,run,sticky⟩ := Resources.unchanged m a bad
  cases Result.ok_injective (charged.symm.trans run)
  exact bad (sticky.symm.trans clear)

/-- Reuse the production insertion after the filter has succeeded.
Only the accepted branch commutes with removing filters. -/
private theorem issued (read : f.sets.val[i.val]? = some p)
    (yes : exposure.settle.Flow.accepts f p.filter n = .ok true)
    (run : exposure.settle.Flow.include f i n = .ok z)
    (clear : z.clock.failure = none) :
    f.clock.failure = none ∧ z.levels = f.levels ∧
      exposure.settle.Flow.include (tickets f) i n = .ok (tickets z) := by
  rw [exposure.settle.Flow.include,at_slot read,bind_ok,yes,bind_ok] at run
  obtain ⟨⟨k,u⟩,key,run⟩ := returned run
  obtain ⟨project,clock,_,sets,_,levels⟩ := ticket_key _ _ key
  obtain ⟨⟨fresh,seen⟩,add,run⟩ := returned run
  have pass : exposure.settle.Flow.accepts (tickets f) (ticket p).filter n = .ok true := rfl
  rw [exposure.settle.Flow.include,at_slot (ticket_read read),bind_ok,pass,bind_ok]
  have put : scope.Index.insert (tickets u).accepted i k () = .ok (fresh,seen) := add
  simp only [project,put,bind_ok,uncurry_apply_pair,ite_true]
  cases fresh with
  | false =>
    cases Result.ok_injective run
    exact ⟨clock ▸ clear,levels,rfl⟩
  | true =>
    obtain ⟨⟨paid,m⟩,charged,run⟩ := returned run
    have bill : budget.Meter.allocate (tickets u).clock 2#usize = .ok (paid,m) := charged
    simp only [bill,bind_ok,uncurry_apply_pair,ite_true]
    cases paid with
    | false =>
      cases Result.ok_injective run
      rw [← clock]
      exact ⟨before charged clear,levels,rfl⟩
    | true =>
      have get : u.sets.val[i.val]? = some p := by rw [sets]; exact read
      have edit (x : Flow) : core.slice.Slice.get_mut
          (core.slice.index.SliceIndexUsizeSlice Port) x.sets.slice i =
          .ok (x.sets.val[i.val]?,x.sets.slice.set_opt i) := RustM3.update _ _
      simp [lift,alloc.vec.Vec.deref_mut,edit,get] at run
      obtain ⟨v,push,run⟩ := returned run
      obtain ⟨w,task,run⟩ := returned run
      cases Result.ok_injective run
      rw [← clock]
      refine ⟨before charged clear,levels,?_⟩
      have pushed : alloc.vec.Vec.push (ticket p).needs n = .ok v := push
      have done : walk.Pending.push (tickets u).work (i,n) = .ok w := task
      simp only [lift,bind_ok,uncurry_apply_pair,alloc.vec.Vec.deref_mut,edit,ticket_read get,
        pushed,done,ite_true]
      have result := ticket_write u i {p with needs := v}
      exact congrArg Result.ok (congrArg (fun ports =>
        {tickets u with sets := ports,accepted := seen,work := w,clock := m}) result.symm)

def Recorded (f z : Flow) : Prop :=
  z.clock.failure = none → f.clock.failure = none ∧ z.levels = f.levels ∧
    ∀ xs, Filed f xs → ∃ ys, Filed z ys

theorem Recorded.refl (f : Flow) : Recorded f f := fun good => ⟨good,rfl,fun xs h => ⟨xs,h⟩⟩

theorem Recorded.trans {t : Flow} (a : Recorded f t) (b : Recorded t z) : Recorded f z := by
  intro clear
  obtain ⟨mid,top,last⟩ := b clear
  obtain ⟨initial,base,first⟩ := a mid
  refine ⟨initial,top.trans base,?_⟩
  intro xs h
  obtain ⟨ys,ready⟩ := first xs h
  exact last ys ready

theorem recorded_include (run : exposure.settle.Flow.include f i n = .ok z) : Recorded f z := by
  intro clear
  cases get : f.sets.val[i.val]? with
  | none => simp [exposure.settle.Flow.include,exposure.Flow.set,fetch,get] at run
  | some p =>
    have call := run
    rw [exposure.settle.Flow.include,at_slot get,bind_ok] at call
    obtain ⟨b,filter,call⟩ := returned call
    cases b with
    | false => cases Result.ok_injective call; exact Recorded.refl f clear
    | true =>
      obtain ⟨clean,levels,project⟩ := issued get filter run clear
      refine ⟨clean,levels,?_⟩
      intro xs h
      obtain ⟨y,actual,change⟩ := originate h.tickets_ready clean (ticket_read get) n
      cases Result.ok_injective (actual.symm.trans project)
      rcases change with stopped|⟨_,⟨ys,done⟩,_⟩
      · change z.clock.failure = some _ at stopped
        cases stopped.symm.trans clear
      exact ⟨ys,unproject done.filed⟩

end RustM4.Access
