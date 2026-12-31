import Proofs.M4.HostMeasure
import Proofs.M4.HostMeter

/-! The guards around the sweep of the structure solver. A refused entry
or storage charge returns the input tables with the stopped meter. The
charges saturate, so the order and the occurrences need no bound. After
the sweep the finishing pass runs only on a clean meter. -/

namespace RustM4.Configured.SourceScheduledQueue

open Aeneas.Std katlang_kernel

private theorem stopped (m : budget.Meter) (why : budget.Stop) :
    ∃ t, budget.Meter.stop m why = .ok t := by
  unfold budget.Meter.stop
  dsimp only
  split <;> exact ⟨_,rfl⟩

private theorem recorded (m : budget.Meter) (amount : Usize) :
    ∃ b t, budget.Meter.record m amount = .ok (b,t) := by
  unfold budget.Meter.record
  simp only [lift,bind_ok]
  split
  · obtain ⟨t,stop⟩ := stopped m (.Entries m.max_entries)
    rw [stop,bind_ok]
    exact ⟨_,_,rfl⟩
  rw [bind_ok]
  exact ⟨_,_,rfl⟩

/-- Both layers start from the same table, so one returned extension serves
the raw and the lower layer. The sweep is reached only on paid charges. -/
theorem guarded {g : graph.Graph} {s : scope.Scopes} {f v : «structure».Facts} {m : budget.Meter}
    {n : Usize} {q : «structure».solve.Queue}
    (fresh : scope.Scopes.fresh s = .ok n) (queue : «structure».solve.Queue.new s = .ok q)
    (extend : «structure».Facts.extend f g s = .ok v)
    (sweep : ∀ c x y t,
      budget.Meter.record m (alloc.vec.Vec.len s.order) = .ok (true,c) →
      budget.scale (alloc.vec.Vec.len s.order) 8#usize = .ok x →
      budget.scale n 4#usize = .ok y →
      budget.Meter.allocate c (core.num.Usize.saturating_add x y) = .ok (true,t) →
      ∃ u w k b, «structure».solve.run_loop0 g s v ⟨v,v⟩ t (alloc.vec.Vec.len s.order) q =
          .ok (u,w,k,b) ∧
        (b.failure = none → ∃ z, «structure».solve.finish g u w b = .ok z)) :
    ∃ z, «structure».solve.run g s v ⟨f,f⟩ m = .ok z := by
  obtain ⟨entered,c,record⟩ := recorded m (alloc.vec.Vec.len s.order)
  obtain ⟨x,wide,_⟩ := HostRules.Cost.scaled (alloc.vec.Vec.len s.order) 8#usize
  obtain ⟨y,deep,_⟩ := HostRules.Cost.scaled n 4#usize
  obtain ⟨paid,t,store,_⟩ := HostRules.allocated c (core.num.Usize.saturating_add x y)
  unfold «structure».solve.run
  simp only [fresh,record,bind_ok,uncurry_apply_pair]
  cases entered with
  | false => exact ⟨_,rfl⟩
  | true =>
    simp only [ite_true,wide,deep,lift,store,bind_ok,uncurry_apply_pair]
    cases paid with
    | false => exact ⟨_,rfl⟩
    | true =>
      obtain ⟨u,w,k,b,loop,finish⟩ := sweep c x y t record wide deep store
      simp only [ite_true,queue,extend,loop,bind_ok,uncurry_apply_pair]
      cases clean : b.failure with
      | some _ => exact ⟨_,rfl⟩
      | none =>
        obtain ⟨⟨_,_,_⟩,done⟩ := finish clean
        have running : core.option.Option.is_none (none : Option budget.Stop) = true := rfl
        simp only [running,ite_true,done,bind_ok,uncurry_apply_pair]
        exact ⟨_,rfl⟩

end RustM4.Configured.SourceScheduledQueue
