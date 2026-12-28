import Proofs.M4.Include
import Proofs.M4.Credit
import Proofs.M4.Applied

namespace RustM4.Access

open Aeneas.Std katlang_kernel

variable {m t : budget.Meter} {b : Bool}

theorem tick (m : budget.Meter) :
    ∃ b t, budget.Meter.spend m 1#usize = .ok (b,t) := by
  simp only [budget.Meter.spend,lift,bind_ok]
  split
  · cases h : m.failure <;> simp [budget.Meter.stop,h]
  cases m.cancel_at <;> cases m.failure <;> simp [budget.Meter.stop]
  split <;> simp

theorem stopped (call : budget.Meter.spend m 1#usize = .ok (false,t)) :
    t.failure ≠ none := by
  have eq := (Applied.failed call).1
  intro h
  simp [h] at eq

theorem ceases (failed : m.failure ≠ none) (call : budget.Meter.spend m 1#usize = .ok (b,t)) :
    b = false ∧ t.failure = m.failure := by
  obtain ⟨eq,same⟩ := Applied.failed call
  exact ⟨by rw [eq,same failed];cases h : m.failure <;> simp_all,same failed⟩

theorem step (call : budget.Meter.spend m 1#usize = .ok (true,t)) :
    t.failure = none ∧ t.storage = m.storage ∧ t.max_storage = m.max_storage ∧ Rounds.Progress m t := by
  have on := (Applied.failed call).1
  have clean : t.failure = none := by simpa using on.symm
  refine ⟨clean,?_,?_,Rounds.paid call (by simp)⟩
  all_goals
    cases h : m.failure <;> cases v : m.cancel_at <;>
      simp [budget.Meter.spend,lift,v,h,budget.Meter.stop,core.option.Option.is_none] at call
    all_goals split at call
    all_goals try simp at call
    all_goals try split at call
    all_goals try simp at call
    all_goals first | (subst t; rfl) | simp_all

variable {d : Network} {xs : List Job} {f : Flow}

theorem Current.step (cur : Current d f xs) (call : budget.Meter.spend f.clock 1#usize = .ok (true,t)) :
    Current d {f with clock := t} xs ∧ Adds f xs {f with clock := t} xs := by
  obtain ⟨_,storage,cap,paid⟩ := Access.step call
  refine ⟨⟨⟨cur.links,cur.rows,cur.distinct,cur.keys,cur.index,cur.address,cur.counts,cur.stored,cur.sound,
    ?_,?_⟩,cur.stack,?_,cur.tasks⟩,
    ⟨fun _ _ h => h,fun _ _ h => h,fun _ _ h => .inl h,paid.increases.le,paid.fixed.symm⟩⟩
  · simpa [storage] using cur.fit
  · simpa [cap] using cur.storage
  · simpa [storage] using cur.length

end RustM4.Access
