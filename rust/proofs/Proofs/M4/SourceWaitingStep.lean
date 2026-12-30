import Proofs.M4.SourceWaitingEnter

/-! Discharge a pending validation frame on a source graph. The visit
can stop the clock. If it continues, it preserves all earlier visits
and every new memo entry describes a passing occurrence. -/

namespace RustM4.SourceAdmission.Waiting

open Aeneas.Std katlang_kernel RustM2 Structural Completion ParentGraph Ownership HostRules

theorem step {g : graph.Graph} {s : admission.order.Order} {r : Network}
    {i : graph.Node} {j : graph.Instance} {a : graph.Algorithm}
    {v : Validation} {keep : graph.Instance → Bool} {R : Regions.Store}
    {k : Usize} {label : Option graph.Member} {rest : List Job}
    (empty : g.levels.val = []) (bounds : Remaining g)
    (active : Active g i (selected g r))
    (seq : Admit.Walk.Sequence g (selected g r) (.Expr i) s)
    (read : g.bodies.val[j.val]? = some a) (wait : a.pending = true)
    (shared : Aligned s.shared)
    (reg : Regions.Storage g (selected g r) (.Expr i) R s.after.val)
    (live : Live g keep R v) (stack : Stack v.todo (.Enter ⟨.Body j,k,label,0#usize⟩ :: rest)) :
    Halt g s v (fun _ => False) ∨ ∃ z, Calm g (selected g r) s keep R v z rest := by
  rcases advance_loop (s := s) (P := fun _ => False) live with stop|⟨clock,bill,ready⟩
  · exact .inl stop
  obtain ⟨t,pop,tail⟩ := Stack.pop stack
  obtain ⟨z,run,visit⟩ := enter empty bounds read wait shared reg
    (outside_scan active seq read wait) (ready.todo t) k label
  have go := step_enter live.calm bill pop run
  by_cases ok : z.clock.failure = none
  · have good := (ready.todo t).advance visit.advances ok visit.memo
    have same : z.chains = v.chains := congrArg (·.chains) visit.changed
    refine .inr ⟨z,go,by rw [visit.changed]; exact good,?_,⟨[],by simp [same]⟩,visit.kept,?_⟩
    · have eq : z.todo = t := congrArg (·.todo) visit.changed
      rw [eq]
      exact tail
    intro q region hit
    rcases visit.added _ _ hit with old|⟨rfl,rfl⟩
    · exact .inl old
    exact .inr ⟨⟨.Body j,[],none⟩,rfl,passes empty bounds read wait [] none,
      [],.nil,fun _ _ => rfl⟩
  left
  unfold Halt
  rw [go]
  exact exhausted_loop (visit.advances.charge ready.charged) ok

end RustM4.SourceAdmission.Waiting
