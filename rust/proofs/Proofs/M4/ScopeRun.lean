import Proofs.M4.ScopeCredits
import Proofs.M4.Traverse

/-! Run the generated scope builder with a distinct-signature
account. Each step still produces the original permission, event,
and prefix, including the slot checks at a reused head. -/

namespace RustM4.Ownership

open Aeneas.Std katlang_kernel

variable {g : graph.Graph} {p : prelude.Prelude} {s t : scope.Scopes}
  {a base math : graph.Algorithm} {i : graph.Instance}
  {cost : Nat → Nat} {ts : Jobs}

structure TraversalSpace (g : graph.Graph) (cost : Nat → Nat) : Prop where
  edges : Edges g
  distribution : Distributed g
  stack : StackSpace g
  width : ∀ q ∈ g.nodes.val, ∃ xs, children g q.term = some xs ∧ xs.length ≤ Usize.max
  heads : HeadBudget g cost

theorem first_keys (p : prelude.Prelude) (read : g.bodies.val[i.val]? = some a) :
    HeadKeys g (firstTask p i a) := by
  intro e mem
  cases List.mem_singleton.mp mem
  exact ⟨_,List.mem_of_getElem? read,.inl rfl⟩

theorem TraversalSpace.next {x} (space : TraversalSpace g cost)
    (start : Initial s g p base math) (data : Outer g p base math)
    (read : g.bodies.val[i.val]? = some a)
    (path : Prefix g p s (firstTask p i a) t (x::ts))
    (credit : BinderCredit t cost) : Permitted g p t ts x := by
  have count := path.census start.census
  have located := path.located space.edges (start.located data space.edges read)
  apply permitted_of_limits space.edges count located
  apply limits_at start data space.edges space.distribution space.stack space.width path
  rintro e rfl _ _ _
  have here := located.2 _ List.mem_cons_self
  exact credit.room space.heads count (path.keys (first_keys p read) _ List.mem_cons_self) here.2.1

theorem run_once {w : Work} {t : scope.Scopes} {ts : Jobs}
    (space : TraversalSpace g cost)
    (start : Initial s g p base math) (data : Outer g p base math)
    (read : g.bodies.val[i.val]? = some a)
    (trace : Prefix g p s (firstTask p i a) t ts) (credit : BinderCredit t cost)
    (tables : Tables t) (dir : Directory g t) (work : Stack w ts) :
    ∃ u, scope.Builder.run_loop ⟨t,w,p⟩ g = .ok (u,p) ∧
      Prefix g p s (firstTask p i a) u [] ∧ Tables u ∧ Directory g u := by
  cases chosen : ts with
  | nil =>
    rw [chosen] at work trace
    exact ⟨t,by rw [scope.Builder.run_loop]; simp [Stack.nil work],trace,tables,dir⟩
  | cons x tail =>
    rw [chosen] at work trace
    obtain ⟨r,pop,stack⟩ := Stack.pop work
    have allowed := space.next start data read trace credit
    obtain ⟨u,z,ys,reuse,step,tabs,d,ready,ev⟩ := event_once allowed tables dir stack
    have kept := credit.after space.heads (trace.keys (first_keys p read)) ev reuse
    obtain ⟨v,run,ok,vt,vd⟩ :=
      run_once space start data read (.next trace ev) kept tabs d ready
    refine ⟨v,?_,ok,vt,vd⟩
    rw [scope.Builder.run_loop,pop,bind_ok]
    simp [step,run]
termination_by (rooms t,total charge ts)
decreasing_by subst ts; exact consumes ev

end RustM4.Ownership
