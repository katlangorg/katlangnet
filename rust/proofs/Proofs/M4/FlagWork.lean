import Proofs.M4.FlagExpressions

/-! Termination of the real propagation loop, including repeated
marks, cycles and forwarding to all readers. A pop strictly reduces
the sum of remaining first visits and outstanding stack allowance. -/

namespace RustM4.FixedMiss

open Aeneas.Std katlang_kernel Ownership RustM2 scope.deferred

variable {g : graph.Graph} {s : scope.Scopes} {c : Clause} {xs : List Mark}
  {used due k rank : Nat} {policy : budget.Policy}

theorem propagate (routes : Routes g s) (q : Queue g c xs used due)
    (marks : Unmarked s k) (room : due ≤ Usize.max) (space : used + k ≤ Usize.max)
    (measure : due + k = rank) :
    ∃ t, Scopes.inspect_loop1 s g c = .ok t := by
  induction rank using Nat.strong_induction_on generalizing s c xs used due k with
  | ind rank ih =>
    rw [Scopes.inspect_loop1]
    cases xs with
    | nil =>
      simp [Stack.nil q.stack]
    | cons x rest =>
      obtain ⟨p,pop,valid,pos,after⟩ := q.pop
      have step {op} (next : Advances g used (due-1) k op) :
          ∃ t, Aeneas.Std.bind op (fun pair => Scopes.inspect_loop1 pair.2 g pair.1) = .ok t := by
        obtain ⟨v,u,ys,a,b,j,call,ok,queue,left,paid,bound,less⟩ := next
        obtain ⟨t,run⟩ := ih (b+j) (by omega) ok queue left (by omega) (by omega) rfl
        exact ⟨t,by rw [call,bind_ok]; exact run⟩
      simp only [pop,bind_ok,uncurry_apply_pair]
      cases x with
      | Body i => exact step (after.body routes marks (by omega) space (i := i) valid)
      | Expression n => exact step (after.expression routes marks (by omega) space n)

theorem work_scan (routes : Routes g s) (seed : Seeded c g.nodes.val.length Usize.max)
    (clear : Configured.Absent.initialFailure g policy = none) :
    ∃ t, Scopes.inspect_loop1 s g c = .ok t := by
  obtain ⟨_,q⟩ := queue_start seed
  have cap := (Configured.Absent.clear_limits clear).2
  have := RustM3.Driver.platform
  simp only [Configured.Excess,Configured.bytes,HostRules.nodeUnits] at cap
  exact propagate routes q routes.unmarked (by omega) (by omega) rfl

theorem inspection {p root} (links : Edges g) (safe : Configured.Absent.Readable g)
    (listed : SourceImage.PropertyOwners.Listed g)
    (origin : Completion.ScopeOrigins g p root s) (room : StackSpace g)
    (clear : Configured.Absent.initialFailure g policy = none) (d : graph.Name) :
    ∃ v, Scopes.inspect s g d = .ok v ∧ Deferred.Preserved s v ∧
      ∃ start t c u, Clause.new = .ok start ∧
        Scopes.inspect_loop0 s g d start 0#usize = .ok (seeded t c) ∧
        Scopes.inspect_loop1 t g c = .ok u ∧ Classified g u v u.order.val := by
  obtain ⟨_,_,_,fresh,scan,same,routes,seed⟩ :=
    seed_scan links safe (Routes.origins listed origin) origin room d
  obtain ⟨u,work⟩ := work_scan routes seed clear
  obtain ⟨v,run,ok,classified⟩ := finish origin fresh scan same work
  exact ⟨v,run,ok,_,_,_,u,fresh,scan,work,classified⟩

end RustM4.FixedMiss
