import Proofs.M4.ScopeRun
import Proofs.M4.EagerScope
import Proofs.M4.OriginQueries

/-! Eager construction from static space bounds. The returned
chains have the same origins and registered declarations as in
the general theorem for a graph allowing every abstract prefix. -/

namespace RustM4.Ownership

open Aeneas.Std katlang_kernel

variable {g : graph.Graph} {p : prelude.Prelude}
  {a base math : graph.Algorithm} {i : graph.Instance} {cost : Nat → Nat}

theorem TraversalSpace.indexed (space : TraversalSpace g cost)
    (data : Outer g p base math) (read : g.bodies.val[i.val]? = some a)
    (eager : ∀ b ∈ g.bodies.val, b.pending = false) :
    ∃ t, scope.build g p (some i) = .ok t ∧ Tables t ∧ Directory g t ∧
      Completion.ScopeOrigins g p (some i) t ∧ Queries g t ∧
      t.regions.val = [] ∧ t.inferred.entries.val = [] := by
  obtain ⟨s,w,init,_,pending,run⟩ := start data read
  obtain ⟨t,done,events,tabs,dir⟩ :=
    run_once space init.initial data read .refl init.initial.credit init.tables init.directory pending
  obtain ⟨⟨h,rank⟩,regions,size,index⟩ := following events (init.forest data) eager
  have empty := regions.trans init.regions
  refine ⟨t,?_,tabs,dir,?_,?_,empty,by rw [index,init.inferred]⟩
  · simp [run,done,inspected,alloc.vec.Vec.is_empty,alloc.vec.Vec.length,empty]
  · exact ⟨base,math,s,t,data,init.initial,init.names,init.inferred,init.directory,
      ⟨a,read,events⟩,rfl,rfl,rfl,rfl,rfl,rfl,rfl,(Deferred.Preserved.refl t).flags⟩
  exact fun _ inj mode j bound n =>
    resolved tabs.binders tabs.promotions tabs.properties inj rank.ranked mode j
      (by rwa [size,init.size]) n

theorem TraversalSpace.build (space : TraversalSpace g cost)
    (data : Outer g p base math) (read : g.bodies.val[i.val]? = some a)
    (eager : ∀ b ∈ g.bodies.val, b.pending = false) :
    ∃ t, scope.build g p (some i) = .ok t ∧ Directory g t ∧
      Completion.ScopeOrigins g p (some i) t ∧ Queries g t ∧
      t.regions.val = [] ∧ t.inferred.entries.val = [] := by
  obtain ⟨s,call,_,record⟩ := space.indexed data read eager
  exact ⟨s,call,record⟩

end RustM4.Ownership
