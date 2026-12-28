import Proofs.M4.Batch

/-! Termination of a scan uses the actual remaining frontier, independently
of how much work is available for any one component classification. -/

namespace RustM4.Support

open Aeneas.Std katlang_kernel

variable {d : Domain} {p : Policy} {env : scope.Scopes} {sys : signature.System}
variable {g : graph.Graph} {s : Reading} {t : Frontier} {m : budget.Meter} {xs : SearchSpace}

set_option maxHeartbeats 1300000 in
theorem scan_loop (c : Classifies p d env sys) (start : p.ready g s)
    (batch : Batch p d t xs) (w : Usize) (m : budget.Meter) :
    ∃ ans h r clock u, signature.search.Domain.step_loop t d.positions d.keys d.links g env sys s m w =
      .ok (ans,h,r,clock,u) ∧ Finished p d xs ans h r clock u := by
  generalize eq : mass xs = cost
  induction cost using Nat.strongRecOn generalizing xs g s t m with
  | ind cost ih =>
    rw [signature.search.Domain.step_loop.eq_def]
    cases xs with
    | nil =>
      have empty : signature.search.Frontier.pop t = .ok (none,t) := by
        simp [signature.search.Frontier.pop,batch.stack.nil]
      exact ⟨none,g,s,m,t,by simp [empty],by
        exact ⟨fun _ => rfl,fun _ => ⟨start,[],batch,.empty,by simp⟩⟩⟩
    | cons a xs =>
      obtain ⟨pop,get,prior,stack⟩ := Support.pop batch.stack
      have back := prior.trans batch.prior
      obtain ⟨paid,clock,spendAt,status,_⟩ := spend m (core.num.Usize.saturating_add w 1#usize)
      cases paid
      · have stop : clock.failure ≠ none := fun h => by simp [h] at status
        exact ⟨none,g,s,clock,pop,by simp [get,lift,spendAt],failed stop rfl⟩
      have allowed : clock.failure = none := Option.isNone_iff_eq_none.mp status.symm
      obtain ⟨v,r,h,b,install,_,classed,after⟩ := classify c start
        (a := a) (fun v ext => batch.narrow v ((front_entry a xs v).mpr (.inl ext))) batch.shape.1 allowed
      by_cases good : b.failure = none
      · obtain ⟨ready,bounds,cert,computed⟩ := after good
        obtain ⟨ans,u,ys,decision,same,access,progress⟩ := transition
          (links := alloc.vec.Vec.deref d.links) (a := a) (goal := p.goal) (s := r)
          stack (by simpa using batch.shape) batch.separate (by simpa using bounds)
          (by simpa using c.small) (by simpa [back] using cert)
        simp at progress
        have decrease : mass ys < cost := progress.decreases.trans_eq eq
        have fresh : Batch p d u ys := by
          refine ⟨same.trans back,access,progress.width,?_,
            fun v h => batch.narrow v (progress.refines v h)⟩
          cases ans with
          | none => exact progress.distinct
          | some item => exact (List.pairwise_cons.mp progress.distinct).2
        cases ans with
        | none =>
          obtain ⟨z,f,q,endAt,last,run,ok⟩ := ih _ decrease ready fresh b rfl
          refine ⟨z,f,q,endAt,last,?_,skip progress ok⟩
          simp [get,lift,spendAt,install,classed,good,decision,run]
        | some answer =>
          have sameItem : a = answer := Option.some.inj (progress.emitted _ rfl).1
          subst answer
          refine ⟨some a,h,r,b,u,?_,found progress fresh ready good computed⟩
          simp [get,lift,spendAt,install,classed,good,decision]
      · refine ⟨none,h,r,b,pop,?_,failed good rfl⟩
        cases err : b.failure with
        | none => contradiction
        | some x => simp [get,lift,spendAt,install,classed,err]

theorem scan (c : Classifies p d env sys) (start : p.ready g s)
    (batch : Batch p d t xs) (m : budget.Meter) :
    ∃ ans h r clock u, signature.search.Domain.step d g env sys s m t =
      .ok (ans,h,r,clock,u) ∧ Finished p d xs ans h r clock u := by
  let width := core.num.Usize.saturating_add (alloc.vec.Vec.len d.links) (alloc.vec.Vec.len d.keys)
  simpa [signature.search.Domain.step,lift,width] using scan_loop c start batch width m

end RustM4.Support
