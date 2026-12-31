import Proofs.M4.SourceCopyStarts

/-! Termination of the production copy stack. Count jobs on the
stack and the reserved work of bodies that have not yet been reached.
The measure can fall even when a step pushes more than it pops. -/

namespace RustM4.Clauses.CopyWalk

open Aeneas.Std katlang_kernel materialization.copy

variable {a g : graph.Graph} {text : Slice materialization.Original}
  {b : Budget a text} {c : Copies} {xs : List Step} {unpaid : List graph.Instance}

private theorem drain (places : Allocations) (state : State b g c xs unpaid)
    (stack : Stack c.work xs) (room : Room g (remaining b xs unpaid)) :
    ∃ h, ∃ d : Copies, Copies.of_loop1 g text c =
      .ok (h,d.bodies,d.nodes,d.pairs,d.work) ∧ CopyState h d ∧ Retained a h := by
  generalize count : remaining b xs unpaid = due
  induction due using Nat.strongRecOn generalizing g c xs unpaid with
  | ind due ih =>
    rw [Copies.of_loop1]
    cases xs with
    | nil =>
      exact ⟨g,c,by simp only [Stack.nil stack,bind_ok,uncurry_apply_pair],state.ok,state.kept⟩
    | cons x xs =>
      obtain ⟨w,pop,tail⟩ := Stack.pop stack
      have prior := state.pop w
      have first := state.known x List.mem_cons_self
      have again (d : Copies) (h : graph.Graph) (step : Next b h d (remaining b (x :: xs) unpaid)) :
          ∃ t, ∃ z : Copies, Copies.of_loop1 h text d =
            .ok (t,z.bodies,z.nodes,z.pairs,z.work) ∧ CopyState t z ∧ Retained a t := by
        obtain ⟨ys,left,work,next,space,less⟩ := step
        rw [count] at less
        exact ih _ less next work space rfl
      rw [pop,bind_ok]
      cases x with
      | Body i =>
        obtain ⟨d,h,call,step⟩ := enter_job (i := i) places prior tail first room
        simp only [uncurry_apply_pair,call,bind_ok]
        exact again d h step
      | Close i =>
        obtain ⟨d,h,call,step⟩ := close_job (i := i) prior tail first room
        simp only [uncurry_apply_pair,call,bind_ok]
        exact again d h step
      | Visit n =>
        obtain ⟨d,h,call,step⟩ := visit_job (n := n) places prior tail first room
        simp only [uncurry_apply_pair,call,bind_ok]
        exact again d h step
      | Leave n =>
        obtain ⟨d,h,call,step⟩ := leave_job (n := n) prior tail first room
        simp only [uncurry_apply_pair,call,bind_ok]
        exact again d h step

/-- Only roots need room before the scan. After the first pass the
reserve pays for each newly scheduled body exactly once. -/
theorem copy_of (places : Allocations) {roots : Slice graph.Instance}
    (valid : roots.val ⊆ b.domain)
    (space : a.bodies.val.length + roots.val.length ≤ Usize.max)
    (room : Room a (reserve b.cost b.domain)) :
    ∃ d h, Copies.of a text roots = .ok (d,h) ∧ CopyState h d ∧ Retained a h := by
  obtain ⟨c,d,g,js,make,loop,step,subset,once,_⟩ :=
    copy_roots (roots := roots) (fun i m => b.read (.start a) i (valid m)) space
  have inside : js ⊆ b.domain := fun {_} mem => valid (subset.subset mem)
  have all : Covered c b.domain b.domain := fun _ m => .inl m
  obtain ⟨left,paid,_,eq⟩ := transfer b.cost all step inside once
  have initial : State b g d (js.reverse.map materialization.copy.Task.Body ++ []) left := by
    refine ⟨step.ok,(Retained.start a).enqueued step,places.roots make loop,paid,?_⟩
    intro x m
    rw [List.append_nil] at m
    obtain ⟨i,rev,rfl⟩ := List.mem_map.mp m
    have mem := List.mem_reverse.mp rev
    exact ⟨inside mem,(step.fresh i mem).2⟩
  have available := room.queue step (q := remaining b (js.reverse.map materialization.copy.Task.Body ++ []) left)
    (by simpa only [remaining,work,List.map_nil,List.sum_nil,Nat.add_zero] using eq.le)
  obtain ⟨h,z,finish,ok,kept⟩ := drain places initial step.pending available
  refine ⟨z,h,?_,ok,kept⟩
  simp only [Copies.of,make,bind_ok,
    SharedSlice.Insts.CoreIterTraitsCollectIntoIteratorSharedIter.into_iter,loop,uncurry_apply_pair,finish]

end RustM4.Clauses.CopyWalk
