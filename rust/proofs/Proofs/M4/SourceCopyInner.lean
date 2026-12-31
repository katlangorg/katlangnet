import Proofs.M4.SourceCopyReach
import Proofs.M4.SourceCopyLeave

/-! Reaching a root always consults the copy index. At a nested body
a module is already a shared unit. Only the other bodies use reach.
Each fresh key accounts for one queued task and one new body. -/

namespace RustM4.Clauses

open Aeneas.Std katlang_kernel materialization.copy

structure CopyState (g : graph.Graph) (c : Copies) : Prop extends CopyIndex g c where
  small : c.bodies.entries.val.length ≤ g.bodies.val.length
  targets : ∀ i j, Ownership.Entry c.bodies i 0#usize j → j.val < g.bodies.val.length

structure Enqueued (g : graph.Graph) (c : Copies) (h : graph.Graph) (d : Copies)
    (xs : List materialization.copy.Task) (added : List graph.Instance) : Prop where
  ok : CopyState h d
  frame : h = {g with bodies := h.bodies}
  table : d = {c with bodies := d.bodies,work := d.work}
  prefixBefore : g.bodies.val <+: h.bodies.val
  size : h.bodies.val.length = g.bodies.val.length + added.length
  pending : Stack d.work (added.reverse.map materialization.copy.Task.Body ++ xs)
  old : ∀ i j, Ownership.Entry c.bodies i 0#usize j → Ownership.Entry d.bodies i 0#usize j
  fresh : ∀ i ∈ added, (¬∃ j, Ownership.Entry c.bodies i 0#usize j) ∧
    ∃ j, Ownership.Entry d.bodies i 0#usize j

variable {g h : graph.Graph} {c d : Copies} {xs : List materialization.copy.Task}
  {a : graph.Algorithm} {i : graph.Instance}

theorem Enqueued.same (ok : CopyState g c) (work : Stack c.work xs) :
    Enqueued g c g c xs [] :=
  ⟨ok,rfl,rfl,List.prefix_refl _,rfl,work,fun _ _ h => h,by simp⟩

theorem reach_body (ok : CopyState g c) (work : Stack c.work xs)
    (read : g.bodies.val[i.val]? = some a)
    (room : g.bodies.val.length < Usize.max) (tasks : xs.length < Usize.max) :
    ∃ d h js, Copies.reach c g i = .ok (d,h) ∧ Enqueued g c h d xs js ∧
      js.Sublist [i] ∧ ∃ j, Ownership.Entry d.bodies i 0#usize j := by
  obtain ⟨d,h,call,aligned,small,hit | miss⟩ :=
    source_copy_reach ok.bodies work read ok.small room tasks
  · obtain ⟨rfl,rfl,found⟩ := hit
    exact ⟨_,_,[],call,.same ok work,List.nil_sublist _,found⟩
  obtain ⟨absent,table,stack,frame,append,entries⟩ := miss
  have found : ∃ j, Ownership.Entry d.bodies i 0#usize j :=
    ⟨_,(entries _ _ _).mpr (.inr ⟨rfl,rfl,rfl⟩)⟩
  have state : CopyState h d := by
    refine ⟨?_,small,?_⟩
    · rw [table,frame]
      exact ⟨ok.nodes,aligned,ok.unique,ok.pairs⟩
    intro x j get
    rw [append,List.length_append,List.length_singleton]
    rcases (entries _ _ _).mp get with old | ⟨_,_,rfl⟩
    · exact lt_trans (ok.targets x j old) (Nat.lt_succ_self _)
    exact Nat.lt_succ_self _
  refine ⟨d,h,[i],call,⟨state,frame,table,⟨_,append.symm⟩,by simp [append],stack,
    fun x j get => (entries x _ j).mpr (.inl get),?_⟩,.refl _,found⟩
  intro x mem
  cases List.mem_singleton.mp mem
  exact ⟨absent,found⟩

theorem inner_body (ok : CopyState g c) (work : Stack c.work xs)
    (read : g.bodies.val[i.val]? = some a)
    (room : g.bodies.val.length < Usize.max) (tasks : xs.length < Usize.max) :
    ∃ d h js, Copies.inner c g i = .ok (d,h) ∧ Enqueued g c h d xs js ∧
      js.Sublist [i] ∧ (a.module = none → ∃ j, Ownership.Entry d.bodies i 0#usize j) := by
  have get : graph.Graph.body g i = .ok a := by
    simp [graph.Graph.body,fetch,RustM2.deref_val,read]
  rw [Copies.inner,get,bind_ok]
  cases flag : a.module with
  | none =>
    obtain ⟨d,h,js,call,step,subset,found⟩ := reach_body ok work read room tasks
    exact ⟨d,h,js,call,step,subset,fun _ => found⟩
  | some => exact ⟨_,_,[],rfl,.same ok work,List.nil_sublist _,by simp⟩

end RustM4.Clauses
