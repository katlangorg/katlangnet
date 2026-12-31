import Proofs.M4.Builder
import Proofs.M4.RootReturns
import Proofs.M4.SourceCopyState

/-! Three steps of a copy can allocate bodies: reaching a root, entering a
body and visiting a block. All of them go through the same reach. A body
that already has a copy changes nothing. Any other body gets the next free
handle, and its new record has no properties yet. Old records and the
member table stay as they were. The proof reads a run that returned, so
the space for the new key follows from the push of the new record. Nothing
is assumed about the stored handles, the text or the pending work. -/

namespace RustM4.Clauses.CopyWalk

open Aeneas.Std katlang_kernel materialization.copy

namespace SourceCopyDestinations

open Access.Root

variable {first : Nat} {g h : graph.Graph} {c d : Copies}

/-- The bound on destinations with what the next insertion needs. The
index can be searched and has no more entries than the arena has bodies. -/
private structure Tracked (first : Nat) (g : graph.Graph) (c : Copies) : Prop where
  index : Ownership.Aligned c.bodies
  small : c.bodies.entries.val.length ≤ g.bodies.val.length
  dest : Destinations first g c

/-- Scheduling work leaves the index of bodies alone. -/
private theorem Tracked.scheduled (ok : Tracked first g c) (same : d.bodies = c.bodies) :
    Tracked first g d := by
  obtain ⟨index,small,lower,mapped⟩ := ok
  rw [← same] at index small mapped
  exact ⟨index,small,lower,mapped⟩

/-- The new index has no entry at all, so every bound holds. -/
private theorem Tracked.start (fresh : Copies.new = .ok c) :
    Tracked g.bodies.val.length g c := by
  delta Copies.new at fresh
  obtain ⟨_,made,fresh⟩ := returned fresh
  obtain ⟨_,_,fresh⟩ := returned fresh
  obtain ⟨_,_,fresh⟩ := returned fresh
  cases Result.ok_injective fresh
  obtain ⟨_,blank,index,entries,free⟩ := Ownership.empty graph.Instance
  cases Result.ok_injective (blank.symm.trans made)
  exact ⟨index,by simp [entries],le_rfl,fun i j hit => by cases (free i 0#usize j).mpr hit⟩

/-- A new key maps to the old end of the arena, where the new record goes.
That record has no properties, so it fits any member table. -/
private theorem Tracked.reach {i : graph.Instance} (ok : Tracked first g c)
    (call : Copies.reach c g i = .ok (d,h)) : Tracked first h d := by
  obtain ⟨found,read,spec⟩ := Ownership.indexed ok.index i 0#usize
  delta Copies.reach at call
  rw [read,bind_ok] at call
  cases found with
  | some =>
    cases Result.ok_injective call
    exact ok
  | none =>
    obtain ⟨⟨_,_⟩,again,call⟩ := returned call
    obtain ⟨⟨_,_⟩,store,call⟩ := returned call
    obtain ⟨_,_,call⟩ := returned call
    cases Result.ok_injective call
    delta graph.Graph.again at again
    obtain ⟨_,_,again⟩ := returned again
    obtain ⟨v,push,again⟩ := returned again
    cases Result.ok_injective again
    have grown := Host.pushedAny push
    have size : v.val.length = g.bodies.val.length + 1 := by simp [grown]
    have small := ok.small
    have space : c.bodies.entries.val.length < Usize.max := by
      have := v.property
      omega
    obtain ⟨_,_,run,index,new,entries⟩ :=
      Ownership.insert ok.index i 0#usize (alloc.vec.Vec.len g.bodies) space
    cases Result.ok_injective (run.symm.trans store)
    cases new.mpr (by rintro ⟨k,hit⟩; cases (spec k).mpr hit)
    obtain ⟨stored,keys⟩ := entries
    have lower := ok.dest.lower
    refine ⟨index,?_,?_,?_⟩
    · change _ ≤ v.val.length
      rw [stored,List.length_append,List.length_singleton]
      omega
    · change _ ≤ v.val.length
      omega
    intro k j hit
    rcases (keys k 0#usize j).mp hit with old | ⟨_,_,rfl⟩
    · obtain ⟨bound,a,get,width⟩ := ok.dest.mapped k j old
      exact ⟨bound,a,at_old ⟨_,grown.symm⟩ get,width⟩
    exact ⟨lower,_,(congrArg (·[g.bodies.val.length]?) grown).trans
      List.getElem?_concat_length,by simp⟩

/-- A module met inside a body is shared, so it gets no destination. -/
private theorem Tracked.inner {i : graph.Instance} (ok : Tracked first g c)
    (call : Copies.inner c g i = .ok (d,h)) : Tracked first h d := by
  delta Copies.inner at call
  obtain ⟨_,_,call⟩ := returned call
  dsimp only at call
  split at call
  · exact ok.reach call
  cases Result.ok_injective call
  exact ok

/-! The loops need no fact about their iterators. Each step keeps the
bound, so an actual return keeps it as well. -/

private theorem rows_loop (items : Slice graph.Node) : ∀ c i,
    Returns (fun d : Copies => d.bodies = c.bodies) (Copies.rows_loop c items i) := by
  apply Copies.rows_loop.fixpoint_induct items
    (motive := fun loop => ∀ c i, Returns (fun d : Copies => d.bodies = c.bodies) (loop c i))
  · frame_admissible
  intro loop ih c i d run
  dsimp only at run
  split at run
  · obtain ⟨_,_,run⟩ := returned run
    obtain ⟨o,_,run⟩ := returned run
    cases o with
    | none => exact ih _ _ _ run
    | some =>
      obtain ⟨w,_,run⟩ := returned run
      exact ih {c with work := w} _ _ run
  cases Result.ok_injective run
  rfl

private theorem rows {r : graph.Rows} (call : Copies.rows c g r = .ok d) :
    d.bodies = c.bodies := by
  delta Copies.rows at call
  obtain ⟨_,_,call⟩ := returned call
  exact rows_loop _ _ _ _ call

private theorem enter_loop : ∀ it c g, Tracked first g c →
    Returns (fun r : Copies × graph.Graph => Tracked first r.2 r.1)
      (Copies.enter_loop it c g) := by
  apply Copies.enter_loop.fixpoint_induct
    (motive := fun loop => ∀ it c g, Tracked first g c →
      Returns (fun r : Copies × graph.Graph => Tracked first r.2 r.1) (loop it c g))
  · frame_admissible
  intro loop ih it c g ok r run
  dsimp only at run
  obtain ⟨⟨o,_⟩,_,run⟩ := returned run
  cases o with
  | none =>
    cases Result.ok_injective run
    exact ok
  | some =>
    obtain ⟨⟨_,_⟩,step,run⟩ := returned run
    exact ih _ _ _ (ok.inner step) _ run

private theorem of_loop0 : ∀ it g c, Tracked first g c →
    Returns (fun r : graph.Graph × Copies => Tracked first r.1 r.2)
      (Copies.of_loop0 it g c) := by
  apply Copies.of_loop0.fixpoint_induct
    (motive := fun loop => ∀ it g c, Tracked first g c →
      Returns (fun r : graph.Graph × Copies => Tracked first r.1 r.2) (loop it g c))
  · frame_admissible
  intro loop ih it g c ok r run
  dsimp only at run
  obtain ⟨⟨o,_⟩,_,run⟩ := returned run
  cases o with
  | none =>
    cases Result.ok_injective run
    exact ok
  | some =>
    obtain ⟨⟨_,_⟩,step,run⟩ := returned run
    exact ih _ _ _ (ok.reach step) _ run

private theorem Tracked.enter {text : Slice materialization.Original} {i : graph.Instance}
    (ok : Tracked first g c) (call : Copies.enter c g text i = .ok (d,h)) :
    Tracked first h d := by
  delta Copies.enter at call
  obtain ⟨_,_,call⟩ := returned call
  obtain ⟨_,_,call⟩ := returned call
  obtain ⟨_,output,call⟩ := returned call
  obtain ⟨_,opens,call⟩ := returned call
  obtain ⟨_,_,call⟩ := returned call
  obtain ⟨_,_,call⟩ := returned call
  have same := (rows opens).trans (rows output)
  exact enter_loop _ _ _ (ok.scheduled same) _ call

/-- A block reaches the body that it holds. Every other term schedules its
operands, and that changes the pending work alone. -/
private theorem Tracked.visit {n : graph.Node} (ok : Tracked first g c)
    (call : Copies.visit c g n = .ok (d,h)) : Tracked first h d := by
  delta Copies.visit at call
  obtain ⟨o,_,call⟩ := returned call
  cases o with
  | some =>
    cases Result.ok_injective call
    exact ok
  | none =>
    obtain ⟨w,_,call⟩ := returned call
    obtain ⟨⟨t,_,_⟩,_,call⟩ := returned call
    cases t with
    | Block => exact (ok.scheduled (d := {c with work := w}) rfl).inner call
    | _ =>
      obtain ⟨_,_,call⟩ := returned call
      cases Result.ok_injective call
      exact ok.scheduled rfl

end SourceCopyDestinations

open SourceCopyDestinations

/-- Every step that can allocate a body keeps each mapped handle in the new
suffix, with a stored record whose properties fit the member table. -/
theorem source_copy_destinations : Allocations where
  roots fresh run := (of_loop0 _ _ _ (.start fresh) _ run).dest
  enter ok before run := (Tracked.enter ⟨ok.bodies,ok.small,before⟩ run).dest
  visit ok before run := (Tracked.visit ⟨ok.bodies,ok.small,before⟩ run).dest

end RustM4.Clauses.CopyWalk
