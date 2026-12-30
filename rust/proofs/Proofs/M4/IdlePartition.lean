import Proofs.M4.IdleQueue
import Proofs.M4.Stack

/-! No equation keys induce no vertices or edges. Establish both
passes of graph construction, the depth-first traversal and the
partition returned by the generated component finder. -/

namespace RustM4.Configured.Idle

open Aeneas.Std katlang_kernel RustM2

variable {g : graph.Graph} {s : scope.Scopes} {f v : «structure».Facts}
  {l : «structure».solve.Layers} {m : budget.Meter}

open signature.components

theorem end_vec (α : Type) :
    Rest ⟨alloc.vec.Vec.deref (alloc.vec.Vec.new α),0⟩ [] := by simp [Rest]

theorem end_index (α : Type) :
    let it : Cursor α := ⟨⟨alloc.vec.Vec.deref (alloc.vec.Vec.new α),0⟩,0#usize⟩
    core.iter.adapters.enumerate.IteratorEnumerate.next
      (core.iter.traits.iterator.IteratorSliceIter α) it = .ok (none,it) :=
  last (end_vec α)

abbrev noKeys := alloc.vec.Vec.deref (alloc.vec.Vec.new signature.Key)

theorem domain (sys : signature.System) :
    ∃ d, Domain.of sys noKeys = .ok d ∧ d.keys = alloc.vec.Vec.new _ := by
  simp only [Domain.of,noKeys,scope.Index.new,catalog.Catalog.new,core.slice.Slice.iter,
    core.iter.traits.iterator.Iterator.enumerate.trait_default,
    core.iter.traits.iterator.Iterator.enumerate.default,bind_ok,
    SharedSlice.Insts.CoreIterTraitsCollectIntoIteratorSharedIter.into_iter]
  rw [Domain.of_loop0,end_index signature.Key]
  simp only [bind_ok,uncurry_apply_pair]
  rw [Domain.of_loop1,exhausted (end_vec signature.Key)]
  simp

theorem adjacency : Edges.new noKeys = .ok ⟨alloc.vec.Vec.new _⟩ := by
  simp only [Edges.new,SharedSlice.Insts.CoreIterTraitsCollectIntoIteratorSharedIter.into_iter,
    bind_ok,noKeys]
  rw [Edges.new_loop,exhausted (end_vec signature.Key)]
  simp

theorem edges {d : Domain} (nil : d.keys = alloc.vec.Vec.new _)
    (sys : signature.System) (flags : Slice Bool) (choice : Bool) :
    Domain.edges d sys flags choice = .ok ⟨alloc.vec.Vec.new _⟩ := by
  simp only [Domain.edges,nil,adjacency,bind_ok,core.slice.Slice.iter,
    core.iter.traits.iterator.Iterator.enumerate.trait_default,
    core.iter.traits.iterator.Iterator.enumerate.default]
  rw [Domain.edges_loop0,end_index signature.Key]
  simp only [bind_ok,uncurry_apply_pair]
  rw [Domain.edges_loop1,end_index (Vec Usize)]
  simp

theorem start_dfs :
    ∃ w, Dfs.new noKeys = .ok w ∧ w.vertices = alloc.vec.Vec.new _ ∧ w.groups = 0#usize := by
  obtain ⟨_,init,_⟩ := Stack.fresh Usize
  obtain ⟨_,beginAt,_⟩ := Stack.fresh signature.components.Step
  simp only [Dfs.new,SharedSlice.Insts.CoreIterTraitsCollectIntoIteratorSharedIter.into_iter,
    bind_ok,noKeys,init,beginAt]
  rw [Dfs.new_loop,exhausted (end_vec signature.Key)]
  simp

theorem partition {d : Domain} (nil : d.keys = alloc.vec.Vec.new _)
    (sys : signature.System) (flags : Slice Bool) (choice : Bool) :
    ∃ p, Domain.groups d sys flags choice = .ok p ∧ p.groups = alloc.vec.Vec.new _ := by
  obtain ⟨w,init,vertices,count⟩ := start_dfs
  simp only [Domain.groups,edges nil,nil,init,bind_ok,core.slice.Slice.iter,
    core.iter.traits.iterator.Iterator.enumerate.trait_default,
    core.iter.traits.iterator.Iterator.enumerate.default]
  rw [Domain.groups_loop,end_index signature.Key]
  simp only [bind_ok,uncurry_apply_pair,Dfs.collect,scope.Index.new,catalog.Catalog.new,
    core.slice.Slice.iter,core.iter.traits.iterator.Iterator.enumerate.trait_default,
    core.iter.traits.iterator.Iterator.enumerate.default]
  rw [Dfs.collect_loop0]
  simp [count,vertices]
  rw [Dfs.collect_loop1,end_index signature.components.Vertex]
  simp

end RustM4.Configured.Idle
