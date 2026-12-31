import Proofs.M4.Iteration

/-! The submitted fork copies complete slices at their own lengths.
These are the actual prefix and nested-table loops. Both return all
their elements, including the empty rows that use no link units. -/

namespace RustM4.Clauses

open Aeneas.Std katlang_kernel RustM2

variable {α : Type}

private theorem copy_loop {it : Iter α} {xs : List α} {v : Vec α}
    (tail : Rest it xs) (space : v.val.length + xs.length ≤ Usize.max) :
    ∃ w, materialization.prefix_loop it v = .ok w ∧ w.val = v.val ++ xs := by
  induction xs generalizing it v with
  | nil =>
    rw [materialization.prefix_loop,exhausted tail,bind_ok]
    exact ⟨_,rfl,by simp⟩
  | cons x xs ih =>
    obtain ⟨j,get,rest⟩ := RustM2.more tail
    rw [List.length_cons] at space
    obtain ⟨u,put,eq⟩ := RustM2.push v x (by omega)
    obtain ⟨w,run,same⟩ := ih (v := u) rest (by simp [eq]; omega)
    rw [materialization.prefix_loop,get,bind_ok]
    simp only [uncurry_apply_pair,put,bind_ok]
    exact ⟨w,run,by simp [same,eq]⟩

theorem copy_prefix (inst : core.marker.Copy α) (s : Slice α) (n : Usize)
    (bound : n.val ≤ s.val.length) :
    ∃ w, materialization.prefix inst s n = .ok w ∧ w.val = s.val.take n.val := by
  obtain ⟨items,get,eq⟩ := readRange s (lo := 0#usize) (by simp) bound
  obtain ⟨w,run,same⟩ :=
    copy_loop (v := alloc.vec.Vec.new α) (rest_start items) (by simp)
  refine ⟨w,?_,by simp [same,eq]⟩
  simp only [materialization.prefix,get,bind_ok,
    SharedSlice.Insts.CoreIterTraitsCollectIntoIteratorSharedIter.into_iter]
  exact run

theorem copy_all (inst : core.marker.Copy α) (v : Vec α) :
    materialization.prefix inst (alloc.vec.Vec.deref v) (alloc.vec.Vec.len v) = .ok v := by
  obtain ⟨w,run,same⟩ :=
    copy_prefix inst (alloc.vec.Vec.deref v) (alloc.vec.Vec.len v) (by simp)
  exact run.trans (congrArg Result.ok (alloc.vec.Vec.ext w v (by simpa using same)))

private theorem table_loop (inst : core.marker.Copy α) {it : Iter (Vec α)}
    {xs : List (Vec α)} {v : Vec (Vec α)}
    (tail : Rest it xs) (space : v.val.length + xs.length ≤ Usize.max) :
    ∃ w, materialization.table_loop inst it v = .ok w ∧ w.val = v.val ++ xs := by
  induction xs generalizing it v with
  | nil =>
    rw [materialization.table_loop,exhausted tail,bind_ok]
    exact ⟨_,rfl,by simp⟩
  | cons x xs ih =>
    obtain ⟨j,get,rest⟩ := RustM2.more tail
    rw [List.length_cons] at space
    obtain ⟨u,put,eq⟩ := RustM2.push v x (by omega)
    obtain ⟨w,run,same⟩ := ih (v := u) rest (by simp [eq]; omega)
    rw [materialization.table_loop,get,bind_ok]
    simp only [uncurry_apply_pair,copy_all,put,bind_ok]
    exact ⟨w,run,by simp [same,eq]⟩

theorem copy_table (inst : core.marker.Copy α) (v : Vec (Vec α)) :
    materialization.table inst (alloc.vec.Vec.deref v) (alloc.vec.Vec.len v) = .ok v := by
  obtain ⟨items,get,eq⟩ := readRange (alloc.vec.Vec.deref v)
    (lo := 0#usize) (hi := alloc.vec.Vec.len v) (by simp) (by simp)
  obtain ⟨w,run,same⟩ :=
    table_loop inst (v := alloc.vec.Vec.new (Vec α)) (rest_start items) (by simp)
  have equal := alloc.vec.Vec.ext w v (by simp [same,eq])
  simp only [materialization.table,get,bind_ok,
    SharedSlice.Insts.CoreIterTraitsCollectIntoIteratorSharedIter.into_iter]
  exact run.trans (congrArg Result.ok equal)

theorem fork_tables {g h : graph.Graph} (run : graph.Graph.fork g = .ok h) :
    h.levels = g.levels ∧ h.nodes = g.nodes ∧ h.rows = g.rows ∧
    h.links = g.links ∧ h.patterns = g.patterns ∧ h.members = g.members := by
  rw [graph.Graph.fork] at run
  obtain ⟨_,_,run⟩ := returned run
  obtain ⟨_,_,run⟩ := returned run
  obtain ⟨_,_,run⟩ := returned run
  obtain ⟨_,_,run⟩ := returned run
  obtain ⟨_,_,run⟩ := returned run
  simp only [copy_all,copy_table,bind_ok] at run
  cases Result.ok_injective run
  exact ⟨rfl,rfl,rfl,rfl,rfl,rfl⟩

end RustM4.Clauses
