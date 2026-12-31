import Proofs.M4.Stack

/-! Entering a body queues its written output and then its opens. Each
call pushes from the last node to the first, so the visits leave the
stack in written order, above the work already there. The nodes may
repeat and need not be readable. -/

namespace RustM4.Clauses

open Aeneas.Std katlang_kernel materialization.copy

/-- The index is the number of nodes still to queue. -/
private theorem queue (ns : Slice graph.Node) {k : Nat} {c : Copies}
    {xs : List materialization.copy.Task} {i : Usize} (eq : i.val = k)
    (inside : k ≤ ns.val.length) (work : Stack c.work xs)
    (space : xs.length + k ≤ Usize.max) :
    ∃ w, Copies.rows_loop c ns i = .ok {c with work := w} ∧
      Stack w ((ns.val.take k).map materialization.copy.Task.Visit ++ xs) := by
  induction k generalizing c xs i with
  | zero =>
    refine ⟨c.work,?_,by simpa using work⟩
    rw [Copies.rows_loop,ite_eq_right (by simp [UScalar.lt_equiv,eq])]
  | succ k ih =>
    have lt : k < ns.val.length := by omega
    have dec : (core.num.Usize.saturating_sub i 1#usize).val = k := by
      simp [RustM3.sub_val,eq]
    obtain ⟨p,put,queued⟩ := work.push (.Visit ns.val[k]) (by omega)
    obtain ⟨w,run,after⟩ := ih (c := {c with work := p}) dec (by omega) queued
      (by simp only [List.length_cons]; omega)
    refine ⟨w,?_,?_⟩
    · rw [Copies.rows_loop,ite_eq_left (by simp [UScalar.lt_equiv,eq])]
      simp only [lift,bind_ok,fetch,dec,List.getElem?_eq_getElem lt,put]
      exact run
    · rw [List.take_succ_eq_append_getElem lt]
      simpa only [List.map_append,List.map_singleton,List.append_assoc,
        List.singleton_append] using after

/-- Queueing a stored bundle always returns. Only the stack changes,
and it needs room for exactly the nodes of the bundle. -/
theorem source_copy_rows {g : graph.Graph} {r : graph.Rows} {v : alloc.vec.Vec graph.Node}
    {c : Copies} {xs : List materialization.copy.Task}
    (read : g.rows.val[r.val]? = some v)
    (work : Stack c.work xs)
    (space : xs.length + v.val.length ≤ Usize.max) :
    ∃ w, Copies.rows c g r = .ok {c with work := w} ∧
      Stack w (v.val.map materialization.copy.Task.Visit ++ xs) := by
  have items : graph.Graph.bundle_items g r = .ok (alloc.vec.Vec.deref v) := by
    unfold graph.Graph.bundle_items
    simp [fetch,read]
  unfold Copies.rows
  rw [items,bind_ok]
  simpa using queue (alloc.vec.Vec.deref v) (i := Slice.len (alloc.vec.Vec.deref v))
    (k := v.val.length) (by simp) (by simp) work space

end RustM4.Clauses
