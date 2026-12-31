import Proofs.M4.Index

/-! A copied body or expression names its rows through a new bundle. The
loop looks up one stored item at a time and keeps the written order. An
item without a copy stays as it is, so each lookup returns for any aligned
index. Repeated items stay repeated. Only the zero handle passes through.
Every other handle takes one new bundle, even when the old one is empty. -/

namespace RustM4.Clauses

open Aeneas.Std katlang_kernel RustM2 materialization.copy

namespace SourceCopyBundle

/-- An aligned index answers for every handle, whether or not it has a copy. -/
private theorem answer {c : Copies} (aligned : Ownership.Aligned c.nodes) (n : graph.Node) :
    ∃ m, Copies.node c n = .ok m := by
  obtain ⟨found,get,_⟩ := Ownership.indexed aligned n 0#usize
  change ∃ m, Aeneas.Std.bind (scope.Index.get c.nodes n 0#usize) _ = .ok m
  rw [get,bind_ok]
  cases found <;> exact ⟨_,rfl⟩

/-- The loop appends one answer for each item that is left. The items it
reads already fit in one vector, so there is room for every push. -/
private theorem loop {c : Copies} (aligned : Ownership.Aligned c.nodes)
    {it : Iter graph.Node} {xs : List graph.Node} {v : Vec graph.Node}
    (rest : Rest it xs) (size : v.val.length + xs.length ≤ Usize.max) :
    ∃ w ys, Copies.bundle_loop it c v = .ok w ∧ w.val = v.val ++ ys ∧
      List.Forall₂ (fun x y => Copies.node c x = .ok y) xs ys := by
  induction xs generalizing it v with
  | nil => exact ⟨v,[],by rw [Copies.bundle_loop,exhausted rest,bind_ok]; rfl,by simp,.nil⟩
  | cons x xs ih =>
    obtain ⟨j,next,tail⟩ := more rest
    obtain ⟨y,copy⟩ := answer aligned x
    rw [List.length_cons] at size
    obtain ⟨u,put,eq⟩ := RustM2.push v y (by omega)
    obtain ⟨w,ys,run,out,all⟩ := ih tail (v := u) (by simp [eq]; omega)
    refine ⟨w,y::ys,?_,by simp [out,eq],.cons copy all⟩
    rw [Copies.bundle_loop,next,bind_ok]
    simp only [uncurry_apply_pair,copy,put,bind_ok,run]

end SourceCopyBundle

/-- Copying a bundle returns for every aligned index. Zero gives back the
same handle and graph and asks for nothing. Any other handle needs a stored
bundle and room for one more. The result is then the next free handle, and
the graph gains exactly one bundle, the answers for the old items in order. -/
theorem source_copy_bundle {g : graph.Graph} {r : graph.Rows} {c : Copies}
    (aligned : Ownership.Aligned c.nodes)
    (read : r ≠ 0#usize → ∃ ns, g.rows.val[r.val]? = some ns)
    (room : r ≠ 0#usize → g.rows.val.length < Usize.max) :
    ∃ k h, Copies.bundle c g r = .ok (k,h) ∧
      ((r = 0#usize ∧ k = r ∧ h = g) ∨
       (r ≠ 0#usize ∧ k.val = g.rows.val.length ∧ h = {g with rows := h.rows} ∧
        ∃ old ns, g.rows.val[r.val]? = some old ∧
          h.rows.val = g.rows.val ++ [ns] ∧
          List.Forall₂ (fun x y => Copies.node c x = .ok y) old.val ns.val)) := by
  by_cases zero : r = 0#usize
  · exact ⟨r,g,ite_eq_left zero,.inl ⟨zero,rfl,rfl⟩⟩
  obtain ⟨old,get⟩ := read zero
  have source : graph.Graph.bundle_items g r = .ok (alloc.vec.Vec.deref old) := by
    change Aeneas.Std.bind (core.slice.Slice.get _ (alloc.vec.Vec.deref g.rows) r) _ = _
    rw [fetch,deref_val,get,bind_ok]
  have start := rest_start (alloc.vec.Vec.deref old)
  rw [deref_val] at start
  obtain ⟨ns,ys,run,out,all⟩ := SourceCopyBundle.loop (v := alloc.vec.Vec.new _) aligned start
    (by simp)
  rw [new_val,List.nil_append] at out
  subst ys
  obtain ⟨rows,put,eq⟩ := RustM2.push g.rows ns (room zero)
  refine ⟨alloc.vec.Vec.len g.rows,{g with rows := rows},(ite_eq_right zero).trans ?_,
    .inr ⟨zero,by simp,rfl,old,ns,get,eq,all⟩⟩
  rw [source,bind_ok]
  change Aeneas.Std.bind (.ok (⟨alloc.vec.Vec.deref old,0⟩ : Iter _)) _ = _
  rw [bind_ok,run,bind_ok]
  change Aeneas.Std.bind (alloc.vec.Vec.push g.rows ns) _ = _
  rw [put,bind_ok]

end RustM4.Clauses
