import Proofs.M4.Place

/-! Termination of the record allocation on every vector, including
the internal unpacking signature and captures with prior records. -/

namespace RustM4.Heads

open Aeneas.Std katlang_kernel RustM2

private theorem fixed {v : Vec graph.Pattern} (id i : Usize) {q : graph.Pattern}
    (read : v.val[i.val]? = some q) :
    ∃ a, graph.Graph.signature_loop v id i =
      graph.Graph.signature_loop (RustM3.write v i a) id (RustM3.Layout.inc i) ∧
        a.written = q.written ∧ a.origin = q.origin := by
  rw [graph.Graph.signature_loop]
  have changeAt : core.slice.Slice.get_mut
      (core.slice.index.SliceIndexUsizeSlice graph.Pattern) v.slice i =
      .ok (v.val[i.val]?,v.slice.set_opt i) := RustM3.update _ _
  simp [lift,alloc.vec.Vec.deref_mut,changeAt,read]
  cases kind : q.kind
  case Bind b =>
    cases slot : b.record <;> simp only [slot,bind_ok,ite_true,Bool.false_eq_true,ite_false] <;>
      exact ⟨{q with kind := _},rfl,rfl,rfl⟩
  all_goals
    simp [RustM3.write,RustM3.Layout.inc]
    exact ⟨_,rfl,rfl,rfl⟩

private theorem positions (id i : Usize) (v : Vec graph.Pattern) (before rest : List graph.Pattern)
    (shape : v.val = before ++ rest) (pos : i.val = before.length) :
    ∃ w, graph.Graph.signature_loop v id i = .ok w ∧ w.val.length = v.val.length := by
  induction rest generalizing i v before with
  | nil =>
    have last : v.val[i.val]? = none := by simp [shape,pos]
    have changeAt : core.slice.Slice.get_mut
        (core.slice.index.SliceIndexUsizeSlice graph.Pattern) v.slice i =
        .ok (v.val[i.val]?,v.slice.set_opt i) := RustM3.update _ _
    refine ⟨v,?_,rfl⟩
    rw [graph.Graph.signature_loop]
    simp [lift,alloc.vec.Vec.deref_mut,changeAt,last,RustM3.Slots.untouched]
  | cons q qs ih =>
    have read : v.val[i.val]? = some q := by simp [shape,pos]
    have more := (List.getElem?_eq_some_iff.mp read).choose.trans_le v.property
    obtain ⟨a,get,_⟩ := fixed id i read
    have next := RustM3.Layout.inc_val i more
    have changed : (RustM3.write v i a).val = (before ++ [a]) ++ qs := by
      rw [RustM3.write_val,shape,pos,List.set_append_right _ _ le_rfl]
      simp
    obtain ⟨w,run,eq⟩ := ih (RustM3.Layout.inc i) _ _ changed (by simp [next,pos])
    exact ⟨w,get.trans run,by simpa [RustM3.write_val] using eq⟩

theorem formal (g : graph.Graph) (v : Vec graph.Pattern)
    (room : g.patterns.val.length < Usize.max) :
    ∃ (id : graph.Patterns), ∃ w u, graph.Graph.signature g v = .ok (id,u) ∧
      id.val = g.patterns.val.length ∧ u.patterns.val = g.patterns.val ++ [w] ∧
      u = {g with patterns := u.patterns} ∧ w.val.length = v.val.length := by
  obtain ⟨w,get,eq⟩ := positions (alloc.vec.Vec.len g.patterns) 0#usize v [] v.val rfl rfl
  obtain ⟨a,add,value⟩ := RustM2.push g.patterns w room
  refine ⟨alloc.vec.Vec.len g.patterns,w,{g with patterns := a},?_,rfl,value,rfl,eq⟩
  simp only [graph.Graph.signature,get,bind_ok,add]

end RustM4.Heads
