import Relations.M4.GeneratedCall
import Proofs.M4.Generate

namespace RustM4.Spread

open Aeneas.Std katlang_kernel RustM2

variable {g : graph.Graph} {m : overlay.Map} {n : graph.Node}
variable {e : graph.Expression} {p : overlay.Place}

theorem stamp (atN : m.places.val[n.val]? = some p)
    (route : «structure».Route) (fallback : Option graph.Site) :
    ∃ u, overlay.Map.stamp m n route fallback = .ok u ∧
      u.places.val = m.places.val.set n.val {p with route,fallback} ∧ u.named = m.named := by
  have edit : core.slice.Slice.get_mut
      (core.slice.index.SliceIndexUsizeSlice overlay.Place) m.places.slice n =
      .ok (m.places.val[n.val]?,m.places.slice.set_opt n) := RustM3.update _ _
  refine ⟨{m with places := RustM3.write m.places n {p with route,fallback}},?_,
    RustM3.write_val _ _ _,rfl⟩
  simp [overlay.Map.stamp,lift,alloc.vec.Vec.deref_mut,edit,atN,RustM3.write]

theorem fromTerm (atN : g.nodes.val[n.val]? = some e)
    (position : m.places.val[n.val]? = some p)
    (paired : g.nodes.val.length = m.places.val.length)
    (room : g.nodes.val.length < Usize.max) (term : graph.Term) :
    ∃ (k : graph.Node) (u : overlay.Map) (h : graph.Graph),
      overlay.Map.from m g n term = .ok (k,u,h) ∧ k.val = g.nodes.val.length ∧
      k.val = m.places.val.length ∧ h.nodes.val = g.nodes.val ++ [{e with term}] ∧
      u.places.val = m.places.val ++ [copied k p] ∧ {h with nodes := g.nodes} = g ∧
      u.named = m.named := by
  let k := alloc.vec.Vec.len g.nodes
  have addr : k.val = g.nodes.val.length := by simp [k]
  obtain ⟨v,push,eq⟩ := RustM2.push g.nodes {e with term} room
  have loc := addr.trans paired
  obtain ⟨map,add,extended,keep⟩ := associate (m := m) loc (by omega) p.origin
  have here : map.places.val[k.val]? = some (fresh k p.origin) := by simp [extended,loc]
  obtain ⟨u,put,all,views⟩ := stamp here p.route p.fallback
  refine ⟨k,u,{g with nodes := v},?_,addr,loc,eq,?_,rfl,views.trans keep⟩
  · rw [overlay.Map.from,expression atN,bind_ok]
    simp [k] at add put
    simp [k,push,entry position,add,put]
  rw [all,extended,loc]
  simp [copied]

theorem invoke (atN : g.nodes.val[n.val]? = some e)
    (position : m.places.val[n.val]? = some p)
    (paired : g.nodes.val.length = m.places.val.length)
    (room : g.nodes.val.length < Usize.max) (args : graph.Rows) :
    ∃ k h u, rewrite.invoke g m n args = .ok (k,h,u) ∧ Inserted g h m u n e p args k := by
  obtain ⟨k,u,h,make,addr,loc,term,orig,rest,views⟩ :=
    fromTerm atN position paired room (invokedTerm n args e.term)
  refine ⟨k,h,u,?_,addr,loc,term,orig,rest,views⟩
  rw [rewrite.invoke,expression atN,bind_ok]
  cases shape : e.term <;> simp [shape,invokedTerm] at make <;> simp [make]

end RustM4.Spread
