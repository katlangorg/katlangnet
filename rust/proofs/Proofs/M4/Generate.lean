import Proofs.M4.CallSite
import Proofs.Write

namespace RustM4.Spread

open Aeneas.Std katlang_kernel RustM2

variable {g : graph.Graph} {m : overlay.Map} {n i : graph.Node}

theorem generate (space : g.nodes.val.length < Usize.max) (term : graph.Term) (site : Option graph.Site) :
    ∃ (n : graph.Node) (h : graph.Graph),
      graph.Graph.expression g term site = .ok (n,h) ∧ n.val = g.nodes.val.length ∧
      h.nodes.val = g.nodes.val ++ [⟨term,site,site⟩] ∧ {h with nodes := g.nodes} = g := by
  obtain ⟨v,push,eq⟩ := RustM2.push g.nodes ⟨term,site,site⟩ space
  rw [graph.Graph.expression,push,bind_ok]
  exact ⟨_,_,rfl,by simp,eq,rfl⟩

theorem associate (aligned : n.val = m.places.val.length) (room : n.val < Usize.max)
    (origin : overlay.Origin) :
    ∃ u, overlay.Map.associate m n origin = .ok u ∧
      u.places.val = m.places.val ++ [fresh n origin] ∧ u.named = m.named := by
  obtain ⟨v,push,eq⟩ := RustM2.push m.places (fresh n origin) (by omega)
  have size : alloc.vec.Vec.len m.places = n := eqval.mpr (by simp [aligned])
  refine ⟨{m with places := v},?_,eq,rfl⟩
  unfold fresh at push
  simp [overlay.Map.associate,size,push]

theorem spread {e} (atN : g.nodes.val[n.val]? = some e)
    (paired : g.nodes.val.length = m.places.val.length)
    (room : g.nodes.val.length < Usize.max) (marker : graph.Member) :
    ∃ i u h, overlay.Map.spread m g n marker = .ok (i,u,h) ∧
      Extension g h m u i ⟨.Spread n none,e.site,e.site⟩ (.Spread marker) := by
  obtain ⟨i,h,add,loc,items,preserved⟩ := generate (g := g) room (.Spread n none) e.site
  obtain ⟨u,put,all,views⟩ := associate (m := m) (loc.trans paired) (by omega) (.Spread marker)
  exact ⟨i,u,h,by simp [overlay.Map.spread,expression atN,add,put],
    loc,loc.trans paired,items,all,preserved,views⟩

theorem mark {p} (atN : m.places.val[n.val]? = some p) (target : graph.Node) :
    ∃ u, overlay.Map.replace m n target = .ok u ∧
      u.places.val = m.places.val.set n.val {p with rewritten := target} ∧ u.named = m.named := by
  have edit : core.slice.Slice.get_mut
      (core.slice.index.SliceIndexUsizeSlice overlay.Place) m.places.slice n =
      .ok (m.places.val[n.val]?,m.places.slice.set_opt n) := RustM3.update _ _
  refine ⟨{m with places := RustM3.write m.places n {p with rewritten := target}},?_,
    RustM3.write_val _ _ _,rfl⟩
  simp [overlay.Map.replace,lift,alloc.vec.Vec.deref_mut,edit,atN,RustM3.write]

end RustM4.Spread
