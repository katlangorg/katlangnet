import Relations.M4.SpliceSite
import Proofs.M4.Edits
import Proofs.Unicode

namespace RustM4.SourceImage

open Aeneas.Std katlang_kernel RustM2

/-- The selected source record determines both the destination and the
unit on the receipt. No second choice of unit is made at the write. -/
theorem splice {a : modules.acquire.Loader} {g : graph.Graph} {unit : graph.Unit}
    {s : modules.source.Source} {id : graph.Instance} (r : modules.acquire.Request) (cached : Bool)
    (nonzero : unit ≠ 0#usize) (entry : a.state.sources.val[unit.val - 1]? = some s)
    (root : s.root = some id) (site : AtSite g r.literal.node r.literal.holder)
    (room : a.state.splices.val.length < Usize.max) :
    ∃ b h, modules.acquire.cache.Loader.splice a g r unit cached = .ok (b,h) ∧
      Receipt a b r unit cached ∧ Replacement g h r.literal.node r.literal.holder id := by
  have source : modules.source.Modules.source a.state unit = .ok (some s) := by
    simp [modules.source.Modules.source,nonzero,lift,fetch,RustM3.sub_val,entry]
  obtain ⟨v,push,eq⟩ := RustM2.push a.state.splices
    ⟨r.literal.node,unit,r.context.owner,cached⟩ room
  let b := {a with state := {a.state with splices := v}}
  have receipt : Receipt a b r unit cached := ⟨v,rfl,eq⟩
  cases place : r.literal.holder with
  | none =>
    simp only [AtSite,place] at site
    let j := r.literal.node
    let e := g.nodes.val[j.val]'site
    let nodes := RustM3.write g.nodes j {e with term := .Block id}
    have get : g.nodes.val[j.val]? = some e := List.getElem?_eq_getElem site
    refine ⟨b,{g with nodes},?_,receipt,e,nodes,get,rfl,RustM3.write_val _ _ _⟩
    rw [modules.acquire.cache.Loader.splice,source,bind_ok]
    have changeAt : core.slice.Slice.get_mut
        (core.slice.index.SliceIndexUsizeSlice graph.Expression) g.nodes.slice r.literal.node =
        .ok (g.nodes.val[r.literal.node.val]?,g.nodes.slice.set_opt r.literal.node) := RustM3.update _ _
    simp only [j] at get
    simp [root,place,lift,alloc.vec.Vec.deref_mut,changeAt,get,push,b,nodes,j,RustM3.write]
  | some m =>
    simp only [AtSite,place] at site
    let p := g.members.val[m.val]'site
    let members := RustM3.write g.members m {p with body := id}
    have get : g.members.val[m.val]? = some p := List.getElem?_eq_getElem site
    refine ⟨b,{g with members},?_,receipt,p,members,get,rfl,RustM3.write_val _ _ _⟩
    rw [modules.acquire.cache.Loader.splice,source,bind_ok]
    have changeAt : core.slice.Slice.get_mut
        (core.slice.index.SliceIndexUsizeSlice graph.Property) g.members.slice m =
        .ok (g.members.val[m.val]?,g.members.slice.set_opt m) := RustM3.update _ _
    simp [root,place,lift,alloc.vec.Vec.deref_mut,changeAt,get,push,b,members,RustM3.write]

end RustM4.SourceImage
