import Proofs.M4.ImportRecords

/-! A rooted module can enter a populated graph. The returned evidence
uses the actual lowered program, its translated root and the original
source text. A separate account tracks the comparison-link arena. -/

namespace RustM4.SourceImage.Imported

open Aeneas.Std katlang_kernel Lowering

variable {g h : graph.Graph} {u : graph.Unit} {s : modules.source.Source}
  {cap : Usize} {profile : reader.Profile} {left : Nat}

theorem marked {i unitId} (ready : Prepared g left) (step : SourceImage.Marked g h i unitId) :
    Prepared h left ∧ h.links = g.links := by
  obtain ⟨a,bs,get,rfl,set⟩ := step
  refine ⟨⟨ready.indexed,?_,?_⟩,rfl⟩
  · intro j b seen
    change bs.val[j.val]? = some b at seen
    rw [set] at seen
    by_cases same : i.val = j.val
    · have low := (List.getElem?_eq_some_iff.mp get).choose
      rw [←same,List.getElem?_set_self low] at seen
      cases Option.some.inj seen
      cases unitId <;> exact ready.counted i a get
    rw [List.getElem?_set_ne same] at seen
    exact ready.counted j b seen
  have old := ready.space
  refine ⟨old.words,old.nodes,old.rows,old.patterns,old.members,?_,old.identities⟩
  change bs.val.length + left ≤ Usize.max
  rw [set,List.length_set]
  exact old.bodies

structure Placed (u : graph.Unit) (s : modules.source.Source) (g h : graph.Graph)
    (root : graph.Instance) (a : graph.Algorithm) (left : Nat) : Prop where
  appended : Appended u s (baseOf u g) root g h
  fresh : g.bodies.val.length ≤ root.val
  atRoot : h.bodies.val[root.val]? = some a
  linked : CoreView.Linked (baseOf u g) (alloc.vec.Vec.deref s.text) s.tree h
  remaining : Prepared h left
  length : h.links.val.length = g.links.val.length + s.tree.tree.links.val.length

theorem place (u : graph.Unit) (read : parser.parse (alloc.vec.Vec.deref s.text) cap profile =
    .ok s.tree) (rooted : s.tree.root ≠ none) (ready : Prepared g (allocationCount s.tree + left))
    (chain : g.links.val.length + s.tree.tree.links.val.length ≤ Usize.max) :
    ∃ h root a, Placed u s g h root a left := by
  have fit := budget (u := u) read (ready.space.restrict (Nat.le_add_right _ _)) chain
  obtain ⟨h,old,run,remaining,linked,shells⟩ :=
    append_room ready.indexed ready.counted fit ready.space
  obtain ⟨stay,length⟩ := preserved read ready.indexed ready.counted fit run old
  have inside := (ParserRoom.Shells.links read).2
  obtain ⟨out,get,_,atId⟩ := Lowering.root s.tree (r := baseOf u g) (by
    intro b hit
    have := (inside b hit).1
    have := fit.slots.addresses
    unfold Room
    omega)
  obtain ⟨b,hit⟩ := Option.ne_none_iff_exists'.mp rooted
  obtain ⟨root,rfl,edge⟩ := atId b hit
  obtain ⟨a,seen,_⟩ := shells b.val _ (List.getElem?_eq_getElem (inside b hit).1)
  unfold Edge at edge
  rw [←edge] at seen
  exact ⟨h,root,a,⟨run,linked.members,stay,get⟩,by rw [edge];exact Nat.le_add_right _ _,
    seen,linked,remaining,length⟩

end RustM4.SourceImage.Imported
