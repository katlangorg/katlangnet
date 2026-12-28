import Proofs.M4.Spare

/-! A freshly allocated helper can acquire its generated output.
No earlier body, name, or pointer then refers to different storage. -/

namespace RustM4.Lowering

open Aeneas.Std katlang_kernel RustM2

variable {g h : graph.Graph} {left : Nat} {owner : graph.Instance}

theorem Prepared.newBody (s : Prepared g (1+left))
    (kind : graph.Definition) (owner : graph.Instance) :
    ∃ i u, graph.Graph.slot g kind = .ok (i,u) ∧ Added g u owner [] [] left ∧
      i.val = g.bodies.val.length ∧ u.bodies.val[i.val]? = some (unused g.next_identity kind) := by
  have room := s.space.bodies
  have space := s.space.identities
  obtain ⟨v,push,eq⟩ := slot g kind (by omega)
  let u := reserved g v
  have len : u.bodies.val.length = g.bodies.val.length + 1 := by simp [u,reserved,eq]
  have next : u.next_identity.val = g.next_identity.val + 1 :=
    RustM3.Layout.inc_val _ (by omega)
  have old : Keeps g.bodies.val u.bodies.val := Keeps.append _ eq
  have count : Counted u := by
    intro i a found
    have low := (List.getElem?_eq_some_iff.mp found).choose
    by_cases earlier : i.val < g.bodies.val.length
    · change v.val[i.val]? = _ at found
      rw [eq,List.getElem?_append_left earlier] at found
      exact s.counted i a found
    have here : i.val = g.bodies.val.length := by omega
    change v.val[i.val]? = _ at found
    simp [eq,here] at found
    subst a
    simp [unused]
  have cap := s.space.restrict (show left ≤ 1 + left by omega)
  refine ⟨_,u,push,⟨⟨s.indexed,count,cap.words,cap.nodes,cap.rows,cap.patterns,cap.members,
    by rw [len];omega,by rw [next];omega⟩,?_,?_,?_⟩,rfl,at_end eq⟩
  · exact ⟨Words.Embeds.refl _,Keeps.refl _,Keeps.refl _,Keeps.refl _,Keeps.refl _,Keeps.refl _,
      by omega,fun _ _ read => ⟨_,old _ _ read,Retained.refl _⟩⟩
  · exact fun _ _ read _ => ⟨_,old _ _ read,SameHead.refl _⟩
  · exact fun _ _ read => ⟨_,old _ _ read,by simp⟩

theorem Added.filled (s : Added g h owner [] [] left) {id : graph.Instance}
    (new : g.bodies.val.length ≤ id.val) (b : graph.Algorithm)
    (blank : b.properties.val = []) : Added g (put h id b) owner [] [] left := by
  have earlier : ∀ (i : graph.Instance) a, g.bodies.val[i.val]? = some a →
      (put h id b).bodies.val[i.val]? = h.bodies.val[i.val]? := by
    intro i a read
    have lt := (List.getElem?_eq_some_iff.mp read).choose
    exact put_other _ (fun ne => by subst i;omega) _
  have cap := s.after.space
  refine ⟨⟨s.after.indexed,?_,cap.words,cap.nodes,cap.rows,cap.patterns,cap.members,
    by rw [put_length];exact cap.bodies,cap.identities⟩,⟨s.grows.words,s.grows.nodes,s.grows.rows,
    s.grows.links,s.grows.patterns,s.grows.members,by rw [put_length];exact s.grows.length,?_⟩,?_,?_⟩
  · intro j a found
    by_cases hit : j = id
    · subst j
      have low := (List.getElem?_eq_some_iff.mp found).choose
      rw [put_length] at low
      have save := put_self (g := h) (i := id) (List.getElem?_eq_getElem low) b
      cases Option.some.inj (found.symm.trans save)
      simp [blank]
    rw [put_other _ hit] at found
    exact s.after.counted j a found
  · intro i a read
    obtain ⟨x,seen,old⟩ := s.grows.bodies i a read
    exact ⟨x,(earlier i a read).trans seen,old⟩
  · intro i a read ne
    obtain ⟨x,seen,old⟩ := s.steady i a read ne
    exact ⟨x,(earlier i a read).trans seen,old⟩
  · intro i a read
    obtain ⟨x,seen,old⟩ := s.order i a read
    exact ⟨x,(earlier i a read).trans seen,old⟩

theorem Prepared.node (s : Prepared g (1+left)) (owner : graph.Instance) (e : graph.Term) :
    ∃ j u, graph.Graph.expression g e none = .ok (j,u) ∧ Added g u owner [] [] left ∧
      u.bodies = g.bodies ∧ u.nodes.val[j.val]? = some ⟨e,none,none⟩ := by
  have bound := s.space.nodes
  obtain ⟨v,push,eq⟩ := RustM2.push g.nodes ⟨e,none,none⟩ (by omega)
  have cap := s.space.restrict (show left ≤ 1+left by omega)
  refine ⟨alloc.vec.Vec.len g.nodes,{g with nodes := v},by simp [graph.Graph.expression,push],
    ⟨⟨s.indexed,s.counted,cap.words,by simp [eq];omega,cap.rows,cap.patterns,cap.members,
      cap.bodies,cap.identities⟩,?_,Unchanged.refl _,Appends.refl _ _⟩,rfl,by simp [eq]⟩
  exact ⟨Words.Embeds.refl _,Keeps.append _ eq,Keeps.refl _,Keeps.refl _,Keeps.refl _,Keeps.refl _,
    le_rfl,fun _ _ read => ⟨_,read,Retained.refl _⟩⟩

theorem Prepared.singleton (s : Prepared g (1+left)) (owner : graph.Instance) (j : graph.Node) :
    ∃ i u, graph.Graph.single g j = .ok (i,u) ∧ Added g u owner [] [] left ∧
      u.bodies = g.bodies ∧ ∃ v, u.rows.val[i.val]? = some v ∧ v.val = [j] := by
  have bound := s.space.rows
  obtain ⟨v,push,eq⟩ := RustM2.push (alloc.vec.Vec.new _) j (by simp;have := RustM2.room;omega)
  obtain ⟨w,add,more⟩ := RustM2.push g.rows v (by omega)
  have cap := s.space.restrict (show left ≤ 1+left by omega)
  refine ⟨alloc.vec.Vec.len g.rows,{g with rows := w},by simp [graph.Graph.single,push,graph.Graph.bundle,add],
    ⟨⟨s.indexed,s.counted,cap.words,cap.nodes,by simp [more];omega,cap.patterns,cap.members,
      cap.bodies,cap.identities⟩,?_,Unchanged.refl _,Appends.refl _ _⟩,rfl,
    v,by simp [more],by simpa using eq⟩
  exact ⟨Words.Embeds.refl _,Keeps.refl _,Keeps.append _ more,Keeps.refl _,Keeps.refl _,Keeps.refl _,
    le_rfl,fun _ _ read => ⟨_,read,Retained.refl _⟩⟩

end RustM4.Lowering
