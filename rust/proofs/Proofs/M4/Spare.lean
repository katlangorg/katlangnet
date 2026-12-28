import Proofs.M4.Enter
import Proofs.M4.FormalSlots

/-! Storage accounting for deconstruction. Each helper allocates
through the ordinary graph operations. The cost also accounts for the
case where every occurrence interns a different source spelling. -/

namespace RustM4.Lowering

open Aeneas.Std katlang_kernel RustM2

variable {g h : graph.Graph} {left : Nat}

theorem Prepared.restrict {n j} (s : Prepared g n) (le : j ≤ n) : Prepared g j :=
  ⟨s.indexed,s.counted,s.space.restrict le⟩

theorem Prepared.table {n : Nat} {y : graph.Names} (s : Prepared g n)
    (index : Words.Indexed y) (emb : Words.Embeds g.names y)
    (room : y.words.val.length + left ≤ Usize.max) (enough : left ≤ n)
    (owner : graph.Instance) :
    Added g {g with names := y} owner [] [] left := by
  obtain ⟨keep,steady⟩ := renameTable (g := g) emb
  have cap := s.space.restrict enough
  exact ⟨⟨index,s.counted,room,cap.nodes,cap.rows,cap.patterns,cap.members,cap.bodies,cap.identities⟩,
    keep,steady,Appends.refl _ _⟩

theorem Prepared.word {y : graph.Names} {i w} (s : Prepared g (1+left))
    (ok : Words.Inserted g.names y i w) (owner : graph.Instance) :
    Added g {g with names := y} owner [] [] left :=
  s.table ok.index ok.old (by have := s.space.words;have := ok.size;omega) (by omega) owner

theorem Prepared.pattern (s : Prepared g (1+left)) (v : Vec graph.Pattern) (owner : graph.Instance) :
    ∃ i u, graph.Graph.signature g v = .ok (i,u) ∧ Added g u owner [] [] left ∧
      i.val = g.patterns.val.length ∧ u.patterns.val.length = i.val + 1 := by
  have bound := s.space.patterns
  obtain ⟨i,w,u,run,eq,store,frame,_⟩ := Heads.formal g v (by omega)
  refine ⟨i,u,run,?_,eq,by simp [eq,store]⟩
  have cap := s.space.restrict (show left ≤ 1 + left by omega)
  rw [frame]
  exact ⟨⟨s.indexed,s.counted,cap.words,cap.nodes,cap.rows,by simp [store];omega,
    cap.members,cap.bodies,cap.identities⟩,
    ⟨Words.Embeds.refl _,Keeps.refl _,Keeps.refl _,Keeps.refl _,Keeps.append [w] store,
      Keeps.refl _,le_rfl,fun _ _ read => ⟨_,read,Retained.refl _⟩⟩,
    Unchanged.refl _,Appends.refl _ _⟩

theorem Prepared.published (s : Prepared g (1+left)) (p : graph.Property)
    (pos : p.owner.val < g.bodies.val.length) :
    ∃ m u, graph.Graph.declare g p = .ok (m,u) ∧ Added g u p.owner [m] [] left := by
  have bound := s.space.members
  have room : g.members.val.length < Usize.max := by omega
  obtain ⟨m,u,run,post⟩ := publish p pos s.counted room
  have cap := s.space.restrict (show left ≤ 1+left by omega)
  obtain ⟨nodes,rows,patterns⟩ := post.tables
  refine ⟨m,u,run,⟨by rw [post.names];exact s.indexed,post.relation,?_⟩,
    post.keeps,post.steady,(appended pos s.counted room run).1⟩
  exact ⟨by rw [post.names];exact cap.words,by rw [nodes];exact cap.nodes,
    by rw [rows];exact cap.rows,by rw [patterns];exact cap.patterns,
    by rw [post.members,List.length_append,List.length_singleton];omega,
    by rw [post.length];exact cap.bodies,by rw [post.fresh];exact cap.identities⟩

theorem Prepared.holder {i : graph.Instance} {a : graph.Algorithm}
    (s : Prepared g left) (owner : graph.Instance) (read : g.bodies.val[i.val]? = some a)
    (j : Usize) :
    Added g (put g i {a with assignment := some (.Holder j)}) owner [] [] left := by
  let b := {a with assignment := some (graph.Deconstruction.Holder j)}
  have preserved : ∀ (k : graph.Instance) x, g.bodies.val[k.val]? = some x →
      ∃ z, (put g i b).bodies.val[k.val]? = some z ∧ Retained x z ∧
        SameHead x z ∧ z.properties = x.properties := by
    intro k x found
    by_cases ne : k = i
    · subst k
      cases Option.some.inj (read.symm.trans found)
      exact ⟨b,put_self read b,⟨rfl,rfl,rfl,rfl,rfl,rfl,rfl,rfl,fun _ m => m⟩,⟨rfl,rfl,rfl⟩,rfl⟩
    exact ⟨x,(put_other g ne b).trans found,Retained.refl _,SameHead.refl _,rfl⟩
  have cap := s.space
  refine ⟨⟨s.indexed,?_,cap.words,cap.nodes,cap.rows,cap.patterns,cap.members,
    by rw [put_length];exact cap.bodies,cap.identities⟩,
    ⟨Words.Embeds.refl _,Keeps.refl _,Keeps.refl _,Keeps.refl _,Keeps.refl _,Keeps.refl _,
      (put_length _ _ _).ge,?_⟩,?_,?_⟩
  · intro k x seen
    have low := (List.getElem?_eq_some_iff.mp seen).choose
    rw [put_length] at low
    have old := List.getElem?_eq_getElem low
    obtain ⟨z,found,_,_,same⟩ := preserved k _ old
    cases Option.some.inj (seen.symm.trans found)
    rw [same]
    exact s.counted k _ old
  · intro k x seen
    obtain ⟨z,found,prior,_⟩ := preserved k x seen
    exact ⟨z,found,prior⟩
  · intro k x seen _
    obtain ⟨z,found,_,prior,_⟩ := preserved k x seen
    exact ⟨z,found,prior⟩
  · intro k x seen
    obtain ⟨z,found,_,_,same⟩ := preserved k x seen
    exact ⟨z,found,by simp [same]⟩

end RustM4.Lowering
