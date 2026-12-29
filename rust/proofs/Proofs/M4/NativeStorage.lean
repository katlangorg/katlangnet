import Proofs.M4.SpareBodies
import Relations.M4.SourceImage

/-! Storage for prelude installation. Only namespace bodies created by
this installation may receive new properties. The complete graph that
entered it is preserved, including all its earlier bodies. -/

namespace RustM4.SourceImage.Allocation

open Aeneas.Std katlang_kernel Lowering

structure Ready (base g : graph.Graph) (n : Nat) : Prop where
  room : Prepared g n
  holds : Preserved base g
  length : base.bodies.val.length ≤ g.bodies.val.length

structure Owner (base g : graph.Graph) (i : graph.Instance) : Prop where
  fresh : base.bodies.val.length ≤ i.val
  valid : i.val < g.bodies.val.length

variable {base g h : graph.Graph} {n k : Nat} {owner : graph.Instance}

theorem Owner.later (a : Owner base g owner) (size : g.bodies.val.length ≤ h.bodies.val.length) :
    Owner base h owner := ⟨a.fresh,a.valid.trans_le size⟩

theorem Ready.initial (start : Prepared g n) : Ready g g n :=
  ⟨start,⟨Keeps.refl _,Keeps.refl _,Keeps.refl _,Keeps.refl _,Keeps.refl _,Keeps.refl _,
    Words.Embeds.refl _,rfl⟩,le_rfl⟩

theorem Ready.less (s : Ready base g n) (le : k ≤ n) : Ready base g k :=
  ⟨s.room.restrict le,s.holds,s.length⟩

theorem Ready.grow (s : Ready base g n) (r : Prepared h k) (t : Retains g h)
    (levels : h.levels = g.levels)
    (old : Keeps base.bodies.val h.bodies.val) : Ready base h k := by
  obtain ⟨nodes,members,_,links,rows,patterns,names,earlier⟩ := s.holds
  exact ⟨r,⟨nodes.trans t.nodes,members.trans t.members,old,links.trans t.links,
    rows.trans t.rows,patterns.trans t.patterns,names.trans t.words,levels.trans earlier⟩,
    s.length.trans t.length⟩

theorem Ready.word (s : Ready base g (1+n)) {names : graph.Names} {i w}
    (entry : Words.Inserted g.names names i w) : Ready base {g with names} n :=
  let step := s.room.word entry 0#usize
  s.grow step.after step.grows rfl s.holds.2.2.1

theorem Ready.body (s : Ready base g (1+n)) (contract : graph.Contract) :
    ∃ i h, graph.Graph.slot g (.Native contract) = .ok (i,h) ∧ Ready base h n ∧
      Owner base h i ∧ g.bodies.val.length ≤ h.bodies.val.length := by
  obtain ⟨v,push,eq⟩ := slot g (.Native contract) (by have := s.room.space.bodies;omega)
  obtain ⟨i,u,run,added,pos,_⟩ := s.room.newBody (.Native contract) 0#usize
  obtain ⟨rfl,rfl⟩ := Prod.mk.inj (Result.ok_injective (run.symm.trans push))
  have app : Keeps g.bodies.val (reserved g v).bodies.val := Keeps.append _ eq
  refine ⟨_,_,push,s.grow added.after added.grows rfl (s.holds.2.2.1.trans app),
    ⟨by rw [pos];exact s.length,?_⟩,added.grows.length⟩
  simp [reserved,eq]

end RustM4.SourceImage.Allocation
