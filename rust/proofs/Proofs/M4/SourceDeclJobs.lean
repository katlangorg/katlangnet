import Proofs.M4.SourceDeclInterval

/-! Account for the new records of a declaration list separately
from its translated source bodies. In the final graph each new job
appears exactly once among member destinations or extra edges. -/

namespace RustM4.SourceAdmission.SourceBranches.Expansion

open Aeneas.Std katlang_kernel SourceImage.Discovery Lowering SourceDeclaredJobs

def declared (tree : raw.Tree) (ds : List raw.Declaration) : List Job :=
  (ds.flatMap (destinations tree)).map Job.body

structure Emits (r : lower.Region) (z : graph.Graph) (ds : List Job)
    (ms : List graph.Member) (rs : List Record) : Prop where
  actual : ∀ a ∈ rs, Written z a
  order : ((ms.map (propJob z) ++ rs.flatMap Record.below).map here).Perm
    (ds.map (atBase r) ++ (rs.map Record.head).map here)

variable {r : lower.Region} {cut : Nat} {tree : raw.Tree} {g h k z : graph.Graph}
  {ds es : List Job} {ms ns : List graph.Member} {rs ss : List Record}

theorem Emits.join (p : Emits r z ds ms rs) (q : Emits r z es ns ss) :
    Emits r z (ds ++ es) (ms ++ ns) (rs ++ ss) := by
  constructor
  · intro j hit
    exact (List.mem_append.mp hit).elim (p.actual j) (q.actual j)
  have both := p.order.append q.order
  simp only [List.map_append] at both
  simp only [List.map_append,List.flatMap_append]
  exact ((exchange ..).trans both).trans (exchange ..)

theorem Emits.one {b : raw.Body} {m : graph.Member} {p : graph.Property}
    (read : z.members.val[m.val]? = some p) (pos : Edge r.bodies b p.body) :
    Emits r z [.body b] [m] [] := by
  refine ⟨by simp,?_⟩
  unfold Edge at pos
  simp [propJob,read,atBase,here,shift,pos]

structure Pass (cut : Nat) (r : lower.Region) (g h : graph.Graph)
    (ds : List Job) (ms : List graph.Member) : Prop where
  later : Later cut g h
  emit : ∀ z, Later cut h z → ∃ rs, Emits r z ds ms rs ∧ NewJobs g h (rs.map Record.head)

theorem Pass.empty (cut : Nat) (r : lower.Region) (g : graph.Graph) :
    Pass cut r g g [] [] := by
  refine ⟨.refl _ _,?_⟩
  intro z _
  exact ⟨[],⟨by simp,by simp⟩,by simp [NewJobs]⟩

theorem Pass.join (p : Pass cut r g h ds ms) (q : Pass cut r h k es ns) :
    Pass cut r g k (ds ++ es) (ms ++ ns) := by
  refine ⟨p.later.trans q.later,?_⟩
  intro z after
  obtain ⟨xs,a,one⟩ := p.emit _ (q.later.trans after)
  obtain ⟨ys,b,two⟩ := q.emit _ after
  exact ⟨_,a.join b,by rw [List.map_append]; exact one.join two p.later.grow q.later.grow⟩

theorem Pass.property {b : raw.Body} {m : graph.Member} {p : graph.Property}
    (post : Later cut g h) (read : h.members.val[m.val]? = some p)
    (pos : Edge r.bodies b p.body) : Pass cut r g h [.body b] [m] := by
  refine ⟨post,?_⟩
  intro z after
  exact ⟨[],.one (after.grow.members _ _ read) pos,by simp [NewJobs]⟩

end RustM4.SourceAdmission.SourceBranches.Expansion
