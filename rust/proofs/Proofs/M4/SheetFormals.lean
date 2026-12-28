import Proofs.M4.SheetRebase

namespace RustM4.Sheet

open Aeneas.Std katlang_kernel RustM2 Lowering
open RustM3

variable {a : Analysis} {g : graph.Graph} {t : Text} {id : graph.Instance}
  {f : graph.Node → graph.Node} {r : graph.Rows → graph.Rows}
  {d : raw.Document} {base : lower.Region}

private theorem placed {k i xs ys ws}
    (top : base.unit = 0#usize)
    (raw : List.Forall₂ Fragment.Parameter xs ws)
    (slots : Heads.Placed base t d g.names k i xs ys) :
    List.Forall₂ (Binder t g) ys ws := by
  induction raw generalizing ys i with
  | nil => cases slots;exact .nil
  | cons written _ ih =>
    cases slots with
    | cons _ copy rest =>
      refine .cons ?_ (ih rest)
      cases written <;>
        simp only [Heads.Corresponds,Heads.attributes] at copy <;>
        obtain ⟨_,word,rfl⟩ := copy <;>
        exact ⟨_,rfl,⟨_,rfl,top,rfl⟩,word,rfl⟩

theorem Frame.formals {i j ws} (frame : Frame g a id f r)
    (linked : CoreView.Linked base t d g) (top : base.unit = 0#usize)
    (raw : Fragment.Formals d.tree i ws) (pos : Edge base.patterns i j) :
    ∃ ys, a.program.patterns.val[j.val]? = some ys ∧
      List.Forall₂ (Binder t g) ys.val ws := by
  obtain ⟨_,read,pairs⟩ := raw
  obtain ⟨k,ys,whereAt,values,copy⟩ := linked.tables.heads _ _ read
  have eq : k = j := UScalar.eq_of_val_eq (whereAt.trans pos.symm)
  subst k
  exact ⟨ys,frame.binders _ _ values,placed top pairs copy⟩

theorem Frame.body {i j w} {m : graph.Member} {p proc}
    (frame : Frame g a id f r) (linked : CoreView.Linked base t d g)
    (top : base.unit = 0#usize)
    (member : g.members.val[m.val]? = some p)
    (read : g.bodies.val[p.body.val]? = some proc)
    (one : Bundle g proc.output [j])
    (raw : Fragment.Expression d.tree false i w) (pos : Edge base.nodes i j) :
    Expr t g a m false (f j) w := by
  cases raw with
  | literal value =>
    obtain ⟨_,seen,extent,atom⟩ := frame.constant linked value pos
    exact ⟨_,seen,⟨_,extent,top,rfl⟩,.constant atom⟩
  | param expr =>
    obtain ⟨x,node,kind,_,extent⟩ := nodeRead linked expr pos
    generalize eq : x.term = form at kind
    cases kind with
    | resolve word =>
      obtain ⟨y,l,hit,b,stored,term,atJ,prior,entry,level,found⟩ :=
        frame.useSite _ _ _ _ _ _ member read one node eq
      obtain ⟨other,seen,image⟩ := frame.nodes _ _ node
      cases Option.some.inj (stored.symm.trans seen)
      refine ⟨y,stored,⟨_,image.extent.trans extent,top,rfl⟩,?_⟩
      rw [term]
      exact .read ⟨p,b,j,x,l,hit,frame.declarations _ _ member,entry,atJ,
        prior,eq,word,level,found⟩

end RustM4.Sheet
