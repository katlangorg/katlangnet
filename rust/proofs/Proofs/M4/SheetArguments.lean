import Proofs.M4.SheetCall

namespace RustM4.Sheet

open Aeneas.Std katlang_kernel RustM2 Lowering
open RustM3

variable {a : Analysis} {g : graph.Graph} {t : Text} {id : graph.Instance}
  {f : graph.Node → graph.Node} {r : graph.Rows → graph.Rows}
  {d : raw.Document} {base : lower.Region}

variable {m : graph.Member} {s : Span}

theorem Frame.slot {i j w}
    (frame : Frame g a id f r) (keys : Words.Identifies g.names)
    (linked : CoreView.Linked base t d g) (top : base.unit = 0#usize)
    (decl : Declaration t g id m s)
    (raw : Fragment.Argument d.tree i w) (pos : Edge base.nodes i j)
    (valid : Elab.ArgAt t w.expression.term)
    (matchName : ∀ site, w.expression.term = .Nullary site → ident t site = ident t s) :
    Supply t g a m (f j) w := by
  cases raw with
  | one expr => exact frame.argument keys linked top decl expr pos valid matchName
  | spread expr written =>
    obtain ⟨x,seen,kind,_,_⟩ := nodeRead linked written pos
    obtain ⟨y,read,image⟩ := frame.nodes _ _ seen
    have shape := image.shape
    generalize eq : x.term = form at shape kind
    cases kind with
    | spread edge =>
      exact ⟨y,_,_,read,shape,frame.argument keys linked top decl expr edge valid matchName⟩

private theorem Frame.slots {ns ys ws}
    (frame : Frame g a id f r) (keys : Words.Identifies g.names)
    (linked : CoreView.Linked base t d g) (top : base.unit = 0#usize)
    (decl : Declaration t g id m s)
    (raw : List.Forall₂ (Fragment.Argument d.tree) ns ws)
    (order : List.Forall₂ (Edge base.nodes) ns ys)
    (valid : ∀ w ∈ ws, Elab.ArgAt t w.expression.term)
    (matchName : ∀ w ∈ ws, ∀ site, w.expression.term = .Nullary site → ident t site = ident t s) :
    List.Forall₂ (Supply t g a m) (ys.map f) ws := by
  induction raw generalizing ys with
  | nil => cases order; exact .nil
  | cons arg _ ih =>
    cases order with
    | cons edge later =>
      exact .cons (frame.slot keys linked top decl arg edge (valid _ (by simp))
        (matchName _ (by simp))) (ih later (fun w h => valid w (by simp [h]))
          (fun w h => matchName w (by simp [h])))

theorem Frame.actuals {i j} {w : syntax.Application}
    (frame : Frame g a id f r) (keys : Words.Identifies g.names)
    (linked : CoreView.Linked base t d g) (top : base.unit = 0#usize)
    (decl : Declaration t g id m w.name)
    (raw : Fragment.Actuals d.tree i w.arguments.val) (pos : Edge base.bundles i j)
    (source : Elab.SourceFacts t w) (closed : Closed t w none) :
    ∃ ys, a.program.rows.val[(r j).val]? = some ys ∧
      List.Forall₂ (Supply t g a m) ys.val w.arguments.val := by
  obtain ⟨ns,rows,slots⟩ := raw
  obtain ⟨_,atJ,order⟩ := rowRead linked rows pos
  obtain ⟨ys,stored,values⟩ := frame.rows _ _ atJ
  exact ⟨ys,stored,by
    rw [values]
    exact frame.slots keys linked top decl slots order source.args closed.nested⟩

end RustM4.Sheet
