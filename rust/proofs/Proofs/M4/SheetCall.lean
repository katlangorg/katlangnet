import Proofs.M4.SheetRebase

namespace RustM4.Sheet

open Aeneas.Std katlang_kernel RustM2 Lowering
open RustM3

variable {a : Analysis} {g : graph.Graph} {t : Text} {id : graph.Instance}
  {f : graph.Node → graph.Node} {r : graph.Rows → graph.Rows}
  {d : raw.Document} {base : lower.Region}

/-- A callee and the named property have the same spelling in the
input. The frame supplies the destination of the call edge. -/
structure Declaration (t : Text) (g : graph.Graph) (id : graph.Instance) (m : graph.Member)
    (s : Span) : Prop where
  named : NamedBy g id m
  nameAt : NameAt t s
  reads : ∃ p, g.members.val[m.val]? = some p ∧ Word t g p.name s

variable {m : graph.Member} {s : Span}

theorem Frame.invoke {n j callee slots lo hi site}
    (frame : Frame g a id f r) (keys : Words.Identifies g.names)
    (linked : CoreView.Linked base t d g) (decl : Declaration t g id m s)
    (call : Fragment.Node d.tree n (.Call callee slots) lo hi)
    (pos : Edge base.nodes n j) (namedAt : Fragment.Name d.tree callee site)
    (valid : NameAt t site) (same : ident t site = ident t s) :
    ∃ x c args, a.program.nodes.val[(f j).val]? = some x ∧
      x.site = some ⟨base.unit,lo⟩ ∧ x.extent = some ⟨base.unit,hi⟩ ∧
      x.term = .Call c (r args) ∧ Target a m c ∧ Edge base.bundles slots args := by
  obtain ⟨x,seen,kind,loc,span⟩ := nodeRead linked call pos
  generalize eq : x.term = form at kind
  cases kind with
  | @call _ _ target args edge order =>
    obtain ⟨z,get,resolve,_,_⟩ := nodeRead linked namedAt edge
    generalize word : z.term = label at resolve
    cases resolve with
    | resolve spelled =>
      obtain ⟨p,member,original⟩ := decl.reads
      have agree := (Word.equal keys spelled original valid decl.nameAt).mpr same
      obtain ⟨origin,e,atE,read⟩ := frame.callee _ _ _ _ _ _ _ seen eq decl.named get word
      obtain ⟨y,atY,image⟩ := frame.nodes _ _ seen
      have shape := image.shape
      rw [eq] at shape
      exact ⟨y,f target,args,atY,image.site.trans loc,image.extent.trans span,shape,
        ⟨p,e,target,frame.declarations _ _ member,atE,by rw [read,agree],origin⟩,order⟩

theorem Frame.argument {i j w}
    (frame : Frame g a id f r) (keys : Words.Identifies g.names)
    (linked : CoreView.Linked base t d g) (top : base.unit = 0#usize)
    (decl : Declaration t g id m s)
    (raw : Fragment.Expression d.tree true i w) (pos : Edge base.nodes i j)
    (valid : Elab.ArgAt t w.term)
    (matchName : ∀ site, w.term = .Nullary site → ident t site = ident t s) :
    Expr t g a m true (f j) w := by
  cases raw with
  | literal value =>
    obtain ⟨_,read,extent,atom⟩ := frame.constant linked value pos
    exact ⟨_,read,⟨_,extent,top,rfl⟩,.constant atom⟩
  | call call namedAt empty =>
    obtain ⟨_,_,_,read,_,extent,term,target,args⟩ :=
      frame.invoke keys linked decl call pos namedAt valid (matchName _ rfl)
    exact ⟨_,read,⟨_,extent,top,rfl⟩,by
      rw [term]
      exact .nested target (frame.empty (noRows linked empty args))⟩

end RustM4.Sheet
