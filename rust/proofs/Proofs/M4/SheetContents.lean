import Proofs.M4.SheetScopes
import Proofs.M4.SheetArguments
import Proofs.M4.SheetFormals

namespace RustM4.Sheet

open Aeneas.Std katlang_kernel RustM2 Lowering
open RustM3

variable {a : Analysis} {g : graph.Graph} {t : Text} {id : graph.Instance}
  {f : graph.Node → graph.Node} {r : graph.Rows → graph.Rows}
  {d : raw.Document} {base : lower.Region}

theorem Frame.application {k n j} {root : graph.Algorithm} {w : syntax.Application}
    (frame : Frame g a id f r) (keys : Words.Identifies g.names)
    (linked : CoreView.Linked base t d g) (top : base.unit = 0#usize)
    (atRoot : g.bodies.val[id.val]? = some root)
    (decls : CoreView.Declarations base t d.tree g id [.Clauses k] root.properties.val)
    (group : Fragment.Group d.tree k w) (call : Fragment.Invocation d.tree n w)
    (pos : Edge base.nodes n j) (valid : Elab.SourceFacts t w)
    (closed : Closed t w none) :
    ∃ m, root.properties.val = [m] ∧ Application t g a m (f j) w := by
  obtain ⟨m,p,proc,c,props,member,site,spell,mark,stored,kind,branch,edge,head⟩ :=
    singleClause group decls
  have decl : Declaration t g id m w.name :=
    ⟨⟨root,atRoot,props⟩,valid.decl,p,member,spell⟩
  obtain ⟨_,_,written,namedAt,actual⟩ := call
  obtain ⟨x,callee,args,seen,atSite,_,term,target,payload⟩ :=
    frame.invoke keys linked decl written pos namedAt valid.useSite closed.callee
  obtain ⟨nodes,values,supply⟩ := frame.actuals keys linked top decl actual payload valid closed
  obtain ⟨_,body,expr⟩ := branch.row
  obtain ⟨b,read,block,pending,noModule,opens,members,item,row,atItem⟩ :=
    scopeRead linked body edge
  cases Option.some.inj (stored.symm.trans read)
  have empty : proc.properties.val = [] := by
    generalize h : proc.properties.val = ms at members
    cases members
    rfl
  obtain ⟨b,now,shell⟩ := frame.bodies _ _ stored
  obtain ⟨typed,ps⟩ := shell.written kind
  obtain ⟨params,binders,pairs⟩ := frame.formals linked top branch.parameters head
  have leaf := frame.body linked top member stored row expr atItem
  exact ⟨m,props,p,b,params,f item,x,callee,r args,nodes,frame.declarations _ _ member,now,
    ⟨_,site,top,rfl⟩,frame.words _ _ spell,mark,typed,shell.pending.trans pending,
    shell.block.trans block,by rw [shell.members,empty],
    by rw [shell.opens];exact frame.empty opens,shell.imported.trans noModule,
    by rw [ps];exact binders,pairs,by rw [shell.output];exact frame.single row,
    leaf,seen,⟨_,atSite,top,rfl⟩,term,target,values,supply⟩

private theorem Frame.root {i ds n} (frame : Frame g a id f r)
    (linked : CoreView.Linked base t d g) (raw : Fragment.Scope d.tree i ds n)
    (pos : Edge base.bodies i id) :
    ∃ b u ps row, g.bodies.val[id.val]? = some b ∧ a.program.bodies.val[id.val]? = some u ∧
      u.properties = b.properties ∧ u.pending = false ∧ Bundle a.program u.opens [] ∧
      a.program.patterns.val[u.parameters.val]? = some ps ∧ ps.val = [] ∧
      Bundle a.program u.output [f row] ∧ Edge base.nodes n row ∧
      CoreView.Declarations base t d.tree g id ds b.properties.val := by
  obtain ⟨b,stored,_,pending,_,opens,decls,row,one,atRow⟩ := scopeRead linked raw pos
  obtain ⟨u,read,shell⟩ := frame.bodies _ _ stored
  obtain ⟨ps,params,empty⟩ := frame.closed _ read
  exact ⟨b,u,ps,row,stored,read,shell.members,shell.pending.trans pending,
    by rw [shell.opens];exact frame.empty opens,params,empty,
    by rw [shell.output];exact frame.single one,atRow,decls⟩

theorem Frame.present {i w program} (frame : Frame g a id f r) (keys : Words.Identifies g.names)
    (linked : CoreView.Linked base t d g) (top : base.unit = 0#usize)
    (raw : Fragment.Root d.tree i w) (pos : Edge base.bodies i id)
    (actual : a.root = some id) (plan : Elab.Prepared t w program) : Presents t g a w := by
  refine ⟨frame.words,?_⟩
  cases raw with
  | literal scope node =>
    obtain ⟨b,u,ps,j,_,read,props,done,opens,head,nil,slot,atJ,members⟩ :=
      frame.root linked scope pos
    have empty : b.properties.val = [] := by
      generalize h : b.properties.val = ms at members
      cases members
      rfl
    obtain ⟨y,atY,_,atom⟩ := frame.constant linked node atJ
    exact ⟨id,u,ps,f j,actual,read,done,opens,head,nil,slot,by rw [props,empty],y,atY,atom⟩
  | call scope group call =>
    obtain ⟨b,u,ps,j,stored,read,props,done,opens,head,nil,slot,atJ,members⟩ :=
      frame.root linked scope pos
    cases program with
    | Literal => exact False.elim plan
    | Call _ _ _ =>
      obtain ⟨ready,_⟩ := plan
      refine ⟨id,u,ps,f j,actual,read,done,opens,head,nil,slot,?_⟩
      simp only [Content,props]
      exact frame.application keys linked top stored members group call atJ ready.source ready.closed

end RustM4.Sheet
