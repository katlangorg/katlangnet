import Proofs.M4.SourceSheetProgramsEntry

/-! From the analysis that the passes return to the published one. The
admission check appends a single node, so a presented worksheet stays
presented. -/

namespace RustM4.Sheet.SourceSheetPrograms

open Aeneas.Std katlang_kernel RustM2 RustM3.Projection

variable {t : Text} {p : Parsed} {a : Analysis} {d : raw.Document} {b g v : graph.Graph}
  {q : prelude.Prelude} {l : Loaded} {z : Analysis} {w : syntax.Worksheet}

section

variable {ns : alloc.vec.Vec graph.Expression} {ls : alloc.vec.Vec graph.HostLevel} {y : Analysis}

/-- An analysis that reads like `z`, with a longer table of nodes. -/
private abbrev grown (z : Analysis) (ns : alloc.vec.Vec graph.Expression)
    (ls : alloc.vec.Vec graph.HostLevel) (y : Analysis) : Analysis :=
  {y with program := {z.program with nodes := ns, levels := ls}, root := z.root,
          scopes := z.scopes, facts := z.facts, map := z.map}

private theorem target (nodes : Lowering.Keeps z.program.nodes.val ns.val) {m' n}
    (x : Target z m' n) : Target (grown z ns ls y) m' n := by
  obtain ⟨p,x,i,member,read,term,origin⟩ := x
  exact ⟨p,x,i,member,nodes _ _ read,term,origin⟩

private theorem expr (nodes : Lowering.Keeps z.program.nodes.val ns.val) {m' role n w}
    (x : Expr t g z m' role n w) : Expr t g (grown z ns ls y) m' role n w := by
  obtain ⟨x,read,site,leaf⟩ := x
  refine ⟨x,nodes _ _ read,site,?_⟩
  generalize x.term = term at leaf ⊢
  generalize w.term = expected at leaf ⊢
  cases leaf with
  | constant a => exact .constant a
  | read u =>
    obtain ⟨p,proc,i,x,l,hit,member,body,origin,get,rest⟩ := u
    exact .read ⟨p,proc,i,x,l,hit,member,body,origin,nodes _ _ get,rest⟩
  | nested callee row => exact .nested (target nodes callee) row

private theorem supply (nodes : Lowering.Keeps z.program.nodes.val ns.val) {m' n w}
    (x : Supply t g z m' n w) : Supply t g (grown z ns ls y) m' n w := by
  unfold Supply at x ⊢
  split at x
  next yes =>
    rw [ite_eq_left yes]
    obtain ⟨x,child,site,read,term,below⟩ := x
    exact ⟨x,child,site,nodes _ _ read,term,expr nodes below⟩
  next no => rw [ite_eq_right no]; exact expr nodes x

private theorem presented (nodes : Lowering.Keeps z.program.nodes.val ns.val)
    (x : Presents t g z w) : Presents t g (grown z ns ls y) w := by
  obtain ⟨names,id,root,ps,row,first,body,ready,opens,params,empty,output,content⟩ := x
  refine ⟨names,id,root,ps,row,first,body,ready,opens,params,empty,output,?_⟩
  cases w with
  | Literal v =>
    obtain ⟨none_,x,read,atom⟩ := content
    exact ⟨none_,x,nodes _ _ read,atom⟩
  | Application w =>
    obtain ⟨m',one,p,proc,params,item,call,callee,args,ids,member,body,site,word,mark,kind,wait,
      block,props,opens,unit,head,binders,out,value,read,here,term,aim,row,each⟩ := content
    exact ⟨m',one,p,proc,params,item,call,callee,args,ids,member,body,site,word,mark,kind,wait,
      block,props,opens,unit,head,binders,out,expr nodes value,nodes _ _ read,here,term,
      target nodes aim,row,each.imp fun _ _ => supply nodes⟩

/-- The relation reads the program, the root, the scopes, the facts and the
map. More nodes at the end do not matter. -/
theorem moved {a b : Analysis} (program : b.program = {a.program with nodes := ns, levels := ls})
    (root : b.root = a.root) (scopes : b.scopes = a.scopes) (facts : b.facts = a.facts)
    (map : b.map = a.map) (nodes : Lowering.Keeps a.program.nodes.val ns.val)
    (x : Presents t g a w) : Presents t g b w := by
  have same : b = grown a ns ls b := by
    rw [grown,← program,← root,← scopes,← facts,← map]
  rw [same]
  exact presented nodes x

end

/-- What the passes owe on an accepted worksheet. The last field speaks
about every return of the admission check on their graph. -/
structure Passed (t : Text) (g : graph.Graph) (z : Analysis) (w : syntax.Worksheet) : Prop where
  ready : Eligible z
  shape : Presents t g z w
  accept : ∀ id v h, z.root = some id → admission.check_root z.program id = .ok (v,h) → v = .Admitted

/-- Publication keeps the worksheet and records the admission. -/
private theorem Passed.published (x : Passed t g z w) (finish : publish z = .ok a) :
    a.admission = some .Admitted ∧ Presents t g a w := by
  have shape := x.shape
  obtain ⟨_,id,_,_,_,root,_⟩ := shape
  obtain ⟨v,h,e,check,rfl,_⟩ := Route.on_root finish x.ready root
  cases x.accept id v h root check
  obtain ⟨_,nodes,frame,_⟩ := Access.admission_frame check
  refine ⟨rfl,?_⟩
  rw [frame]
  refine moved (ns := h.nodes) (ls := h.levels) rfl rfl rfl rfl rfl ?_ x.shape
  rw [nodes]
  intro i y hit
  exact (List.getElem?_append_left (List.getElem?_eq_some_iff.mp hit).1).trans hit

/-- The two parts of the driver from one contract on the passes. -/
theorem Stages.finished (x : Stages t p a d b g v q l z) (input : Input t p)
    (call : analyze t lexer.MAX_NOTICES .Native = .ok a) (clean : issueFor p = none)
    (keys : Words.Identifies g.names) (pass : Passed t g z p.worksheet) :
    a.admission = some .Admitted ∧
      ∃ id program, a.root = some id ∧ elaboration.elaborate t a id = .ok (.Ok program) := by
  obtain ⟨accepted,shape⟩ := pass.published x.finish
  exact ⟨accepted,elaborated input clean call accepted keys shape⟩

end RustM4.Sheet.SourceSheetPrograms
