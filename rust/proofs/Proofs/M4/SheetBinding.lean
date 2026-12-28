import Proofs.M4.SheetIndex

/-! The selected position of a parameter is the one the M2 evaluator
will bind. A constant body selects no parameter. -/

namespace RustM4.Sheet

open Aeneas.Std katlang_kernel RustM2

variable {g : graph.Graph} {a : Analysis} {t : Text} {id : graph.Instance}
  {root : graph.Algorithm} {row : graph.Node}

set_option maxHeartbeats 1500000 in
theorem Application.binding {m w proc}
    (keys : Words.Identifies g.names)
    (stored : a.program.bodies.val[id.val]? = some root)
    (props : root.properties.val = [m])
    (h : Application t g a m row w) (ready : Elab.Ready t w proc) :
    ∃ b, projection.binding a.program id = .ok b ∧
      elaboration.agrees (.Call proc w.site w.arguments) b = .ok true := by
  obtain ⟨p,owner,params,item,_,_,_,_,decl,body,_,_,_,_,_,_,_,_,_,head,pairs,one,
    ⟨expr,node,_,leaf⟩,_⟩ := h
  have prop := (Admit.property_iff ..).mpr decl
  have term := ready.body
  have source := ready.source.body
  generalize ref : expr.term = form at leaf
  generalize raw : w.body.term = syntaxTerm at term source leaf
  cases leaf with
  | constant atom =>
    refine ⟨none,?_,?_⟩
    · cases atom <;>
        simp [projection.binding,Transport.body stored,fetch,props,prop,Transport.body body,
          one.only,Spread.expression node,ref]
    · cases eq : proc.body <;> simp [eq,Elab.Body] at term; simp [elaboration.agrees,eq]
  | read use =>
    obtain ⟨_,_,_,_,_,_,_,_,_,_,_,spelled,_⟩ := use
    cases eq : proc.body with
    | Constant => simp [eq,Elab.Body] at term
    | Parameter index =>
      rw [eq] at term
      have chosen := selected keys spelled source pairs ready.source.parameters term.1 term.2
      have get : graph.Graph.items a.program owner.parameters = .ok (alloc.vec.Vec.deref params) :=
        by simp [graph.Graph.items,fetch,head]
      refine ⟨some index,?_,by simp [elaboration.agrees,eq]⟩
      simp [projection.binding,Transport.body stored,props,fetch,prop,Transport.body body,
        one.only,Spread.expression node,ref,get,core.slice.Slice.iter,
        core.iter.traits.iterator.Iterator.enumerate.trait_default,
        core.iter.traits.iterator.Iterator.enumerate.default,chosen]

theorem binding {w program} (keys : Words.Identifies g.names)
    (stored : a.program.bodies.val[id.val]? = some root)
    (h : Content t g a root row w) (ready : Elab.Prepared t w program) :
    ∃ b, projection.binding a.program id = .ok b ∧
      elaboration.agrees program b = .ok true := by
  cases w with
  | Literal v =>
    cases program with
    | Literal =>
      obtain ⟨props,_⟩ := h
      exact ⟨none,by simp [projection.binding,Transport.body stored,fetch,props],rfl⟩
    | Call => exact False.elim ready
  | Application w =>
    cases program with
    | Literal => exact False.elim ready
    | Call proc site args =>
      obtain ⟨m,props,app⟩ := h
      obtain ⟨procOk,rfl,rfl⟩ := ready
      exact app.binding keys stored props procOk

end RustM4.Sheet
