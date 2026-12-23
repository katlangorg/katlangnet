import Proofs.Root

/-! One resolved invocation environment for the root row and all supplied computations. -/

namespace RustM2

open KatLang katlang_kernel

namespace Execution

/-- Package the source evidence once. There is no assumption about a runtime answer. -/
structure Invocation where
  text : Text
  app : syntax.Application
  head : elaboration.Procedure
  ready : Elab.Ready text app head

namespace Invocation

variable (w : Invocation)

def id := ident w.text w.app.name
def fn := Expr.resolve w.id
def form := formals w.text w.app.parameters.val
def ps := patterns w.text w.app.parameters.val
def body := termExpr w.text w.app.body.term
def slots := w.app.arguments.val.map (slotExpr w.text)
def row := Expr.call w.fn w.slots
def decl := member w.id w.form w.body
def outer := owner [w.decl] w.row
def caller := site [w.decl] w.row
def callee := childOfInContext w.outer w.decl.alg w.caller
def target : ResolvedProperty := ⟨w.outer,w.decl,w.callee⟩
def frame := CtxMsg.call w.fn
def minimum := needMinimumSuppliedSlots w.ps
def zero := needAcceptsCardinality w.ps 0

theorem formal_eq : (Algorithm.parameterPatterns w.callee).map NeedPattern.ofParameter = w.ps :=
  formal_patterns _ _

theorem unique : (names w.text w.app.parameters.val).Nodup := w.ready.closed.unique

theorem valid : RustBinder.Valid w.ps := w.ready.valid

theorem admitted : Admitted (root w.text (.Application w.app)) (block [w.decl] w.row) := by
  have v := admitted_head w.text w.app.parameters.val w.unique
    ((Elab.valid _ _).mp w.valid)
  have gr := row_ground w.text w.app
  rw [w.ready.closed.callee] at gr
  simp only [root,w.ready.closed.callee]
  exact call_admitted (term_ground _ _) v gr w.id

theorem lookup_raw :
    lookupLexicalPropertyRaw w.outer w.id w.caller = pure w.target := by
  have eq : w.outer.lookupPropDefAny? w.id = some w.decl := by
    change KatLang.lookupPropDefAny? [w.decl] w.id = _
    have nm : w.decl.name = w.id := rfl
    simp [KatLang.lookupPropDefAny?,nm]
  rw [lookupLexicalPropertyRaw,eq]
  rfl

theorem property (s : EvalState) :
    (lookupLexicalProperty w.outer w.id w.caller).runState s = (.ok w.target,s) := by
  apply production_ok (.lookupLexicalProperty w.outer w.id w.caller)
  rw [evalStep,EvalBody.lookupLexicalProperty,w.lookup_raw]
  rfl

theorem resolve (s : EvalState) :
    (resolveAlg w.fn w.caller).runState s = (.ok w.callee,s) := by
  apply production_ok (.resolveAlg w.fn w.caller)
  change (lookupLexicalProperty w.outer w.id w.caller >>= fun rp => pure rp.alg).runState s = _
  rw [bind_value (w.property s)]
  rfl

theorem resolve_callee (s : EvalState) :
    (resolveCalleeAlg w.fn w.caller).runState s = (.ok w.callee,s) := by
  apply production_ok (.resolveCalleeAlg w.fn w.caller)
  exact w.resolve s

theorem written_origin (dispatch : EvalCtx) :
    EvalBody.writtenCalleeBinding? evalUnbounded w.fn w.caller dispatch =
      pure (some (w.outer,w.decl)) := by
  change (do
    match ← evalAttempt (lookupLexicalPropertyRaw w.outer w.id w.caller) with
    | .ok r => EvalBody.publicationBinding? evalUnbounded r.owner r.binding r.alg w.caller
    | .error _ => pure none) = _
  rw [w.lookup_raw]
  rfl

def supply (es : List Expr) := NeedSupply.form evalSupplySpread w.caller [] es

def dispatch (origin : CalleeOrigin) (cells : List NeedSupply.Sourced) :=
  evalSuppliedCallCounted origin w.callee cells w.caller [] w.id

def written := CalleeOrigin.written w.fn w.caller

variable {w} {s u t : EvalState} {es : List Expr} {cells : List NeedSupply.Sourced}
    {v : CountedResult} {err : Error}

theorem resolved_ok (h : (w.supply es).runState s = (.ok cells,u))
    (d : (w.dispatch w.written cells).runState u = (.ok v,t)) :
    (evalResolvedCallCounted w.callee es w.caller [] w.id w.written).runState s = (.ok v,t) := by
  apply production_ok (.evalResolvedCallCounted w.callee es w.caller [] w.id w.written)
  change (w.supply es >>= w.dispatch w.written).runState s = _
  rw [bind_value h]
  exact d

theorem resolved_error (h : (w.supply es).runState s = (.ok cells,u))
    (d : (w.dispatch w.written cells).runState u = (.error err,t)) :
    (evalResolvedCallCounted w.callee es w.caller [] w.id w.written).runState s = (.error err,t) := by
  apply production_error (.evalResolvedCallCounted w.callee es w.caller [] w.id w.written)
  change (w.supply es >>= w.dispatch w.written).runState s = _
  rw [bind_value h]
  exact d

theorem formation_error (h : (w.supply es).runState s = (.error err,t)) :
    (evalResolvedCallCounted w.callee es w.caller [] w.id w.written).runState s = (.error err,t) := by
  apply production_error (.evalResolvedCallCounted w.callee es w.caller [] w.id w.written)
  exact bind_failure h (w.dispatch w.written)

theorem call_ok
    (h : (evalResolvedCallCounted w.callee es w.caller [] w.id w.written).runState s = (.ok v,t)) :
    (evalCounted (.call w.fn es) w.caller []).runState s = (.ok v,t) := by
  apply production_ok (.evalCounted (.call w.fn es) w.caller [])
  apply production_ok (.evalCallCountedExpr w.fn es w.caller [])
  change (withCtx w.frame (resolveCalleeAlg w.fn w.caller) >>= fun a =>
    withCtx w.frame (evalResolvedCallCounted a es w.caller [] (openExprName w.fn) w.written)).runState s = _
  rw [bind_value (context_ok _ (w.resolve_callee s)), show openExprName w.fn = w.id from openExprName.eq_1 _]
  exact context_ok _ h

theorem call_error
    (h : (evalResolvedCallCounted w.callee es w.caller [] w.id w.written).runState s = (.error err,t)) :
    (evalCounted (.call w.fn es) w.caller []).runState s = (.error (.withContext w.frame err),t) := by
  apply production_error (.evalCounted (.call w.fn es) w.caller [])
  apply production_error (.evalCallCountedExpr w.fn es w.caller [])
  change (withCtx w.frame (resolveCalleeAlg w.fn w.caller) >>= fun a =>
    withCtx w.frame (evalResolvedCallCounted a es w.caller [] (openExprName w.fn) w.written)).runState s = _
  rw [bind_value (context_ok _ (w.resolve_callee s)), show openExprName w.fn = w.id from openExprName.eq_1 _]
  exact context_error _ h

end Invocation

end Execution
end RustM2
