import KatLang

/-! Lean 14, C3. Two properties keep their names and exposures while their algorithm
    declarations change places. This is a binding-cell key comparison. -/
namespace CrossExposure
open KatLang

def slot (name : String) (exposure : PropExposure) (propertyId algorithmId : Nat) : PropDef :=
  { privateLocalProp name exposure (.alias none [] [] (.param "p") (some (.shared algorithmId)))
    with identity := some (.shared propertyId) }

def owner (first second : Nat) : Algorithm :=
  (alg ["p"] [] [slot "A" .exported 10 first,
    slot "B" (.localCapturedAncestorParams ["p"]) 11 second] [.num 1]).withDeclarationId (some (.shared 20))

def rawPair : Expr := .capture [.algorithmExpr (owner 7 8), .algorithmExpr (owner 8 7)]

/-- Take the two owners from ONE jointly identified input. Supply the invocation from C3 at
    observation time, as input scopes do not carry the evaluator's activation. -/
def observes (e : Expr) (marked : Bool) : Bool := Id.run do
  let prepared := (identifyPropertyExpr e).run' 0
  -- The encoder's pair must pass public admission. The unmarked pair is a direct key probe.
  if marked then
    unless checkProgramAdmission prepared matches .ok () do return false
  let .capture [.algorithmExpr l, .algorithmExpr r] := prepared | return false
  let [la, lb] := l.props | return false
  let [ra, rb] := r.props | return false
  let decl := fun (a : Algorithm) => PropertyIdentity.callableDeclaration a.declarationId
  unless (decl l).isSome && decl l == decl r && (decl la.alg).isSome && (decl lb.alg).isSome &&
    decl la.alg != decl lb.alg && decl la.alg == decl rb.alg && decl lb.alg == decl ra.alg do return false
  let ls := l.asScopeCtx.withActivation 0
  let rs := r.asScopeCtx.withActivation 0
  let a := la.alg.withParent (some ls)
  let b := rb.alg.withParent (some rs)
  let ctx : EvalCtx := { callStack := [], bindingContext := 99 }
  let state : EvalState := { lexicalActivations := #[{ values := [], bindingContext := 3, ownsInvocation := true }] }
  let lm := PropertyIdentity.componentToken? l.declarationId
  let rm := PropertyIdentity.componentToken? r.declarationId
  let expectedOwners := if marked then lm.isSome && rm.isSome && lm != rm
    else lm.isNone && rm.isNone && reprStr (cacheScopeShape ls) == reprStr (cacheScopeShape rs)
  return expectedOwners && aliasCellIsExported a && !aliasCellIsExported b &&
    aliasCellBindingContext a ctx state == some 3 && aliasCellBindingContext b ctx state == some 3 &&
    ((aliasBindingCellKey a ctx state == aliasBindingCellKey b ctx state) == !marked)

#guard match checkProgramAdmission ((identifyPropertyExpr rawPair).run' 0) with
  | .error v => v == .propertyIdentityConflict 10 "A" "A"
  | .ok () => false
#guard observes rawPair false
-- Both slots in the same order select the same exposure for declaration 7.
#guard !observes (.capture [.algorithmExpr (owner 7 8), .algorithmExpr (owner 7 8)]) false

end CrossExposure
