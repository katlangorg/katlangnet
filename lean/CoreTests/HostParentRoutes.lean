import CoreTests.HostParentDifferential

/-!
Production route checks for the host-parent corpus. These statements and observations
continue to apply after removal of retained-cell read records. The generated differential
module supplies the actual programs, root inputs and receiver classification.
-/

namespace HostParentDifferential
open KatLang
open KatLang.BreakpointReplay

/-- Projection starts with the raw lexical lookup in the supplied context. -/
example (rec : EvalRec) (name : Ident) (caller : EvalCtx) (owner : Algorithm) (rest : List Algorithm)
    (h : caller.callStack = owner :: rest) :
    ∃ k : Except Error ResolvedProperty → EvalM (Option Algorithm),
      EvalBody.projectNeedWritten rec (.resolve name) caller =
        (evalAttempt (lookupLexicalPropertyRaw owner name caller) >>= k) := by
  simp only [EvalBody.projectNeedWritten, h]
  exact ⟨_, rfl⟩

/-- A supplied link establishes its receiver cell and immediately demands its value. -/
example (classify : NeedPlan.CallShape → EvalM PlanRoute) (demand : Nat → EvalM CountedResult) (a : Nat) :
    ∃ k : Nat → CountedResult → EvalM Nat,
      NeedLink.decodeCallee classify demand a = (NeedLink.receiverCell a >>= fun r => demand r >>= k r) :=
  ⟨_, rfl⟩

/-- A suspended call with a written callee name executes its plan. Classification needs no lookup. -/
example (ev : Expr → EvalCtx → ValEnv → EvalM CountedResult) (rec : EvalRec) (demand : Nat → EvalM CountedResult)
    (a : Nat) (name : Ident) (args : OutputBundle) (caller : EvalCtx) (values : ValEnv) :
    NeedDemand.suspendedValue ev rec.planRoute demand a (.expression (.call (.resolve name) args) caller values) =
      (do match ← withCtx (CtxMsg.call (.resolve name))
              (NeedPlan.routeOf rec.planRoute.classify a ⟨.resolve name, args, caller, values, .call⟩) with
          | .intrinsic => reCountValueBoundary <$> ev (.call (.resolve name) args) caller values
          | r => NeedPlan.executeAlong rec.planRoute a ⟨.resolve name, args, caller, values, .call⟩ r) :=
  rfl

example (rec : EvalRec) (name : Ident) (args : OutputBundle) (caller : EvalCtx) (values : ValEnv) :
    rec.planRoute.classify ⟨.resolve name, args, caller, values, .call⟩ = pure .call :=
  rfl

/-- Execution resolves the callee in the cell’s own context. -/
example (rec : EvalRec) (a : Nat) (shape : NeedPlan.CallShape) :
    ∃ k : Algorithm → EvalM CountedResult,
      NeedPlan.executeAlong rec.planRoute a shape .call =
        (withCtx shape.ctxMsg (rec.resolveCalleeAlg shape.callee shape.caller) >>= k) :=
  ⟨_, rfl⟩

example (rec : EvalRec) (name : Ident) (caller : EvalCtx) :
    EvalBody.resolveCalleeAlg rec (.resolve name) caller = rec.resolveAlg (.resolve name) caller :=
  rfl

example (rec : EvalRec) (name : Ident) (caller : EvalCtx) (owner : Algorithm) (rest : List Algorithm)
    (h : caller.callStack = owner :: rest) :
    EvalBody.resolveAlg rec (.resolve name) caller = rec.lookupLexical owner name caller := by
  simp only [EvalBody.resolveAlg, h]

example (rec : EvalRec) (owner : Algorithm) (name : Ident) (caller : EvalCtx) :
    ∃ k : ResolvedProperty → EvalM ResolvedProperty,
      EvalBody.lookupLexicalProperty rec owner name caller = (lookupLexicalPropertyRaw owner name caller >>= k) :=
  ⟨_, rfl⟩

example (rec : EvalRec) (owner : Algorithm) (name : Ident) (caller : EvalCtx) :
    ∃ k : ResolvedProperty → EvalM Algorithm,
      rec.lookupLexical owner name caller = (rec.lookupLexicalProperty owner name caller >>= k) :=
  ⟨_, rfl⟩

/-- A planned invocation assigns its written call receiver a single receiver cell. -/
example (source : Expr) (callee : Expr) (args : OutputBundle) (caller : EvalCtx) (values : ValEnv) :
    NeedLink.supplyReceiver .link source (.call callee args) caller values =
      allocateNeedAs .receiver (.expression source caller values) :=
  rfl

/-- Both channels demand the receiver cell as soon as they establish it. -/
example (rec : EvalRec) (link : Nat) :
    ∃ k : Nat → NeedCell → Result → EvalM (Option Algorithm),
      EvalBody.plannedLinkCallable rec link =
        (show EvalM (Option Algorithm) from do
          let cell ← NeedLink.receiverCell link
          let some linkCell := (← get).needs[link]? | throw (Error.illegalInEval "invalid need address")
          EvalBody.plannedReceiverValue rec linkCell cell >>= k cell linkCell) :=
  ⟨_, rfl⟩

example (rec : EvalRec) (cell : Nat) (link : NeedCell) (callee : Expr) (args : OutputBundle) (fallback : Expr)
    (caller : EvalCtx) (values : ValEnv)
    (h : link.suspension = .expression (.dotMember (.call callee args) "Algorithm" fallback none) caller values) :
    EvalBody.plannedReceiverValue rec link cell = Prod.fst <$> rec.demandNeedRecursive cell := by
  simp only [EvalBody.plannedReceiverValue, h, linkEdge?]
  rfl

/-- An argumentless edge goes to the evaluator at the cell address. The receiver role selects the invocation receiver read. -/
example (ev : Expr → EvalCtx → ValEnv → EvalM CountedResult) (route : NeedPlan.Route)
    (demand : Nat → EvalM CountedResult) (a : Nat) (receiver fallback : Expr) (caller : EvalCtx) (values : ValEnv) :
    NeedDemand.suspendedValue ev route demand a (.expression (.dotMember receiver "Algorithm" fallback none) caller values) =
      (reCountValueBoundary <$> ev (.dotMember receiver "Algorithm" fallback none) caller values) :=
  rfl

example (rec : EvalRec) (a : Nat) (receiver fallback : Expr) (ctx : EvalCtx) (env : ValEnv) :
    EvalBody.evalSuppliedAt rec a (.dotMember receiver "Algorithm" fallback none) ctx env =
      (do if ← NeedLink.isInvocationReceiver a then
            let value ← EvalBody.invocationReceiverValue rec receiver ctx env
            pure (value, Result.valueCount value)
          else if ← rec.algorithmIntrinsicRoute receiver ctx then rec.linkValue a
          else rec.evalCounted (.dotMember receiver "Algorithm" fallback none) ctx env) :=
  rfl

/-- A call has no receiver identity. Its value evaluation begins by resolving the callee. -/
example (rec : EvalRec) (receiver : Expr) (ctx : EvalCtx) (env : ValEnv) :
    ∃ k : Option Algorithm → EvalM Result,
      EvalBody.invocationReceiverValue rec receiver ctx env = (rec.resolveDotReceiver? receiver ctx >>= k) ∧
        k none = withNestedMissingOutput (rec.eval receiver ctx env) :=
  ⟨_, rfl, rfl⟩

example (rec : EvalRec) (f : Expr) (args : OutputBundle) (ctx : EvalCtx) :
    ∃ k : Except Error Algorithm → EvalM (Option Algorithm),
      EvalBody.resolveDotReceiver? rec (.call f args) ctx = (evalAttempt (rec.resolveAlg (.call f args) ctx) >>= k) ∧
        k (.error (Error.notAnAlgorithm "call expression")) = pure none :=
  ⟨_, rfl, rfl⟩

example (rec : EvalRec) (f : Expr) (args : OutputBundle) (ctx : EvalCtx) :
    EvalBody.resolveAlg rec (.call f args) ctx = .error (Error.notAnAlgorithm "call expression") :=
  rfl

example (rec : EvalRec) (receiver : Expr) (ctx : EvalCtx) (env : ValEnv) :
    ∃ k : CountedResult → EvalM Result, rec.eval receiver ctx env = (rec.evalCounted receiver ctx env >>= k) :=
  ⟨_, rfl⟩

example (rec : EvalRec) (f : Expr) (args : OutputBundle) (ctx : EvalCtx) (env : ValEnv) :
    EvalBody.evalCounted rec (.call f args) ctx env = rec.evalCallCountedExpr f args ctx env :=
  rfl

example (rec : EvalRec) (name : Ident) (args : OutputBundle) (ctx : EvalCtx) (env : ValEnv) :
    ∃ k : Algorithm → EvalM CountedResult,
      EvalBody.evalCallCountedExpr rec (.resolve name) args ctx env =
        (withCtx (CtxMsg.call (.resolve name)) (rec.resolveCalleeAlg (.resolve name) ctx) >>= k) :=
  ⟨_, rfl⟩

/-- A supplied dotted receiver first selects its route, then executes along that route. -/
example (ev : Expr → EvalCtx → ValEnv → EvalM CountedResult) (route : NeedPlan.Route)
    (demand : Nat → EvalM CountedResult) (a : Nat) (name member : Ident) (fallback : Expr) (args : OutputBundle)
    (caller : EvalCtx) (values : ValEnv) :
    ∃ k : PlanRoute → EvalM CountedResult,
      NeedDemand.suspendedValue ev route demand a
          (.expression (.dotMember (.resolve name) member fallback (some args)) caller values) =
        (withCtx (CtxMsg.dotCall (.resolve name) member)
          (NeedPlan.routeOf route.classify a ⟨.dotMember (.resolve name) member fallback none, args, caller, values,
            .dot (.resolve name) member fallback⟩) >>= k) ∧
      k .call = NeedPlan.executeAlong route a ⟨.dotMember (.resolve name) member fallback none, args, caller, values,
        .dot (.resolve name) member fallback⟩ .call :=
  ⟨_, rfl, rfl⟩

theorem openGetRunState (s : EvalState) : (get : EvalM EvalState).runState s = (.ok s, s) := rfl

/-- A fresh dotted plan classifies by resolving the receiver. A written head starts with a lexical lookup. -/
example (classify : NeedPlan.CallShape → EvalM PlanRoute) (a : Nat) (shape : NeedPlan.CallShape) (s : EvalState)
    (cell : NeedCell) (h : s.needs[a]? = some cell) (hr : cell.route = none) :
    ∃ record : PlanRoute → EvalM PlanRoute,
      (NeedPlan.routeOf classify a shape).runState s = (classify shape >>= record).runState s := by
  refine ⟨fun r => show EvalM PlanRoute from do
    match ((← get).needs[a]?).bind NeedCell.route with
    | some recorded => pure recorded
    | none =>
      NeedPlan.setRoute a r
      pure r, ?_⟩
  simp only [NeedPlan.routeOf, EvalM.bind_runState, openGetRunState, h, hr]
  rfl

example (rec : EvalRec) (name member : Ident) (fallback : Expr) (args : OutputBundle) (caller : EvalCtx)
    (values : ValEnv) :
    ∃ k : Option Algorithm → EvalM PlanRoute,
      rec.planRoute.classify ⟨.dotMember (.resolve name) member fallback none, args, caller, values,
          .dot (.resolve name) member fallback⟩ = (rec.resolveDotReceiver? (.resolve name) caller >>= k) :=
  ⟨_, rfl⟩

example (rec : EvalRec) (name : Ident) (caller : EvalCtx) (owner : Algorithm) (rest : List Algorithm)
    (h : caller.callStack = owner :: rest) :
    ∃ k : ResolvedProperty → EvalM (Option Algorithm),
      EvalBody.resolveDotReceiver? rec (.resolve name) caller = (lookupLexicalPropertyRaw owner name caller >>= k) := by
  simp only [EvalBody.resolveDotReceiver?, h]
  exact ⟨_, rfl⟩

/-- The member route projects the path again in the same context at execution. -/
example (rec : EvalRec) (name member : Ident) (fallback : Expr) (caller : EvalCtx) :
    ∃ k : Option Algorithm → EvalM Algorithm,
      EvalBody.resolveCalleeAlg rec (.dotMember (.resolve name) member fallback none) caller =
        (rec.projectNeedStructuralMember (.dotMember (.resolve name) member fallback none) caller >>= k) :=
  ⟨_, rfl⟩

example (rec : EvalRec) (name member : Ident) (fallback : Expr) (caller : EvalCtx) :
    ∃ k : Option Algorithm → EvalM (Option Algorithm),
      EvalBody.projectNeedStructuralMember rec (.dotMember (.resolve name) member fallback none) caller =
        (rec.projectNeedStructuralMember (.resolve name) caller >>= k) :=
  ⟨_, rfl⟩

example (rec : EvalRec) (name : Ident) (caller : EvalCtx) (owner : Algorithm) (rest : List Algorithm)
    (h : caller.callStack = owner :: rest) :
    ∃ k : ResolvedProperty → EvalM (Option Algorithm),
      EvalBody.projectNeedStructuralMember rec (.resolve name) caller = (lookupLexicalPropertyRaw owner name caller >>= k) := by
  simp only [EvalBody.projectNeedStructuralMember, h]
  exact ⟨_, rfl⟩

/-- An argumentless path resolves its receiver first, all the way to its head. -/
example (rec : EvalRec) (receiver : Expr) (member : Ident) (fallback : Expr) (args : OutputBundle) (caller : EvalCtx)
    (values : ValEnv) :
    ∃ k : Option Algorithm → EvalM PlanRoute,
      rec.planRoute.classify ⟨.dotMember receiver member fallback none, args, caller, values,
          .dot receiver member fallback⟩ = (rec.resolveDotReceiver? receiver caller >>= k) :=
  ⟨_, rfl⟩

example (rec : EvalRec) (o : Expr) (n : Ident) (fb : Expr) (ctx : EvalCtx) :
    ∃ k : Option Algorithm → EvalM (Option Algorithm),
      EvalBody.resolveDotReceiver? rec (.dotMember o n fb none) ctx = (rec.resolveDotReceiver? o ctx >>= k) :=
  ⟨_, rfl⟩

example (rec : EvalRec) (receiver : Expr) (member : Ident) (fallback : Expr) (caller : EvalCtx) :
    ∃ k : Option Algorithm → EvalM Algorithm,
      EvalBody.resolveCalleeAlg rec (.dotMember receiver member fallback none) caller =
        (rec.projectNeedStructuralMember (.dotMember receiver member fallback none) caller >>= k) :=
  ⟨_, rfl⟩

example (rec : EvalRec) (o : Expr) (n : Ident) (fb : Expr) (ctx : EvalCtx) :
    ∃ k : Option Algorithm → EvalM (Option Algorithm),
      EvalBody.projectNeedStructuralMember rec (.dotMember o n fb none) ctx = (rec.projectNeedStructuralMember o ctx >>= k) :=
  ⟨_, rfl⟩

/-- A named invocation receiver resolves the name for its identity and again for its value. -/
example (rec : EvalRec) (receiver : Expr) (ctx : EvalCtx) (env : ValEnv) :
    ∃ k : Option Algorithm → EvalM Result,
      EvalBody.invocationReceiverValue rec receiver ctx env = (rec.resolveDotReceiver? receiver ctx >>= k) ∧
        k none = withNestedMissingOutput (rec.eval receiver ctx env) ∧
        ∀ alg, k (some alg) = rec.referenceReceiverValue receiver alg ctx env :=
  ⟨_, rfl, rfl, fun _ => rfl⟩

example (rec : EvalRec) (target : Expr) (alg : Algorithm) (ctx : EvalCtx) (env : ValEnv) :
    EvalBody.referenceReceiverValue rec target alg ctx env =
      (do
        let valueAlg := (← rec.resolveAliasValueTarget alg ctx).alg
        if !(← hasSuppliedParameterCell target ctx env) then
          match zeroArgumentDemandError? (some target) valueAlg with
          | some err => .error err
          | none => pure ()
        rec.evalDotStringReceiverValue target alg ctx env) :=
  rfl

example (rec : EvalRec) (n : Ident) (alg : Algorithm) (ctx : EvalCtx) (env : ValEnv) (owner : Algorithm)
    (rest : List Algorithm) (h : ctx.callStack = owner :: rest) :
    ∃ k : ResolvedProperty → EvalM Result,
      EvalBody.evalDotStringReceiverValue rec (.resolve n) alg ctx env =
        withNestedMissingOutput (lookupLexicalPropertyRaw owner n ctx >>= k) := by
  simp only [EvalBody.evalDotStringReceiverValue, h]
  exact ⟨_, rfl⟩

example (rec : EvalRec) (e : Expr) (ctx : EvalCtx) (env : ValEnv) :
    rec.eval e ctx env = (rec.evalCounted e ctx env >>= fun out => pure out.fst) :=
  rfl

example (rec : EvalRec) (n : Ident) (ctx : EvalCtx) (env : ValEnv) (owner : Algorithm) (rest : List Algorithm)
    (h : ctx.callStack = owner :: rest) :
    ∃ k : AliasTerminal → EvalM CountedResult,
      EvalBody.evalCounted rec (.resolve n) ctx env = (rec.lookupLexicalValueProperty owner n ctx >>= k) := by
  simp only [EvalBody.evalCounted, h]
  exact ⟨_, rfl⟩

example (rec : EvalRec) (owner : Algorithm) (n : Ident) (ctx : EvalCtx) :
    ∃ k : ResolvedProperty → EvalM AliasTerminal,
      EvalBody.lookupLexicalValueProperty rec owner n ctx = (lookupLexicalPropertyRaw owner n ctx >>= k) :=
  ⟨_, rfl⟩

/-- A dotted-call receiver evaluates its memberless carrier’s row one push below the caller. -/
example (rec : EvalRec) (o : Expr) (n : Ident) (fb : Expr) (args : OutputBundle) (ctx : EvalCtx) :
    EvalBody.resolveDotReceiver? rec (.dotMember o n fb (some args)) ctx =
      (do
        match ← evalAttempt (rec.resolveAlg (.dotMember o n fb (some args)) ctx) with
        | .ok a => pure (some a)
        | .error (.notAnAlgorithm _) => pure none
        | .error err => .error err) :=
  rfl

example (rec : EvalRec) (o : Expr) (n : Ident) (fb : Expr) (args : OutputBundle) (ctx : EvalCtx) :
    EvalBody.resolveAlg rec (.dotMember o n fb (some args)) ctx =
      identifyRuntimeAlgorithm (wireToCaller ctx (Algorithm.ofExpr (.dotMember o n fb (some args)))) :=
  rfl

example (ctx : EvalCtx) (e : Expr) (s : Nat) :
    ∃ p, (wireToCaller ctx (Algorithm.ofExpr e)).withDeclarationId (some (.runtime s)) =
      .mk p [] [] [] [e] (some (.runtime s)) := by
  unfold wireToCaller Algorithm.ofExpr
  split
  · exact ⟨_, rfl⟩
  · exact ⟨_, rfl⟩

example (rec : EvalRec) (o : Expr) (n : Ident) (fb : Expr) (args : OutputBundle) (alg : Algorithm) (ctx : EvalCtx)
    (env : ValEnv) :
    EvalBody.evalDotStringReceiverValue rec (.dotMember o n fb (some args)) alg ctx env =
      withNestedMissingOutput (rec.evalZeroArgumentDemandOutput alg ctx env) :=
  rfl

example (rec : EvalRec) (a : Algorithm) (ctx : EvalCtx) (env : ValEnv) :
    rec.evalZeroArgumentDemandOutput a ctx env =
      (rec.evalZeroArgumentDemandOutputCounted a ctx env >>= fun out => pure out.fst) :=
  rfl

example (rec : EvalRec) (p : Option ScopeCtx) (op : List Expr) (pr : List PropDef) (out : OutputBundle)
    (id : Option PropertyIdentity) (ctx : EvalCtx) (env : ValEnv) :
    EvalBody.evalZeroArgumentDemandOutputCounted rec (.mk p [] op pr out id) ctx env =
      rec.evalAlgOutputCounted (.mk p [] op pr out id) ctx env :=
  rfl

example (rec : EvalRec) (a : Algorithm) (ctx : EvalCtx) (env : ValEnv) :
    rec.evalAlgOutputCounted a ctx env = rec.evalAlgOutputCountedCore a ctx env :=
  rfl

example (rec : EvalRec) (a : Algorithm) (ctx : EvalCtx) (env : ValEnv) :
    EvalBody.evalAlgOutputCountedCore rec a ctx env =
      (rec.evalAlgOutputPreparedCore a ctx env >>= fun out => pure out.counted) :=
  rfl

example (rec : EvalRec) (p : Option ScopeCtx) (e : Expr) (id : Option PropertyIdentity) (ctx : EvalCtx) (env : ValEnv) :
    ∃ k : EvalCtx → EvalM PreparedAlgorithmOutput,
      EvalBody.evalAlgOutputPreparedCore rec (.mk p [] [] [] [e] id) ctx env =
        (pure () >>= fun _ => pure () >>= fun _ => enterAlgorithmBody (.mk p [] [] [] [e] id) ctx env >>= k) :=
  ⟨_, rfl⟩

example (rec : EvalRec) (e : Expr) (rowCtx : EvalCtx) (env : ValEnv) :
    ∃ k : CountedResult → EvalM PreparedAlgorithmOutput,
      EvalBody.evalOutputRowsPreparedCore rec [e] rowCtx env =
        (withNestedMissingOutput (rec.evalCounted e rowCtx env) >>= k) :=
  ⟨_, rfl⟩

example (rec : EvalRec) (o : Expr) (n : Ident) (fb : Expr) (argsOpt : Option OutputBundle) (ctx : EvalCtx)
    (env : ValEnv) :
    EvalBody.evalCounted rec (.dotMember o n fb argsOpt) ctx env =
      withCtx (CtxMsg.dotCall o n) (rec.evalDotCallCounted o n fb argsOpt ctx env) :=
  rfl

example (rec : EvalRec) (o : Expr) (n : Ident) (fb : Expr) (argsOpt : Option OutputBundle) (ctx : EvalCtx)
    (env : ValEnv) :
    ∃ k : Option Algorithm → EvalM CountedResult,
      EvalBody.evalDotCallCounted rec o n fb argsOpt ctx env = (rec.resolveDotReceiver? o ctx >>= k) :=
  ⟨_, rfl⟩

/-- The replays start from the same admitted root as the public run. -/
example (program : Expr) (rows : RootRowInputs) (root : Algorithm)
    (incoming : program.holdsActivatedHostLevel = false)
    (identified : (identifyPropertyExpr program).run' 0 = .algorithmExpr root)
    (ready : Algorithm.acceptsZeroSuppliedArguments (wireToCaller { callStack := [preludeAlg] } root) = true) :
    runResultM program rows = openNameRun evalUnbounded root :=
  runResultM_eq_openNameRun program rows root incoming identified ready

/-- A demand marks its suspended cell as evaluating before computing its value. -/
example (ev : Expr → EvalCtx → ValEnv → EvalM CountedResult) (route : NeedPlan.Route)
    (demand : Nat → EvalM CountedResult) (a : Nat) (s : EvalState) (cell : NeedCell)
    (h : s.needs[a]? = some cell) (hs : cell.state = .suspended) :
    ∃ k : Except Error CountedResult → EvalM CountedResult,
      (NeedDemand.step ev route demand a).runState s =
        (evalAttempt (NeedDemand.suspendedValue ev route demand a cell.suspension) >>= k).runState
          { s with needs := s.needs.modify a (fun c => { c with state := .evaluating }) } := by
  refine ⟨fun outcome => show EvalM CountedResult from do
    modify fun s => { s with needs := s.needs.modify a (fun cell => { cell with state := .completed outcome }) }
    return ← outcome, ?_⟩
  simp only [NeedDemand.step, EvalM.bind_runState, openGetRunState, h, hs, EvalM.modify_runState]

/-- Invocation executes the recorded route, including the fallback callee on extension calls. -/
example (rec : EvalRec) (a : Nat) :
    EvalBody.invokeCallReferenceValue rec (.callRef a) = NeedPlan.invoke rec.planRoute ⟨a⟩ :=
  rfl

example (route : NeedPlan.Route) (a : Nat) (shape : NeedPlan.CallShape) :
    ∃ k : PlanRoute → EvalM CountedResult,
      NeedPlan.execute route a shape = (withCtx shape.ctxMsg (NeedPlan.routeOf route.classify a shape) >>= k) ∧
        k .call = NeedPlan.executeAlong route a shape .call ∧
        k .extension = NeedPlan.executeAlong route a shape .extension :=
  ⟨_, rfl, rfl, rfl⟩

example (route : NeedPlan.Route) (a : Nat) (eff : NeedPlan.CallShape) :
    NeedPlan.calleeAlong route a eff .call = route.target eff.callee eff.caller ∧
      NeedPlan.calleeAlong route a eff .extension = route.target eff.callee eff.caller :=
  ⟨rfl, rfl⟩

example (receiver : Expr) (name : Ident) (fallback : Expr) (args : OutputBundle) (caller : EvalCtx)
    (values : ValEnv) :
    (NeedPlan.effective ⟨.dotMember receiver name fallback none, args, caller, values, .dot receiver name fallback⟩
      .extension).callee = fallback :=
  rfl

/-- A recorded route is returned as it is: no execution after the first classifies again. -/
example (classify : NeedPlan.CallShape → EvalM PlanRoute) (a : Nat) (shape : NeedPlan.CallShape) (s : EvalState)
    (cell : NeedCell) (r : PlanRoute) (h : s.needs[a]? = some cell) (hr : cell.route = some r) :
    (NeedPlan.routeOf classify a shape).runState s = (.ok r, s) := by
  simp only [NeedPlan.routeOf, EvalM.bind_runState, openGetRunState, h, hr]
  rfl

def openRouteText : Option PlanRoute → String
  | some .call => "call"
  | some .algorithm => "algorithm"
  | some .extension => "extension"
  | some .intrinsic => "intrinsic"
  | none => "none"

def openValueText : NeedState → String
  | .suspended => "suspended"
  | .evaluating => "evaluating"
  | .completed (.ok _) => "ok"
  | .completed (.error err) => "err " ++ errCategory err

/-- Ordinary errors retain the heap. An incomplete run supplies no route or tick evidence. -/
private def completedState? (c : ProgramCase) : Option EvalState :=
  let (outcome, state) := (runResultM c.expr c.rootRows).runState EvalState.empty
  outcome.completed?.map fun _ => state

/-- HP-25 records the route and the state of the value independently, in allocation order. -/
def openPlanRouteStates (c : ProgramCase) : Option (List String) := do
  let state ← completedState? c
  guard (state.needs.size ≤ 1024)
  let mut entries := #[]
  for cell in state.needs do
    let .expression (.dotMember receiver member _ (some _)) _ _ := cell.suspension | continue
    let some name := openHeadName? receiver | continue
    entries := entries.push (name ++ "." ++ member ++ " route=" ++ openRouteText cell.route ++ " value=" ++ openValueText cell.state)
  return entries.toList

/-- Cell `a`'s VALUE began. -/
def openBegun (a : Nat) (s : EvalState) : Bool :=
  match s.needs[a]? with
  | some { state := .suspended, .. } => false
  | some _ => true
  | none => false

/-- Plan `a`'s route was classified: recorded, classified by its VALUE (which began first), or SELECTED by a
    loop setup whose step's supply depends on the selection (owner decision C2-1, `NeedPlan.selectedViewCells`).
    That selection consumes the head like a classification but records no route: it establishes the callee cell of
    a dotted plan that is no link (`NeedPlan.deferredCalleeCell`), which no other operation establishes without
    recording the route, and it prepares the bundle in between, which demands no cell. -/
def openRouted (a : Nat) (s : EvalState) : Bool :=
  match s.needs[a]? with
  | some cell =>
    cell.route.isSome || openBegun a s
      || (cell.callee.isSome
        && match NeedPlan.ofSuspension? cell.suspension with
          | some shape => (linkEdge? shape.callee).isNone
          | none => false)
  | none => false

/-- The witnesses compare names provided by an `open`. A direct lexical hit takes
    precedence, and a failed lookup contributes no selection. -/
private def providedByOpen (name : Ident) (caller : EvalCtx) (state : EvalState) : Bool :=
  match caller.callStack with
  | [] => false
  | owner :: _ =>
    (lookupLexicalDirect owner name).isNone &&
      (((lookupLexicalPropertyRaw owner name caller).runState state).1 matches .ok _)

/-- Allocation order of demanded plain calls through an `open`, excluding links' receiver cells. -/
def openPlainCallOrder (c : ProgramCase) : Option (List String) := do
  let state ← completedState? c
  let receivers := suppliedLinkReceivers state.needs
  let mut names := #[]
  for a in List.range state.needs.size do
    if receivers.contains a || !openBegun a state then continue
    let some cell := state.needs[a]? | failure
    let .expression (.call (.resolve name) _) caller _ := cell.suspension | continue
    if !providedByOpen name caller state then continue
    names := names.push name
  return names.toList

/-- Allocation order of plain dotted plans. Every witness must have selected a route. -/
def openPlainRouteOrder (c : ProgramCase) : Option (List String) := do
  let state ← completedState? c
  let receivers := suppliedLinkReceivers state.needs
  let mut names := #[]
  for a in List.range state.needs.size do
    if receivers.contains a then continue
    let some cell := state.needs[a]? | failure
    let .expression (.dotMember receiver _ _ (some _)) caller _ := cell.suspension | continue
    let some name := openHeadName? receiver | continue
    if !providedByOpen name caller state then continue
    guard (openRouted a state)
    names := names.push name
  return names.toList

/-- The callee name and context of a plan whose executions read their callee afresh: a call of a written name, or a
    dotted plan whose recorded route is the extension route and whose fallback is a written name. -/
def openInvokeCallee? (cell : NeedCell) : Option (Ident × EvalCtx) :=
  match cell.suspension with
  | .expression (.call (.resolve name) _) caller _ => some (name, caller)
  | .expression (.dotMember _ _ (.resolve name) (some _)) caller _ =>
      if cell.route == some .extension then some (name, caller) else none
  | _ => none

/-- Whether `call` is an `Invoke()` execution of plan `a` (C#: `Evaluator.InvokeCallReferenceValue` over a reference
    to that plan). -/
def openInvokeOf (a : Nat) : EvalCall → Bool
  | .invokeCallReferenceValue (.callRef b) => b == a
  | _ => false

/-- HP-28 observes the tick at entry to each invocation of a named call or extension.
    Each such callee ticks once. Two plans at one tick would make the observation ambiguous. -/
def openInvokeTicks (c : ProgramCase) : Option (List Nat) := do
  let state ← completedState? c
  let plans := (List.range state.needs.size).filter fun a =>
    match state.needs[a]?.bind openInvokeCallee? with
    | some (name, caller) => providedByOpen name caller state
    | none => false
  let root ← openRunRoot? c.expr
  let mut ticks := #[]
  for tick in List.range (state.tickCounter + 1) do
    let hits := plans.filter fun a =>
      openReplayStops root (fun call s => openInvokeOf a call && s.tickCounter == tick)
    guard (hits.length ≤ 1)
    if !hits.isEmpty then ticks := ticks.push tick
  return ticks.toList

-- Expectations carried forward from the host-parent guards at 96fdabb3.
#guard openPlanRouteStates hp_25a == some ["Box.Mk route=call value=ok"]
#guard openPlanRouteStates hp_25b == some ["Box.Mk route=call value=suspended"]
#guard openPlanRouteStates hp_25c == some ["Box.Mk route=call value=ok"]
#guard openPlanRouteStates hp_25d == some ["Box.Mk route=call value=suspended"]
#guard openPlanRouteStates hp_25e == some ["Box.Mk route=call value=ok"]
#guard openPlanRouteStates hp_25f == some ["Box.Mk route=call value=suspended"]
#guard openPlanRouteStates hp_25g == some ["Box.Mk route=call value=ok"]
#guard openPlanRouteStates hp_25h == some ["Box.Mk route=call value=suspended"]
#guard openPlanRouteStates hp_25i == some ["Box.Mk route=call value=ok"]
#guard openPlanRouteStates hp_25j == some ["Box.Mk route=call value=ok"]
#guard openPlanRouteStates hp_25k == some ["Box.Mk route=call value=ok"]
#guard openPlanRouteStates hp_25l == some ["Box.Mk route=call value=ok"]
#guard openPlanRouteStates hp_25m == some ["R.Algorithm route=algorithm value=ok"]
#guard openPlanRouteStates hp_25n == some ["R.Algorithm route=algorithm value=ok"]
#guard openPlanRouteStates hp_25o == some ["Box.Mk route=call value=ok"]
#guard openPlanRouteStates hp_25p == some ["Box.Mk route=call value=ok"]
#guard openPlanRouteStates hp_25q == some ["Box.Mk route=call value=ok"]
#guard openPlanRouteStates hp_25r == some ["Box.Mk route=call value=suspended"]
#guard openPlanRouteStates hp_25s == some ["Box.Mk route=call value=suspended"]
#guard openPlanRouteStates hp_25t == some ["Box.Mk route=call value=suspended"]
#guard openPlanRouteStates hp_25u == some ["Box.Mk route=call value=ok"]
#guard openPlanRouteStates hp_25v == some ["Box.Mk route=call value=ok", "Box.Mk route=call value=ok"]
#guard openPlanRouteStates hp_25w == some ["Box.Mk route=call value=ok", "Box.Mk route=call value=ok"]

#guard openInvokeTicks hp_28a == some [0, 1]
#guard openInvokeTicks hp_28b == some [0, 2]
#guard openInvokeTicks hp_28c == some [0, 1, 2]
#guard openInvokeTicks hp_28d == some [0, 2]
#guard openInvokeTicks hp_28e == some [0, 1]
#guard openInvokeTicks hp_28f == some [0, 1]
#guard openInvokeTicks hp_28g == some []
#guard openInvokeTicks hp_28h == some [1]

#guard openPlainCallOrder hp_24f == some ["G", "H"]
#guard openPlainCallOrder hp_24f != some ["H", "G"]
#guard openPlainCallOrder hp_27a == some ["G", "G", "H"]
#guard openPlainCallOrder hp_27a != some ["G", "H", "G"]
#guard openPlainRouteOrder hp_26k == some ["R", "R2"]
#guard openPlainRouteOrder hp_26k != some ["R2", "R"]
#guard openPlainRouteOrder hp_27c == some ["R", "R2", "R"]
#guard openPlainRouteOrder hp_27c != some ["R2", "R", "R"]

end HostParentDifferential
