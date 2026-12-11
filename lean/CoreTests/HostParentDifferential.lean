import KatLang
import CoreTests.StructuralIdentity
import KatLangArityLaws.BreakpointReplay

/-!
GENERATED FILE - DO NOT EDIT BY HAND.

HOST-DIFF-1: Lean/C# differential corpus of HOST-BUILT ASTs with pre-wired `ScopeCtx`
parent chains (dotnet/tests/KatLang.Tests/HostParentDifferential/HostParentDifferentialCorpus.cs).
Each program below is `LeanAstEncoder`'s encoding of the SAME constructed C# AST the C#
evaluator ran on every route (plain, counted, generic, optimized, suspending async); each
`#guard` pins the C# neutral observation and the C# published zero-argument cache entries
(per property name, and in total), on success and on failure alike (KL-06). A successful
case's `structural` guard also pins the C# `kl-struct-v1` identity of its value against the
Lean exporter's text (KL-07 pilot; `CoreTests/StructuralIdentity.lean`). A case with a reviewed
`tick()` count (`ExpectedTickCount`) guards the final `tickCounter` of its counted run at that
count, which the generator first requires of C#'s generic, optimized and suspending async routes.
Every case that names a tick builtin or executes `tick()` on a C# route has such a count, `0`
included: the generator refuses a case without one.
Every case of HP-19 to HP-32, HP-35 and HP-39 whose tree is the front end's own classification of
ordinary source also guards Lean's exposure judgment on that matched input (`exposureAgrees`, Q-59,
with its `eraseExposure` control
when the tree carries a local-only member). A case of an R-1
family (HP-19 to HP-29) also guards its `openConsumptions`, `openReceiverConsumptions`,
`openInvocationReceiverConsumptions`, `openReceiverHeadConsumptions`,
`openReceiverHeadRepeats`, `openPlainCallConsumptions`, `openPlainRouteConsumptions` and
`openInvokeCalleeConsumptions` (ledger R-1, the open-target rule's evidence): the open
selections its retained cells' computations consume at a supplied name's projection, at a
supplied link receiver's callee, at a planned `.Algorithm` invocation's receiver, at a
supplied link's dotted receiver's head and again at its member route's execution (the held
member call, owner decision 2026-12-05), at a plain supplied call's callee, at a plain
supplied dotted plan's route head and at each
`Invoke()` execution's callee, each with its target admissions in order, against the C#
observation (`OpenConsumptionTrace`). The two plain sites follow the demand order, and the
invoke site the execution order, that breakpoint replays of the Lean run observe
(`openDemandOrder`, `openInvokeCalleeConsumptions`); the replays are the maintained
`KatLangArityLaws/BreakpointReplay.lean`, whose kernel theorems state when a replay stops
(`openBreakAt_prefix`, `openRunStops_spec`). An equality guard requires a definite observation from Lean.
A missing trace also fails the guard, including a suspended open-provided head with no recorded route.
A reviewed divergence would be excluded from the comparable partition, its guards pinning
Lean's own observation and that it is not C#'s; there is none (the R-1 head-repeat witnesses
HP-25a…h were divergent until the owner decision of 2026-12-05 and are comparable since). Every comparable case
also guards its `heldPlanEvents` (ledger R-1, the held member call): each held plan's route
classification, member-route executions and callee projection, in order, with the plan's identity
(`<path>#<n>`, attributed by the cell the enclosing evaluator calls name, `heldBreakAt`), the
attachment, the verdict and the publications at each, observed by breakpoint replays against the C#
observation (`HeldPlanEventTrace`). A case with held plan events also guards their admission evidence
(`heldPlanConsumptions`): the open selection each route, execution and callee projection consumed. The
two witnesses whose plans share their path text in one context (HP-25v/w) also guard that the
attribution by context and path text alone is undetermined (`heldPlanEventsWith false`); `!=` guards
below pin one-step mutations of five witnesses' events and three witnesses' evidence.
The LEAN ONLY guards record the plan route and VALUE state (`openPlanRouteStates`, HP-25a…w),
the final heap's allocation order for plain supplied calls (`openPlainCallOrder`, HP-24f and HP-27a)
and plain dotted plans (`openPlainRouteOrder`, HP-26k and HP-27c), and HP-30's final
runtime-declaration counter (`nextRuntimeDeclaration`). The allocation-order guards pin the
reviewed order and its difference from the demand order used in the cross-engine traces.

Partition (machine-checked by the `*CaseIds.length` guards below):
- corpus cases: 470
- comparable cases: 470
- known divergences, pinned on both sides and excluded from comparison: 0

Regenerate from the repo root with:
  $env:KATLANG_REGENERATE_HOST_PARENT_DIFFERENTIAL = "1"
  dotnet test .\dotnet\KatLang.slnx --filter HostParentDifferential
-/

namespace HostParentDifferential
open KatLang
open KatLang.BreakpointReplay

-- Compact graph terms contain sequential lets; this bounds elaboration of the
-- accepted join-spine fixtures without changing any evaluator limit or observation.
set_option maxRecDepth 4096

/-- Neutral raw-structure encoding shared with the C# harness:
    atom -> `1`, string -> `'x'`, Boolean -> `true` / `false`,
    sequence -> `S[a, b]`, empty -> `S[]`, exact list -> `L[a, b]`,
    call reference and argument view -> `CallReference` (never a run result: the run boundary refuses both),
    deferred list item and pending list -> `Deferred` (never a run result: a run value is materialized). -/
partial def neutral : Result -> String
  | .atom n => toString n
  | .str s => "'" ++ s ++ "'"
  | .bool b => Result.boolText b
  | .sequenceValue rs => "S[" ++ String.intercalate ", " (rs.map neutral) ++ "]"
  | .listValue rs => "L[" ++ String.intercalate ", " (rs.map neutral) ++ "]"
  | .callRef _ => "CallReference"
  | .argView _ => "CallReference"
  | .deferred _ => "Deferred"
  | .pendingList _ => "Deferred"

/-- Innermost-error category shared with the C# harness
    (`SemanticExplorerHarness.ErrorCategory`). -/
partial def errCategory : Error -> String
  | .withContext _ inner => errCategory inner
  | .arityMismatch _ _ => "arity"
  | .badArity => "arity"
  | .branchArityMismatch _ _ _ => "arity"
  | .branchOutputArityMismatch _ _ _ => "arity"
  | .badIndex => "index"
  | .typeMismatch _ => "type"
  | .missingOutput _ => "missingOutput"
  | .spreadMissingOutput => "spreadMissingOutput"
  | .unknownName _ => "unknownName"
  | .divByZero => "div0"
  | .demandCycle => "demandCycle"
  | .noMatchingBranch _ => "branch"
  | .unknownProperty _ _ => "unknownProperty"
  | .notPublicProperty _ _ => "notPublicProperty"
  | .localOnlyProperty _ _ _ _ => "localOnlyProperty"
  | .notAnAlgorithm _ => "notAnAlgorithm"
  | .illegalInOpen _ => "illegalInOpen"
  | .badOpenForm _ => "badOpenForm"
  | .illegalInEval _ => "illegalInEval"
  | .ambiguousOpen _ _ => "ambiguousOpen"
  | .duplicateProperty _ => "duplicateProperty"
  | .duplicateBranchPattern => "duplicateBranchPattern"
  | .explicitParamsRequireOutput => "explicitParamsRequireOutput"
  | .unresolvedImplicitParams _ => "unresolvedImplicitParams"
  -- Lean-only: the R7 incomplete outcome of the fuel-indexed core; no public run returns it.
  | .fuelExhausted => "incomplete"

/-- Supplementary Q-67 fields; not a change to FORMAL-06 or `obs`.
    Descriptions, messages, contexts, branch display names and host policy are excluded. -/
structure SharedErrorPayload where
  kind : String
  names : List String := []
  counts : List Nat := []
  deriving BEq, Repr

inductive SharedErrorObservation where
  | matched (payload : Option SharedErrorPayload)
  | mismatch
  deriving BEq, Repr

def exposureKind : PropExposure -> String
  | .exported => "exported"
  | .localCapturedAncestorParams _ => "captured"
  | .localConditional => "conditional"

/-- A local-only refusal's reason beside its exposure: nothing for the default `.exposure`
    (C#: `MetamorphicErrorDetail`, `LocalOnlyPropertyReason`). -/
def reasonNames : LocalOnlyReason -> List String
  | .exposure => []
  | .unnamedAliasReuse => ["unnamedAliasReuse"]
  | .namedAliasReuse => ["namedAliasReuse"]

partial def sharedError : Error -> Option SharedErrorPayload
  | .withContext _ inner => sharedError inner
  | .arityMismatch expected actual => some { kind := "arity", counts := [expected, actual] }
  | .badArity => some { kind := "badArity" }
  | .branchArityMismatch _ expected actual => some { kind := "branchArity", counts := [expected, actual] }
  | .branchOutputArityMismatch _ expected actual => some { kind := "branchOutputArity", counts := [expected, actual] }
  | .unknownName name => some { kind := "unknownName", names := [name] }
  | .unknownProperty _ name => some { kind := "unknownProperty", names := [name] }
  | .notPublicProperty _ name => some { kind := "notPublicProperty", names := [name] }
  | .localOnlyProperty _ name exposure reason =>
      some { kind := "localOnlyProperty", names := [name, exposureKind exposure] ++ reasonNames reason }
  | .ambiguousOpen name _ => some { kind := "ambiguousOpen", names := [name] }
  | .duplicateProperty name => some { kind := "duplicateProperty", names := [name] }
  | .unresolvedImplicitParams names => some { kind := "unresolvedImplicitParams", names := names }
  | .badIndex => some { kind := "index" }
  | .divByZero => some { kind := "div0" }
  | .demandCycle => some { kind := "demandCycle" }
  | .duplicateBranchPattern => some { kind := "duplicateBranchPattern" }
  | .explicitParamsRequireOutput => some { kind := "explicitParamsRequireOutput" }
  | .missingOutput _ => some { kind := "missingOutput" }
  | .spreadMissingOutput => some { kind := "spreadMissingOutput" }
  | .typeMismatch _ | .noMatchingBranch _ | .notAnAlgorithm _
    | .illegalInOpen _ | .badOpenForm _ | .illegalInEval _ | .fuelExhausted => none

/-- ONE PROGRAM OF A DIFFERENTIAL CORPUS, AS A RUN RECEIVES IT: the elaborated program and the
    root-row input facts its front end settled (`RootRowInputs`, Q-42) — none for a host-built
    tree and for every root no output row of which requires an inferred root input. A plain
    `Expr` is such a case with no facts, so a guard reads the same for both. -/
structure ProgramCase where
  expr : Expr
  rootRows : RootRowInputs := []

instance : Coe Expr ProgramCase := ⟨fun e => { expr := e }⟩

/-- `program` run with the root-row input facts `rootRows` (Q-42): how a guard names a
    program whose elaborated root carries such facts (C#: `LeanAstEncoder.RunReference`). -/
def withRootRows (program : Expr) (rootRows : RootRowInputs) : ProgramCase :=
  { expr := program, rootRows := rootRows }

/-- Counted variant of `runResultM`: the same admission prefix (`withAdmittedProgram`: the incoming
    check of the program as received, declaration identification, then the public admission entry)
    and root wiring, but keeping the
    root emitted count (`evalAlgOutputCounted` / `evalCounted`), matching the
    C# `Evaluator.RunCounted` observation. A root that still requires a supplied argument fails
    through the ONE definition `runResultM` uses (`missingRootInputs`, Q-42). -/
def runCountedM (e : Expr) (rootRows : RootRowInputs := []) : EvalM CountedResult :=
  withAdmittedProgram e fun e => do
    let ctx := { callStack := [preludeAlg] }
    -- The run result boundary of `runResultM` (CallReference S1): a counted run result
    -- that contains a call reference is refused exactly as the plain one is.
    let counted <- match e with
      | .algorithmExpr a =>
          let wired := wireToCaller ctx a
          if Algorithm.acceptsZeroSuppliedArguments wired then
            evalZeroArgumentDemandOutputCounted wired ctx []
          else
            missingRootInputs wired rootRows ctx
      | _ => evalCounted e ctx []
    -- A run value is materialized before it leaves the run (lazy collections, issue #204),
    -- exactly as `runResultM` materializes it; the root emitted count is kept.
    let value <- materializeVia demandNeedRecursive counted.fst
    let _ <- exportRunValue value
    pure (value, counted.snd)

/-- Neutral observation string shared verbatim with the C# harness.
    Also cross-checks Lean's plain (`runResult`) and counted evaluators on
    every case: any disagreement between the two produces an
    `internalMismatch ...` observation, which can never equal a pinned
    expectation, so the guard fails and names the case. -/
def obs (c : ProgramCase) : String :=
  match runCountedM c.expr c.rootRows |>.run EvalState.empty, runResult c.expr c.rootRows with
  | .ok ((r, n), _), .ok r2 =>
      if r == r2 then s!"ok raw={neutral r} n={n}"
      else s!"internalMismatch counted={neutral r} plain={neutral r2}"
  | .error e1, .error e2 =>
      if errCategory e1 == errCategory e2 then s!"err {errCategory e1}"
      else s!"internalMismatch countedErr={errCategory e1} plainErr={errCategory e2}"
  | .ok ((r, _), _), .error e2 => s!"internalMismatch counted=ok:{neutral r} plain=err:{errCategory e2}"
  | .error e1, .ok r2 => s!"internalMismatch counted=err:{errCategory e1} plain=ok:{neutral r2}"

/-- Extra guards are emitted only for supported failures, so successful cases incur
    no extra evaluator runs. Both Lean routes must agree independently. -/
def errorObs (c : ProgramCase) : SharedErrorObservation :=
  match runCountedM c.expr c.rootRows |>.run EvalState.empty, runResult c.expr c.rootRows with
  | .error e1, .error e2 =>
      if sharedError e1 == sharedError e2 then .matched (sharedError e1)
      else .mismatch
  | _, _ => .mismatch

/-- KL-06: the comparable publication set of ONE finished run, read from its outcome and its
    final state. `EvalM` keeps the completed state on failure (`runResultWithState` drops it
    there), so a failed run still shows every entry a successful owner published before the
    failure, while a failed owner published none. An incomplete outcome (R7; no public run
    returns it) or an owner still active when the run ended has NO comparable publication set
    (C#: the harness requires every owner released): it observes `none`, which no guard
    expects, and never an empty cache (`some []`). -/
def publicationsOf (outcome : Except Error Result) (state : EvalState) : Option ZeroArgPropertyCache :=
  if outcome.isIncomplete || !state.activeZeroArgProperties.isEmpty then none
  else some state.zeroArgPropertyCache

/-- The zero-argument property cache entries ONE plain run published, on success AND on
    failure. Every `#guard` is its own evaluation, so each cache guard below runs its
    program once. -/
def publications (c : ProgramCase) : Option ZeroArgPropertyCache :=
  match (runResultM c.expr c.rootRows).runState EvalState.empty with
  | (outcome, state) => publicationsOf outcome state

/-- Published zero-argument property cache entries of one run named `name` (C#: the entries the
    run-scoped publication law PUBLISHED for bindings of that name, kept beside a failure). -/
def cacheEntries (c : ProgramCase) (name : String) : Option Nat :=
  (publications c).map fun cache => (cache.filter (·.1.propertyName == name)).length

/-- Every published zero-argument property cache entry of one run. -/
def cacheTotal (c : ProgramCase) : Option Nat :=
  (publications c).map List.length

-- KL-06 observation states (hand-written states, not evaluator programs): NO OBSERVATION
-- (`none`: an incomplete outcome, or an owner still active), a completed run with an EMPTY
-- cache (`some 0`) and a completed run with entries are three different observations, and
-- a failed run keeps the entries of its state exactly as a successful one does.
def observedEntryProbe : ZeroArgPropertyCacheKey :=
  { accessKind := .lexical, owner := "", hostOwners := [], componentOwners := [], propertyName := "P",
    propertyAlgorithm := "", valEnv := none, bindingContext := none }
#guard (publicationsOf (.error .fuelExhausted) EvalState.empty).isNone
#guard (publicationsOf (.ok (.atom 0)) { EvalState.empty with activeZeroArgProperties := [observedEntryProbe] }).isNone
#guard (publicationsOf (.ok (.atom 0)) EvalState.empty).map List.length == some 0
#guard (publicationsOf (.error .divByZero) EvalState.empty).map List.length == some 0
#guard (publicationsOf (.error .divByZero)
    { EvalState.empty with zeroArgPropertyCache := [(observedEntryProbe, (.atom 7, 1))] }).map List.length == some 1
/-- KL-07 pilot: the `kl-struct-v1` identity (`StructuralIdentity.encode`,
    `CoreTests/StructuralIdentity.lean`) of the value ONE plain run returns; `none` on
    failure. Each successful case's guard compares it with the C# encoder's text of the C#
    value (`MetamorphicStructuralIdentity.Encode`): unlike the neutral text, which writes
    strings between unescaped quotes, it never writes two different values alike. Every
    `#guard` is its own evaluation, so each structural guard runs its program once more. -/
def structural (e : Expr) : Option String :=
  match runResult e with
  | .ok value => StructuralIdentity.encode value
  | .error _ => none

/-- Pin the consumption site used by the reconstruction below. With this caller, the name projection
    begins with the noted lookup. The continuation handles the projection outcome after its notes. -/
example (rec : EvalRec) (name : Ident) (caller : EvalCtx) (owner : Algorithm) (rest : List Algorithm)
    (h : caller.callStack = owner :: rest) :
    ∃ k : Except Error ResolvedProperty → EvalM (Option Algorithm),
      EvalBody.projectNeedWritten rec (.resolve name) caller =
        (evalAttempt (lookupLexicalPropertyNoted owner name caller) >>= k) := by
  simp only [EvalBody.projectNeedWritten, h]
  exact ⟨_, rfl⟩

/-- Pin the RECEIVER site used by `openReceiverConsumptions`, one step of the evaluator at a time. (1) Both
    channels of a supplied link establish its receiver cell and demand that cell's VALUE at once, so the
    receivers' computations begin in the order the cells are allocated. -/
example (classify : NeedPlan.CallShape → EvalM PlanRoute) (demand : Nat → EvalM CountedResult) (a : Nat) :
    ∃ k : Nat → CountedResult → EvalM Nat,
      NeedLink.decodeCallee classify demand a = (NeedLink.receiverCell a >>= fun r => demand r >>= k r) :=
  ⟨_, rfl⟩

/-- (2) The VALUE of a suspended call whose callee is a written name is its plan's execution, whose route
    the classifier decides without a lookup. -/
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

/-- (3) The execution's first phase is the callee law in the cell's own context; its name arm is the noted
    lookup. -/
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
      EvalBody.lookupLexicalProperty rec owner name caller = (lookupLexicalPropertyNoted owner name caller >>= k) :=
  ⟨_, rfl⟩

example (rec : EvalRec) (owner : Algorithm) (name : Ident) (caller : EvalCtx) :
    ∃ k : ResolvedProperty → EvalM Algorithm,
      rec.lookupLexical owner name caller = (rec.lookupLexicalProperty owner name caller >>= k) :=
  ⟨_, rfl⟩

/-- Pin the PLANNED `.Algorithm` INVOCATION RECEIVER site used by `openInvocationReceiverConsumptions`, one step of
    the evaluator at a time. (1) A planned invocation's callee link (`NeedInvocationRole.link`) keeps the
    invocation receiver evaluator for a written receiver that is a call: it allocates ONE cell over its own edge,
    born `NeedInvocationRole.receiver` (`allocateNeedAs`, the only writer of a cell's role). -/
example (source : Expr) (callee : Expr) (args : OutputBundle) (caller : EvalCtx) (values : ValEnv) :
    NeedLink.supplyReceiver .link source (.call callee args) caller values =
      allocateNeedAs .receiver (.expression source caller values) :=
  rfl

/-- (2) Both readers that establish a link's receiver cell demand it at once: the link's own channels
    (`NeedLink.decodeCallee`, pinned above) and the plan's callee read, which reads the link cell and then demands
    the cell of a receiver that is a call. -/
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

/-- (3) The receiver cell's VALUE: an argumentless edge is no plan (`NeedPlan.callShape?`), so the cell's own edge
    goes to its evaluator, `EvalBody.evalSuppliedAt` at the cell's address, which reads a cell marked `receiver`
    through the invocation receiver read of the edge's receiver. -/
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

/-- (4) The invocation receiver read of a call: a call has no receiver identity — the identity attempt fails with
    `notAnAlgorithm` before it reads or writes state, which is `none` — so the call is evaluated, and the first
    step of a call of a written name is its callee law in the cell's own context (pinned above). -/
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

/-- Pin the DOTTED RECEIVER HEAD site used by `openReceiverHeadConsumptions`. (1) The VALUE of a supplied link's
    dotted receiver `X.M(args)` — a plan the link's channel allocates and demands at once (pinned above) — first
    decides the plan's route, and a member route (`.call`) then executes along it. -/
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

/-- (2) A fresh cell's route is unrecorded, so it is classified (`InvocationPlan.routeOf_fresh`); a dot form's
    classification resolves its receiver first, and a written name receiver's resolution begins with the noted
    lookup in the cell's own context. -/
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
      EvalBody.resolveDotReceiver? rec (.resolve name) caller = (lookupLexicalPropertyNoted owner name caller >>= k) := by
  simp only [EvalBody.resolveDotReceiver?, h]
  exact ⟨_, rfl⟩

/-- (3) On the member route the execution's callee phase (`NeedPlan.executeAlong`, pinned above) resolves the member
    path again, so it consumes the head's selection a second time, in the same context. C# does the same since the
    owner decision of 2026-12-05 (ledger R-1, the held member call; `Evaluator.ResolvePlannedMember`).
    `openReceiverHeadRepeats` reads these occurrences and is compared with C#. -/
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
      EvalBody.projectNeedStructuralMember rec (.resolve name) caller = (lookupLexicalPropertyNoted owner name caller >>= k) := by
  simp only [EvalBody.projectNeedStructuralMember, h]
  exact ⟨_, rfl⟩

/-- (4) A HEAD REACHED THROUGH ARGUMENTLESS EDGES (`Lib.Box.Mk(0)`, December 2026): a dot form's classification
    resolves its WHOLE receiver path first, whatever its shape, and an argumentless edge resolves its own receiver
    first, so the path's first consuming step is its head's noted lookup (the `.resolve` pin above) in the cell's
    own context. The member route's callee phase projects the same path from its head again, in both engines. -/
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

/-- (5) A planned invocation's NAME receiver (`R.Algorithm(5)`): the receiver read resolves the name's identity
    first (pin (4) of the invocation receiver site, then the `.resolve` arm above), and an identified receiver is
    then READ — `referenceReceiverValue` ends with `evalDotStringReceiverValue`, whose `.resolve` arm begins with the
    same noted lookup; an unidentified one is evaluated, and a name's evaluation begins with it too. So a receiver
    read that succeeds consumed the name's selection TWICE, in the cell's own context, and so did C#. -/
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
        withNestedMissingOutput (lookupLexicalPropertyNoted owner n ctx >>= k) := by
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
      EvalBody.lookupLexicalValueProperty rec owner n ctx = (lookupLexicalPropertyNoted owner n ctx >>= k) :=
  ⟨_, rfl⟩

/-- (6) A planned invocation's DOTTED-CALL receiver (`Box.Mk(k).Algorithm(5)`): an argument-bearing edge has the
    identity of its memberless dot CARRIER, built without a lookup (a fresh runtime declaration over the edge, wired
    to the caller), so the receiver is read as that carrier's zero-argument output: the body is entered — for this
    parameterless body with no members, `ctx.push carrier` — and its one row, the edge, is evaluated there as a dot
    call, which resolves its receiver path first. The first consuming step is the head's noted lookup one push below
    the cell's context; C# evaluates the same carrier (`Evaluator.ResolveDotCallAlgorithm`). `openCarrierLookup`
    enters a carrier exactly so; only its runtime declaration serial, which the final heap does not keep, comes
    from the final state, and a body with no members, opens or parameters selects and reads nothing by it. -/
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

/-- R-1, THE OPEN-TARGET RULE'S EVIDENCE (`OpenConsumptionTrace`): a member's exposure as a consumption trace
    writes it. -/
def openExposureText : PropExposure → String
  | .exported => "exported"
  | .localCapturedAncestorParams required => "captured(" ++ String.intercalate "," required ++ ")"
  | .localConditional => "conditional"

/-- The display name of the `open` whose frame an admission's refusal carries (`OpenAdmission.underOpen`,
    `CtxMsg.openMsg`). -/
def openFrameOf (msg : String) : String :=
  let pre := "while resolving open: "
  if msg.startsWith pre then (msg.drop pre.length).toString else msg

/-- One admitted `open`-target step (`OpenAdmission`): its frame, the step's receiver as written and member,
    the member's exposure, and the activations the access used. -/
structure OpenStepObservation where
  frame : String
  receiver : String
  member : String
  exposure : String
  reads : List Nat

/-- One consumed `open` selection: the alias whose retained cell's computation consumed it (the name its reuse
    refusal carries, `aliasReuseRefusal`), the selected member, the providing `open`, the member's exposure and
    the activations its admission used (the evidence of `admitMember?` the selection carries,
    `ResolvedProperty.openAccess`), and the selection's target admissions in order
    (`ResolvedProperty.openAdmissions`). -/
structure OpenConsumptionObservation where
  record : String
  name : String
  provider : String
  exposure : String
  reads : List Nat
  steps : List OpenStepObservation

def openStepObservation (admission : OpenAdmission) : OpenStepObservation :=
  match admission.refusal with
  | .withContext msg (.localOnlyProperty receiver member exposure .exposure) =>
      { frame := openFrameOf msg, receiver := receiver, member := member,
        exposure := openExposureText exposure, reads := admission.reads }
  -- No resolution reports another shape (`openAdmissionOf` under `OpenAdmission.underOpen`); no C# step is
  -- written so, and a guard fails on it.
  | _ => { frame := "?", receiver := "?", member := "?", exposure := "?", reads := admission.reads }

def openRecordName (state : EvalState) (address : Nat) : String :=
  match cellInputsAt? address state.cellInputs.records with
  | some record =>
      match record.refusal with
      | .localOnlyProperty _ name _ _ => name
      | _ => "?"
  | none => "?"

/-- THE SELECTION ONE OCCURRENCE CONSUMED: the noted lookup of `name` at `caller` (whose call stack starts with
    `owner`) inside the computation of the retained cell `record`, recomputed from `state`. The lookup is
    state-free (`MemberSettled.lookup_admissions_everywhere`), so this is exactly the selection that occurrence
    noted. `some none` for a structural selection or a failed lookup; `none` (a failed guard) for an `open`
    selection of another member or with a refusal no C# step writes. -/
def openConsumptionOf? (state : EvalState) (record : Nat) (owner : Algorithm) (name : Ident) (caller : EvalCtx) :
    Option (Option OpenConsumptionObservation) :=
  match (lookupLexicalPropertyRaw owner name caller).runState state with
  | (.ok resolved, _) =>
      match resolved.openAccess with
      | none => some none
      | some ⟨reads, .localOnlyProperty provider member exposure .exposure⟩ =>
          if member == name && resolved.openAdmissions.length ≤ 4096 then
            some (some { record := openRecordName state record, name := member, provider := provider,
                         exposure := openExposureText exposure,
                         reads := reads,
                         steps := resolved.openAdmissions.map openStepObservation })
          else none
      | some _ => none
  | _ => some none

/-- THE CONSUMED `open` SELECTIONS OF ONE PLAIN RUN AT A SUPPLIED NAME'S PROJECTION, inside retained cells'
    computations: every cell of the final state whose suspension is a written name supplied in a context marked
    by a retained cell (`EvalCtx.inputRecord`) and whose CALLABLE projection ran, with the selection that
    projection consumed (`openConsumptionOf?`) when an `open` provided it. A structural selection, a failed lookup
    and a cell never projected give none. -/
def openConsumptionObservations (c : ProgramCase) : Option (List OpenConsumptionObservation) := do
  let (_, state) := (runResultM c.expr c.rootRows).runState EvalState.empty
  guard (state.needs.size ≤ 1024)
  let mut entries := #[]
  for cell in state.needs do
    let .expression (.resolve name) caller _ := cell.suspension | continue
    let .projected _ := cell.callable | continue
    let some record := caller.inputRecord | continue
    let owner :: _ := caller.callStack | continue
    match openConsumptionOf? state record owner name caller with
    | none => failure
    | some none => continue
    | some (some entry) => entries := entries.push entry
  return entries.toList

/-- The receiver cells of the SUPPLIED `X.Algorithm` links of a heap (`NeedLink.receiverCell`): links written as an
    argument or an alias row — not a planned invocation's callee link (`NeedInvocationRole.link`, whose receiver
    keeps the invocation receiver evaluator) — whose written receiver is no parameter, so each receiver cell was
    allocated for that link alone and holds the written receiver itself. -/
def suppliedLinkReceivers (needs : Array NeedCell) : List Nat :=
  needs.toList.filterMap fun link =>
    match link.receiver, link.suspension with
    | some r, .expression source _ _ =>
        match linkEdge? source with
        | some (.param _, _) => none
        | some _ => if link.invocation == .link then none else some r
        | none => none
    | _, _ => none

/-- THE CONSUMED `open` SELECTIONS OF ONE PLAIN RUN AT A SUPPLIED LINK RECEIVER'S CALLEE, inside retained cells'
    computations: every receiver cell of a supplied link (`suppliedLinkReceivers`) whose suspension is a call of a
    written name, supplied in a context marked by a retained cell, and whose VALUE computation began — its plan's
    execution, whose first phase is the callee's noted lookup at the cell's own context (the pins above) — with
    the selection that lookup consumed (`openConsumptionOf?`) when an `open` provided it. The cells are read in
    allocation order, which is the order the receivers' computations began: each channel establishes its link's
    receiver and demands it at once. -/
def openReceiverConsumptionObservations (c : ProgramCase) : Option (List OpenConsumptionObservation) := do
  let (_, state) := (runResultM c.expr c.rootRows).runState EvalState.empty
  guard (state.needs.size ≤ 1024)
  let receivers := suppliedLinkReceivers state.needs
  let mut entries := #[]
  for address in List.range state.needs.size do
    if !receivers.contains address then continue
    let some cell := state.needs[address]? | continue
    let .expression (.call (.resolve name) _) caller _ := cell.suspension | continue
    if let .suspended := cell.state then continue
    let some record := caller.inputRecord | continue
    let owner :: _ := caller.callStack | continue
    match openConsumptionOf? state record owner name caller with
    | none => failure
    | some none => continue
    | some (some entry) => entries := entries.push entry
  return entries.toList

/-- The written HEAD name of a receiver path: the name itself, or the name a chain of ARGUMENTLESS dot edges starts
    from (`Lib.Box`: `Lib`); none for every other receiver. Pins (4): the path's first consuming step is the
    head's noted lookup. C#: `OpenSelectionObservations.HeadNameOf`. -/
def openHeadName? : Expr → Option Ident
  | .resolve name => some name
  | .dotMember receiver _ _ none => openHeadName? receiver
  | _ => none

/-- The carrier a DOTTED-CALL receiver is read through, and the context its row is evaluated in (pins (6)): the
    identity attempt's fresh runtime declaration over the edge, wired to the caller, entered as the evaluator enters
    it. Only the runtime serial comes from `state` (the final heap keeps none); with the state after the entry. -/
def openCarrierLookup (state : EvalState) (receiver : Expr) (caller : EvalCtx) (values : ValEnv) :
    Option (Algorithm × EvalCtx × EvalState) :=
  match (show EvalM (Algorithm × EvalCtx) from do
      let carrier ← identifyRuntimeAlgorithm (wireToCaller caller (Algorithm.ofExpr receiver))
      let entered ← enterAlgorithmBody carrier caller values
      pure (carrier, entered)).runState state with
  | (.ok (carrier, entered), after) => some (carrier, entered, after)
  | _ => none

/-- THE BREAKPOINT REPLAYS of this artifact are the maintained `KatLang.BreakpointReplay` (`lean/KatLangArityLaws/
    BreakpointReplay.lean`): `openBreakAt stop` runs the model's fuel-indexed evaluator and ends the run with THE incomplete
    outcome at the first recursive call whose entry satisfies `stop call state`; `openRunStops expr stop` answers whether
    the replayed plain run of `expr` stops, for a zero-input root whose ordinary run completes (`openRunRoot?`). Its
    kernel theorems give its ordinary call and state prefix through the first match (`openBreakAt_ordered_prefix`),
    and identify the observed bit with that match in the ordinary run (`openRunStops_firstStop`);
    `runResultM_eq_openNameRun` pins the replayed run to the public entry for a received program that holds no
    activated host level, which the encoder never writes. -/
example (program : Expr) (rows : RootRowInputs) (root : Algorithm)
    (incoming : program.holdsActivatedHostLevel = false)
    (identified : (identifyPropertyExpr program).run' 0 = .algorithmExpr root)
    (ready : Algorithm.acceptsZeroSuppliedArguments (wireToCaller { callStack := [preludeAlg] } root) = true) :
    runResultM program rows = openNameRun evalUnbounded root :=
  runResultM_eq_openNameRun program rows root incoming identified ready

/-- The VALUE computation of the receiver cell at `address` begins with this call (pin (3)). -/
def openSuppliedAt (address : Nat) (call : EvalCall) (_ : EvalState) : Bool :=
  match call with
  | .evalSuppliedAt a _ _ _ => a == address
  | _ => false

/-- A name receiver's SECOND lookup, its VALUE read: the two continuations of `EvalBody.invocationReceiverValue` — a
    name with no identity enters `evalCounted`, an identified name passes the arity check in `referenceReceiverValue`
    and enters `evalDotStringReceiverValue` — are recursive calls over the written name, each starting with the noted
    lookup in the cell's own context (pins (5)). The breakpoint is the first such call entered while the receiver cell's
    VALUE is in flight (`NeedCell.state` evaluating, written only by `NeedDemand.step`); the identity resolution before
    it makes none. -/
def openNameValueRead (address : Nat) (name : Ident) (call : EvalCall) (s : EvalState) : Bool :=
  (match s.needs[address]? with
   | some { state := .evaluating, .. } => true
   | _ => false) &&
  (match call with
   | .evalCounted (.resolve n) _ _ => n == name
   | .evalDotStringReceiverValue (.resolve n) _ _ _ => n == name
   | _ => false)

/-- Whether the name receiver `name` at `address` reached its VALUE read, by breakpoint replays of the plain run, in
    runs that fail afterwards too: stopping at the cell's VALUE must interrupt the run, and the answer is whether
    stopping at its value read does (`openRunStops_spec` states both answers). -/
def nameReceiverReachedValue (expr : Expr) (address : Nat) (name : Ident) : Option Bool := do
  guard (← openRunStops expr (openSuppliedAt address))
  openRunStops expr (openNameValueRead address name)

/-- THE CONSUMED `open` SELECTIONS OF ONE PLAIN RUN AT A PLANNED `.Algorithm` INVOCATION'S RECEIVER, inside
    retained cells' computations: every cell marked `NeedInvocationRole.receiver` — the one receiver cell of a
    planned invocation's callee link, over the link's own edge — supplied in a context marked by a retained cell,
    whose VALUE computation began (the invocation receiver read), with the selection each of its consuming lookups
    consumed (`openConsumptionOf?`) when an `open` provided it:
    * a CALL of a written name (`Mk(k)`): its callee lookup, at the cell's own context, once;
    * a written NAME (`R`): its identity lookup at the cell's own context, followed by its value lookup when
      the evaluator reached it (pins (5), `nameReceiverReachedValue`), even if the value failed afterwards;
    * an argument-bearing DOTTED CALL over a written head path (`Box.Mk(k)`, `Lib.Box.Mk(k)`, December 2026): the
      head's lookup inside the receiver's dot carrier (pins (6), `openCarrierLookup`), once.
    The cells are read in allocation order, which is the order the receivers' computations began: each reader
    establishes the cell and demands it at once. -/
def openInvocationReceiverConsumptionObservations (c : ProgramCase) : Option (List OpenConsumptionObservation) := do
  let (_, state) := (runResultM c.expr c.rootRows).runState EvalState.empty
  guard (state.needs.size ≤ 1024)
  let mut entries := #[]
  for address in List.range state.needs.size do
    let some cell := state.needs[address]? | failure
    if cell.invocation != .receiver then continue
    let .expression source caller values := cell.suspension | continue
    let some (receiver, _) := linkEdge? source | continue
    if let .suspended := cell.state then continue
    let some record := caller.inputRecord | continue
    let owner :: _ := caller.callStack | continue
    match receiver with
    | .call (.resolve name) _ =>
        match openConsumptionOf? state record owner name caller with
        | none => failure
        | some none => continue
        | some (some entry) => entries := entries.push entry
    | .resolve name =>
        match openConsumptionOf? state record owner name caller with
        | none => failure
        | some none => continue
        | some (some entry) =>
            entries := entries.push entry
            if ← nameReceiverReachedValue c.expr address name then entries := entries.push entry
    | .dotMember path _ _ (some _) =>
        let some name := openHeadName? path | continue
        let some (carrier, entered, after) := openCarrierLookup state receiver caller values | failure
        match openConsumptionOf? after record carrier name entered with
        | none => failure
        | some none => continue
        | some (some entry) => entries := entries.push entry
    | _ => continue
  return entries.toList

/-- THE CONSUMED `open` SELECTIONS OF ONE PLAIN RUN AT A SUPPLIED LINK'S DOTTED RECEIVER'S HEAD, inside retained
    cells' computations: every receiver cell of a supplied link (`suppliedLinkReceivers`) whose suspension is an
    argument-bearing dot edge over a written head path `X.M(args)` — a name, or since December 2026 a name followed
    by argumentless edges (`Lib.Box.Mk(0)`, `openHeadName?`) — supplied in a context marked by a retained cell, and
    whose VALUE computation began — its route classification, whose first consuming step is the head's lookup at
    the cell's own context (the pins above, (4) for a path) — with the selection that lookup consumed
    (`openConsumptionOf?`) when an `open` provided it, in allocation order (the order the receivers' computations
    began). With `repeats`, only the cells whose recorded route is the member route `.call`: their execution's
    callee phase consumed the same selection AGAIN (pins (3) and (4) of the head site), right after the route. -/
def openReceiverHeadConsumptionObservations (c : ProgramCase) (repeats : Bool) :
    Option (List OpenConsumptionObservation) := do
  let (_, state) := (runResultM c.expr c.rootRows).runState EvalState.empty
  guard (state.needs.size ≤ 1024)
  let receivers := suppliedLinkReceivers state.needs
  let mut entries := #[]
  for address in List.range state.needs.size do
    if !receivers.contains address then continue
    let some cell := state.needs[address]? | continue
    let .expression (.dotMember receiver _ _ (some _)) caller _ := cell.suspension | continue
    let some name := openHeadName? receiver | continue
    if let .suspended := cell.state then continue
    if repeats && cell.route != some .call then continue
    let some record := caller.inputRecord | continue
    let owner :: _ := caller.callStack | continue
    match openConsumptionOf? state record owner name caller with
    | none => failure
    | some none => continue
    | some (some entry) => entries := entries.push entry
  return entries.toList

def openInsertRead (read : Nat) : List Nat → List Nat
  | [] => [read]
  | other :: rest =>
      if read < other then read :: other :: rest
      else if read == other then other :: rest
      else other :: openInsertRead read rest

def openReadRank (ranks : List Nat) (read : Nat) : Nat := (ranks.takeWhile (· != read)).length

def openReadsText (ranks : List Nat) (reads : List Nat) : String :=
  String.intercalate "," (reads.map fun read => toString (openReadRank ranks read))

/-- THE TRACE A GUARD COMPARES with the C# observation (`OpenConsumptionTrace`): one text per consumption —
    `record|name|provider|exposure@reads|step;…`, each step `frame:receiver.member[exposure]@reads` — every
    activation written as its rank among the activations the entries of the one list mention. -/
def openTrace (observed : List OpenConsumptionObservation) : List String :=
  let ranks := observed.foldl (fun ranks entry =>
    (entry.reads ++ entry.steps.flatMap (·.reads)).foldl (fun ranks read => openInsertRead read ranks) ranks) []
  observed.map fun entry =>
    entry.record ++ "|" ++ entry.name ++ "|" ++ entry.provider ++ "|" ++ entry.exposure ++ "@"
      ++ openReadsText ranks entry.reads ++ "|"
      ++ String.intercalate ";" (entry.steps.map fun step =>
        step.frame ++ ":" ++ step.receiver ++ "." ++ step.member ++ "[" ++ step.exposure ++ "]@"
          ++ openReadsText ranks step.reads)

/-- The supplied-name trace, in cell order: the multi-lookup witness projects its cells in allocation order. -/
def openConsumptions (c : ProgramCase) : Option (List String) := do
  return openTrace (← openConsumptionObservations c)

/-- The link-receiver trace, in receiver allocation order: the order the receivers' computations began. -/
def openReceiverConsumptions (c : ProgramCase) : Option (List String) := do
  return openTrace (← openReceiverConsumptionObservations c)

/-- The planned-invocation receiver trace, in receiver allocation order: the order the receivers' reads began. -/
def openInvocationReceiverConsumptions (c : ProgramCase) : Option (List String) := do
  return openTrace (← openInvocationReceiverConsumptionObservations c)

/-- The dotted-receiver head trace, in receiver allocation order: the route classifications' head lookups. -/
def openReceiverHeadConsumptions (c : ProgramCase) : Option (List String) := do
  return openTrace (← openReceiverHeadConsumptionObservations c false)

/-- The member routes' second head lookups (their executions' callee phases), in receiver allocation order. -/
def openReceiverHeadRepeats (c : ProgramCase) : Option (List String) := do
  return openTrace (← openReceiverHeadConsumptionObservations c true)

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

/-- LEAN ONLY — THE EARLY ROUTE'S EVIDENCE (HP-25, December 2026): every plan of an argument-bearing dot form over a
    written head path supplied in a context a retained cell marked, in allocation order, with the route its first
    route-dependent operation recorded (`NeedCell.route`; written once, and only by a classification that was
    admitted) and its VALUE state. A recorded member route `call` beside a VALUE refused at the head's step is the
    trace of the held member call's rule (ledger R-1, owner decision 2026-12-05): the classification consumed the head
    and was admitted, and the execution's callee phase (pin (3)) consumed it again and was refused. C# keeps no such
    heap; its own record of those consumptions is `OpenSelectionSite.PlainRouteRepeat`. -/
def openPlanRouteStates (c : ProgramCase) : Option (List String) := do
  let (_, state) := (runResultM c.expr c.rootRows).runState EvalState.empty
  guard (state.needs.size ≤ 1024)
  let mut entries := #[]
  for cell in state.needs do
    let .expression (.dotMember receiver member _ (some _)) caller _ := cell.suspension | continue
    let some name := openHeadName? receiver | continue
    let some _ := caller.inputRecord | continue
    entries := entries.push (name ++ "." ++ member ++ " route=" ++ openRouteText cell.route ++ " value=" ++ openValueText cell.state)
  return entries.toList

/-- THE PLAIN SITES AND THEIR DEMAND ORDER (December 2026). A PLAIN supplied plan — a supplied call or dotted plan that
    is no supplied link's receiver — is allocated when its consumer's supply is formed and demanded whenever that
    consumer needs it, so the final heap's allocation order is not the order of its consuming lookups (HP-24f:
    `Pick(G(k), H(k))` allocates `G(k)` first, `Pick(a, b) = b + a` demands `H(k)` first). The order is OBSERVED: the plain
    run is replayed through the model's own fuel-indexed evaluator with a breakpoint, and each compared cell carries a
    monotone TRACE in the state that flips at its consuming lookup. (P1) The VALUE trace: demanding a suspended cell
    marks it `evaluating` before its computation starts (`NeedDemand.step` is the only writer of `NeedCell.state`). For
    a call of a written name the computation's route needs no lookup and its execution's first phase is the callee's
    noted lookup (pins (2) and (3) of the receiver site), so no other cell's VALUE starts between the trace and the
    lookup. (P2) The ROUTE trace: a fresh plan's route is recorded right after its classification (pin (2) of the head
    site), and a dotted plan's classification begins with its head's noted lookup (pins (2) and (4) of the head site);
    a classification its plan's VALUE runs is preceded by that VALUE's trace instead. Between a written head's lookup
    and the record the classification demands no cell unless the head's binding is a runtime-target alias
    (`resolveAliasStructure`), which no compared witness selects. -/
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

/-- (P1) Cell `a`'s VALUE began. -/
def openBegun (a : Nat) (s : EvalState) : Bool :=
  match s.needs[a]? with
  | some { state := .suspended, .. } => false
  | some _ => true
  | none => false

/-- (P2) Plan `a`'s route was classified: recorded, classified by its VALUE (which began first), or SELECTED by a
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

/-- THE DEMAND ORDER of the compared `cells` (address and observation, in allocation order) of one run, by their
    traces and breakpoint replays of the plain run (`openRunStops`, `KatLang.BreakpointReplay`): for each pair one
    replay asks whether some call entry sees the first's trace set and the second's not, another the converse, and
    exactly one must hold — two traces that flip between the same two entries are refused (`none`). A replay that does
    not stop IS the ordinary run, and one that stops reaches the first matching ordinary entry
    (`openRunStops_firstStop`). The traces are monotone, and each flips next to its cell's consuming lookup — just before it
    (P1) or just after it (P2) — with no other compared flip between, so the order of the flips is the order of the
    lookups. Equal observations stay separate entries. -/
def openDemandOrder {α : Type} (expr : Expr) (trace : Nat → EvalState → Bool) (cells : List (Nat × α)) :
    Option (List α) := do
  let n := cells.length
  let mut later := Array.replicate n 0
  for i in List.range n do
    for j in List.range n do
      if i < j then
        let some (a, _) := cells[i]? | failure
        let some (b, _) := cells[j]? | failure
        let aFirst ← openRunStops expr (fun _ s => trace a s && !trace b s)
        let bFirst ← openRunStops expr (fun _ s => trace b s && !trace a s)
        guard (aFirst != bFirst)
        later := if aFirst then later.modify j (· + 1) else later.modify i (· + 1)
  let mut ordered := #[]
  for rank in List.range n do
    let some i := (List.range n).find? (fun i => later[i]? == some rank) | failure
    let some (_, x) := cells[i]? | failure
    ordered := ordered.push x
  return ordered.toList

/-- The PLAIN SUPPLIED CALLS of one plain run, in allocation order: every cell whose suspension is a call of a written
    name, no supplied link's receiver, supplied in a context a retained cell marked, whose VALUE began — its plan's
    execution, whose first consuming step is the callee's noted lookup — with the selection that lookup consumed
    (`openConsumptionOf?`) when an `open` provided it. -/
def openPlainCallCells (c : ProgramCase) : Option (List (Nat × OpenConsumptionObservation)) := do
  let (_, state) := (runResultM c.expr c.rootRows).runState EvalState.empty
  guard (state.needs.size ≤ 1024)
  let receivers := suppliedLinkReceivers state.needs
  let mut cells := #[]
  for address in List.range state.needs.size do
    if receivers.contains address then continue
    let some cell := state.needs[address]? | continue
    let .expression (.call (.resolve name) _) caller _ := cell.suspension | continue
    if !openBegun address state then continue
    let some record := caller.inputRecord | continue
    let owner :: _ := caller.callStack | continue
    match openConsumptionOf? state record owner name caller with
    | none => failure
    | some none => continue
    | some (some entry) => cells := cells.push (address, entry)
  return cells.toList

/-- The PLAIN SUPPLIED DOTTED PLANS of one plain run, in allocation order: every cell whose suspension is an
    argument-bearing dot edge over a written head path (`openHeadName?`), no supplied link's receiver, supplied in a
    context a retained cell marked, whose route was classified or selected (`openRouted`) — a classification or
    selection whose first consuming step is the head's noted lookup — with the selection that lookup consumed when an
    `open` provided it. An open-provided head on a suspended cell with no recorded route and no selected callee is
    ambiguous: an early classification can consume its head and fail before recording the route. Refuse the
    comparison in this state. A member route's second head lookup belongs to its execution. -/
def openPlainRouteCells (c : ProgramCase) : Option (List (Nat × OpenConsumptionObservation)) := do
  let (_, state) := (runResultM c.expr c.rootRows).runState EvalState.empty
  guard (state.needs.size ≤ 1024)
  let receivers := suppliedLinkReceivers state.needs
  let mut cells := #[]
  for address in List.range state.needs.size do
    if receivers.contains address then continue
    let some cell := state.needs[address]? | continue
    let .expression (.dotMember receiver _ _ (some _)) caller _ := cell.suspension | continue
    let some name := openHeadName? receiver | continue
    let some record := caller.inputRecord | continue
    let owner :: _ := caller.callStack | continue
    match openConsumptionOf? state record owner name caller with
    | none => failure
    | some none => continue
    | some (some entry) =>
      guard (openRouted address state)
      cells := cells.push (address, entry)
  return cells.toList

/-- The plain-call trace, in the DEMAND order the breakpoint replays observe. -/
def openPlainCallConsumptions (c : ProgramCase) : Option (List String) := do
  return openTrace (← openDemandOrder c.expr openBegun (← openPlainCallCells c))

/-- The plain route-head trace, in the order the classifications ran. -/
def openPlainRouteConsumptions (c : ProgramCase) : Option (List String) := do
  return openTrace (← openDemandOrder c.expr openRouted (← openPlainRouteCells c))

/-- LEAN ONLY: the plain supplied calls' callee names in ALLOCATION order, the order the final heap keeps. -/
def openPlainCallOrder (c : ProgramCase) : Option (List String) := do
  return (← openPlainCallCells c).map (·.2.name)

/-- LEAN ONLY: the plain dotted plans' head names in ALLOCATION order. -/
def openPlainRouteOrder (c : ProgramCase) : Option (List String) := do
  return (← openPlainRouteCells c).map (·.2.name)

/-- THE INVOKE SITE (December 2026): the callee lookup that EACH `Invoke()` execution of a plan makes. `R.Invoke()`
    reaches `invokeCallReferenceValue` with R's VALUE, a call reference, and runs `NeedPlan.invoke`; every execution
    runs the plan's callee phase again (`NeedPlan.execute` → `NeedPlan.executeAlong` → `NeedPlan.calleeAlong`), which on
    a route that names its callee — the written callee on the call route, an extension's fallback — is the ordinary
    callee law (`route.target`, production `resolveCalleeAlg`), a fresh noted lookup in the plan's own context (pin (3) of
    the receiver site). Nothing else an execution reads is fresh: the route is classified once and recorded
    (`NeedPlan.routeOf`, pins below), the VALUE is memoized in the cell (`NeedDemand.step`) and never written by an
    invocation, and the callee cell is recorded once (`NeedPlan.calleeCell`) with its CALLABLE memoized. A member route's
    callee phase reads the receiver's HEAD again (in both engines, ledger R-1; not compared for a plain plan) and the
    `.Algorithm` route reads its callee cell, so neither plan is a candidate. C#: `OpenSelectionSite.InvokeCallee`. -/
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

/-- THE INVOKE TRACE: the callee lookups of the `Invoke()` executions of one plain run, one entry per execution, in
    the order the executions ran. Candidates are the plans `openInvokeCallee?` names, supplied in a context a retained
    cell marked, whose callee an `open` provided (`openConsumptionOf?` gives the evidence, the same for every execution
    of one plan: one context, one state-free lookup). The executions are OBSERVED by breakpoint replays of the plain
    run (`openRunStops`, `KatLang.BreakpointReplay`) that stop at an `Invoke()` of one plan entered while the run's
    `tick()` counter (`EvalState.tickCounter`, genuine language state, advanced only by `runTick`) has one value. The
    compared callees tick once in each body, after their callee lookup, so the counter numbers the executions in
    order: one replay per candidate and counter value decides which plan's `Invoke()` ran at that value, and two plans
    at one value are refused (`none`). Two executions of ONE plan at one value — the first ticking nothing — would
    merge into one entry; the case's tick guard and C#'s trace then disagree, so such a case fails rather than
    passes. -/
def openInvokeExecutions (c : ProgramCase) : Option (List (Nat × OpenConsumptionObservation)) := do
  let (_, state) := (runResultM c.expr c.rootRows).runState EvalState.empty
  guard (state.needs.size ≤ 1024)
  let mut plans := #[]
  for address in List.range state.needs.size do
    let some cell := state.needs[address]? | continue
    let some (name, caller) := openInvokeCallee? cell | continue
    let some record := caller.inputRecord | continue
    let owner :: _ := caller.callStack | continue
    match openConsumptionOf? state record owner name caller with
    | none => failure
    | some none => continue
    | some (some entry) => plans := plans.push (address, entry)
  if plans.isEmpty then return []
  let root ← openRunRoot? c.expr
  let mut entries := #[]
  for tick in List.range (state.tickCounter + 1) do
    let mut found : Option OpenConsumptionObservation := none
    for (a, entry) in plans do
      if openReplayStops root (fun call s => openInvokeOf a call && s.tickCounter == tick) then
        guard found.isNone
        found := some entry
    if let some entry := found then entries := entries.push (tick, entry)
  return entries.toList

def openInvokeCalleeConsumptions (c : ProgramCase) : Option (List String) := do
  return openTrace ((← openInvokeExecutions c).map Prod.snd)

def openInvokeTicks (c : ProgramCase) : Option (List Nat) := do
  return (← openInvokeExecutions c).map Prod.fst

/-- THE HELD PLAN EVENTS (ledger R-1, the held member call, owner decision 2026-12-05; December 2026). A HELD plan is a
    plain supplied dotted plan — an argument-bearing dot form over a written head path (`openHeadName?`), supplied in a
    context a retained cell marked (`EvalCtx.inputRecord`), that is no supplied link's receiver
    (`suppliedLinkReceivers`) — whose final recorded route is the member route (`call`) or none. Its events are the
    decisions the run makes about it, each at the entry of the recursive call that makes it:
    * `route` — its route's classification (`NeedPlan.routeOf` → `classifyPlanRouteWith`), entered at its receiver's
      resolution (`resolveDotReceiver?` of the plan's receiver in the plan's own context) while the cell has no route;
    * `exec` — an execution's callee phase on the member route (`NeedPlan.executeAlong` → `NeedPlan.calleeAlong` →
      `resolveCalleeAlg` over the argumentless path `t.N` in the plan's own context): its VALUE and each `Invoke()`;
    * `callee` — the CALLABLE projection of its recorded callee cell (`projectNeedWrittenAt`), for `.Algorithm` or a loop.
    C#: `EvaluationObservations.PlannedMemberSelected` (route, exec) and `SuppliedPathProjected` (callee). -/
structure HeldPlan where
  address : Nat
  path : String
  shape : NeedPlan.CallShape
  callee : Option Nat

inductive HeldPlanEventKind where
  | route | exec | callee
  deriving BEq, Repr

def HeldPlanEventKind.text : HeldPlanEventKind → String
  | .route => "route"
  | .exec => "exec"
  | .callee => "callee"

def HeldPlanEventKind.all : List HeldPlanEventKind := [.route, .exec, .callee]

/-- The held plans of a final heap, in allocation order, each with the shape its classification reads. -/
def heldPlans (state : EvalState) : List HeldPlan :=
  let receivers := suppliedLinkReceivers state.needs
  (List.range state.needs.size).filterMap fun a =>
    if receivers.contains a then none else
    match state.needs[a]? with
    | some cell =>
      match cell.suspension with
      | .expression (.dotMember receiver member fallback (some args)) caller values =>
        match openHeadName? receiver, caller.inputRecord with
        | some _, some _ =>
          if cell.route == none || cell.route == some .call then
            some { address := a, path := openExprName receiver ++ "." ++ member,
                   shape := ⟨.dotMember receiver member fallback none, args, caller, values, .dot receiver member fallback⟩,
                   callee := cell.callee }
          else none
        | _, _ => none
      | _ => none
    | none => none

/-- A context's fingerprint: what tells the plan's own context from another one at a call entry. -/
def heldPlanSameCtx (a b : EvalCtx) : Bool :=
  a.bindingContext == b.bindingContext && a.inputRecord == b.inputRecord &&
    a.callStack.length == b.callStack.length && a.detachedBefore == b.detachedBefore

def HeldPlan.receiver (p : HeldPlan) : Expr :=
  match p.shape.form with
  | .dot receiver _ _ => receiver
  | .call => p.shape.callee

/-- Whether the call entered in state `s` COULD be the plan's event of kind `k`: the call the decision begins with, in
    the plan's context (`heldPlanSameCtx`) over its path text, in the cell's route state; for `callee`, the projection of
    the plan's own recorded callee cell. Two plans of one path text supplied in one context both match a `route` or
    `exec` entry: which cell the entry belongs to is `heldPlanOwner?`'s. -/
def HeldPlan.firesAt (p : HeldPlan) : HeldPlanEventKind → EvalCall → EvalState → Bool
  | .route, .resolveDotReceiver? r ctx, s =>
      heldPlanSameCtx ctx p.shape.caller && openExprName r == openExprName p.receiver &&
        (s.needs[p.address]?).any (fun cell => cell.route.isNone)
  | .exec, .resolveCalleeAlg f ctx, s =>
      ((s.needs[p.address]?).bind NeedCell.route) == some .call && heldPlanSameCtx ctx p.shape.caller &&
        (match f with | .dotMember _ _ _ none => true | _ => false) &&
        openExprName f == p.path
  | .callee, .projectNeedWrittenAt c _ _, _ => p.callee == some c
  | _, _, _ => false

/-- The monotone clock the events are ordered by (`openDemandOrder`'s). -/
def heldPlanClock (s : EvalState) : Nat := s.needs.size + s.nextBindingContext

/-- CELL IDENTITY AT A CALL ENTRY (December 2026): the need cell an evaluator call is ABOUT — the cell whose VALUE it
    demands or computes (`demandNeedRecursive`, `evalSuppliedAt`), the plan whose argument view it reads
    (`argumentViewCells`, `evalArgumentViewBuiltin`), the plan a call reference names when it is invoked
    (`invokeCallReferenceValue`) or projected (`algorithmOfValue`), and the cell a projection, link or captured callee
    read starts from. A held plan's route is classified by `NeedPlan.routeOf` and its member route executed by
    `NeedPlan.execute` inside one of the first six over the plan's own address (`NeedDemand.suspendedValue`,
    `NeedPlan.viewCells`, `NeedPlan.invoke`, `EvalBody.algorithmOfValue`), whose first recursive request is the event's
    call. -/
def heldCallAddress? : EvalCall → Option Nat
  | .demandNeedRecursive a => some a
  | .evalSuppliedAt a _ _ _ => some a
  | .argumentViewCells a => some a
  | .evalArgumentViewBuiltin _ a => some a
  | .invokeCallReferenceValue (.callRef a) => some a
  | .algorithmOfValue (.callRef a) _ _ _ => some a
  | .projectNeedCallable a => some a
  | .projectNeedWrittenAt a _ _ => some a
  | .linkCallable a => some a
  | .linkValue a => some a
  | .capturedCallee a => some a
  | _ => none

/-- THE BREAKPOINT REPLAY WITH ENCLOSING CELLS: `openBreakAt`, except that the predicate also receives the cells the
    ENCLOSING recursive calls name (`heldCallAddress?`), innermost first. The list is passed down with each request
    and read by the predicate only, so the replay runs exactly what `openBreakAt` runs (`heldBreakAt_forget`), and like
    it approximates the ordinary evaluator at the same fuel (`heldBreakAt_approx`). -/
def heldBreakAt (stop : List Nat → EvalCall → EvalState → Bool) (enclosing : List Nat) : Nat → EvalRec
  | 0 => fun _ => EvalM.incomplete
  | Nat.succ fuel => fun call =>
      (show EvalM call.Ret from do
        if stop enclosing call (← get) then EvalM.incomplete
        else evalStep (heldBreakAt stop ((heldCallAddress? call).toList ++ enclosing) fuel) call).normalizeIncomplete

theorem heldBreakAt_succ_runState (stop : List Nat → EvalCall → EvalState → Bool) (enclosing : List Nat) (n : Nat)
    (c : EvalCall) (s : EvalState) :
    (heldBreakAt stop enclosing (n + 1) c).runState s =
      if stop enclosing c s then ((.error .fuelExhausted, {}) : Except Error c.Ret × EvalState)
      else ((evalStep (heldBreakAt stop ((heldCallAddress? c).toList ++ enclosing) n) c).normalizeIncomplete).runState s := by
  show (EvalM.normalizeIncomplete ((get : EvalM EvalState) >>= fun st =>
      if stop enclosing c st = true then (EvalM.incomplete : EvalM c.Ret)
      else evalStep (heldBreakAt stop ((heldCallAddress? c).toList ++ enclosing) n) c)).runState s = _
  rw [normalizeIncomplete_runState, EvalM.bind_runState, get_runState]
  cases h : stop enclosing c s with
  | true => dsimp only; rw [h]; rfl
  | false => dsimp only; rw [h]; rfl

/-- A predicate that ignores the enclosing cells makes the replay `openBreakAt`, whose kernel theorems
    (`openBreakAt_prefix`, `openRunStops_firstStop`) then apply. -/
theorem heldBreakAt_forget (stop : EvalCall → EvalState → Bool) :
    ∀ n enclosing, heldBreakAt (fun _ => stop) enclosing n = openBreakAt stop n
  | 0, _ => rfl
  | Nat.succ n, enclosing => by
    funext c
    apply EvalM.ext
    intro s
    rw [heldBreakAt_succ_runState, openBreakAt_succ_runState, heldBreakAt_forget stop n]

open Lean.Order in
/-- OUTCOME APPROXIMATION, as `openBreakAt_approx`: every answer of the replay is the ordinary answer at the same fuel
    (outcome and final state) or THE incomplete outcome. -/
theorem heldBreakAt_approx (stop : List Nat → EvalCall → EvalState → Bool) :
    ∀ n enclosing, heldBreakAt stop enclosing n ⊑ evalFuel n
  | 0, _ => fun _ _ => .inl rfl
  | Nat.succ n, enclosing => fun c s => by
    unfold EvalM.IsIncompleteAt
    rw [heldBreakAt_succ_runState]
    cases h : stop enclosing c s with
    | true => exact .inl rfl
    | false =>
      simp only [Bool.false_eq_true, ite_false]
      exact KatLang.EvaluatorCore.normalize_mono
        (KatLang.EvaluatorCore.evalStep_monotone _ _ (heldBreakAt_approx stop n _) c) s

/-- ONE BIT: whether the replay of the public run of `root` with the breakpoint `stop` stops (`openReplayStops`'s). -/
def heldReplayStops (root : Algorithm) (stop : List Nat → EvalCall → EvalState → Bool) : Bool :=
  ((openNameRun (heldBreakAt stop [] initialFuel) root).runState EvalState.empty).1.isIncomplete

/-- THE PLAN AN EVENT BELONGS TO: among the plans whose event of kind `k` the call could be (`HeldPlan.firesAt`), the
    only one; or, with `identity`, the one whose cell the innermost enclosing call names (`heldCallAddress?`). Without
    `identity` — the attribution by context and path text alone, used until December 2026 — two candidates are
    undetermined, and so they are with it when no enclosing call names either. -/
def heldPlanOwner? (identity : Bool) (plans : List HeldPlan) (k : HeldPlanEventKind) (enclosing : List Nat)
    (call : EvalCall) (s : EvalState) : Option Nat :=
  match plans.filter (fun p => p.firesAt k call s) with
  | [] => none
  | [p] => some p.address
  | candidates => if identity then enclosing.find? (fun a => candidates.any (·.address == a)) else none

/-- An entry that two plans could own and `heldPlanOwner?` cannot attribute. -/
def heldPlanAmbiguous (identity : Bool) (plans : List HeldPlan) (enclosing : List Nat) (call : EvalCall) (s : EvalState) :
    Bool :=
  HeldPlanEventKind.all.any fun k =>
    (plans.filter (fun p => p.firesAt k call s)).length ≥ 2 && (heldPlanOwner? identity plans k enclosing call s).isNone

partial def heldPlanUnwrap : Error → Error
  | .withContext _ inner => heldPlanUnwrap inner
  | e => e

def heldPlanVerdictOf {α : Type} : Except Error α → String
  | .ok _ => "ok"
  | .error e =>
    match heldPlanUnwrap e with
    | .localOnlyProperty _ name _ _ => "refused " ++ name
    | inner => "error " ++ errCategory inner

/-- The decision an event makes, run from its entry state: the classification for `route`, the entered call
    otherwise; its verdict and the state it returns. -/
def HeldPlan.decision (p : HeldPlan) (k : HeldPlanEventKind) (c : EvalCall) (s : EvalState) : String × EvalState :=
  match k with
  | .route =>
    let (outcome, after) := ((evalFuel initialFuel).planRoute.classify p.shape).runState s
    (heldPlanVerdictOf outcome, after)
  | _ =>
    let (outcome, after) := (evalFuel initialFuel c).runState s
    (heldPlanVerdictOf outcome, after)

/-- The clock values in `[lo, hi]` at which some event fires, by bisection (one replay per interval). -/
def heldPlanClocks (root : Algorithm) (fires : List Nat → EvalCall → EvalState → Bool) : Nat → Nat → Nat → Option (List Nat)
  | 0, _, _ => none
  | Nat.succ depth, lo, hi =>
    if hi < lo then some [] else
    if !heldReplayStops root (fun e c s => lo ≤ heldPlanClock s && heldPlanClock s ≤ hi && fires e c s) then some []
    else if lo == hi then some [lo]
    else do
      let mid := (lo + hi) / 2
      return (← heldPlanClocks root fires depth lo mid) ++ (← heldPlanClocks root fires depth (mid + 1) hi)

def heldPlanPublished (cache : ZeroArgPropertyCache) (name : String) : Nat :=
  (cache.filter (·.1.propertyName == name)).length

/-- One observed event: its plan, its kind, and `<kind> <attached|served> <verdict> [<name>=<count>,…]`. -/
structure HeldPlanEvent where
  plan : HeldPlan
  kind : HeldPlanEventKind
  text : String

/-- THE HELD PLAN EVENTS of one plain run, in order, with the run's final state. The attachment is read at the entry
    (`CellRecords.serving` empty; C# `EvaluationBudget.ServingDetached` null); the verdict (`ok`, `refused <member>` for
    `localOnlyProperty`, otherwise `error <category>`) and the zero-argument publications per property name
    (`zeroArgPropertyCache`) are those of the decision run from the entry state (`HeldPlan.decision`), so C# reads them
    once the decision is made. Every value is found with one-bit replays (`heldReplayStops`) among the final run's
    candidates; a verdict outside them is `none`. Each entry is attributed to ONE plan (`heldPlanOwner?`), and an entry
    two plans could own that `identity` cannot attribute makes the trace undetermined (`none`). Events are ordered by
    `heldPlanClock`, its firing values found by bisection. One clock's events must be ONE plan's, its route first — its
    executions and its callee projection need the recorded route (`NeedPlan.routeOf`) — and a clock with events of two
    plans, or with both an execution and a callee projection, is undetermined (`none`). Two events of one kind and plan
    at one clock would merge into one; C#'s trace then has one more, so such a case fails rather than passes. -/
def heldPlanTrace (identity : Bool) (c : ProgramCase) : Option (EvalState × List HeldPlanEvent) := do
  let (outcome, state) := (runResultM c.expr c.rootRows).runState EvalState.empty
  guard (state.needs.size ≤ 1024)
  let plans := heldPlans state
  if plans.isEmpty then return (state, [])
  let root ← openRunRoot? c.expr
  guard (!heldReplayStops root (heldPlanAmbiguous identity plans))
  let fires := fun e call s => HeldPlanEventKind.all.any fun k => (heldPlanOwner? identity plans k e call s).isSome
  let clocks ← heldPlanClocks root fires 64 0 (heldPlanClock state)
  let names := (state.zeroArgPropertyCache.map (·.1.propertyName)).eraseDups.mergeSort (fun a b => decide (a ≤ b))
  let failure? : List String := match outcome with
    | .error e => match heldPlanUnwrap e with
      | .localOnlyProperty owner name _ _ => ["refused " ++ name, "refused " ++ owner]
      | inner => ["error " ++ errCategory inner]
    | .ok _ => []
  let mut out : Array HeldPlanEvent := #[]
  for t in clocks do
    let mut found : List (Nat × HeldPlanEventKind) := []
    for p in plans do
      for k in HeldPlanEventKind.all do
        let hit := fun e call s =>
          heldPlanClock s == t && p.firesAt k call s && heldPlanOwner? identity plans k e call s == some p.address
        if !heldReplayStops root hit then continue
        found := found ++ [(p.address, k)]
        let attachment :=
          if heldReplayStops root (fun e call s => hit e call s && s.cellInputs.serving.isEmpty) then "attached" else "served"
        let candidates := ["ok"] ++ failure? ++ (p.path.splitOn ".").map ("refused " ++ ·)
        let some verdict := candidates.find? (fun v => heldReplayStops root (fun e call s => hit e call s && (p.decision k call s).1 == v))
          | failure
        let mut published := #[]
        for n in names do
          let mut count := 0
          while heldReplayStops root (fun e call s => hit e call s && heldPlanPublished (p.decision k call s).2.zeroArgPropertyCache n > count) do
            count := count + 1
          if count > 0 then published := published.push (n ++ "=" ++ toString count)
        out := out.push { plan := p, kind := k,
                          text := k.text ++ " " ++ attachment ++ " " ++ verdict ++ " [" ++ String.intercalate "," published.toList ++ "]" }
    guard (found.length ≥ 1)
    guard (found.all (·.1 == (found.head?.map (·.1)).getD 0))
    guard (!(found.any (·.2 == .exec) && found.any (·.2 == .callee)))
  return (state, out.toList)

/-- Each event with its plan's path and identity `<path>#<n>`: `n` is the plan's rank among the plans in the order of
    their first events (C# numbers its plan objects so). -/
def heldPlanLabels (events : List HeldPlanEvent) : List (HeldPlanEvent × String) :=
  let order := (events.map (·.plan.address)).eraseDups
  events.map fun e => (e, e.plan.path ++ "#" ++ toString ((order.takeWhile (· != e.plan.address)).length + 1))

/-- The held plan events as `<path>#<n> <kind> <attached|served> <verdict> [<name>=<count>,…]`, attributed by cell
    (`identity`) or by context and path text alone. -/
def heldPlanEventsWith (identity : Bool) (c : ProgramCase) : Option (List String) := do
  let (_, events) ← heldPlanTrace identity c
  return (heldPlanLabels events).map fun (e, label) => label ++ " " ++ e.text

/-- THE HELD PLAN EVENTS each comparable case guards: attributed by cell. -/
def heldPlanEvents (c : ProgramCase) : Option (List String) := heldPlanEventsWith true c

/-- The `open` selection an event consumed: its plan's head looked up in the plan's own context for `route` and `exec`
    (the receiver resolution and the callee phase over the member path begin with it), and in the callee cell's own
    recorded context for `callee` (its projection resolves the path from its head). The lookup is state-free
    (`MemberSettled.lookup_admissions_everywhere`), so `openConsumptionOf?` recomputes from the final state exactly the
    selection the event noted; `some none` for a structural selection, `none` (a failed guard) for an unreadable one. -/
def heldPlanEvidence? (state : EvalState) (p : HeldPlan) (k : HeldPlanEventKind) :
    Option (Option OpenConsumptionObservation) :=
  let site : Option (Expr × EvalCtx) :=
    match k with
    | .callee =>
      match p.callee.bind (fun c => state.needs[c]?) with
      | some { suspension := .expression path caller _, .. } => some (path, caller)
      | _ => none
    | _ => some (p.receiver, p.shape.caller)
  match site with
  | none => none
  | some (path, caller) =>
    match openHeadName? path, caller.inputRecord, caller.callStack with
    | some name, some record, owner :: _ => openConsumptionOf? state record owner name caller
    | _, _, _ => none

/-- THE ADMISSION EVIDENCE OF THE HELD PLAN EVENTS (December 2026), in event order: for each event whose head an
    `open` provides, `<path>#<n> <kind>|` and its consumption as `openTrace` writes it — so the plain plans'
    member-route executions and the callee cells' projections are compared at their own events. C#: the consumption
    each event's own lookup recorded (`HeldPlanEventTrace`). -/
def heldPlanConsumptions (c : ProgramCase) : Option (List String) := do
  let (state, events) ← heldPlanTrace true c
  let mut labels := #[]
  let mut entries := #[]
  for (e, label) in heldPlanLabels events do
    match ← heldPlanEvidence? state e.plan e.kind with
    | none => continue
    | some entry =>
      labels := labels.push (label ++ " " ++ e.kind.text)
      entries := entries.push entry
  return (labels.toList.zip (openTrace entries.toList)).map fun (l, t) => l ++ "|" ++ t

-- Exporter cross-check (KL-07; StructuralIdentityExamples): every Lean-comparable example
-- value was built by C# and is written here as a Lean literal; the expected text is the C#
-- encoder's text of the C# value.
-- zero
#guard StructuralIdentity.encode (.atom 0) == some "kl-struct-v1:1:n1:0"
-- negative-zero
#guard StructuralIdentity.encode (.atom 0) == some "kl-struct-v1:1:n1:0"
-- seven
#guard StructuralIdentity.encode (.atom 7) == some "kl-struct-v1:1:n3:7e0"
-- integer-1200
#guard StructuralIdentity.encode (.atom 1200) == some "kl-struct-v1:1:n4:12e2"
-- integer-1200.00
#guard StructuralIdentity.encode (.atom 1200) == some "kl-struct-v1:1:n4:12e2"
-- negative-5
#guard StructuralIdentity.encode (.atom (-5)) == some "kl-struct-v1:1:n4:-5e0"
-- negative-120
#guard StructuralIdentity.encode (.atom (-120)) == some "kl-struct-v1:1:n5:-12e1"
-- collision-two-strings
#guard StructuralIdentity.encode (.listValue [(.str "a"), (.str "b")]) == some "kl-struct-v1:3:t1:at1:bl2:0,1,;"
-- collision-one-string
#guard StructuralIdentity.encode (.listValue [(.str "a', 'b")]) == some "kl-struct-v1:2:t6:a', 'bl1:0,;"
-- empty-sequence
#guard StructuralIdentity.encode (.sequenceValue []) == some "kl-struct-v1:1:s0:;"
-- empty-list
#guard StructuralIdentity.encode (.listValue []) == some "kl-struct-v1:1:l0:;"
-- booleans
#guard StructuralIdentity.encode (.listValue [(.bool true), (.bool false)]) == some "kl-struct-v1:3:b1b0l2:0,1,;"
-- kinds
#guard StructuralIdentity.encode (.listValue [(.atom 1), (.str "1"), (.bool true)]) == some "kl-struct-v1:4:n3:1e0t1:1b1l3:0,1,2,;"
-- backslash
#guard StructuralIdentity.encode (.str "a\\b") == some "kl-struct-v1:1:t3:a\\\\b"
-- printable
#guard StructuralIdentity.encode (.str "\"q\" ~") == some "kl-struct-v1:1:t5:\"q\" ~"
-- controls
#guard StructuralIdentity.encode (.str "a\nb\t") == some "kl-struct-v1:1:t4:a\\u000Ab\\u0009"
-- non-bmp
#guard StructuralIdentity.encode (.str "😀") == some "kl-struct-v1:1:t2:\\uD83D\\uDE00"
-- bmp-and-non-bmp
#guard StructuralIdentity.encode (.str "é𐐷x") == some "kl-struct-v1:1:t4:\\u00E9\\uD801\\uDC37x"
-- nested
#guard StructuralIdentity.encode (.sequenceValue [(.atom 1), (.listValue [(.atom 2), (.sequenceValue [])]), (.listValue [])]) == some "kl-struct-v1:6:n3:1e0n3:2e0s0:;l2:1,2,;l0:;s3:0,3,4,;"
-- shared-subtree
#guard StructuralIdentity.encode (.sequenceValue [(.listValue [(.atom 1), (.str "a")]), (.listValue [(.atom 1), (.str "a")])]) == some "kl-struct-v1:4:n3:1e0t1:al2:0,1,;s2:2,2,;"
-- independent-subtrees
#guard StructuralIdentity.encode (.sequenceValue [(.listValue [(.atom 1), (.str "a")]), (.listValue [(.atom 1), (.str "a")])]) == some "kl-struct-v1:4:n3:1e0t1:al2:0,1,;s2:2,2,;"
-- repeated-atom
#guard StructuralIdentity.encode (.listValue [(.atom 7), (.atom 7)]) == some "kl-struct-v1:2:n3:7e0l2:0,0,;"
-- repeated-across-levels
#guard StructuralIdentity.encode (.listValue [(.listValue [(.atom 1)]), (.atom 1)]) == some "kl-struct-v1:3:n3:1e0l1:0,;l2:1,0,;"
-- eleven-atoms
#guard StructuralIdentity.encode (.listValue [(.atom 0), (.atom 1), (.atom 2), (.atom 3), (.atom 4), (.atom 5), (.atom 6), (.atom 7), (.atom 8), (.atom 9), (.atom 10)]) == some "kl-struct-v1:12:n1:0n3:1e0n3:2e0n3:3e0n3:4e0n3:5e0n3:6e0n3:7e0n3:8e0n3:9e0n3:1e1l11:0,1,2,3,4,5,6,7,8,9,10,;"
-- long-string
#guard StructuralIdentity.encode (.str "hello, world") == some "kl-struct-v1:1:t12:hello, world"


-- HP-01a: host parent property read through an opened block
def hp_01a : Expr :=
  (.algorithmExpr (alg [] [(.algorithmExpr (Algorithm.withParent (some (ScopeCtx.mk none [] [] [privateProp "P" (alg [] [] [] [.num 7])] [] [] none (some (.host 0)))) (alg [] [] [publicProp "Run" (alg [] [] [] [.resolve "P"])] [])))] [] [.resolve "Run"]))
#guard obs hp_01a == "ok raw=7 n=1"
#guard structural hp_01a == some "kl-struct-v1:1:n3:7e0"
#guard cacheEntries hp_01a "P" == some 1
#guard cacheEntries hp_01a "Run" == some 1
#guard cacheTotal hp_01a == some 2
#guard heldPlanEvents hp_01a == some []

-- HP-01b: three reads of one host property share ONE entry
def hp_01b : Expr :=
  (.algorithmExpr (alg [] [(.algorithmExpr (Algorithm.withParent (some (ScopeCtx.mk none [] [] [privateProp "P" (alg [] [] [] [.num 7])] [] [] none (some (.host 0)))) (alg [] [] [publicProp "Run" (alg [] [] [] [(.binary .add (.binary .add (.resolve "P") (.resolve "P")) (.resolve "P"))])] [])))] [] [.resolve "Run"]))
#guard obs hp_01b == "ok raw=21 n=1"
#guard structural hp_01b == some "kl-struct-v1:1:n4:21e0"
#guard cacheEntries hp_01b "P" == some 1
#guard cacheEntries hp_01b "Run" == some 1
#guard cacheTotal hp_01b == some 2
#guard heldPlanEvents hp_01b == some []

-- HP-01c: an exported host property is evaluated once per run (both readers get the first evaluation)
def hp_01c : Expr :=
  (.algorithmExpr (alg [] [(.algorithmExpr (Algorithm.withParent (some (ScopeCtx.mk none [] [] [privateProp "P" (alg [] [] [] [(.call (.algorithmExpr (Algorithm.builtin .tickBuiltin)) [])])] [] [] none (some (.host 0)))) (alg [] [] [publicProp "Run" (alg [] [] [] [(.call (.resolve "G") [.num 1]), (.call (.resolve "G") [.num 2])]), publicProp "G" (alg ["x"] [] [] [.resolve "P"])] [])))] [] [.resolve "Run"]))
#guard obs hp_01c == "ok raw=S[1, 1] n=1"
#guard structural hp_01c == some "kl-struct-v1:2:n3:1e0s2:0,0,;"
#guard ((runCountedM hp_01c).runState EvalState.empty).2.tickCounter == 1
#guard cacheEntries hp_01c "P" == some 1
#guard cacheEntries hp_01c "Run" == some 1
#guard cacheTotal hp_01c == some 2
#guard heldPlanEvents hp_01c == some []

-- HP-01d: a public host property is read by the block like a private one
def hp_01d : Expr :=
  (.algorithmExpr (alg [] [(.algorithmExpr (Algorithm.withParent (some (ScopeCtx.mk none [] [] [publicProp "P" (alg [] [] [] [.num 3])] [] [] none (some (.host 0)))) (alg [] [] [publicProp "Run" (alg [] [] [] [(.binary .mul (.resolve "P") (.num 2))])] [])))] [] [.resolve "Run"]))
#guard obs hp_01d == "ok raw=6 n=1"
#guard structural hp_01d == some "kl-struct-v1:1:n3:6e0"
#guard cacheEntries hp_01d "P" == some 1
#guard cacheEntries hp_01d "Run" == some 1
#guard cacheTotal hp_01d == some 2
#guard heldPlanEvents hp_01d == some []

-- HP-02a: a grandparent host level is reached through its parent level
def hp_02a : Expr :=
  (.algorithmExpr (alg [] [(.algorithmExpr (Algorithm.withParent (some (ScopeCtx.mk (some (ScopeCtx.mk none [] [] [privateProp "V" (alg [] [] [] [.num 1])] [] [] none (some (.host 0)))) [] [] [privateProp "W" (alg [] [] [] [.num 2])] [] [] none (some (.host 1)))) (alg [] [] [publicProp "Run" (alg [] [] [] [(.binary .add (.binary .mul (.resolve "V") (.num 10)) (.resolve "W"))])] [])))] [] [.resolve "Run"]))
#guard obs hp_02a == "ok raw=12 n=1"
#guard structural hp_02a == some "kl-struct-v1:1:n4:12e0"
#guard cacheEntries hp_02a "Run" == some 1
#guard cacheEntries hp_02a "V" == some 1
#guard cacheEntries hp_02a "W" == some 1
#guard cacheTotal hp_02a == some 3
#guard heldPlanEvents hp_02a == some []

-- HP-02b: the nearest declaring level wins (parent V shadows grandparent V)
def hp_02b : Expr :=
  (.algorithmExpr (alg [] [(.algorithmExpr (Algorithm.withParent (some (ScopeCtx.mk (some (ScopeCtx.mk none [] [] [privateProp "V" (alg [] [] [] [.num 1])] [] [] none (some (.host 0)))) [] [] [privateProp "V" (alg [] [] [] [.num 2])] [] [] none (some (.host 1)))) (alg [] [] [publicProp "Run" (alg [] [] [] [.resolve "V"])] [])))] [] [.resolve "Run"]))
#guard obs hp_02b == "ok raw=2 n=1"
#guard structural hp_02b == some "kl-struct-v1:1:n3:2e0"
#guard cacheEntries hp_02b "Run" == some 1
#guard cacheEntries hp_02b "V" == some 1
#guard cacheTotal hp_02b == some 2
#guard heldPlanEvents hp_02b == some []

-- HP-02c: a host level's own property beats its opened provider (ownership before opens)
def hp_02c : Expr :=
  (.algorithmExpr (alg [] [(.algorithmExpr (Algorithm.withParent (some (ScopeCtx.mk none [] [(.algorithmExpr (alg [] [] [publicProp "V" (alg [] [] [] [.num 5])] []))] [privateProp "V" (alg [] [] [] [.num 2])] [] [] none (some (.host 0)))) (alg [] [] [publicProp "Run" (alg [] [] [] [.resolve "V"])] [])))] [] [.resolve "Run"]))
#guard obs hp_02c == "ok raw=2 n=1"
#guard structural hp_02c == some "kl-struct-v1:1:n3:2e0"
#guard cacheEntries hp_02c "Run" == some 1
#guard cacheEntries hp_02c "V" == some 1
#guard cacheTotal hp_02c == some 2
#guard heldPlanEvents hp_02c == some []

-- HP-02d: a grandparent's property beats the parent level's open (the whole owner walk first)
def hp_02d : Expr :=
  (.algorithmExpr (alg [] [(.algorithmExpr (Algorithm.withParent (some (ScopeCtx.mk (some (ScopeCtx.mk none [] [] [privateProp "V" (alg [] [] [] [.num 1])] [] [] none (some (.host 0)))) [] [(.algorithmExpr (alg [] [] [publicProp "V" (alg [] [] [] [.num 5])] []))] [] [] [] none (some (.host 1)))) (alg [] [] [publicProp "Run" (alg [] [] [] [.resolve "V"])] [])))] [] [.resolve "Run"]))
#guard obs hp_02d == "ok raw=1 n=1"
#guard structural hp_02d == some "kl-struct-v1:1:n3:1e0"
#guard cacheEntries hp_02d "Run" == some 1
#guard cacheEntries hp_02d "V" == some 1
#guard cacheTotal hp_02d == some 2
#guard heldPlanEvents hp_02d == some []

-- HP-02e: a name no level declares falls back to a host level's open provider
def hp_02e : Expr :=
  (.algorithmExpr (alg [] [(.algorithmExpr (Algorithm.withParent (some (ScopeCtx.mk (some (ScopeCtx.mk none [] [] [privateProp "V" (alg [] [] [] [.num 1])] [] [] none (some (.host 0)))) [] [(.algorithmExpr (alg [] [] [publicProp "U" (alg [] [] [] [.num 5])] []))] [] [] [] none (some (.host 1)))) (alg [] [] [publicProp "Run" (alg [] [] [] [(.binary .add (.resolve "U") (.resolve "V"))])] [])))] [] [.resolve "Run"]))
#guard obs hp_02e == "ok raw=6 n=1"
#guard structural hp_02e == some "kl-struct-v1:1:n3:6e0"
#guard cacheEntries hp_02e "Run" == some 1
#guard cacheEntries hp_02e "U" == some 1
#guard cacheEntries hp_02e "V" == some 1
#guard cacheTotal hp_02e == some 3
#guard heldPlanEvents hp_02e == some []

-- HP-02f: an undeclared name under a host chain is an unknown name
def hp_02f : Expr :=
  (.algorithmExpr (alg [] [(.algorithmExpr (Algorithm.withParent (some (ScopeCtx.mk (some (ScopeCtx.mk none [] [] [privateProp "V" (alg [] [] [] [.num 1])] [] [] none (some (.host 0)))) [] [] [privateProp "W" (alg [] [] [] [.num 2])] [] [] none (some (.host 1)))) (alg [] [] [publicProp "Run" (alg [] [] [] [.resolve "Z"])] [])))] [] [.resolve "Run"]))
#guard obs hp_02f == "err unknownName"
#guard errorObs hp_02f == .matched (some { kind := "unknownName", names := ["Z"], counts := [] })
#guard cacheTotal hp_02f == some 0
#guard heldPlanEvents hp_02f == some []

-- HP-03a: a block opens a host-declared namespace and reads its PUBLIC member
def hp_03a : Expr :=
  (.algorithmExpr (alg [] [(.algorithmExpr (Algorithm.withParent (some (ScopeCtx.mk none [] [] [privateProp "M" (alg [] [] [publicProp "A" (alg [] [] [] [.num 1]), privateProp "B" (alg [] [] [] [.num 2])] [])] [] [] none (some (.host 0)))) (alg [] [.resolve "M"] [publicProp "Run" (alg [] [] [] [.resolve "A"])] [])))] [] [.resolve "Run"]))
#guard obs hp_03a == "ok raw=1 n=1"
#guard structural hp_03a == some "kl-struct-v1:1:n3:1e0"
#guard cacheEntries hp_03a "A" == some 1
#guard cacheEntries hp_03a "Run" == some 1
#guard cacheTotal hp_03a == some 2
#guard heldPlanEvents hp_03a == some []

-- HP-03b: a PRIVATE member is not open-provided (structured refusal)
def hp_03b : Expr :=
  (.algorithmExpr (alg [] [(.algorithmExpr (Algorithm.withParent (some (ScopeCtx.mk none [] [] [privateProp "M" (alg [] [] [publicProp "A" (alg [] [] [] [.num 1]), privateProp "B" (alg [] [] [] [.num 2])] [])] [] [] none (some (.host 0)))) (alg [] [.resolve "M"] [publicProp "Run" (alg [] [] [] [.resolve "B"])] [])))] [] [.resolve "Run"]))
#guard obs hp_03b == "err unknownName"
#guard errorObs hp_03b == .matched (some { kind := "unknownName", names := ["B"], counts := [] })
#guard cacheTotal hp_03b == some 0
#guard heldPlanEvents hp_03b == some []

-- HP-03c: structural dot access selects the declared PRIVATE member of a host namespace
def hp_03c : Expr :=
  (.algorithmExpr (alg [] [(.algorithmExpr (Algorithm.withParent (some (ScopeCtx.mk none [] [] [privateProp "M" (alg [] [] [publicProp "A" (alg [] [] [] [.num 1]), privateProp "B" (alg [] [] [] [.num 2])] [])] [] [] none (some (.host 0)))) (alg [] [] [publicProp "Run" (alg [] [] [] [(.binary .add (.dotCall (.resolve "M") "B" none) (.dotCall (.resolve "M") "A" none))])] [])))] [] [.resolve "Run"]))
#guard obs hp_03c == "ok raw=3 n=1"
#guard structural hp_03c == some "kl-struct-v1:1:n3:3e0"
#guard cacheEntries hp_03c "A" == some 1
#guard cacheEntries hp_03c "B" == some 1
#guard cacheEntries hp_03c "Run" == some 1
#guard cacheTotal hp_03c == some 3
#guard heldPlanEvents hp_03c == some []

-- HP-03d: a dotted open step through a private member is refused
def hp_03d : Expr :=
  (.algorithmExpr (alg [] [(.algorithmExpr (Algorithm.withParent (some (ScopeCtx.mk none [] [] [privateProp "M" (alg [] [] [privateProp "N" (alg [] [] [publicProp "K" (alg [] [] [] [.num 4])] [])] [])] [] [] none (some (.host 0)))) (alg [] [(.dotCall (.resolve "M") "N" none)] [publicProp "Run" (alg [] [] [] [.resolve "K"])] [])))] [] [.resolve "Run"]))
#guard obs hp_03d == "err notPublicProperty"
#guard errorObs hp_03d == .matched (some { kind := "notPublicProperty", names := ["N"], counts := [] })
#guard cacheTotal hp_03d == some 0
#guard heldPlanEvents hp_03d == some []

-- HP-03e: a dotted open step through a public member is open-provided
def hp_03e : Expr :=
  (.algorithmExpr (alg [] [(.algorithmExpr (Algorithm.withParent (some (ScopeCtx.mk none [] [] [privateProp "M" (alg [] [] [publicProp "N" (alg [] [] [publicProp "K" (alg [] [] [] [.num 4])] [])] [])] [] [] none (some (.host 0)))) (alg [] [(.dotCall (.resolve "M") "N" none)] [publicProp "Run" (alg [] [] [] [.resolve "K"])] [])))] [] [.resolve "Run"]))
#guard obs hp_03e == "ok raw=4 n=1"
#guard structural hp_03e == some "kl-struct-v1:1:n3:4e0"
#guard cacheEntries hp_03e "K" == some 1
#guard cacheEntries hp_03e "Run" == some 1
#guard cacheTotal hp_03e == some 2
#guard heldPlanEvents hp_03e == some []

-- HP-04a: a block property shadows the host parent's property of the same name
def hp_04a : Expr :=
  (.algorithmExpr (alg [] [(.algorithmExpr (Algorithm.withParent (some (ScopeCtx.mk none [] [] [privateProp "V" (alg [] [] [] [.num 1])] [] [] none (some (.host 0)))) (alg [] [] [publicProp "Run" (alg [] [] [] [.resolve "V"]), privateProp "V" (alg [] [] [] [.num 3])] [])))] [] [.resolve "Run"]))
#guard obs hp_04a == "ok raw=3 n=1"
#guard structural hp_04a == some "kl-struct-v1:1:n3:3e0"
#guard cacheEntries hp_04a "Run" == some 1
#guard cacheEntries hp_04a "V" == some 1
#guard cacheTotal hp_04a == some 2
#guard heldPlanEvents hp_04a == some []

-- HP-04b: a block property shadows a host level's open provider
def hp_04b : Expr :=
  (.algorithmExpr (alg [] [(.algorithmExpr (Algorithm.withParent (some (ScopeCtx.mk none [] [(.algorithmExpr (alg [] [] [publicProp "V" (alg [] [] [] [.num 9])] []))] [] [] [] none (some (.host 0)))) (alg [] [] [publicProp "Run" (alg [] [] [] [.resolve "V"]), privateProp "V" (alg [] [] [] [.num 3])] [])))] [] [.resolve "Run"]))
#guard obs hp_04b == "ok raw=3 n=1"
#guard structural hp_04b == some "kl-struct-v1:1:n3:3e0"
#guard cacheEntries hp_04b "Run" == some 1
#guard cacheEntries hp_04b "V" == some 1
#guard cacheTotal hp_04b == some 2
#guard heldPlanEvents hp_04b == some []

-- HP-04c: a property of the reading body shadows both block and host declarations
def hp_04c : Expr :=
  (.algorithmExpr (alg [] [(.algorithmExpr (Algorithm.withParent (some (ScopeCtx.mk none [] [] [privateProp "V" (alg [] [] [] [.num 1])] [] [] none (some (.host 0)))) (alg [] [] [publicProp "Run" (alg [] [] [privateProp "V" (alg [] [] [] [.num 4])] [.resolve "V"]), privateProp "V" (alg [] [] [] [.num 3])] [])))] [] [.resolve "Run"]))
#guard obs hp_04c == "ok raw=4 n=1"
#guard structural hp_04c == some "kl-struct-v1:1:n3:4e0"
#guard cacheEntries hp_04c "Run" == some 1
#guard cacheEntries hp_04c "V" == some 1
#guard cacheTotal hp_04c == some 2
#guard heldPlanEvents hp_04c == some []

-- HP-05a: an unactivated local-only host property keys on the ACCESS context: one entry per G call
def hp_05a : Expr :=
  (.algorithmExpr (alg [] [(.algorithmExpr (Algorithm.withParent (some (ScopeCtx.mk none ["x"] [] [privateLocalProp "P" (.localCapturedAncestorParams ["x"]) (alg [] [] [] [(.call (.algorithmExpr (Algorithm.builtin .tickBuiltin)) [])])] [] [] none (some (.host 0)))) (alg [] [] [publicProp "Run" (alg [] [] [] [(.call (.resolve "G") [.num 1]), (.call (.resolve "G") [.num 2])]), publicProp "G" (alg ["x"] [] [] [.resolve "P"])] [])))] [] [.resolve "Run"]))
#guard obs hp_05a == "ok raw=S[1, 2] n=1"
#guard structural hp_05a == some "kl-struct-v1:3:n3:1e0n3:2e0s2:0,1,;"
#guard ((runCountedM hp_05a).runState EvalState.empty).2.tickCounter == 2
#guard cacheEntries hp_05a "P" == some 2
#guard cacheEntries hp_05a "Run" == some 1
#guard cacheTotal hp_05a == some 3
#guard heldPlanEvents hp_05a == some []

-- HP-05b: two reads within ONE access context share the local-only entry
def hp_05b : Expr :=
  (.algorithmExpr (alg [] [(.algorithmExpr (Algorithm.withParent (some (ScopeCtx.mk none ["x"] [] [privateLocalProp "P" (.localCapturedAncestorParams ["x"]) (alg [] [] [] [(.call (.algorithmExpr (Algorithm.builtin .tickBuiltin)) [])])] [] [] none (some (.host 0)))) (alg [] [] [publicProp "Run" (alg [] [] [] [(.call (.resolve "G2") [.num 3])]), publicProp "G2" (alg ["x"] [] [] [(.binary .add (.resolve "P") (.resolve "P"))])] [])))] [] [.resolve "Run"]))
#guard obs hp_05b == "ok raw=2 n=1"
#guard structural hp_05b == some "kl-struct-v1:1:n3:2e0"
#guard ((runCountedM hp_05b).runState EvalState.empty).2.tickCounter == 1
#guard cacheEntries hp_05b "P" == some 1
#guard cacheEntries hp_05b "Run" == some 1
#guard cacheTotal hp_05b == some 2
#guard heldPlanEvents hp_05b == some []

-- HP-05c: a host level's Parameters take no part in property lookup (the name stays unknown)
def hp_05c : Expr :=
  (.algorithmExpr (alg [] [(.algorithmExpr (Algorithm.withParent (some (ScopeCtx.mk none ["x"] [] [] [] [] none (some (.host 0)))) (alg [] [] [publicProp "Run" (alg [] [] [] [.resolve "x"])] [])))] [] [.resolve "Run"]))
#guard obs hp_05c == "err unknownName"
#guard errorObs hp_05c == .matched (some { kind := "unknownName", names := ["x"], counts := [] })
#guard cacheTotal hp_05c == some 0
#guard heldPlanEvents hp_05c == some []

-- HP-05d: structural access M.L to a local-only member whose input x is named by the host level's Parameters
def hp_05d : Expr :=
  (.algorithmExpr (alg [] [(.algorithmExpr (Algorithm.withParent (some (ScopeCtx.mk none ["x"] [] [privateProp "M" (alg [] [] [publicLocalProp "L" (.localCapturedAncestorParams ["x"]) (alg [] [] [] [.param "x"])] [])] [] [] none (some (.host 0)))) (alg [] [] [publicProp "Run" (alg [] [] [] [(.call (.resolve "G") [.num 1])]), publicProp "G" (alg ["x"] [] [] [(.dotCall (.resolve "M") "L" none)])] [])))] [] [.resolve "Run"]))
#guard obs hp_05d == "err localOnlyProperty"
#guard errorObs hp_05d == .matched (some { kind := "localOnlyProperty", names := ["L", "captured"], counts := [] })
#guard cacheTotal hp_05d == some 0
#guard heldPlanEvents hp_05d == some []

-- HP-05e: structural access M.L to a local-only member whose input x is named by no level
def hp_05e : Expr :=
  (.algorithmExpr (alg [] [(.algorithmExpr (Algorithm.withParent (some (ScopeCtx.mk none [] [] [privateProp "M" (alg [] [] [publicLocalProp "L" (.localCapturedAncestorParams ["x"]) (alg [] [] [] [.param "x"])] [])] [] [] none (some (.host 0)))) (alg [] [] [publicProp "Run" (alg [] [] [] [(.call (.resolve "G") [.num 1])]), publicProp "G" (alg ["x"] [] [] [(.dotCall (.resolve "M") "L" none)])] [])))] [] [.resolve "Run"]))
#guard obs hp_05e == "err localOnlyProperty"
#guard errorObs hp_05e == .matched (some { kind := "localOnlyProperty", names := ["L", "captured"], counts := [] })
#guard cacheTotal hp_05e == some 0
#guard heldPlanEvents hp_05e == some []

-- HP-05f: structural access M.L to a local-only member whose input x is required at owner depth 1, the host level naming it
def hp_05f : Expr :=
  (.algorithmExpr (alg [] [(.algorithmExpr (Algorithm.withParent (some (ScopeCtx.mk none ["x"] [] [privateProp "M" (alg [] [] [{ (publicLocalProp "L" (.localCapturedAncestorParams ["x"]) (alg [] [] [] [.param "x"])) with requiredOwnerDepths := some [("x", some 1)] }] [])] [] [] none (some (.host 0)))) (alg [] [] [publicProp "Run" (alg [] [] [] [(.call (.resolve "G") [.num 1])]), publicProp "G" (alg ["x"] [] [] [(.dotCall (.resolve "M") "L" none)])] [])))] [] [.resolve "Run"]))
#guard obs hp_05f == "err localOnlyProperty"
#guard errorObs hp_05f == .matched (some { kind := "localOnlyProperty", names := ["L", "captured"], counts := [] })
#guard cacheTotal hp_05f == some 0
#guard heldPlanEvents hp_05f == some []

-- HP-05g: structural access M.L to a local-only member whose input x is required at owner depth 1, the host level NOT naming it
def hp_05g : Expr :=
  (.algorithmExpr (alg [] [(.algorithmExpr (Algorithm.withParent (some (ScopeCtx.mk none [] [] [privateProp "M" (alg [] [] [{ (publicLocalProp "L" (.localCapturedAncestorParams ["x"]) (alg [] [] [] [.param "x"])) with requiredOwnerDepths := some [("x", some 1)] }] [])] [] [] none (some (.host 0)))) (alg [] [] [publicProp "Run" (alg [] [] [] [(.call (.resolve "G") [.num 1])]), publicProp "G" (alg ["x"] [] [] [(.dotCall (.resolve "M") "L" none)])] [])))] [] [.resolve "Run"]))
#guard obs hp_05g == "err localOnlyProperty"
#guard errorObs hp_05g == .matched (some { kind := "localOnlyProperty", names := ["L", "captured"], counts := [] })
#guard cacheTotal hp_05g == some 0
#guard heldPlanEvents hp_05g == some []

-- HP-05h: open access to a local-only member whose input x is named by the host level's Parameters
def hp_05h : Expr :=
  (.algorithmExpr (alg [] [(.algorithmExpr (Algorithm.withParent (some (ScopeCtx.mk none ["x"] [] [privateProp "M" (alg [] [] [publicLocalProp "L" (.localCapturedAncestorParams ["x"]) (alg [] [] [] [.param "x"])] [])] [] [] none (some (.host 0)))) (alg [] [.resolve "M"] [publicProp "Run" (alg [] [] [] [(.call (.resolve "G") [.num 1])]), publicProp "G" (alg ["x"] [] [] [.resolve "L"])] [])))] [] [.resolve "Run"]))
#guard obs hp_05h == "err localOnlyProperty"
#guard errorObs hp_05h == .matched (some { kind := "localOnlyProperty", names := ["L", "captured"], counts := [] })
#guard cacheTotal hp_05h == some 0
#guard heldPlanEvents hp_05h == some []

-- HP-05i: open access to a local-only member whose input x is named by no level
def hp_05i : Expr :=
  (.algorithmExpr (alg [] [(.algorithmExpr (Algorithm.withParent (some (ScopeCtx.mk none [] [] [privateProp "M" (alg [] [] [publicLocalProp "L" (.localCapturedAncestorParams ["x"]) (alg [] [] [] [.param "x"])] [])] [] [] none (some (.host 0)))) (alg [] [.resolve "M"] [publicProp "Run" (alg [] [] [] [(.call (.resolve "G") [.num 1])]), publicProp "G" (alg ["x"] [] [] [.resolve "L"])] [])))] [] [.resolve "Run"]))
#guard obs hp_05i == "err localOnlyProperty"
#guard errorObs hp_05i == .matched (some { kind := "localOnlyProperty", names := ["L", "captured"], counts := [] })
#guard cacheTotal hp_05i == some 0
#guard heldPlanEvents hp_05i == some []

-- HP-05j: structural access Box.L to a local-only member naming an unbound input, exact owners ABSENT
def hp_05j : Expr :=
  (.algorithmExpr (alg [] [] [privateProp "Box" (alg [] [] [publicLocalProp "L" (.localCapturedAncestorParams ["absent"]) (alg [] [] [] [.num 7])] [])] [(.dotCall (.resolve "Box") "L" none)]))
#guard obs hp_05j == "err localOnlyProperty"
#guard errorObs hp_05j == .matched (some { kind := "localOnlyProperty", names := ["L", "captured"], counts := [] })
#guard cacheTotal hp_05j == some 0
#guard heldPlanEvents hp_05j == some []

-- HP-05k: structural access Box.L to a local-only member naming an unbound input, exact owners EMPTY
def hp_05k : Expr :=
  (.algorithmExpr (alg [] [] [privateProp "Box" (alg [] [] [{ (publicLocalProp "L" (.localCapturedAncestorParams ["absent"]) (alg [] [] [] [.num 7])) with requiredOwnerDepths := some [] }] [])] [(.dotCall (.resolve "Box") "L" none)]))
#guard obs hp_05k == "ok raw=7 n=1"
#guard structural hp_05k == some "kl-struct-v1:1:n3:7e0"
#guard cacheEntries hp_05k "L" == some 1
#guard cacheTotal hp_05k == some 1
#guard heldPlanEvents hp_05k == some []

-- HP-06a: CACHE-PUB-1: H(x) = P() establishes the empty entry; the later read reuses it
def hp_06a : Expr :=
  (.algorithmExpr (alg [] [(.algorithmExpr (Algorithm.withParent (some (ScopeCtx.mk none [] [] [privateProp "P" (alg [] [] [] [(.call (.algorithmExpr (Algorithm.builtin .tickBuiltin)) [])])] [] [] none (some (.host 0)))) (alg [] [] [publicProp "Run" (alg [] [] [] [(.call (.resolve "H") [.num 1]), (.call (.resolve "G") [.num 2])]), publicProp "H" (alg ["x"] [] [] [(.call (.resolve "P") [])]), publicProp "G" (alg ["x"] [] [] [.resolve "P"])] [])))] [] [.resolve "Run"]))
#guard obs hp_06a == "ok raw=S[1, 1] n=1"
#guard structural hp_06a == some "kl-struct-v1:2:n3:1e0s2:0,0,;"
#guard ((runCountedM hp_06a).runState EvalState.empty).2.tickCounter == 1
#guard cacheEntries hp_06a "P" == some 1
#guard cacheEntries hp_06a "Run" == some 1
#guard cacheTotal hp_06a == some 2
#guard heldPlanEvents hp_06a == some []

-- HP-06b: an established entry is never replaced by a later fresh P()
def hp_06b : Expr :=
  (.algorithmExpr (alg [] [(.algorithmExpr (Algorithm.withParent (some (ScopeCtx.mk none [] [] [privateProp "P" (alg [] [] [] [(.call (.algorithmExpr (Algorithm.builtin .tickBuiltin)) [])])] [] [] none (some (.host 0)))) (alg [] [] [publicProp "Run" (alg [] [] [] [(.call (.resolve "G") [.num 1]), (.call (.resolve "H") [.num 2]), (.call (.resolve "G") [.num 3])]), publicProp "H" (alg ["x"] [] [] [(.call (.resolve "P") [])]), publicProp "G" (alg ["x"] [] [] [.resolve "P"])] [])))] [] [.resolve "Run"]))
#guard obs hp_06b == "ok raw=S[1, 2, 1] n=1"
#guard structural hp_06b == some "kl-struct-v1:3:n3:1e0n3:2e0s3:0,1,0,;"
#guard ((runCountedM hp_06b).runState EvalState.empty).2.tickCounter == 2
#guard cacheEntries hp_06b "P" == some 1
#guard cacheEntries hp_06b "Run" == some 1
#guard cacheTotal hp_06b == some 2
#guard heldPlanEvents hp_06b == some []

-- HP-06c: Q-37: the outermost read owns the entry, the re-entrant read publishes nothing
def hp_06c : Expr :=
  (.algorithmExpr (alg [] [(.algorithmExpr (Algorithm.withParent (some (ScopeCtx.mk none [] [] [privateProp "P" (alg [] [] [] [(.call (.resolve "K") [(.call (.algorithmExpr (Algorithm.builtin .tickBuiltin)) [])])]), privateProp "K" (.conditional none [] [⟨.litInt 1, (alg [] [] [] [(.binary .add (.call (.resolve "G") [.num 0]) (.num 100))])⟩, ⟨.bind "n", (alg [] [] [] [.num 1])⟩]), publicProp "G" (alg ["x"] [] [] [.resolve "P"])] [] [] none (some (.host 0)))) (alg [] [] [publicProp "Run" (alg [] [] [] [(.call (.resolve "G") [.num 1]), (.call (.resolve "G") [.num 5])])] [])))] [] [.resolve "Run"]))
#guard obs hp_06c == "ok raw=S[101, 101] n=1"
#guard structural hp_06c == some "kl-struct-v1:2:n5:101e0s2:0,0,;"
#guard ((runCountedM hp_06c).runState EvalState.empty).2.tickCounter == 2
#guard cacheEntries hp_06c "P" == some 1
#guard cacheEntries hp_06c "Run" == some 1
#guard cacheTotal hp_06c == some 2
#guard heldPlanEvents hp_06c == some []

-- HP-06d: Q-37 with the owning access an explicit P() (CACHE-PUB-1)
def hp_06d : Expr :=
  (.algorithmExpr (alg [] [(.algorithmExpr (Algorithm.withParent (some (ScopeCtx.mk none [] [] [privateProp "P" (alg [] [] [] [(.call (.resolve "K") [(.call (.algorithmExpr (Algorithm.builtin .tickBuiltin)) [])])]), privateProp "K" (.conditional none [] [⟨.litInt 1, (alg [] [] [] [(.binary .add (.call (.resolve "G") [.num 0]) (.num 100))])⟩, ⟨.bind "n", (alg [] [] [] [.num 1])⟩]), publicProp "G" (alg ["x"] [] [] [.resolve "P"])] [] [] none (some (.host 0)))) (alg [] [] [publicProp "Run" (alg [] [] [] [(.call (.resolve "H") [.num 1]), (.call (.resolve "G") [.num 5])]), publicProp "H" (alg ["x"] [] [] [(.call (.resolve "P") [])])] [])))] [] [.resolve "Run"]))
#guard obs hp_06d == "ok raw=S[101, 101] n=1"
#guard structural hp_06d == some "kl-struct-v1:2:n5:101e0s2:0,0,;"
#guard ((runCountedM hp_06d).runState EvalState.empty).2.tickCounter == 2
#guard cacheEntries hp_06d "P" == some 1
#guard cacheEntries hp_06d "Run" == some 1
#guard cacheTotal hp_06d == some 2
#guard heldPlanEvents hp_06d == some []

-- HP-07a: two calls of a host-declared F keep their own local-only L and M entries
def hp_07a : Expr :=
  (.algorithmExpr (alg [] [(.algorithmExpr (Algorithm.withParent (some (ScopeCtx.mk none [] [] [publicProp "F" (alg ["x"] [] [privateLocalProp "L" (.localCapturedAncestorParams ["x"]) (alg [] [] [] [(.binary .mul (.param "x") (.num 10))]), privateLocalProp "M" (.localCapturedAncestorParams ["x"]) (alg [] [] [] [(.binary .add (.resolve "L") (.num 1))])] [.resolve "M"])] [] [] none (some (.host 0)))) (alg [] [] [publicProp "Run" (alg [] [] [] [(.call (.resolve "F") [.num 1]), (.call (.resolve "F") [.num 2])])] [])))] [] [.resolve "Run"]))
#guard obs hp_07a == "ok raw=S[11, 21] n=1"
#guard structural hp_07a == some "kl-struct-v1:3:n4:11e0n4:21e0s2:0,1,;"
#guard cacheEntries hp_07a "L" == some 2
#guard cacheEntries hp_07a "M" == some 2
#guard cacheEntries hp_07a "Run" == some 1
#guard cacheTotal hp_07a == some 5
#guard heldPlanEvents hp_07a == some []

-- HP-07b: repeated calls with one argument still bind fresh activations (D2)
def hp_07b : Expr :=
  (.algorithmExpr (alg [] [(.algorithmExpr (Algorithm.withParent (some (ScopeCtx.mk none [] [] [publicProp "F" (alg ["x"] [] [privateLocalProp "L" (.localCapturedAncestorParams ["x"]) (alg [] [] [] [(.binary .mul (.param "x") (.num 10))]), privateLocalProp "M" (.localCapturedAncestorParams ["x"]) (alg [] [] [] [(.binary .add (.resolve "L") (.num 1))])] [.resolve "M"])] [] [] none (some (.host 0)))) (alg [] [] [publicProp "Run" (alg [] [] [] [(.binary .add (.call (.resolve "F") [.num 1]) (.call (.resolve "F") [.num 1]))])] [])))] [] [.resolve "Run"]))
#guard obs hp_07b == "ok raw=22 n=1"
#guard structural hp_07b == some "kl-struct-v1:1:n4:22e0"
#guard cacheEntries hp_07b "L" == some 2
#guard cacheEntries hp_07b "M" == some 2
#guard cacheEntries hp_07b "Run" == some 1
#guard cacheTotal hp_07b == some 5
#guard heldPlanEvents hp_07b == some []

-- HP-08a: two fresh equal host levels, each with its own P: two owners
def hp_08a : Expr :=
  (.algorithmExpr (alg [] [(.algorithmExpr (Algorithm.withParent (some (ScopeCtx.mk none [] [] [privateProp "P" (alg [] [] [] [(.call (.algorithmExpr (Algorithm.builtin .tickBuiltin)) [])])] [] [] none (some (.host 0)))) (alg [] [] [publicProp "RunA" (alg [] [] [] [(.call (.resolve "G") [.num 1])]), publicProp "G" (alg ["x"] [] [] [.resolve "P"])] []))), (.algorithmExpr (Algorithm.withParent (some (ScopeCtx.mk none [] [] [privateProp "P" (alg [] [] [] [(.call (.algorithmExpr (Algorithm.builtin .tickBuiltin)) [])])] [] [] none (some (.host 1)))) (alg [] [] [publicProp "RunB" (alg [] [] [] [(.call (.resolve "G") [.num 2])]), publicProp "G" (alg ["x"] [] [] [.resolve "P"])] [])))] [] [.resolve "RunA", .resolve "RunB"]))
#guard obs hp_08a == "ok raw=S[1, 2] n=2"
#guard structural hp_08a == some "kl-struct-v1:3:n3:1e0n3:2e0s2:0,1,;"
#guard ((runCountedM hp_08a).runState EvalState.empty).2.tickCounter == 2
#guard cacheEntries hp_08a "P" == some 2
#guard cacheEntries hp_08a "RunA" == some 1
#guard cacheEntries hp_08a "RunB" == some 1
#guard cacheTotal hp_08a == some 4
#guard heldPlanEvents hp_08a == some []

-- HP-08b: ONE Property object declared by two distinct host levels: two owners (former 5b shape)
def hp_08b : Expr :=
  (.algorithmExpr (alg [] [(.algorithmExpr (Algorithm.withParent (some (ScopeCtx.mk none [] [] [{ (privateProp "P" (Algorithm.withDeclarationId (some (.shared 0)) (alg [] [] [] [(.call (.algorithmExpr (Algorithm.builtin .tickBuiltin)) [])]))) with identity := some (.shared 0) }] [] [] none (some (.host 0)))) (alg [] [] [publicProp "RunA" (alg [] [] [] [(.call (.resolve "G") [.num 1])]), publicProp "G" (alg ["x"] [] [] [.resolve "P"])] []))), (.algorithmExpr (Algorithm.withParent (some (ScopeCtx.mk none [] [] [{ (privateProp "P" (Algorithm.withDeclarationId (some (.shared 0)) (alg [] [] [] [(.call (.algorithmExpr (Algorithm.builtin .tickBuiltin)) [])]))) with identity := some (.shared 0) }] [] [] none (some (.host 1)))) (alg [] [] [publicProp "RunB" (alg [] [] [] [(.call (.resolve "G") [.num 2])]), publicProp "G" (alg ["x"] [] [] [.resolve "P"])] [])))] [] [.resolve "RunA", .resolve "RunB"]))
#guard obs hp_08b == "ok raw=S[1, 2] n=2"
#guard structural hp_08b == some "kl-struct-v1:3:n3:1e0n3:2e0s2:0,1,;"
#guard ((runCountedM hp_08b).runState EvalState.empty).2.tickCounter == 2
#guard cacheEntries hp_08b "P" == some 2
#guard cacheEntries hp_08b "RunA" == some 1
#guard cacheEntries hp_08b "RunB" == some 1
#guard cacheTotal hp_08b == some 4
#guard heldPlanEvents hp_08b == some []

-- HP-08c: two distinct host levels sharing ONE property list: two owners
def hp_08c : Expr :=
  (.algorithmExpr (alg [] [(.algorithmExpr (Algorithm.withParent (some (ScopeCtx.mk none [] [] [{ (privateProp "P" (Algorithm.withDeclarationId (some (.shared 0)) (alg [] [] [] [(.call (.algorithmExpr (Algorithm.builtin .tickBuiltin)) [])]))) with identity := some (.shared 0) }] [] [] none (some (.host 0)))) (alg [] [] [publicProp "RunA" (alg [] [] [] [(.call (.resolve "G") [.num 1])]), publicProp "G" (alg ["x"] [] [] [.resolve "P"])] []))), (.algorithmExpr (Algorithm.withParent (some (ScopeCtx.mk none [] [] [{ (privateProp "P" (Algorithm.withDeclarationId (some (.shared 0)) (alg [] [] [] [(.call (.algorithmExpr (Algorithm.builtin .tickBuiltin)) [])]))) with identity := some (.shared 0) }] [] [] none (some (.host 1)))) (alg [] [] [publicProp "RunB" (alg [] [] [] [(.call (.resolve "G") [.num 2])]), publicProp "G" (alg ["x"] [] [] [.resolve "P"])] [])))] [] [.resolve "RunA", .resolve "RunB"]))
#guard obs hp_08c == "ok raw=S[1, 2] n=2"
#guard structural hp_08c == some "kl-struct-v1:3:n3:1e0n3:2e0s2:0,1,;"
#guard ((runCountedM hp_08c).runState EvalState.empty).2.tickCounter == 2
#guard cacheEntries hp_08c "P" == some 2
#guard cacheEntries hp_08c "RunA" == some 1
#guard cacheEntries hp_08c "RunB" == some 1
#guard cacheTotal hp_08c == some 4
#guard heldPlanEvents hp_08c == some []

-- HP-08d: a record `with` copy of a host level is another owner
def hp_08d : Expr :=
  (.algorithmExpr (alg [] [(.algorithmExpr (Algorithm.withParent (some (ScopeCtx.mk none [] [] [{ (privateProp "P" (Algorithm.withDeclarationId (some (.shared 0)) (alg [] [] [] [(.call (.algorithmExpr (Algorithm.builtin .tickBuiltin)) [])]))) with identity := some (.shared 0) }] [] [] none (some (.host 0)))) (alg [] [] [publicProp "RunA" (alg [] [] [] [(.call (.resolve "G") [.num 1])]), publicProp "G" (alg ["x"] [] [] [.resolve "P"])] []))), (.algorithmExpr (Algorithm.withParent (some (ScopeCtx.mk none [] [] [{ (privateProp "P" (Algorithm.withDeclarationId (some (.shared 0)) (alg [] [] [] [(.call (.algorithmExpr (Algorithm.builtin .tickBuiltin)) [])]))) with identity := some (.shared 0) }] [] [] none (some (.host 1)))) (alg [] [] [publicProp "RunB" (alg [] [] [] [(.call (.resolve "G") [.num 2])]), publicProp "G" (alg ["x"] [] [] [.resolve "P"])] [])))] [] [.resolve "RunA", .resolve "RunB"]))
#guard obs hp_08d == "ok raw=S[1, 2] n=2"
#guard structural hp_08d == some "kl-struct-v1:3:n3:1e0n3:2e0s2:0,1,;"
#guard ((runCountedM hp_08d).runState EvalState.empty).2.tickCounter == 2
#guard cacheEntries hp_08d "P" == some 2
#guard cacheEntries hp_08d "RunA" == some 1
#guard cacheEntries hp_08d "RunB" == some 1
#guard cacheTotal hp_08d == some 4
#guard heldPlanEvents hp_08d == some []

-- HP-08e: distinct parent objects over record-equal grandparents (copies) keep two owners
def hp_08e : Expr :=
  (.algorithmExpr (alg [] [(.algorithmExpr (Algorithm.withParent (some (ScopeCtx.mk (some (ScopeCtx.mk none [] [] [{ (privateProp "P" (Algorithm.withDeclarationId (some (.shared 0)) (alg [] [] [] [(.call (.algorithmExpr (Algorithm.builtin .tickBuiltin)) [])]))) with identity := some (.shared 0) }] [] [] none (some (.host 0)))) [] [] [] [] [] none (some (.host 1)))) (alg [] [] [publicProp "RunA" (alg [] [] [] [(.call (.resolve "G") [.num 1])]), publicProp "G" (alg ["x"] [] [] [.resolve "P"])] []))), (.algorithmExpr (Algorithm.withParent (some (ScopeCtx.mk (some (ScopeCtx.mk none [] [] [{ (privateProp "P" (Algorithm.withDeclarationId (some (.shared 0)) (alg [] [] [] [(.call (.algorithmExpr (Algorithm.builtin .tickBuiltin)) [])]))) with identity := some (.shared 0) }] [] [] none (some (.host 2)))) [] [] [] [] [] none (some (.host 3)))) (alg [] [] [publicProp "RunB" (alg [] [] [] [(.call (.resolve "G") [.num 2])]), publicProp "G" (alg ["x"] [] [] [.resolve "P"])] [])))] [] [.resolve "RunA", .resolve "RunB"]))
#guard obs hp_08e == "ok raw=S[1, 2] n=2"
#guard structural hp_08e == some "kl-struct-v1:3:n3:1e0n3:2e0s2:0,1,;"
#guard ((runCountedM hp_08e).runState EvalState.empty).2.tickCounter == 2
#guard cacheEntries hp_08e "P" == some 2
#guard cacheEntries hp_08e "RunA" == some 1
#guard cacheEntries hp_08e "RunB" == some 1
#guard cacheTotal hp_08e == some 4
#guard heldPlanEvents hp_08e == some []

-- HP-08f: two distinct host levels with distinct declarations of different values
def hp_08f : Expr :=
  (.algorithmExpr (alg [] [(.algorithmExpr (Algorithm.withParent (some (ScopeCtx.mk none [] [] [privateProp "P" (alg [] [] [] [.num 10])] [] [] none (some (.host 0)))) (alg [] [] [publicProp "RunA" (alg [] [] [] [(.call (.resolve "G") [.num 1])]), publicProp "G" (alg ["x"] [] [] [.resolve "P"])] []))), (.algorithmExpr (Algorithm.withParent (some (ScopeCtx.mk none [] [] [privateProp "P" (alg [] [] [] [.num 20])] [] [] none (some (.host 1)))) (alg [] [] [publicProp "RunB" (alg [] [] [] [(.call (.resolve "G") [.num 2])]), publicProp "G" (alg ["x"] [] [] [.resolve "P"])] [])))] [] [.resolve "RunA", .resolve "RunB"]))
#guard obs hp_08f == "ok raw=S[10, 20] n=2"
#guard structural hp_08f == some "kl-struct-v1:3:n3:1e1n3:2e1s2:0,1,;"
#guard cacheEntries hp_08f "P" == some 2
#guard cacheEntries hp_08f "RunA" == some 1
#guard cacheEntries hp_08f "RunB" == some 1
#guard cacheTotal hp_08f == some 4
#guard heldPlanEvents hp_08f == some []

-- HP-08g: NEED-04: F from two fresh equal host levels is two callables
def hp_08g : Expr :=
  (.algorithmExpr (alg [] [(.algorithmExpr (Algorithm.withParent (some (ScopeCtx.mk none [] [] [privateProp "F" (algWithParameters [{ name := "xs", kind := .collecting }] [] [] [.num 7])] [] [] none (some (.host 0)))) (alg [] [] [publicProp "FA" (.alias none [] [] (.resolve "F"))] []))), (.algorithmExpr (Algorithm.withParent (some (ScopeCtx.mk none [] [] [privateProp "F" (algWithParameters [{ name := "xs", kind := .collecting }] [] [] [.num 7])] [] [] none (some (.host 1)))) (alg [] [] [publicProp "FB" (.alias none [] [] (.resolve "F"))] [])))] [privateProp "P" (alg ["f", "f"] [] [] [.num 0])] [(.call (.resolve "P") [.resolve "FA", .resolve "FB"])]))
#guard obs hp_08g == "err type"
#guard cacheTotal hp_08g == some 0
#guard heldPlanEvents hp_08g == some []

-- HP-08h: NEED-04: one F Property in two distinct host levels is two callables
def hp_08h : Expr :=
  (.algorithmExpr (alg [] [(.algorithmExpr (Algorithm.withParent (some (ScopeCtx.mk none [] [] [{ (privateProp "F" (Algorithm.withDeclarationId (some (.shared 0)) (algWithParameters [{ name := "xs", kind := .collecting }] [] [] [.num 7]))) with identity := some (.shared 0) }] [] [] none (some (.host 0)))) (alg [] [] [publicProp "FA" (.alias none [] [] (.resolve "F"))] []))), (.algorithmExpr (Algorithm.withParent (some (ScopeCtx.mk none [] [] [{ (privateProp "F" (Algorithm.withDeclarationId (some (.shared 0)) (algWithParameters [{ name := "xs", kind := .collecting }] [] [] [.num 7]))) with identity := some (.shared 0) }] [] [] none (some (.host 1)))) (alg [] [] [publicProp "FB" (.alias none [] [] (.resolve "F"))] [])))] [privateProp "P" (alg ["f", "f"] [] [] [.num 0])] [(.call (.resolve "P") [.resolve "FA", .resolve "FB"])]))
#guard obs hp_08h == "err type"
#guard cacheTotal hp_08h == some 0
#guard heldPlanEvents hp_08h == some []

-- HP-08i: NEED-04: one property list in two distinct host levels is two callables
def hp_08i : Expr :=
  (.algorithmExpr (alg [] [(.algorithmExpr (Algorithm.withParent (some (ScopeCtx.mk none [] [] [{ (privateProp "F" (Algorithm.withDeclarationId (some (.shared 0)) (algWithParameters [{ name := "xs", kind := .collecting }] [] [] [.num 7]))) with identity := some (.shared 0) }] [] [] none (some (.host 0)))) (alg [] [] [publicProp "FA" (.alias none [] [] (.resolve "F"))] []))), (.algorithmExpr (Algorithm.withParent (some (ScopeCtx.mk none [] [] [{ (privateProp "F" (Algorithm.withDeclarationId (some (.shared 0)) (algWithParameters [{ name := "xs", kind := .collecting }] [] [] [.num 7]))) with identity := some (.shared 0) }] [] [] none (some (.host 1)))) (alg [] [] [publicProp "FB" (.alias none [] [] (.resolve "F"))] [])))] [privateProp "P" (alg ["f", "f"] [] [] [.num 0])] [(.call (.resolve "P") [.resolve "FA", .resolve "FB"])]))
#guard obs hp_08i == "err type"
#guard cacheTotal hp_08i == some 0
#guard heldPlanEvents hp_08i == some []

-- HP-08j: NEED-04: a record `with` copy of the host level is another callable scope
def hp_08j : Expr :=
  (.algorithmExpr (alg [] [(.algorithmExpr (Algorithm.withParent (some (ScopeCtx.mk none [] [] [{ (privateProp "F" (Algorithm.withDeclarationId (some (.shared 0)) (algWithParameters [{ name := "xs", kind := .collecting }] [] [] [.num 7]))) with identity := some (.shared 0) }] [] [] none (some (.host 0)))) (alg [] [] [publicProp "FA" (.alias none [] [] (.resolve "F"))] []))), (.algorithmExpr (Algorithm.withParent (some (ScopeCtx.mk none [] [] [{ (privateProp "F" (Algorithm.withDeclarationId (some (.shared 0)) (algWithParameters [{ name := "xs", kind := .collecting }] [] [] [.num 7]))) with identity := some (.shared 0) }] [] [] none (some (.host 1)))) (alg [] [] [publicProp "FB" (.alias none [] [] (.resolve "F"))] [])))] [privateProp "P" (alg ["f", "f"] [] [] [.num 0])] [(.call (.resolve "P") [.resolve "FA", .resolve "FB"])]))
#guard obs hp_08j == "err type"
#guard cacheTotal hp_08j == some 0
#guard heldPlanEvents hp_08j == some []

-- HP-08k: a host level and an evaluator-owned block declaring ONE property list are two owners
def hp_08k : Expr :=
  (.algorithmExpr (alg [] [(.algorithmExpr (Algorithm.withParent (some (ScopeCtx.mk none [] [] [{ (privateProp "P" (Algorithm.withDeclarationId (some (.shared 0)) (alg [] [] [] [(.call (.algorithmExpr (Algorithm.builtin .tickBuiltin)) [])]))) with identity := some (.shared 0) }, { (publicProp "G" (Algorithm.withDeclarationId (some (.shared 1)) (alg ["x"] [] [] [.resolve "P"]))) with identity := some (.shared 1) }] [] [] none (some (.host 0)))) (alg [] [] [publicProp "RunA" (alg [] [] [] [(.call (.resolve "G") [.num 1])])] []))), (.algorithmExpr (alg [] [] [{ (privateProp "P" (Algorithm.withDeclarationId (some (.shared 0)) (alg [] [] [] [(.call (.algorithmExpr (Algorithm.builtin .tickBuiltin)) [])]))) with identity := some (.shared 2) }, { (publicProp "G" (Algorithm.withDeclarationId (some (.shared 1)) (alg ["x"] [] [] [.resolve "P"]))) with identity := some (.shared 3) }] []))] [] [.resolve "RunA", (.call (.resolve "G") [.num 2])]))
#guard obs hp_08k == "ok raw=S[1, 2] n=2"
#guard structural hp_08k == some "kl-struct-v1:3:n3:1e0n3:2e0s2:0,1,;"
#guard ((runCountedM hp_08k).runState EvalState.empty).2.tickCounter == 2
#guard cacheEntries hp_08k "P" == some 2
#guard cacheEntries hp_08k "RunA" == some 1
#guard cacheTotal hp_08k == some 3
#guard heldPlanEvents hp_08k == some []

-- HP-09a: one host level object opened by two blocks: one owner, one entry
def hp_09a : Expr :=
  (.algorithmExpr (alg [] [(.algorithmExpr (Algorithm.withParent (some (ScopeCtx.mk none [] [] [{ (privateProp "P" (Algorithm.withDeclarationId (some (.shared 0)) (alg [] [] [] [(.call (.algorithmExpr (Algorithm.builtin .tickBuiltin)) [])]))) with identity := some (.shared 0) }] [] [] none (some (.host 0)))) (alg [] [] [publicProp "RunA" (alg [] [] [] [(.call (.resolve "G") [.num 1])]), publicProp "G" (alg ["x"] [] [] [.resolve "P"])] []))), (.algorithmExpr (Algorithm.withParent (some (ScopeCtx.mk none [] [] [{ (privateProp "P" (Algorithm.withDeclarationId (some (.shared 0)) (alg [] [] [] [(.call (.algorithmExpr (Algorithm.builtin .tickBuiltin)) [])]))) with identity := some (.shared 0) }] [] [] none (some (.host 0)))) (alg [] [] [publicProp "RunB" (alg [] [] [] [(.call (.resolve "G") [.num 2])]), publicProp "G" (alg ["x"] [] [] [.resolve "P"])] [])))] [] [.resolve "RunA", .resolve "RunB"]))
#guard obs hp_09a == "ok raw=S[1, 1] n=2"
#guard structural hp_09a == some "kl-struct-v1:2:n3:1e0s2:0,0,;"
#guard ((runCountedM hp_09a).runState EvalState.empty).2.tickCounter == 1
#guard cacheEntries hp_09a "P" == some 1
#guard cacheEntries hp_09a "RunA" == some 1
#guard cacheEntries hp_09a "RunB" == some 1
#guard cacheTotal hp_09a == some 3
#guard heldPlanEvents hp_09a == some []

-- HP-09b: one grandparent object reached through two distinct children: one owner
def hp_09b : Expr :=
  (.algorithmExpr (alg [] [(.algorithmExpr (Algorithm.withParent (some (ScopeCtx.mk (some (ScopeCtx.mk none [] [] [{ (privateProp "P" (Algorithm.withDeclarationId (some (.shared 0)) (alg [] [] [] [(.call (.algorithmExpr (Algorithm.builtin .tickBuiltin)) [])]))) with identity := some (.shared 0) }] [] [] none (some (.host 0)))) [] [] [privateProp "W" (alg [] [] [] [.num 1])] [] [] none (some (.host 1)))) (alg [] [] [publicProp "RunA" (alg [] [] [] [(.call (.resolve "G") [.num 1])]), publicProp "G" (alg ["x"] [] [] [.resolve "P"])] []))), (.algorithmExpr (Algorithm.withParent (some (ScopeCtx.mk (some (ScopeCtx.mk none [] [] [{ (privateProp "P" (Algorithm.withDeclarationId (some (.shared 0)) (alg [] [] [] [(.call (.algorithmExpr (Algorithm.builtin .tickBuiltin)) [])]))) with identity := some (.shared 0) }] [] [] none (some (.host 0)))) [] [] [privateProp "W" (alg [] [] [] [.num 2])] [] [] none (some (.host 2)))) (alg [] [] [publicProp "RunB" (alg [] [] [] [(.call (.resolve "G") [.num 2])]), publicProp "G" (alg ["x"] [] [] [.resolve "P"])] [])))] [] [.resolve "RunA", .resolve "RunB"]))
#guard obs hp_09b == "ok raw=S[1, 1] n=2"
#guard structural hp_09b == some "kl-struct-v1:2:n3:1e0s2:0,0,;"
#guard ((runCountedM hp_09b).runState EvalState.empty).2.tickCounter == 1
#guard cacheEntries hp_09b "P" == some 1
#guard cacheEntries hp_09b "RunA" == some 1
#guard cacheEntries hp_09b "RunB" == some 1
#guard cacheTotal hp_09b == some 3
#guard heldPlanEvents hp_09b == some []

-- HP-09c: one opened block object listed twice in one open list is one provider
def hp_09c : Expr :=
  (.algorithmExpr (alg [] [(.algorithmExpr (Algorithm.withDeclarationId (some (.shared 3)) (Algorithm.withParent (some (ScopeCtx.mk none [] [] [{ (privateProp "P" (Algorithm.withDeclarationId (some (.shared 2)) (alg [] [] [] [(.call (.algorithmExpr (Algorithm.builtin .tickBuiltin)) [])]))) with identity := some (.shared 2) }] [] [] none (some (.host 0)))) (alg [] [] [{ (publicProp "Run" (Algorithm.withDeclarationId (some (.shared 0)) (alg [] [] [] [(.call (.resolve "G") [.num 1]), (.call (.resolve "G") [.num 2])]))) with identity := some (.shared 0) }, { (publicProp "G" (Algorithm.withDeclarationId (some (.shared 1)) (alg ["x"] [] [] [.resolve "P"]))) with identity := some (.shared 1) }] [])))), (.algorithmExpr (Algorithm.withDeclarationId (some (.shared 3)) (Algorithm.withParent (some (ScopeCtx.mk none [] [] [{ (privateProp "P" (Algorithm.withDeclarationId (some (.shared 2)) (alg [] [] [] [(.call (.algorithmExpr (Algorithm.builtin .tickBuiltin)) [])]))) with identity := some (.shared 2) }] [] [] none (some (.host 0)))) (alg [] [] [{ (publicProp "Run" (Algorithm.withDeclarationId (some (.shared 0)) (alg [] [] [] [(.call (.resolve "G") [.num 1]), (.call (.resolve "G") [.num 2])]))) with identity := some (.shared 0) }, { (publicProp "G" (Algorithm.withDeclarationId (some (.shared 1)) (alg ["x"] [] [] [.resolve "P"]))) with identity := some (.shared 1) }] []))))] [] [.resolve "Run"]))
#guard obs hp_09c == "ok raw=S[1, 1] n=1"
#guard structural hp_09c == some "kl-struct-v1:2:n3:1e0s2:0,0,;"
#guard ((runCountedM hp_09c).runState EvalState.empty).2.tickCounter == 1
#guard cacheEntries hp_09c "P" == some 1
#guard cacheEntries hp_09c "Run" == some 1
#guard cacheTotal hp_09c == some 2
#guard heldPlanEvents hp_09c == some []

-- HP-09d: NEED-04: F reached through ONE host level object twice is one callable
def hp_09d : Expr :=
  (.algorithmExpr (alg [] [(.algorithmExpr (Algorithm.withParent (some (ScopeCtx.mk none [] [] [{ (privateProp "F" (Algorithm.withDeclarationId (some (.shared 0)) (algWithParameters [{ name := "xs", kind := .collecting }] [] [] [.num 7]))) with identity := some (.shared 0) }] [] [] none (some (.host 0)))) (alg [] [] [publicProp "FA" (.alias none [] [] (.resolve "F"))] []))), (.algorithmExpr (Algorithm.withParent (some (ScopeCtx.mk none [] [] [{ (privateProp "F" (Algorithm.withDeclarationId (some (.shared 0)) (algWithParameters [{ name := "xs", kind := .collecting }] [] [] [.num 7]))) with identity := some (.shared 0) }] [] [] none (some (.host 0)))) (alg [] [] [publicProp "FB" (.alias none [] [] (.resolve "F"))] [])))] [privateProp "P" (alg ["f", "f"] [] [] [.num 0])] [(.call (.resolve "P") [.resolve "FA", .resolve "FB"])]))
#guard obs hp_09d == "ok raw=0 n=1"
#guard structural hp_09d == some "kl-struct-v1:1:n1:0"
#guard cacheTotal hp_09d == some 0
#guard heldPlanEvents hp_09d == some []

-- HP-10a: a block opens a dotted path into a host-declared namespace
def hp_10a : Expr :=
  (.algorithmExpr (alg [] [(.algorithmExpr (Algorithm.withParent (some (ScopeCtx.mk none [] [] [privateProp "Lib" (alg [] [] [publicProp "N" (alg [] [] [publicProp "K" (alg [] [] [] [.num 4])] [])] [])] [] [] none (some (.host 0)))) (alg [] [(.dotCall (.resolve "Lib") "N" none)] [publicProp "Run" (alg [] [] [] [.resolve "K"])] [])))] [] [.resolve "Run"]))
#guard obs hp_10a == "ok raw=4 n=1"
#guard structural hp_10a == some "kl-struct-v1:1:n3:4e0"
#guard cacheEntries hp_10a "K" == some 1
#guard cacheEntries hp_10a "Run" == some 1
#guard cacheTotal hp_10a == some 2
#guard heldPlanEvents hp_10a == some []

-- HP-10b: a block's own open target is another block with ITS OWN pre-wired parent
def hp_10b : Expr :=
  (.algorithmExpr (alg [] [(.algorithmExpr (Algorithm.withParent (some (ScopeCtx.mk none [] [] [privateProp "Y" (alg [] [] [] [.num 100])] [] [] none (some (.host 1)))) (alg [] [(.algorithmExpr (Algorithm.withParent (some (ScopeCtx.mk none [] [] [privateProp "Z" (alg [] [] [] [.num 5])] [] [] none (some (.host 0)))) (alg [] [] [publicProp "Z2" (alg [] [] [] [(.binary .add (.resolve "Z") (.num 1))])] [])))] [publicProp "Run" (alg [] [] [] [(.binary .add (.resolve "Z2") (.resolve "Y"))])] [])))] [] [.resolve "Run"]))
#guard obs hp_10b == "ok raw=106 n=1"
#guard structural hp_10b == some "kl-struct-v1:1:n5:106e0"
#guard cacheEntries hp_10b "Run" == some 1
#guard cacheEntries hp_10b "Y" == some 1
#guard cacheEntries hp_10b "Z" == some 1
#guard cacheEntries hp_10b "Z2" == some 1
#guard cacheTotal hp_10b == some 4
#guard heldPlanEvents hp_10b == some []

-- HP-10c: structural member access into a host-declared object
def hp_10c : Expr :=
  (.algorithmExpr (alg [] [(.algorithmExpr (Algorithm.withParent (some (ScopeCtx.mk none [] [] [privateProp "Obj" (alg [] [] [publicProp "A" (alg [] [] [] [.num 2]), privateProp "B" (alg [] [] [] [.num 3])] [])] [] [] none (some (.host 0)))) (alg [] [] [publicProp "Run" (alg [] [] [] [(.binary .add (.dotCall (.resolve "Obj") "A" none) (.dotCall (.resolve "Obj") "B" none))])] [])))] [] [.resolve "Run"]))
#guard obs hp_10c == "ok raw=5 n=1"
#guard structural hp_10c == some "kl-struct-v1:1:n3:5e0"
#guard cacheEntries hp_10c "A" == some 1
#guard cacheEntries hp_10c "B" == some 1
#guard cacheEntries hp_10c "Run" == some 1
#guard cacheTotal hp_10c == some 3
#guard heldPlanEvents hp_10c == some []

-- HP-10d: a host level's own open target supplies a name to the block
def hp_10d : Expr :=
  (.algorithmExpr (alg [] [(.algorithmExpr (Algorithm.withParent (some (ScopeCtx.mk none [] [(.algorithmExpr (alg [] [] [publicProp "Q" (alg [] [] [] [.num 8])] []))] [] [] [] none (some (.host 0)))) (alg [] [] [publicProp "Run" (alg [] [] [] [.resolve "Q"])] [])))] [] [.resolve "Run"]))
#guard obs hp_10d == "ok raw=8 n=1"
#guard structural hp_10d == some "kl-struct-v1:1:n3:8e0"
#guard cacheEntries hp_10d "Q" == some 1
#guard cacheEntries hp_10d "Run" == some 1
#guard cacheTotal hp_10d == some 2
#guard heldPlanEvents hp_10d == some []

-- HP-10e: a member of a member through a two-level host chain
def hp_10e : Expr :=
  (.algorithmExpr (alg [] [(.algorithmExpr (Algorithm.withParent (some (ScopeCtx.mk (some (ScopeCtx.mk none [] [] [privateProp "Outer" (alg [] [] [publicProp "Mid" (alg [] [] [publicProp "Leaf" (alg [] [] [] [.num 6])] [])] [])] [] [] none (some (.host 0)))) [] [] [privateProp "W" (alg [] [] [] [.num 1])] [] [] none (some (.host 1)))) (alg [] [] [publicProp "Run" (alg [] [] [] [(.binary .add (.dotCall (.dotCall (.resolve "Outer") "Mid" none) "Leaf" none) (.resolve "W"))])] [])))] [] [.resolve "Run"]))
#guard obs hp_10e == "ok raw=7 n=1"
#guard structural hp_10e == some "kl-struct-v1:1:n3:7e0"
#guard cacheEntries hp_10e "Leaf" == some 1
#guard cacheEntries hp_10e "Run" == some 1
#guard cacheEntries hp_10e "W" == some 1
#guard cacheTotal hp_10e == some 3
#guard heldPlanEvents hp_10e == some []

-- HP-10f: a shared expression diamond in a host parent uses compact Lean let terms
def hp_10f : Expr :=
  (let hd0 : Expr := .resolve "P"; let hd1 : Algorithm := (alg [] [] [] [hd0]); let hd2 : Expr := .num 1; let hd3 : Expr := (.binary .add (hd2) (hd2)); let hd4 : Expr := (.binary .add (hd3) (hd3)); let hd5 : Expr := (.binary .add (hd4) (hd4)); let hd6 : Expr := (.binary .add (hd5) (hd5)); let hd7 : Expr := (.binary .add (hd6) (hd6)); let hd8 : Expr := (.binary .add (hd7) (hd7)); let hd9 : Expr := (.binary .add (hd8) (hd8)); let hd10 : Expr := (.binary .add (hd9) (hd9)); let hd11 : Expr := (.binary .add (hd10) (hd10)); let hd12 : Expr := (.binary .add (hd11) (hd11)); let hd13 : Expr := (.binary .add (hd12) (hd12)); let hd14 : Expr := (.binary .add (hd13) (hd13)); let hd15 : Algorithm := (alg [] [] [] [hd14]); let hd16 : ScopeCtx := (ScopeCtx.mk none [] [] [privateProp "P" hd15] [] [] none (some (.host 0))); let hd17 : Algorithm := (Algorithm.withParent (some hd16) (alg [] [] [publicProp "Run" hd1] [])); let hd18 : Expr := (.algorithmExpr hd17); let hd19 : Expr := .resolve "Run"; let hd20 : Algorithm := (alg [] [hd18] [] [hd19]); let hd21 : Expr := (.algorithmExpr hd20); hd21)
#guard obs hp_10f == "ok raw=4096 n=1"
#guard structural hp_10f == some "kl-struct-v1:1:n6:4096e0"
#guard cacheEntries hp_10f "P" == some 1
#guard cacheEntries hp_10f "Run" == some 1
#guard cacheTotal hp_10f == some 2
#guard heldPlanEvents hp_10f == some []

-- HP-10g: compact terms keep the declaring contexts of shared host properties distinct
def hp_10g : Expr :=
  (let hd0 : Expr := .resolve "G"; let hd1 : Expr := .num 1; let hd2 : Expr := (.call (hd0) [hd1]); let hd3 : Algorithm := (alg [] [] [] [hd2]); let hd4 : Expr := .resolve "P"; let hd5 : Algorithm := (alg ["x"] [] [] [hd4]); let hd6 : Expr := (.algorithmExpr (Algorithm.builtin .tickBuiltin)); let hd7 : Expr := (.call (hd6) []); let hd8 : Algorithm := (Algorithm.withDeclarationId (some (.shared 0)) (alg [] [] [] [hd7])); let hd9 : Expr := .num 1; let hd10 : Expr := (.binary .add (hd9) (hd9)); let hd11 : Expr := (.binary .add (hd10) (hd10)); let hd12 : Expr := (.binary .add (hd11) (hd11)); let hd13 : Expr := (.binary .add (hd12) (hd12)); let hd14 : Expr := (.binary .add (hd13) (hd13)); let hd15 : Expr := (.binary .add (hd14) (hd14)); let hd16 : Expr := (.binary .add (hd15) (hd15)); let hd17 : Expr := (.binary .add (hd16) (hd16)); let hd18 : Expr := (.binary .add (hd17) (hd17)); let hd19 : Expr := (.binary .add (hd18) (hd18)); let hd20 : Expr := (.binary .add (hd19) (hd19)); let hd21 : Expr := (.binary .add (hd20) (hd20)); let hd22 : Algorithm := (Algorithm.withDeclarationId (some (.shared 1)) (alg [] [] [] [hd21])); let hd23 : ScopeCtx := (ScopeCtx.mk none [] [] [{ (privateProp "P" hd8) with identity := some (.shared 0) }, { (privateProp "Large" hd22) with identity := some (.shared 1) }] [] [] none (some (.host 0))); let hd24 : Algorithm := (Algorithm.withParent (some hd23) (alg [] [] [publicProp "RunA" hd3, publicProp "G" hd5] [])); let hd25 : Expr := (.algorithmExpr hd24); let hd26 : Expr := .resolve "G"; let hd27 : Expr := .num 2; let hd28 : Expr := (.call (hd26) [hd27]); let hd29 : Algorithm := (alg [] [] [] [hd28]); let hd30 : Expr := .resolve "P"; let hd31 : Algorithm := (alg ["x"] [] [] [hd30]); let hd32 : Expr := (.algorithmExpr (Algorithm.builtin .tickBuiltin)); let hd33 : Expr := (.call (hd32) []); let hd34 : Algorithm := (Algorithm.withDeclarationId (some (.shared 0)) (alg [] [] [] [hd33])); let hd35 : Expr := .num 1; let hd36 : Expr := (.binary .add (hd35) (hd35)); let hd37 : Expr := (.binary .add (hd36) (hd36)); let hd38 : Expr := (.binary .add (hd37) (hd37)); let hd39 : Expr := (.binary .add (hd38) (hd38)); let hd40 : Expr := (.binary .add (hd39) (hd39)); let hd41 : Expr := (.binary .add (hd40) (hd40)); let hd42 : Expr := (.binary .add (hd41) (hd41)); let hd43 : Expr := (.binary .add (hd42) (hd42)); let hd44 : Expr := (.binary .add (hd43) (hd43)); let hd45 : Expr := (.binary .add (hd44) (hd44)); let hd46 : Expr := (.binary .add (hd45) (hd45)); let hd47 : Expr := (.binary .add (hd46) (hd46)); let hd48 : Algorithm := (Algorithm.withDeclarationId (some (.shared 1)) (alg [] [] [] [hd47])); let hd49 : ScopeCtx := (ScopeCtx.mk none [] [] [{ (privateProp "P" hd34) with identity := some (.shared 0) }, { (privateProp "Large" hd48) with identity := some (.shared 1) }] [] [] none (some (.host 1))); let hd50 : Algorithm := (Algorithm.withParent (some hd49) (alg [] [] [publicProp "RunB" hd29, publicProp "G" hd31] [])); let hd51 : Expr := (.algorithmExpr hd50); let hd52 : Expr := .resolve "RunA"; let hd53 : Expr := .resolve "RunB"; let hd54 : Algorithm := (alg [] [hd25, hd51] [] [hd52, hd53]); let hd55 : Expr := (.algorithmExpr hd54); hd55)
#guard obs hp_10g == "ok raw=S[1, 2] n=2"
#guard structural hp_10g == some "kl-struct-v1:3:n3:1e0n3:2e0s2:0,1,;"
#guard ((runCountedM hp_10g).runState EvalState.empty).2.tickCounter == 2
#guard cacheEntries hp_10g "Large" == some 0
#guard cacheEntries hp_10g "P" == some 2
#guard cacheEntries hp_10g "RunA" == some 1
#guard cacheEntries hp_10g "RunB" == some 1
#guard cacheTotal hp_10g == some 4
#guard heldPlanEvents hp_10g == some []

-- HP-10h: an evaluator-accepted spread spine beyond recursive depth uses iterative compact printing
def hp_10h : Expr :=
  (let hd0 : Expr := .resolve "P"; let hd1 : Algorithm := (alg [] [] [] [hd0]); let hd2 : Expr := .num 1; let hd3 : Expr := (.sequenceSpread (hd2)); let hd4 : Expr := (.sequenceSpread (hd3)); let hd5 : Expr := (.sequenceSpread (hd4)); let hd6 : Expr := (.sequenceSpread (hd5)); let hd7 : Expr := (.sequenceSpread (hd6)); let hd8 : Expr := (.sequenceSpread (hd7)); let hd9 : Expr := (.sequenceSpread (hd8)); let hd10 : Expr := (.sequenceSpread (hd9)); let hd11 : Expr := (.sequenceSpread (hd10)); let hd12 : Expr := (.sequenceSpread (hd11)); let hd13 : Expr := (.sequenceSpread (hd12)); let hd14 : Expr := (.sequenceSpread (hd13)); let hd15 : Expr := (.sequenceSpread (hd14)); let hd16 : Expr := (.sequenceSpread (hd15)); let hd17 : Expr := (.sequenceSpread (hd16)); let hd18 : Expr := (.sequenceSpread (hd17)); let hd19 : Expr := (.sequenceSpread (hd18)); let hd20 : Expr := (.sequenceSpread (hd19)); let hd21 : Expr := (.sequenceSpread (hd20)); let hd22 : Expr := (.sequenceSpread (hd21)); let hd23 : Expr := (.sequenceSpread (hd22)); let hd24 : Expr := (.sequenceSpread (hd23)); let hd25 : Expr := (.sequenceSpread (hd24)); let hd26 : Expr := (.sequenceSpread (hd25)); let hd27 : Expr := (.sequenceSpread (hd26)); let hd28 : Expr := (.sequenceSpread (hd27)); let hd29 : Expr := (.sequenceSpread (hd28)); let hd30 : Expr := (.sequenceSpread (hd29)); let hd31 : Expr := (.sequenceSpread (hd30)); let hd32 : Expr := (.sequenceSpread (hd31)); let hd33 : Expr := (.sequenceSpread (hd32)); let hd34 : Expr := (.sequenceSpread (hd33)); let hd35 : Expr := (.sequenceSpread (hd34)); let hd36 : Expr := (.sequenceSpread (hd35)); let hd37 : Expr := (.sequenceSpread (hd36)); let hd38 : Expr := (.sequenceSpread (hd37)); let hd39 : Expr := (.sequenceSpread (hd38)); let hd40 : Expr := (.sequenceSpread (hd39)); let hd41 : Expr := (.sequenceSpread (hd40)); let hd42 : Expr := (.sequenceSpread (hd41)); let hd43 : Expr := (.sequenceSpread (hd42)); let hd44 : Expr := (.sequenceSpread (hd43)); let hd45 : Expr := (.sequenceSpread (hd44)); let hd46 : Expr := (.sequenceSpread (hd45)); let hd47 : Expr := (.sequenceSpread (hd46)); let hd48 : Expr := (.sequenceSpread (hd47)); let hd49 : Expr := (.sequenceSpread (hd48)); let hd50 : Expr := (.sequenceSpread (hd49)); let hd51 : Expr := (.sequenceSpread (hd50)); let hd52 : Expr := (.sequenceSpread (hd51)); let hd53 : Expr := (.sequenceSpread (hd52)); let hd54 : Expr := (.sequenceSpread (hd53)); let hd55 : Expr := (.sequenceSpread (hd54)); let hd56 : Expr := (.sequenceSpread (hd55)); let hd57 : Expr := (.sequenceSpread (hd56)); let hd58 : Expr := (.sequenceSpread (hd57)); let hd59 : Expr := (.sequenceSpread (hd58)); let hd60 : Expr := (.sequenceSpread (hd59)); let hd61 : Expr := (.sequenceSpread (hd60)); let hd62 : Expr := (.sequenceSpread (hd61)); let hd63 : Expr := (.sequenceSpread (hd62)); let hd64 : Expr := (.sequenceSpread (hd63)); let hd65 : Expr := (.sequenceSpread (hd64)); let hd66 : Expr := (.sequenceSpread (hd65)); let hd67 : Expr := (.sequenceSpread (hd66)); let hd68 : Expr := (.sequenceSpread (hd67)); let hd69 : Expr := (.sequenceSpread (hd68)); let hd70 : Expr := (.sequenceSpread (hd69)); let hd71 : Expr := (.sequenceSpread (hd70)); let hd72 : Expr := (.sequenceSpread (hd71)); let hd73 : Expr := (.sequenceSpread (hd72)); let hd74 : Expr := (.sequenceSpread (hd73)); let hd75 : Expr := (.sequenceSpread (hd74)); let hd76 : Expr := (.sequenceSpread (hd75)); let hd77 : Expr := (.sequenceSpread (hd76)); let hd78 : Expr := (.sequenceSpread (hd77)); let hd79 : Expr := (.sequenceSpread (hd78)); let hd80 : Expr := (.sequenceSpread (hd79)); let hd81 : Expr := (.sequenceSpread (hd80)); let hd82 : Expr := (.sequenceSpread (hd81)); let hd83 : Expr := (.sequenceSpread (hd82)); let hd84 : Expr := (.sequenceSpread (hd83)); let hd85 : Expr := (.sequenceSpread (hd84)); let hd86 : Expr := (.sequenceSpread (hd85)); let hd87 : Expr := (.sequenceSpread (hd86)); let hd88 : Expr := (.sequenceSpread (hd87)); let hd89 : Expr := (.sequenceSpread (hd88)); let hd90 : Expr := (.sequenceSpread (hd89)); let hd91 : Expr := (.sequenceSpread (hd90)); let hd92 : Expr := (.sequenceSpread (hd91)); let hd93 : Expr := (.sequenceSpread (hd92)); let hd94 : Expr := (.sequenceSpread (hd93)); let hd95 : Expr := (.sequenceSpread (hd94)); let hd96 : Expr := (.sequenceSpread (hd95)); let hd97 : Expr := (.sequenceSpread (hd96)); let hd98 : Expr := (.sequenceSpread (hd97)); let hd99 : Expr := (.sequenceSpread (hd98)); let hd100 : Expr := (.sequenceSpread (hd99)); let hd101 : Expr := (.sequenceSpread (hd100)); let hd102 : Expr := (.sequenceSpread (hd101)); let hd103 : Expr := (.sequenceSpread (hd102)); let hd104 : Expr := (.sequenceSpread (hd103)); let hd105 : Expr := (.sequenceSpread (hd104)); let hd106 : Expr := (.sequenceSpread (hd105)); let hd107 : Expr := (.sequenceSpread (hd106)); let hd108 : Expr := (.sequenceSpread (hd107)); let hd109 : Expr := (.sequenceSpread (hd108)); let hd110 : Expr := (.sequenceSpread (hd109)); let hd111 : Expr := (.sequenceSpread (hd110)); let hd112 : Expr := (.sequenceSpread (hd111)); let hd113 : Expr := (.sequenceSpread (hd112)); let hd114 : Expr := (.sequenceSpread (hd113)); let hd115 : Expr := (.sequenceSpread (hd114)); let hd116 : Expr := (.sequenceSpread (hd115)); let hd117 : Expr := (.sequenceSpread (hd116)); let hd118 : Expr := (.sequenceSpread (hd117)); let hd119 : Expr := (.sequenceSpread (hd118)); let hd120 : Expr := (.sequenceSpread (hd119)); let hd121 : Expr := (.sequenceSpread (hd120)); let hd122 : Expr := (.sequenceSpread (hd121)); let hd123 : Expr := (.sequenceSpread (hd122)); let hd124 : Expr := (.sequenceSpread (hd123)); let hd125 : Expr := (.sequenceSpread (hd124)); let hd126 : Expr := (.sequenceSpread (hd125)); let hd127 : Expr := (.sequenceSpread (hd126)); let hd128 : Expr := (.sequenceSpread (hd127)); let hd129 : Expr := (.sequenceSpread (hd128)); let hd130 : Expr := (.sequenceSpread (hd129)); let hd131 : Expr := (.sequenceSpread (hd130)); let hd132 : Expr := (.sequenceSpread (hd131)); let hd133 : Expr := (.sequenceSpread (hd132)); let hd134 : Expr := (.sequenceSpread (hd133)); let hd135 : Expr := (.sequenceSpread (hd134)); let hd136 : Expr := (.sequenceSpread (hd135)); let hd137 : Expr := (.sequenceSpread (hd136)); let hd138 : Expr := (.sequenceSpread (hd137)); let hd139 : Expr := (.sequenceSpread (hd138)); let hd140 : Expr := (.sequenceSpread (hd139)); let hd141 : Expr := (.sequenceSpread (hd140)); let hd142 : Expr := (.sequenceSpread (hd141)); let hd143 : Expr := (.sequenceSpread (hd142)); let hd144 : Expr := (.sequenceSpread (hd143)); let hd145 : Expr := (.sequenceSpread (hd144)); let hd146 : Expr := (.sequenceSpread (hd145)); let hd147 : Expr := (.sequenceSpread (hd146)); let hd148 : Expr := (.sequenceSpread (hd147)); let hd149 : Expr := (.sequenceSpread (hd148)); let hd150 : Expr := (.sequenceSpread (hd149)); let hd151 : Expr := (.sequenceSpread (hd150)); let hd152 : Expr := (.sequenceSpread (hd151)); let hd153 : Expr := (.sequenceSpread (hd152)); let hd154 : Expr := (.sequenceSpread (hd153)); let hd155 : Expr := (.sequenceSpread (hd154)); let hd156 : Expr := (.sequenceSpread (hd155)); let hd157 : Expr := (.sequenceSpread (hd156)); let hd158 : Expr := (.sequenceSpread (hd157)); let hd159 : Expr := (.sequenceSpread (hd158)); let hd160 : Expr := (.sequenceSpread (hd159)); let hd161 : Expr := (.sequenceSpread (hd160)); let hd162 : Expr := (.sequenceSpread (hd161)); let hd163 : Expr := (.sequenceSpread (hd162)); let hd164 : Expr := (.sequenceSpread (hd163)); let hd165 : Expr := (.sequenceSpread (hd164)); let hd166 : Expr := (.sequenceSpread (hd165)); let hd167 : Expr := (.sequenceSpread (hd166)); let hd168 : Expr := (.sequenceSpread (hd167)); let hd169 : Expr := (.sequenceSpread (hd168)); let hd170 : Expr := (.sequenceSpread (hd169)); let hd171 : Expr := (.sequenceSpread (hd170)); let hd172 : Expr := (.sequenceSpread (hd171)); let hd173 : Expr := (.sequenceSpread (hd172)); let hd174 : Expr := (.sequenceSpread (hd173)); let hd175 : Expr := (.sequenceSpread (hd174)); let hd176 : Expr := (.sequenceSpread (hd175)); let hd177 : Expr := (.sequenceSpread (hd176)); let hd178 : Expr := (.sequenceSpread (hd177)); let hd179 : Expr := (.sequenceSpread (hd178)); let hd180 : Expr := (.sequenceSpread (hd179)); let hd181 : Expr := (.sequenceSpread (hd180)); let hd182 : Expr := (.sequenceSpread (hd181)); let hd183 : Expr := (.sequenceSpread (hd182)); let hd184 : Expr := (.sequenceSpread (hd183)); let hd185 : Expr := (.sequenceSpread (hd184)); let hd186 : Expr := (.sequenceSpread (hd185)); let hd187 : Expr := (.sequenceSpread (hd186)); let hd188 : Expr := (.sequenceSpread (hd187)); let hd189 : Expr := (.sequenceSpread (hd188)); let hd190 : Expr := (.sequenceSpread (hd189)); let hd191 : Expr := (.sequenceSpread (hd190)); let hd192 : Expr := (.sequenceSpread (hd191)); let hd193 : Expr := (.sequenceSpread (hd192)); let hd194 : Expr := (.sequenceSpread (hd193)); let hd195 : Expr := (.sequenceSpread (hd194)); let hd196 : Expr := (.sequenceSpread (hd195)); let hd197 : Expr := (.sequenceSpread (hd196)); let hd198 : Expr := (.sequenceSpread (hd197)); let hd199 : Expr := (.sequenceSpread (hd198)); let hd200 : Expr := (.sequenceSpread (hd199)); let hd201 : Expr := (.sequenceSpread (hd200)); let hd202 : Expr := (.sequenceSpread (hd201)); let hd203 : Expr := (.sequenceSpread (hd202)); let hd204 : Expr := (.sequenceSpread (hd203)); let hd205 : Expr := (.sequenceSpread (hd204)); let hd206 : Expr := (.sequenceSpread (hd205)); let hd207 : Expr := (.sequenceSpread (hd206)); let hd208 : Expr := (.sequenceSpread (hd207)); let hd209 : Expr := (.sequenceSpread (hd208)); let hd210 : Expr := (.sequenceSpread (hd209)); let hd211 : Expr := (.sequenceSpread (hd210)); let hd212 : Expr := (.sequenceSpread (hd211)); let hd213 : Expr := (.sequenceSpread (hd212)); let hd214 : Expr := (.sequenceSpread (hd213)); let hd215 : Expr := (.sequenceSpread (hd214)); let hd216 : Expr := (.sequenceSpread (hd215)); let hd217 : Expr := (.sequenceSpread (hd216)); let hd218 : Expr := (.sequenceSpread (hd217)); let hd219 : Expr := (.sequenceSpread (hd218)); let hd220 : Expr := (.sequenceSpread (hd219)); let hd221 : Expr := (.sequenceSpread (hd220)); let hd222 : Expr := (.sequenceSpread (hd221)); let hd223 : Expr := (.sequenceSpread (hd222)); let hd224 : Expr := (.sequenceSpread (hd223)); let hd225 : Expr := (.sequenceSpread (hd224)); let hd226 : Expr := (.sequenceSpread (hd225)); let hd227 : Expr := (.sequenceSpread (hd226)); let hd228 : Expr := (.sequenceSpread (hd227)); let hd229 : Expr := (.sequenceSpread (hd228)); let hd230 : Expr := (.sequenceSpread (hd229)); let hd231 : Expr := (.sequenceSpread (hd230)); let hd232 : Expr := (.sequenceSpread (hd231)); let hd233 : Expr := (.sequenceSpread (hd232)); let hd234 : Expr := (.sequenceSpread (hd233)); let hd235 : Expr := (.sequenceSpread (hd234)); let hd236 : Expr := (.sequenceSpread (hd235)); let hd237 : Expr := (.sequenceSpread (hd236)); let hd238 : Expr := (.sequenceSpread (hd237)); let hd239 : Expr := (.sequenceSpread (hd238)); let hd240 : Expr := (.sequenceSpread (hd239)); let hd241 : Expr := (.sequenceSpread (hd240)); let hd242 : Expr := (.sequenceSpread (hd241)); let hd243 : Expr := (.sequenceSpread (hd242)); let hd244 : Expr := (.sequenceSpread (hd243)); let hd245 : Expr := (.sequenceSpread (hd244)); let hd246 : Expr := (.sequenceSpread (hd245)); let hd247 : Expr := (.sequenceSpread (hd246)); let hd248 : Expr := (.sequenceSpread (hd247)); let hd249 : Expr := (.sequenceSpread (hd248)); let hd250 : Expr := (.sequenceSpread (hd249)); let hd251 : Expr := (.sequenceSpread (hd250)); let hd252 : Expr := (.sequenceSpread (hd251)); let hd253 : Expr := (.sequenceSpread (hd252)); let hd254 : Expr := (.sequenceSpread (hd253)); let hd255 : Expr := (.sequenceSpread (hd254)); let hd256 : Expr := (.sequenceSpread (hd255)); let hd257 : Expr := (.sequenceSpread (hd256)); let hd258 : Expr := (.sequenceSpread (hd257)); let hd259 : Expr := (.sequenceSpread (hd258)); let hd260 : Expr := (.sequenceSpread (hd259)); let hd261 : Expr := (.sequenceSpread (hd260)); let hd262 : Expr := (.sequenceSpread (hd261)); let hd263 : Expr := (.sequenceSpread (hd262)); let hd264 : Expr := (.sequenceSpread (hd263)); let hd265 : Expr := (.sequenceSpread (hd264)); let hd266 : Expr := (.sequenceSpread (hd265)); let hd267 : Expr := (.sequenceSpread (hd266)); let hd268 : Expr := (.sequenceSpread (hd267)); let hd269 : Expr := (.sequenceSpread (hd268)); let hd270 : Expr := (.sequenceSpread (hd269)); let hd271 : Expr := (.sequenceSpread (hd270)); let hd272 : Expr := (.sequenceSpread (hd271)); let hd273 : Expr := (.sequenceSpread (hd272)); let hd274 : Expr := (.sequenceSpread (hd273)); let hd275 : Expr := (.sequenceSpread (hd274)); let hd276 : Expr := (.sequenceSpread (hd275)); let hd277 : Expr := (.sequenceSpread (hd276)); let hd278 : Expr := (.sequenceSpread (hd277)); let hd279 : Expr := (.sequenceSpread (hd278)); let hd280 : Expr := (.sequenceSpread (hd279)); let hd281 : Expr := (.sequenceSpread (hd280)); let hd282 : Expr := (.sequenceSpread (hd281)); let hd283 : Expr := (.sequenceSpread (hd282)); let hd284 : Expr := (.sequenceSpread (hd283)); let hd285 : Expr := (.sequenceSpread (hd284)); let hd286 : Expr := (.sequenceSpread (hd285)); let hd287 : Expr := (.sequenceSpread (hd286)); let hd288 : Expr := (.sequenceSpread (hd287)); let hd289 : Expr := (.sequenceSpread (hd288)); let hd290 : Expr := (.sequenceSpread (hd289)); let hd291 : Expr := (.sequenceSpread (hd290)); let hd292 : Expr := (.sequenceSpread (hd291)); let hd293 : Expr := (.sequenceSpread (hd292)); let hd294 : Expr := (.sequenceSpread (hd293)); let hd295 : Expr := (.sequenceSpread (hd294)); let hd296 : Expr := (.sequenceSpread (hd295)); let hd297 : Expr := (.sequenceSpread (hd296)); let hd298 : Expr := (.sequenceSpread (hd297)); let hd299 : Expr := (.sequenceSpread (hd298)); let hd300 : Expr := (.sequenceSpread (hd299)); let hd301 : Expr := (.sequenceSpread (hd300)); let hd302 : Expr := (.sequenceSpread (hd301)); let hd303 : Expr := (.sequenceSpread (hd302)); let hd304 : Algorithm := (alg [] [] [] [hd303]); let hd305 : ScopeCtx := (ScopeCtx.mk none [] [] [privateProp "P" hd304] [] [] none (some (.host 0))); let hd306 : Algorithm := (Algorithm.withParent (some hd305) (alg [] [] [publicProp "Run" hd1] [])); let hd307 : Expr := (.algorithmExpr hd306); let hd308 : Expr := .resolve "Run"; let hd309 : Algorithm := (alg [] [hd307] [] [hd308]); let hd310 : Expr := (.algorithmExpr hd309); hd310)
#guard obs hp_10h == "ok raw=1 n=1"
#guard structural hp_10h == some "kl-struct-v1:1:n3:1e0"
#guard cacheEntries hp_10h "P" == some 1
#guard cacheEntries hp_10h "Run" == some 1
#guard cacheTotal hp_10h == some 2
#guard heldPlanEvents hp_10h == some []

-- HP-10i: an evaluator-accepted join spine preserves the non-spread empty-leaf rule
def hp_10i : Expr :=
  (let hd0 : Expr := .resolve "P"; let hd1 : Algorithm := (alg [] [] [] [hd0]); let hd2 : Expr := .num 1; let hd3 : Expr := (.emptySequence 0); let hd4 : Expr := (.sequenceConstruct (hd2) (hd3)); let hd5 : Expr := (.emptySequence 0); let hd6 : Expr := (.sequenceConstruct (hd4) (hd5)); let hd7 : Expr := (.emptySequence 0); let hd8 : Expr := (.sequenceConstruct (hd6) (hd7)); let hd9 : Expr := (.emptySequence 0); let hd10 : Expr := (.sequenceConstruct (hd8) (hd9)); let hd11 : Expr := (.emptySequence 0); let hd12 : Expr := (.sequenceConstruct (hd10) (hd11)); let hd13 : Expr := (.emptySequence 0); let hd14 : Expr := (.sequenceConstruct (hd12) (hd13)); let hd15 : Expr := (.emptySequence 0); let hd16 : Expr := (.sequenceConstruct (hd14) (hd15)); let hd17 : Expr := (.emptySequence 0); let hd18 : Expr := (.sequenceConstruct (hd16) (hd17)); let hd19 : Expr := (.emptySequence 0); let hd20 : Expr := (.sequenceConstruct (hd18) (hd19)); let hd21 : Expr := (.emptySequence 0); let hd22 : Expr := (.sequenceConstruct (hd20) (hd21)); let hd23 : Expr := (.emptySequence 0); let hd24 : Expr := (.sequenceConstruct (hd22) (hd23)); let hd25 : Expr := (.emptySequence 0); let hd26 : Expr := (.sequenceConstruct (hd24) (hd25)); let hd27 : Expr := (.emptySequence 0); let hd28 : Expr := (.sequenceConstruct (hd26) (hd27)); let hd29 : Expr := (.emptySequence 0); let hd30 : Expr := (.sequenceConstruct (hd28) (hd29)); let hd31 : Expr := (.emptySequence 0); let hd32 : Expr := (.sequenceConstruct (hd30) (hd31)); let hd33 : Expr := (.emptySequence 0); let hd34 : Expr := (.sequenceConstruct (hd32) (hd33)); let hd35 : Expr := (.emptySequence 0); let hd36 : Expr := (.sequenceConstruct (hd34) (hd35)); let hd37 : Expr := (.emptySequence 0); let hd38 : Expr := (.sequenceConstruct (hd36) (hd37)); let hd39 : Expr := (.emptySequence 0); let hd40 : Expr := (.sequenceConstruct (hd38) (hd39)); let hd41 : Expr := (.emptySequence 0); let hd42 : Expr := (.sequenceConstruct (hd40) (hd41)); let hd43 : Expr := (.emptySequence 0); let hd44 : Expr := (.sequenceConstruct (hd42) (hd43)); let hd45 : Expr := (.emptySequence 0); let hd46 : Expr := (.sequenceConstruct (hd44) (hd45)); let hd47 : Expr := (.emptySequence 0); let hd48 : Expr := (.sequenceConstruct (hd46) (hd47)); let hd49 : Expr := (.emptySequence 0); let hd50 : Expr := (.sequenceConstruct (hd48) (hd49)); let hd51 : Expr := (.emptySequence 0); let hd52 : Expr := (.sequenceConstruct (hd50) (hd51)); let hd53 : Expr := (.emptySequence 0); let hd54 : Expr := (.sequenceConstruct (hd52) (hd53)); let hd55 : Expr := (.emptySequence 0); let hd56 : Expr := (.sequenceConstruct (hd54) (hd55)); let hd57 : Expr := (.emptySequence 0); let hd58 : Expr := (.sequenceConstruct (hd56) (hd57)); let hd59 : Expr := (.emptySequence 0); let hd60 : Expr := (.sequenceConstruct (hd58) (hd59)); let hd61 : Expr := (.emptySequence 0); let hd62 : Expr := (.sequenceConstruct (hd60) (hd61)); let hd63 : Expr := (.emptySequence 0); let hd64 : Expr := (.sequenceConstruct (hd62) (hd63)); let hd65 : Expr := (.emptySequence 0); let hd66 : Expr := (.sequenceConstruct (hd64) (hd65)); let hd67 : Expr := (.emptySequence 0); let hd68 : Expr := (.sequenceConstruct (hd66) (hd67)); let hd69 : Expr := (.emptySequence 0); let hd70 : Expr := (.sequenceConstruct (hd68) (hd69)); let hd71 : Expr := (.emptySequence 0); let hd72 : Expr := (.sequenceConstruct (hd70) (hd71)); let hd73 : Expr := (.emptySequence 0); let hd74 : Expr := (.sequenceConstruct (hd72) (hd73)); let hd75 : Expr := (.emptySequence 0); let hd76 : Expr := (.sequenceConstruct (hd74) (hd75)); let hd77 : Expr := (.emptySequence 0); let hd78 : Expr := (.sequenceConstruct (hd76) (hd77)); let hd79 : Expr := (.emptySequence 0); let hd80 : Expr := (.sequenceConstruct (hd78) (hd79)); let hd81 : Expr := (.emptySequence 0); let hd82 : Expr := (.sequenceConstruct (hd80) (hd81)); let hd83 : Expr := (.emptySequence 0); let hd84 : Expr := (.sequenceConstruct (hd82) (hd83)); let hd85 : Expr := (.emptySequence 0); let hd86 : Expr := (.sequenceConstruct (hd84) (hd85)); let hd87 : Expr := (.emptySequence 0); let hd88 : Expr := (.sequenceConstruct (hd86) (hd87)); let hd89 : Expr := (.emptySequence 0); let hd90 : Expr := (.sequenceConstruct (hd88) (hd89)); let hd91 : Expr := (.emptySequence 0); let hd92 : Expr := (.sequenceConstruct (hd90) (hd91)); let hd93 : Expr := (.emptySequence 0); let hd94 : Expr := (.sequenceConstruct (hd92) (hd93)); let hd95 : Expr := (.emptySequence 0); let hd96 : Expr := (.sequenceConstruct (hd94) (hd95)); let hd97 : Expr := (.emptySequence 0); let hd98 : Expr := (.sequenceConstruct (hd96) (hd97)); let hd99 : Expr := (.emptySequence 0); let hd100 : Expr := (.sequenceConstruct (hd98) (hd99)); let hd101 : Expr := (.emptySequence 0); let hd102 : Expr := (.sequenceConstruct (hd100) (hd101)); let hd103 : Expr := (.emptySequence 0); let hd104 : Expr := (.sequenceConstruct (hd102) (hd103)); let hd105 : Expr := (.emptySequence 0); let hd106 : Expr := (.sequenceConstruct (hd104) (hd105)); let hd107 : Expr := (.emptySequence 0); let hd108 : Expr := (.sequenceConstruct (hd106) (hd107)); let hd109 : Expr := (.emptySequence 0); let hd110 : Expr := (.sequenceConstruct (hd108) (hd109)); let hd111 : Expr := (.emptySequence 0); let hd112 : Expr := (.sequenceConstruct (hd110) (hd111)); let hd113 : Expr := (.emptySequence 0); let hd114 : Expr := (.sequenceConstruct (hd112) (hd113)); let hd115 : Expr := (.emptySequence 0); let hd116 : Expr := (.sequenceConstruct (hd114) (hd115)); let hd117 : Expr := (.emptySequence 0); let hd118 : Expr := (.sequenceConstruct (hd116) (hd117)); let hd119 : Expr := (.emptySequence 0); let hd120 : Expr := (.sequenceConstruct (hd118) (hd119)); let hd121 : Expr := (.emptySequence 0); let hd122 : Expr := (.sequenceConstruct (hd120) (hd121)); let hd123 : Expr := (.emptySequence 0); let hd124 : Expr := (.sequenceConstruct (hd122) (hd123)); let hd125 : Expr := (.emptySequence 0); let hd126 : Expr := (.sequenceConstruct (hd124) (hd125)); let hd127 : Expr := (.emptySequence 0); let hd128 : Expr := (.sequenceConstruct (hd126) (hd127)); let hd129 : Expr := (.emptySequence 0); let hd130 : Expr := (.sequenceConstruct (hd128) (hd129)); let hd131 : Expr := (.emptySequence 0); let hd132 : Expr := (.sequenceConstruct (hd130) (hd131)); let hd133 : Expr := (.emptySequence 0); let hd134 : Expr := (.sequenceConstruct (hd132) (hd133)); let hd135 : Expr := (.emptySequence 0); let hd136 : Expr := (.sequenceConstruct (hd134) (hd135)); let hd137 : Expr := (.emptySequence 0); let hd138 : Expr := (.sequenceConstruct (hd136) (hd137)); let hd139 : Expr := (.emptySequence 0); let hd140 : Expr := (.sequenceConstruct (hd138) (hd139)); let hd141 : Expr := (.emptySequence 0); let hd142 : Expr := (.sequenceConstruct (hd140) (hd141)); let hd143 : Expr := (.emptySequence 0); let hd144 : Expr := (.sequenceConstruct (hd142) (hd143)); let hd145 : Expr := (.emptySequence 0); let hd146 : Expr := (.sequenceConstruct (hd144) (hd145)); let hd147 : Expr := (.emptySequence 0); let hd148 : Expr := (.sequenceConstruct (hd146) (hd147)); let hd149 : Expr := (.emptySequence 0); let hd150 : Expr := (.sequenceConstruct (hd148) (hd149)); let hd151 : Expr := (.emptySequence 0); let hd152 : Expr := (.sequenceConstruct (hd150) (hd151)); let hd153 : Expr := (.emptySequence 0); let hd154 : Expr := (.sequenceConstruct (hd152) (hd153)); let hd155 : Expr := (.emptySequence 0); let hd156 : Expr := (.sequenceConstruct (hd154) (hd155)); let hd157 : Expr := (.emptySequence 0); let hd158 : Expr := (.sequenceConstruct (hd156) (hd157)); let hd159 : Expr := (.emptySequence 0); let hd160 : Expr := (.sequenceConstruct (hd158) (hd159)); let hd161 : Expr := (.emptySequence 0); let hd162 : Expr := (.sequenceConstruct (hd160) (hd161)); let hd163 : Expr := (.emptySequence 0); let hd164 : Expr := (.sequenceConstruct (hd162) (hd163)); let hd165 : Expr := (.emptySequence 0); let hd166 : Expr := (.sequenceConstruct (hd164) (hd165)); let hd167 : Expr := (.emptySequence 0); let hd168 : Expr := (.sequenceConstruct (hd166) (hd167)); let hd169 : Expr := (.emptySequence 0); let hd170 : Expr := (.sequenceConstruct (hd168) (hd169)); let hd171 : Expr := (.emptySequence 0); let hd172 : Expr := (.sequenceConstruct (hd170) (hd171)); let hd173 : Expr := (.emptySequence 0); let hd174 : Expr := (.sequenceConstruct (hd172) (hd173)); let hd175 : Expr := (.emptySequence 0); let hd176 : Expr := (.sequenceConstruct (hd174) (hd175)); let hd177 : Expr := (.emptySequence 0); let hd178 : Expr := (.sequenceConstruct (hd176) (hd177)); let hd179 : Expr := (.emptySequence 0); let hd180 : Expr := (.sequenceConstruct (hd178) (hd179)); let hd181 : Expr := (.emptySequence 0); let hd182 : Expr := (.sequenceConstruct (hd180) (hd181)); let hd183 : Expr := (.emptySequence 0); let hd184 : Expr := (.sequenceConstruct (hd182) (hd183)); let hd185 : Expr := (.emptySequence 0); let hd186 : Expr := (.sequenceConstruct (hd184) (hd185)); let hd187 : Expr := (.emptySequence 0); let hd188 : Expr := (.sequenceConstruct (hd186) (hd187)); let hd189 : Expr := (.emptySequence 0); let hd190 : Expr := (.sequenceConstruct (hd188) (hd189)); let hd191 : Expr := (.emptySequence 0); let hd192 : Expr := (.sequenceConstruct (hd190) (hd191)); let hd193 : Expr := (.emptySequence 0); let hd194 : Expr := (.sequenceConstruct (hd192) (hd193)); let hd195 : Expr := (.emptySequence 0); let hd196 : Expr := (.sequenceConstruct (hd194) (hd195)); let hd197 : Expr := (.emptySequence 0); let hd198 : Expr := (.sequenceConstruct (hd196) (hd197)); let hd199 : Expr := (.emptySequence 0); let hd200 : Expr := (.sequenceConstruct (hd198) (hd199)); let hd201 : Expr := (.emptySequence 0); let hd202 : Expr := (.sequenceConstruct (hd200) (hd201)); let hd203 : Expr := (.emptySequence 0); let hd204 : Expr := (.sequenceConstruct (hd202) (hd203)); let hd205 : Expr := (.emptySequence 0); let hd206 : Expr := (.sequenceConstruct (hd204) (hd205)); let hd207 : Expr := (.emptySequence 0); let hd208 : Expr := (.sequenceConstruct (hd206) (hd207)); let hd209 : Expr := (.emptySequence 0); let hd210 : Expr := (.sequenceConstruct (hd208) (hd209)); let hd211 : Expr := (.emptySequence 0); let hd212 : Expr := (.sequenceConstruct (hd210) (hd211)); let hd213 : Expr := (.emptySequence 0); let hd214 : Expr := (.sequenceConstruct (hd212) (hd213)); let hd215 : Expr := (.emptySequence 0); let hd216 : Expr := (.sequenceConstruct (hd214) (hd215)); let hd217 : Expr := (.emptySequence 0); let hd218 : Expr := (.sequenceConstruct (hd216) (hd217)); let hd219 : Expr := (.emptySequence 0); let hd220 : Expr := (.sequenceConstruct (hd218) (hd219)); let hd221 : Expr := (.emptySequence 0); let hd222 : Expr := (.sequenceConstruct (hd220) (hd221)); let hd223 : Expr := (.emptySequence 0); let hd224 : Expr := (.sequenceConstruct (hd222) (hd223)); let hd225 : Expr := (.emptySequence 0); let hd226 : Expr := (.sequenceConstruct (hd224) (hd225)); let hd227 : Expr := (.emptySequence 0); let hd228 : Expr := (.sequenceConstruct (hd226) (hd227)); let hd229 : Expr := (.emptySequence 0); let hd230 : Expr := (.sequenceConstruct (hd228) (hd229)); let hd231 : Expr := (.emptySequence 0); let hd232 : Expr := (.sequenceConstruct (hd230) (hd231)); let hd233 : Expr := (.emptySequence 0); let hd234 : Expr := (.sequenceConstruct (hd232) (hd233)); let hd235 : Expr := (.emptySequence 0); let hd236 : Expr := (.sequenceConstruct (hd234) (hd235)); let hd237 : Expr := (.emptySequence 0); let hd238 : Expr := (.sequenceConstruct (hd236) (hd237)); let hd239 : Expr := (.emptySequence 0); let hd240 : Expr := (.sequenceConstruct (hd238) (hd239)); let hd241 : Expr := (.emptySequence 0); let hd242 : Expr := (.sequenceConstruct (hd240) (hd241)); let hd243 : Expr := (.emptySequence 0); let hd244 : Expr := (.sequenceConstruct (hd242) (hd243)); let hd245 : Expr := (.emptySequence 0); let hd246 : Expr := (.sequenceConstruct (hd244) (hd245)); let hd247 : Expr := (.emptySequence 0); let hd248 : Expr := (.sequenceConstruct (hd246) (hd247)); let hd249 : Expr := (.emptySequence 0); let hd250 : Expr := (.sequenceConstruct (hd248) (hd249)); let hd251 : Expr := (.emptySequence 0); let hd252 : Expr := (.sequenceConstruct (hd250) (hd251)); let hd253 : Expr := (.emptySequence 0); let hd254 : Expr := (.sequenceConstruct (hd252) (hd253)); let hd255 : Expr := (.emptySequence 0); let hd256 : Expr := (.sequenceConstruct (hd254) (hd255)); let hd257 : Expr := (.emptySequence 0); let hd258 : Expr := (.sequenceConstruct (hd256) (hd257)); let hd259 : Expr := (.emptySequence 0); let hd260 : Expr := (.sequenceConstruct (hd258) (hd259)); let hd261 : Expr := (.emptySequence 0); let hd262 : Expr := (.sequenceConstruct (hd260) (hd261)); let hd263 : Expr := (.emptySequence 0); let hd264 : Expr := (.sequenceConstruct (hd262) (hd263)); let hd265 : Expr := (.emptySequence 0); let hd266 : Expr := (.sequenceConstruct (hd264) (hd265)); let hd267 : Expr := (.emptySequence 0); let hd268 : Expr := (.sequenceConstruct (hd266) (hd267)); let hd269 : Expr := (.emptySequence 0); let hd270 : Expr := (.sequenceConstruct (hd268) (hd269)); let hd271 : Expr := (.emptySequence 0); let hd272 : Expr := (.sequenceConstruct (hd270) (hd271)); let hd273 : Expr := (.emptySequence 0); let hd274 : Expr := (.sequenceConstruct (hd272) (hd273)); let hd275 : Expr := (.emptySequence 0); let hd276 : Expr := (.sequenceConstruct (hd274) (hd275)); let hd277 : Expr := (.emptySequence 0); let hd278 : Expr := (.sequenceConstruct (hd276) (hd277)); let hd279 : Expr := (.emptySequence 0); let hd280 : Expr := (.sequenceConstruct (hd278) (hd279)); let hd281 : Expr := (.emptySequence 0); let hd282 : Expr := (.sequenceConstruct (hd280) (hd281)); let hd283 : Expr := (.emptySequence 0); let hd284 : Expr := (.sequenceConstruct (hd282) (hd283)); let hd285 : Expr := (.emptySequence 0); let hd286 : Expr := (.sequenceConstruct (hd284) (hd285)); let hd287 : Expr := (.emptySequence 0); let hd288 : Expr := (.sequenceConstruct (hd286) (hd287)); let hd289 : Expr := (.emptySequence 0); let hd290 : Expr := (.sequenceConstruct (hd288) (hd289)); let hd291 : Expr := (.emptySequence 0); let hd292 : Expr := (.sequenceConstruct (hd290) (hd291)); let hd293 : Expr := (.emptySequence 0); let hd294 : Expr := (.sequenceConstruct (hd292) (hd293)); let hd295 : Expr := (.emptySequence 0); let hd296 : Expr := (.sequenceConstruct (hd294) (hd295)); let hd297 : Expr := (.emptySequence 0); let hd298 : Expr := (.sequenceConstruct (hd296) (hd297)); let hd299 : Expr := (.emptySequence 0); let hd300 : Expr := (.sequenceConstruct (hd298) (hd299)); let hd301 : Expr := (.emptySequence 0); let hd302 : Expr := (.sequenceConstruct (hd300) (hd301)); let hd303 : Expr := (.emptySequence 0); let hd304 : Expr := (.sequenceConstruct (hd302) (hd303)); let hd305 : Expr := (.emptySequence 0); let hd306 : Expr := (.sequenceConstruct (hd304) (hd305)); let hd307 : Expr := (.emptySequence 0); let hd308 : Expr := (.sequenceConstruct (hd306) (hd307)); let hd309 : Expr := (.emptySequence 0); let hd310 : Expr := (.sequenceConstruct (hd308) (hd309)); let hd311 : Expr := (.emptySequence 0); let hd312 : Expr := (.sequenceConstruct (hd310) (hd311)); let hd313 : Expr := (.emptySequence 0); let hd314 : Expr := (.sequenceConstruct (hd312) (hd313)); let hd315 : Expr := (.emptySequence 0); let hd316 : Expr := (.sequenceConstruct (hd314) (hd315)); let hd317 : Expr := (.emptySequence 0); let hd318 : Expr := (.sequenceConstruct (hd316) (hd317)); let hd319 : Expr := (.emptySequence 0); let hd320 : Expr := (.sequenceConstruct (hd318) (hd319)); let hd321 : Expr := (.emptySequence 0); let hd322 : Expr := (.sequenceConstruct (hd320) (hd321)); let hd323 : Expr := (.emptySequence 0); let hd324 : Expr := (.sequenceConstruct (hd322) (hd323)); let hd325 : Expr := (.emptySequence 0); let hd326 : Expr := (.sequenceConstruct (hd324) (hd325)); let hd327 : Expr := (.emptySequence 0); let hd328 : Expr := (.sequenceConstruct (hd326) (hd327)); let hd329 : Expr := (.emptySequence 0); let hd330 : Expr := (.sequenceConstruct (hd328) (hd329)); let hd331 : Expr := (.emptySequence 0); let hd332 : Expr := (.sequenceConstruct (hd330) (hd331)); let hd333 : Expr := (.emptySequence 0); let hd334 : Expr := (.sequenceConstruct (hd332) (hd333)); let hd335 : Expr := (.emptySequence 0); let hd336 : Expr := (.sequenceConstruct (hd334) (hd335)); let hd337 : Expr := (.emptySequence 0); let hd338 : Expr := (.sequenceConstruct (hd336) (hd337)); let hd339 : Expr := (.emptySequence 0); let hd340 : Expr := (.sequenceConstruct (hd338) (hd339)); let hd341 : Expr := (.emptySequence 0); let hd342 : Expr := (.sequenceConstruct (hd340) (hd341)); let hd343 : Expr := (.emptySequence 0); let hd344 : Expr := (.sequenceConstruct (hd342) (hd343)); let hd345 : Expr := (.emptySequence 0); let hd346 : Expr := (.sequenceConstruct (hd344) (hd345)); let hd347 : Expr := (.emptySequence 0); let hd348 : Expr := (.sequenceConstruct (hd346) (hd347)); let hd349 : Expr := (.emptySequence 0); let hd350 : Expr := (.sequenceConstruct (hd348) (hd349)); let hd351 : Expr := (.emptySequence 0); let hd352 : Expr := (.sequenceConstruct (hd350) (hd351)); let hd353 : Expr := (.emptySequence 0); let hd354 : Expr := (.sequenceConstruct (hd352) (hd353)); let hd355 : Expr := (.emptySequence 0); let hd356 : Expr := (.sequenceConstruct (hd354) (hd355)); let hd357 : Expr := (.emptySequence 0); let hd358 : Expr := (.sequenceConstruct (hd356) (hd357)); let hd359 : Expr := (.emptySequence 0); let hd360 : Expr := (.sequenceConstruct (hd358) (hd359)); let hd361 : Expr := (.emptySequence 0); let hd362 : Expr := (.sequenceConstruct (hd360) (hd361)); let hd363 : Expr := (.emptySequence 0); let hd364 : Expr := (.sequenceConstruct (hd362) (hd363)); let hd365 : Expr := (.emptySequence 0); let hd366 : Expr := (.sequenceConstruct (hd364) (hd365)); let hd367 : Expr := (.emptySequence 0); let hd368 : Expr := (.sequenceConstruct (hd366) (hd367)); let hd369 : Expr := (.emptySequence 0); let hd370 : Expr := (.sequenceConstruct (hd368) (hd369)); let hd371 : Expr := (.emptySequence 0); let hd372 : Expr := (.sequenceConstruct (hd370) (hd371)); let hd373 : Expr := (.emptySequence 0); let hd374 : Expr := (.sequenceConstruct (hd372) (hd373)); let hd375 : Expr := (.emptySequence 0); let hd376 : Expr := (.sequenceConstruct (hd374) (hd375)); let hd377 : Expr := (.emptySequence 0); let hd378 : Expr := (.sequenceConstruct (hd376) (hd377)); let hd379 : Expr := (.emptySequence 0); let hd380 : Expr := (.sequenceConstruct (hd378) (hd379)); let hd381 : Expr := (.emptySequence 0); let hd382 : Expr := (.sequenceConstruct (hd380) (hd381)); let hd383 : Expr := (.emptySequence 0); let hd384 : Expr := (.sequenceConstruct (hd382) (hd383)); let hd385 : Expr := (.emptySequence 0); let hd386 : Expr := (.sequenceConstruct (hd384) (hd385)); let hd387 : Expr := (.emptySequence 0); let hd388 : Expr := (.sequenceConstruct (hd386) (hd387)); let hd389 : Expr := (.emptySequence 0); let hd390 : Expr := (.sequenceConstruct (hd388) (hd389)); let hd391 : Expr := (.emptySequence 0); let hd392 : Expr := (.sequenceConstruct (hd390) (hd391)); let hd393 : Expr := (.emptySequence 0); let hd394 : Expr := (.sequenceConstruct (hd392) (hd393)); let hd395 : Expr := (.emptySequence 0); let hd396 : Expr := (.sequenceConstruct (hd394) (hd395)); let hd397 : Expr := (.emptySequence 0); let hd398 : Expr := (.sequenceConstruct (hd396) (hd397)); let hd399 : Expr := (.emptySequence 0); let hd400 : Expr := (.sequenceConstruct (hd398) (hd399)); let hd401 : Expr := (.emptySequence 0); let hd402 : Expr := (.sequenceConstruct (hd400) (hd401)); let hd403 : Expr := (.emptySequence 0); let hd404 : Expr := (.sequenceConstruct (hd402) (hd403)); let hd405 : Expr := (.emptySequence 0); let hd406 : Expr := (.sequenceConstruct (hd404) (hd405)); let hd407 : Expr := (.emptySequence 0); let hd408 : Expr := (.sequenceConstruct (hd406) (hd407)); let hd409 : Expr := (.emptySequence 0); let hd410 : Expr := (.sequenceConstruct (hd408) (hd409)); let hd411 : Expr := (.emptySequence 0); let hd412 : Expr := (.sequenceConstruct (hd410) (hd411)); let hd413 : Expr := (.emptySequence 0); let hd414 : Expr := (.sequenceConstruct (hd412) (hd413)); let hd415 : Expr := (.emptySequence 0); let hd416 : Expr := (.sequenceConstruct (hd414) (hd415)); let hd417 : Expr := (.emptySequence 0); let hd418 : Expr := (.sequenceConstruct (hd416) (hd417)); let hd419 : Expr := (.emptySequence 0); let hd420 : Expr := (.sequenceConstruct (hd418) (hd419)); let hd421 : Expr := (.emptySequence 0); let hd422 : Expr := (.sequenceConstruct (hd420) (hd421)); let hd423 : Expr := (.emptySequence 0); let hd424 : Expr := (.sequenceConstruct (hd422) (hd423)); let hd425 : Expr := (.emptySequence 0); let hd426 : Expr := (.sequenceConstruct (hd424) (hd425)); let hd427 : Expr := (.emptySequence 0); let hd428 : Expr := (.sequenceConstruct (hd426) (hd427)); let hd429 : Expr := (.emptySequence 0); let hd430 : Expr := (.sequenceConstruct (hd428) (hd429)); let hd431 : Expr := (.emptySequence 0); let hd432 : Expr := (.sequenceConstruct (hd430) (hd431)); let hd433 : Expr := (.emptySequence 0); let hd434 : Expr := (.sequenceConstruct (hd432) (hd433)); let hd435 : Expr := (.emptySequence 0); let hd436 : Expr := (.sequenceConstruct (hd434) (hd435)); let hd437 : Expr := (.emptySequence 0); let hd438 : Expr := (.sequenceConstruct (hd436) (hd437)); let hd439 : Expr := (.emptySequence 0); let hd440 : Expr := (.sequenceConstruct (hd438) (hd439)); let hd441 : Expr := (.emptySequence 0); let hd442 : Expr := (.sequenceConstruct (hd440) (hd441)); let hd443 : Expr := (.emptySequence 0); let hd444 : Expr := (.sequenceConstruct (hd442) (hd443)); let hd445 : Expr := (.emptySequence 0); let hd446 : Expr := (.sequenceConstruct (hd444) (hd445)); let hd447 : Expr := (.emptySequence 0); let hd448 : Expr := (.sequenceConstruct (hd446) (hd447)); let hd449 : Expr := (.emptySequence 0); let hd450 : Expr := (.sequenceConstruct (hd448) (hd449)); let hd451 : Expr := (.emptySequence 0); let hd452 : Expr := (.sequenceConstruct (hd450) (hd451)); let hd453 : Expr := (.emptySequence 0); let hd454 : Expr := (.sequenceConstruct (hd452) (hd453)); let hd455 : Expr := (.emptySequence 0); let hd456 : Expr := (.sequenceConstruct (hd454) (hd455)); let hd457 : Expr := (.emptySequence 0); let hd458 : Expr := (.sequenceConstruct (hd456) (hd457)); let hd459 : Expr := (.emptySequence 0); let hd460 : Expr := (.sequenceConstruct (hd458) (hd459)); let hd461 : Expr := (.emptySequence 0); let hd462 : Expr := (.sequenceConstruct (hd460) (hd461)); let hd463 : Expr := (.emptySequence 0); let hd464 : Expr := (.sequenceConstruct (hd462) (hd463)); let hd465 : Expr := (.emptySequence 0); let hd466 : Expr := (.sequenceConstruct (hd464) (hd465)); let hd467 : Expr := (.emptySequence 0); let hd468 : Expr := (.sequenceConstruct (hd466) (hd467)); let hd469 : Expr := (.emptySequence 0); let hd470 : Expr := (.sequenceConstruct (hd468) (hd469)); let hd471 : Expr := (.emptySequence 0); let hd472 : Expr := (.sequenceConstruct (hd470) (hd471)); let hd473 : Expr := (.emptySequence 0); let hd474 : Expr := (.sequenceConstruct (hd472) (hd473)); let hd475 : Expr := (.emptySequence 0); let hd476 : Expr := (.sequenceConstruct (hd474) (hd475)); let hd477 : Expr := (.emptySequence 0); let hd478 : Expr := (.sequenceConstruct (hd476) (hd477)); let hd479 : Expr := (.emptySequence 0); let hd480 : Expr := (.sequenceConstruct (hd478) (hd479)); let hd481 : Expr := (.emptySequence 0); let hd482 : Expr := (.sequenceConstruct (hd480) (hd481)); let hd483 : Expr := (.emptySequence 0); let hd484 : Expr := (.sequenceConstruct (hd482) (hd483)); let hd485 : Expr := (.emptySequence 0); let hd486 : Expr := (.sequenceConstruct (hd484) (hd485)); let hd487 : Expr := (.emptySequence 0); let hd488 : Expr := (.sequenceConstruct (hd486) (hd487)); let hd489 : Expr := (.emptySequence 0); let hd490 : Expr := (.sequenceConstruct (hd488) (hd489)); let hd491 : Expr := (.emptySequence 0); let hd492 : Expr := (.sequenceConstruct (hd490) (hd491)); let hd493 : Expr := (.emptySequence 0); let hd494 : Expr := (.sequenceConstruct (hd492) (hd493)); let hd495 : Expr := (.emptySequence 0); let hd496 : Expr := (.sequenceConstruct (hd494) (hd495)); let hd497 : Expr := (.emptySequence 0); let hd498 : Expr := (.sequenceConstruct (hd496) (hd497)); let hd499 : Expr := (.emptySequence 0); let hd500 : Expr := (.sequenceConstruct (hd498) (hd499)); let hd501 : Expr := (.emptySequence 0); let hd502 : Expr := (.sequenceConstruct (hd500) (hd501)); let hd503 : Expr := (.emptySequence 0); let hd504 : Expr := (.sequenceConstruct (hd502) (hd503)); let hd505 : Expr := (.emptySequence 0); let hd506 : Expr := (.sequenceConstruct (hd504) (hd505)); let hd507 : Expr := (.emptySequence 0); let hd508 : Expr := (.sequenceConstruct (hd506) (hd507)); let hd509 : Expr := (.emptySequence 0); let hd510 : Expr := (.sequenceConstruct (hd508) (hd509)); let hd511 : Expr := (.emptySequence 0); let hd512 : Expr := (.sequenceConstruct (hd510) (hd511)); let hd513 : Expr := (.emptySequence 0); let hd514 : Expr := (.sequenceConstruct (hd512) (hd513)); let hd515 : Expr := (.emptySequence 0); let hd516 : Expr := (.sequenceConstruct (hd514) (hd515)); let hd517 : Expr := (.emptySequence 0); let hd518 : Expr := (.sequenceConstruct (hd516) (hd517)); let hd519 : Expr := (.emptySequence 0); let hd520 : Expr := (.sequenceConstruct (hd518) (hd519)); let hd521 : Expr := (.emptySequence 0); let hd522 : Expr := (.sequenceConstruct (hd520) (hd521)); let hd523 : Expr := (.emptySequence 0); let hd524 : Expr := (.sequenceConstruct (hd522) (hd523)); let hd525 : Expr := (.emptySequence 0); let hd526 : Expr := (.sequenceConstruct (hd524) (hd525)); let hd527 : Expr := (.emptySequence 0); let hd528 : Expr := (.sequenceConstruct (hd526) (hd527)); let hd529 : Expr := (.emptySequence 0); let hd530 : Expr := (.sequenceConstruct (hd528) (hd529)); let hd531 : Expr := (.emptySequence 0); let hd532 : Expr := (.sequenceConstruct (hd530) (hd531)); let hd533 : Expr := (.emptySequence 0); let hd534 : Expr := (.sequenceConstruct (hd532) (hd533)); let hd535 : Expr := (.emptySequence 0); let hd536 : Expr := (.sequenceConstruct (hd534) (hd535)); let hd537 : Expr := (.emptySequence 0); let hd538 : Expr := (.sequenceConstruct (hd536) (hd537)); let hd539 : Expr := (.emptySequence 0); let hd540 : Expr := (.sequenceConstruct (hd538) (hd539)); let hd541 : Expr := (.emptySequence 0); let hd542 : Expr := (.sequenceConstruct (hd540) (hd541)); let hd543 : Expr := (.emptySequence 0); let hd544 : Expr := (.sequenceConstruct (hd542) (hd543)); let hd545 : Expr := (.emptySequence 0); let hd546 : Expr := (.sequenceConstruct (hd544) (hd545)); let hd547 : Expr := (.emptySequence 0); let hd548 : Expr := (.sequenceConstruct (hd546) (hd547)); let hd549 : Expr := (.emptySequence 0); let hd550 : Expr := (.sequenceConstruct (hd548) (hd549)); let hd551 : Expr := (.emptySequence 0); let hd552 : Expr := (.sequenceConstruct (hd550) (hd551)); let hd553 : Expr := (.emptySequence 0); let hd554 : Expr := (.sequenceConstruct (hd552) (hd553)); let hd555 : Expr := (.emptySequence 0); let hd556 : Expr := (.sequenceConstruct (hd554) (hd555)); let hd557 : Expr := (.emptySequence 0); let hd558 : Expr := (.sequenceConstruct (hd556) (hd557)); let hd559 : Expr := (.emptySequence 0); let hd560 : Expr := (.sequenceConstruct (hd558) (hd559)); let hd561 : Expr := (.emptySequence 0); let hd562 : Expr := (.sequenceConstruct (hd560) (hd561)); let hd563 : Expr := (.emptySequence 0); let hd564 : Expr := (.sequenceConstruct (hd562) (hd563)); let hd565 : Expr := (.emptySequence 0); let hd566 : Expr := (.sequenceConstruct (hd564) (hd565)); let hd567 : Expr := (.emptySequence 0); let hd568 : Expr := (.sequenceConstruct (hd566) (hd567)); let hd569 : Expr := (.emptySequence 0); let hd570 : Expr := (.sequenceConstruct (hd568) (hd569)); let hd571 : Expr := (.emptySequence 0); let hd572 : Expr := (.sequenceConstruct (hd570) (hd571)); let hd573 : Expr := (.emptySequence 0); let hd574 : Expr := (.sequenceConstruct (hd572) (hd573)); let hd575 : Expr := (.emptySequence 0); let hd576 : Expr := (.sequenceConstruct (hd574) (hd575)); let hd577 : Expr := (.emptySequence 0); let hd578 : Expr := (.sequenceConstruct (hd576) (hd577)); let hd579 : Expr := (.emptySequence 0); let hd580 : Expr := (.sequenceConstruct (hd578) (hd579)); let hd581 : Expr := (.emptySequence 0); let hd582 : Expr := (.sequenceConstruct (hd580) (hd581)); let hd583 : Expr := (.emptySequence 0); let hd584 : Expr := (.sequenceConstruct (hd582) (hd583)); let hd585 : Expr := (.emptySequence 0); let hd586 : Expr := (.sequenceConstruct (hd584) (hd585)); let hd587 : Expr := (.emptySequence 0); let hd588 : Expr := (.sequenceConstruct (hd586) (hd587)); let hd589 : Expr := (.emptySequence 0); let hd590 : Expr := (.sequenceConstruct (hd588) (hd589)); let hd591 : Expr := (.emptySequence 0); let hd592 : Expr := (.sequenceConstruct (hd590) (hd591)); let hd593 : Expr := (.emptySequence 0); let hd594 : Expr := (.sequenceConstruct (hd592) (hd593)); let hd595 : Expr := (.emptySequence 0); let hd596 : Expr := (.sequenceConstruct (hd594) (hd595)); let hd597 : Expr := (.emptySequence 0); let hd598 : Expr := (.sequenceConstruct (hd596) (hd597)); let hd599 : Expr := (.emptySequence 0); let hd600 : Expr := (.sequenceConstruct (hd598) (hd599)); let hd601 : Expr := (.emptySequence 0); let hd602 : Expr := (.sequenceConstruct (hd600) (hd601)); let hd603 : Expr := (.emptySequence 0); let hd604 : Expr := (.sequenceConstruct (hd602) (hd603)); let hd605 : Algorithm := (alg [] [] [] [hd604]); let hd606 : ScopeCtx := (ScopeCtx.mk none [] [] [privateProp "P" hd605] [] [] none (some (.host 0))); let hd607 : Algorithm := (Algorithm.withParent (some hd606) (alg [] [] [publicProp "Run" hd1] [])); let hd608 : Expr := (.algorithmExpr hd607); let hd609 : Expr := .resolve "Run"; let hd610 : Algorithm := (alg [] [hd608] [] [hd609]); let hd611 : Expr := (.algorithmExpr hd610); hd611)
#guard obs hp_10i == "ok raw=1 n=1"
#guard structural hp_10i == some "kl-struct-v1:1:n3:1e0"
#guard cacheEntries hp_10i "P" == some 1
#guard cacheEntries hp_10i "Run" == some 1
#guard cacheTotal hp_10i == some 2
#guard heldPlanEvents hp_10i == some []

-- HP-11a: a host-declared static alias calls its target
def hp_11a : Expr :=
  (.algorithmExpr (alg [] [(.algorithmExpr (Algorithm.withParent (some (ScopeCtx.mk none [] [] [privateProp "Inc" (alg ["x"] [] [] [(.binary .add (.param "x") (.num 1))]), privateProp "A" (.alias none [] [] (.resolve "Inc"))] [] [] none (some (.host 0)))) (alg [] [] [publicProp "Run" (alg [] [] [] [(.call (.resolve "A") [.num 5])])] [])))] [] [.resolve "Run"]))
#guard obs hp_11a == "ok raw=6 n=1"
#guard structural hp_11a == some "kl-struct-v1:1:n3:6e0"
#guard cacheEntries hp_11a "Run" == some 1
#guard cacheTotal hp_11a == some 1
#guard heldPlanEvents hp_11a == some []

-- HP-11b: a host alias chain B -> A -> Inc
def hp_11b : Expr :=
  (.algorithmExpr (alg [] [(.algorithmExpr (Algorithm.withParent (some (ScopeCtx.mk none [] [] [privateProp "Inc" (alg ["x"] [] [] [(.binary .add (.param "x") (.num 1))]), privateProp "A" (.alias none [] [] (.resolve "Inc")), privateProp "B" (.alias none [] [] (.resolve "A"))] [] [] none (some (.host 0)))) (alg [] [] [publicProp "Run" (alg [] [] [] [(.call (.resolve "B") [.num 5])])] [])))] [] [.resolve "Run"]))
#guard obs hp_11b == "ok raw=6 n=1"
#guard structural hp_11b == some "kl-struct-v1:1:n3:6e0"
#guard cacheEntries hp_11b "Run" == some 1
#guard cacheTotal hp_11b == some 1
#guard heldPlanEvents hp_11b == some []

-- HP-11c: a host alias resolves its target in the HOST scope, never the block's shadowing Inc
def hp_11c : Expr :=
  (.algorithmExpr (alg [] [(.algorithmExpr (Algorithm.withParent (some (ScopeCtx.mk none [] [] [privateProp "Inc" (alg ["x"] [] [] [(.binary .add (.param "x") (.num 1))]), privateProp "A" (.alias none [] [] (.resolve "Inc"))] [] [] none (some (.host 0)))) (alg [] [] [publicProp "Run" (alg [] [] [] [(.binary .add (.call (.resolve "A") [.num 5]) (.call (.resolve "Inc") [.num 5]))]), privateProp "Inc" (alg ["x"] [] [] [(.binary .add (.param "x") (.num 100))])] [])))] [] [.resolve "Run"]))
#guard obs hp_11c == "ok raw=111 n=1"
#guard structural hp_11c == some "kl-struct-v1:1:n5:111e0"
#guard cacheEntries hp_11c "Run" == some 1
#guard cacheTotal hp_11c == some 1
#guard heldPlanEvents hp_11c == some []

-- HP-11d: a block alias over a host-declared target
def hp_11d : Expr :=
  (.algorithmExpr (alg [] [(.algorithmExpr (Algorithm.withParent (some (ScopeCtx.mk none [] [] [privateProp "Inc" (alg ["x"] [] [] [(.binary .add (.param "x") (.num 1))])] [] [] none (some (.host 0)))) (alg [] [] [publicProp "Run" (alg [] [] [] [(.call (.resolve "A2") [.num 5])]), privateProp "A2" (.alias none [] [] (.resolve "Inc"))] [])))] [] [.resolve "Run"]))
#guard obs hp_11d == "ok raw=6 n=1"
#guard structural hp_11d == some "kl-struct-v1:1:n3:6e0"
#guard cacheEntries hp_11d "Run" == some 1
#guard cacheTotal hp_11d == some 1
#guard heldPlanEvents hp_11d == some []

-- HP-11e: an alias in a grandparent level through a member path
def hp_11e : Expr :=
  (.algorithmExpr (alg [] [(.algorithmExpr (Algorithm.withParent (some (ScopeCtx.mk (some (ScopeCtx.mk none [] [] [privateProp "M" (alg [] [] [publicProp "Twice" (alg ["x"] [] [] [(.binary .mul (.param "x") (.num 2))])] [])] [] [] none (some (.host 0)))) [] [] [privateProp "T" (.alias none [] [] ((.dotCall (.resolve "M") "Twice" none)))] [] [] none (some (.host 1)))) (alg [] [] [publicProp "Run" (alg [] [] [] [(.call (.resolve "T") [.num 21])])] [])))] [] [.resolve "Run"]))
#guard obs hp_11e == "ok raw=42 n=1"
#guard structural hp_11e == some "kl-struct-v1:1:n4:42e0"
#guard cacheEntries hp_11e "Run" == some 1
#guard cacheTotal hp_11e == some 1
#guard heldPlanEvents hp_11e == some []

-- HP-12a: D4 terminal fallback: a zero-parameter target keeps ordinary-property semantics (A, A(), A, A())
def hp_12a : Expr :=
  (.algorithmExpr (alg [] [(.algorithmExpr (Algorithm.withParent (some (ScopeCtx.mk none [] [] [privateProp "F" (alg [] [] [] [.num 7]), privateProp "Capture" (algWithParameters [{ name := "op", kind := .metaRef }] [] [] [.param "op"]), privateProp "R" (alg [] [] [] [(.call (.resolve "Capture") [(.call (.resolve "F") [])])]), privateProp "A" (.alias none [] [] ((.dotCall (.resolve "R") "Algorithm" none)))] [] [] none (some (.host 0)))) (alg [] [] [publicProp "Run" (alg [] [] [] [.resolve "A", (.call (.resolve "A") []), .resolve "A", (.call (.resolve "A") [])])] [])))] [] [.resolve "Run"]))
#guard obs hp_12a == "ok raw=S[7, 7, 7, 7] n=1"
#guard structural hp_12a == some "kl-struct-v1:2:n3:7e0s4:0,0,0,0,;"
#guard cacheEntries hp_12a "A" == some 0
#guard cacheEntries hp_12a "F" == some 1
#guard cacheEntries hp_12a "R" == some 1
#guard cacheEntries hp_12a "Run" == some 1
#guard cacheTotal hp_12a == some 3
#guard heldPlanEvents hp_12a == some []

-- HP-12b: D3 parameterized forwarding: A(args) is a fresh call of the projected F
def hp_12b : Expr :=
  (.algorithmExpr (alg [] [(.algorithmExpr (Algorithm.withParent (some (ScopeCtx.mk none [] [] [privateProp "F" (alg ["v"] [] [] [(.binary .add (.param "v") (.num 1))]), privateProp "Capture" (algWithParameters [{ name := "op", kind := .metaRef }] [] [] [.param "op"]), privateProp "R" (alg [] [] [] [(.call (.resolve "Capture") [(.call (.resolve "F") [.num 1])])]), privateProp "A" (.alias none [] [] ((.dotCall (.resolve "R") "Algorithm" none)))] [] [] none (some (.host 0)))) (alg [] [] [publicProp "Run" (alg [] [] [] [(.call (.resolve "A") [.num 5]), (.call (.resolve "A") [.num 10])])] [])))] [] [.resolve "Run"]))
#guard obs hp_12b == "ok raw=S[6, 11] n=1"
#guard structural hp_12b == some "kl-struct-v1:3:n3:6e0n4:11e0s2:0,1,;"
#guard cacheEntries hp_12b "A" == some 0
#guard cacheEntries hp_12b "R" == some 1
#guard cacheEntries hp_12b "Run" == some 1
#guard cacheTotal hp_12b == some 2
#guard heldPlanEvents hp_12b == some []

-- HP-12c: one host object opened twice shares the alias's declaring namespace (HOST-ALIAS-R14)
def hp_12c : Expr :=
  (.algorithmExpr (alg [] [(.algorithmExpr (Algorithm.withParent (some (ScopeCtx.mk none [] [] [{ (privateProp "F" (Algorithm.withDeclarationId (some (.shared 0)) (alg [] [] [] [.num 7]))) with identity := some (.shared 0) }, { (privateProp "Capture" (Algorithm.withDeclarationId (some (.shared 1)) (algWithParameters [{ name := "op", kind := .metaRef }] [] [] [.param "op"]))) with identity := some (.shared 1) }, { (privateProp "R" (Algorithm.withDeclarationId (some (.shared 2)) (alg [] [] [] [(.call (.resolve "Capture") [(.call (.resolve "F") [])])]))) with identity := some (.shared 2) }, { (privateProp "A" (Algorithm.withDeclarationId (some (.shared 3)) (.alias none [] [] ((.dotCall (.resolve "R") "Algorithm" none))))) with identity := some (.shared 3) }] [] [] none (some (.host 0)))) (alg [] [] [publicProp "RunA" (alg [] [] [] [.resolve "A"])] []))), (.algorithmExpr (Algorithm.withParent (some (ScopeCtx.mk none [] [] [{ (privateProp "F" (Algorithm.withDeclarationId (some (.shared 0)) (alg [] [] [] [.num 7]))) with identity := some (.shared 0) }, { (privateProp "Capture" (Algorithm.withDeclarationId (some (.shared 1)) (algWithParameters [{ name := "op", kind := .metaRef }] [] [] [.param "op"]))) with identity := some (.shared 1) }, { (privateProp "R" (Algorithm.withDeclarationId (some (.shared 2)) (alg [] [] [] [(.call (.resolve "Capture") [(.call (.resolve "F") [])])]))) with identity := some (.shared 2) }, { (privateProp "A" (Algorithm.withDeclarationId (some (.shared 3)) (.alias none [] [] ((.dotCall (.resolve "R") "Algorithm" none))))) with identity := some (.shared 3) }] [] [] none (some (.host 0)))) (alg [] [] [publicProp "RunB" (alg [] [] [] [(.call (.resolve "A") [])])] [])))] [] [.resolve "RunA", .resolve "RunB"]))
#guard obs hp_12c == "ok raw=S[7, 7] n=2"
#guard structural hp_12c == some "kl-struct-v1:2:n3:7e0s2:0,0,;"
#guard cacheEntries hp_12c "A" == some 0
#guard cacheEntries hp_12c "F" == some 1
#guard cacheEntries hp_12c "R" == some 1
#guard cacheEntries hp_12c "RunA" == some 1
#guard cacheEntries hp_12c "RunB" == some 1
#guard cacheTotal hp_12c == some 4
#guard heldPlanEvents hp_12c == some []

-- HP-12d: record-equal host objects sharing the member list keep one namespace each (HOST-ALIAS-R14)
def hp_12d : Expr :=
  (.algorithmExpr (alg [] [(.algorithmExpr (Algorithm.withParent (some (ScopeCtx.mk none [] [] [{ (privateProp "F" (Algorithm.withDeclarationId (some (.shared 0)) (alg [] [] [] [.num 7]))) with identity := some (.shared 0) }, { (privateProp "Capture" (Algorithm.withDeclarationId (some (.shared 1)) (algWithParameters [{ name := "op", kind := .metaRef }] [] [] [.param "op"]))) with identity := some (.shared 1) }, { (privateProp "R" (Algorithm.withDeclarationId (some (.shared 2)) (alg [] [] [] [(.call (.resolve "Capture") [(.call (.resolve "F") [])])]))) with identity := some (.shared 2) }, { (privateProp "A" (Algorithm.withDeclarationId (some (.shared 3)) (.alias none [] [] ((.dotCall (.resolve "R") "Algorithm" none))))) with identity := some (.shared 3) }] [] [] none (some (.host 0)))) (alg [] [] [publicProp "RunA" (alg [] [] [] [.resolve "A"])] []))), (.algorithmExpr (Algorithm.withParent (some (ScopeCtx.mk none [] [] [{ (privateProp "F" (Algorithm.withDeclarationId (some (.shared 0)) (alg [] [] [] [.num 7]))) with identity := some (.shared 0) }, { (privateProp "Capture" (Algorithm.withDeclarationId (some (.shared 1)) (algWithParameters [{ name := "op", kind := .metaRef }] [] [] [.param "op"]))) with identity := some (.shared 1) }, { (privateProp "R" (Algorithm.withDeclarationId (some (.shared 2)) (alg [] [] [] [(.call (.resolve "Capture") [(.call (.resolve "F") [])])]))) with identity := some (.shared 2) }, { (privateProp "A" (Algorithm.withDeclarationId (some (.shared 3)) (.alias none [] [] ((.dotCall (.resolve "R") "Algorithm" none))))) with identity := some (.shared 3) }] [] [] none (some (.host 1)))) (alg [] [] [publicProp "RunB" (alg [] [] [] [(.call (.resolve "A") [])])] [])))] [] [.resolve "RunA", .resolve "RunB"]))
#guard obs hp_12d == "ok raw=S[7, 7] n=2"
#guard structural hp_12d == some "kl-struct-v1:2:n3:7e0s2:0,0,;"
#guard cacheEntries hp_12d "A" == some 0
#guard cacheEntries hp_12d "F" == some 2
#guard cacheEntries hp_12d "R" == some 2
#guard cacheEntries hp_12d "RunA" == some 1
#guard cacheEntries hp_12d "RunB" == some 1
#guard cacheTotal hp_12d == some 6
#guard heldPlanEvents hp_12d == some []

-- HP-13a: a host property whose CONDITIONAL value carries its own parent: lookup wiring replaces it
def hp_13a : Expr :=
  (.algorithmExpr (alg [] [(.algorithmExpr (Algorithm.withParent (some (ScopeCtx.mk none [] [] [privateProp "V" (alg [] [] [] [.num 1]), privateProp "Inc" (alg ["x"] [] [] [(.binary .add (.param "x") (.num 1))]), privateProp "K" (Algorithm.withParent (some (ScopeCtx.mk none [] [] [privateProp "V" (alg [] [] [] [.num 99]), privateProp "Inc" (alg ["x"] [] [] [(.binary .add (.param "x") (.num 100))])] [] [] none (some (.host 1)))) (.conditional none [] [⟨.litInt 0, (alg [] [] [] [.resolve "V"])⟩, ⟨.bind "n", (alg [] [] [] [(.binary .add (.param "n") (.resolve "V"))])⟩]))] [] [] none (some (.host 0)))) (alg [] [] [publicProp "Run" (alg [] [] [] [(.call (.resolve "K") [.num 0]), (.call (.resolve "K") [.num 5])])] [])))] [] [.resolve "Run"]))
#guard obs hp_13a == "ok raw=S[1, 6] n=1"
#guard structural hp_13a == some "kl-struct-v1:3:n3:1e0n3:6e0s2:0,1,;"
#guard cacheEntries hp_13a "Run" == some 1
#guard cacheEntries hp_13a "V" == some 1
#guard cacheTotal hp_13a == some 2
#guard heldPlanEvents hp_13a == some []

-- HP-13b: a host property whose ALIAS value carries its own parent: lookup wiring replaces it
def hp_13b : Expr :=
  (.algorithmExpr (alg [] [(.algorithmExpr (Algorithm.withParent (some (ScopeCtx.mk none [] [] [privateProp "V" (alg [] [] [] [.num 1]), privateProp "Inc" (alg ["x"] [] [] [(.binary .add (.param "x") (.num 1))]), privateProp "A" (Algorithm.withParent (some (ScopeCtx.mk none [] [] [privateProp "V" (alg [] [] [] [.num 99]), privateProp "Inc" (alg ["x"] [] [] [(.binary .add (.param "x") (.num 100))])] [] [] none (some (.host 1)))) (.alias none [] [] (.resolve "Inc")))] [] [] none (some (.host 0)))) (alg [] [] [publicProp "Run" (alg [] [] [] [(.call (.resolve "A") [.num 1])])] [])))] [] [.resolve "Run"]))
#guard obs hp_13b == "ok raw=2 n=1"
#guard structural hp_13b == some "kl-struct-v1:1:n3:2e0"
#guard cacheEntries hp_13b "Run" == some 1
#guard cacheTotal hp_13b == some 1
#guard heldPlanEvents hp_13b == some []

-- HP-13c: a pre-wired CONDITIONAL as an open target is refused when a lookup reaches it
def hp_13c : Expr :=
  (.algorithmExpr (alg [] [(.algorithmExpr (Algorithm.withParent (some (ScopeCtx.mk none [] [] [privateProp "V" (alg [] [] [] [.num 1]), privateProp "Inc" (alg ["x"] [] [] [(.binary .add (.param "x") (.num 1))])] [] [] none (some (.host 0)))) (.conditional none [] [⟨.litInt 0, (alg [] [] [] [.num 1])⟩])))] [] [.resolve "Z"]))
#guard obs hp_13c == "err illegalInOpen"
#guard cacheTotal hp_13c == some 0
#guard heldPlanEvents hp_13c == some []

-- HP-13d: a pre-wired ALIAS as an open target is refused when a lookup reaches it
def hp_13d : Expr :=
  (.algorithmExpr (alg [] [(.algorithmExpr (Algorithm.withParent (some (ScopeCtx.mk none [] [] [privateProp "V" (alg [] [] [] [.num 1]), privateProp "Inc" (alg ["x"] [] [] [(.binary .add (.param "x") (.num 1))])] [] [] none (some (.host 0)))) (.alias none [] [] (.resolve "Inc"))))] [] [.resolve "Z"]))
#guard obs hp_13d == "err illegalInOpen"
#guard cacheTotal hp_13d == some 0
#guard heldPlanEvents hp_13d == some []

-- HP-13e: a pre-wired PROGRAM ROOT is wired under the prelude: its host parent is replaced
def hp_13e : Expr :=
  (.algorithmExpr (Algorithm.withParent (some (ScopeCtx.mk none [] [] [privateProp "V" (alg [] [] [] [.num 1]), privateProp "Inc" (alg ["x"] [] [] [(.binary .add (.param "x") (.num 1))])] [] [] none (some (.host 0)))) (alg [] [] [] [.resolve "V"])))
#guard obs hp_13e == "err unknownName"
#guard errorObs hp_13e == .matched (some { kind := "unknownName", names := ["V"], counts := [] })
#guard cacheTotal hp_13e == some 0
#guard heldPlanEvents hp_13e == some []

-- HP-13f: a pre-wired inline block in VALUE position is wired to its caller
def hp_13f : Expr :=
  (.algorithmExpr (alg [] [(.algorithmExpr (Algorithm.withParent (some (ScopeCtx.mk none [] [] [privateProp "V" (alg [] [] [] [.num 1]), privateProp "Inc" (alg ["x"] [] [] [(.binary .add (.param "x") (.num 1))])] [] [] none (some (.host 1)))) (alg [] [] [publicProp "Run" (alg [] [] [] [(.algorithmExpr (Algorithm.withParent (some (ScopeCtx.mk none [] [] [privateProp "V" (alg [] [] [] [.num 99]), privateProp "Inc" (alg ["x"] [] [] [(.binary .add (.param "x") (.num 100))])] [] [] none (some (.host 0)))) (alg [] [] [] [.resolve "V"])))])] [])))] [] [.resolve "Run"]))
#guard obs hp_13f == "ok raw=1 n=1"
#guard structural hp_13f == some "kl-struct-v1:1:n3:1e0"
#guard cacheEntries hp_13f "Run" == some 1
#guard cacheEntries hp_13f "V" == some 1
#guard cacheTotal hp_13f == some 2
#guard heldPlanEvents hp_13f == some []

-- HP-13g: a pre-wired inline CALLEE is wired to its caller
def hp_13g : Expr :=
  (.algorithmExpr (alg [] [(.algorithmExpr (Algorithm.withParent (some (ScopeCtx.mk none [] [] [privateProp "V" (alg [] [] [] [.num 1]), privateProp "Inc" (alg ["x"] [] [] [(.binary .add (.param "x") (.num 1))])] [] [] none (some (.host 1)))) (alg [] [] [publicProp "Run" (alg [] [] [] [(.call (.algorithmExpr (Algorithm.withParent (some (ScopeCtx.mk none [] [] [privateProp "V" (alg [] [] [] [.num 99]), privateProp "Inc" (alg ["x"] [] [] [(.binary .add (.param "x") (.num 100))])] [] [] none (some (.host 0)))) (alg ["y"] [] [] [(.binary .add (.param "y") (.resolve "V"))]))) [.num 3])])] [])))] [] [.resolve "Run"]))
#guard obs hp_13g == "ok raw=4 n=1"
#guard structural hp_13g == some "kl-struct-v1:1:n3:4e0"
#guard cacheEntries hp_13g "Run" == some 1
#guard cacheEntries hp_13g "V" == some 1
#guard cacheTotal hp_13g == some 2
#guard heldPlanEvents hp_13g == some []

-- HP-13h: a pre-wired inline CONDITIONAL callee is wired to its caller
def hp_13h : Expr :=
  (.algorithmExpr (alg [] [(.algorithmExpr (Algorithm.withParent (some (ScopeCtx.mk none [] [] [privateProp "V" (alg [] [] [] [.num 1]), privateProp "Inc" (alg ["x"] [] [] [(.binary .add (.param "x") (.num 1))])] [] [] none (some (.host 1)))) (alg [] [] [publicProp "Run" (alg [] [] [] [(.call (.algorithmExpr (Algorithm.withParent (some (ScopeCtx.mk none [] [] [privateProp "V" (alg [] [] [] [.num 99]), privateProp "Inc" (alg ["x"] [] [] [(.binary .add (.param "x") (.num 100))])] [] [] none (some (.host 0)))) (.conditional none [] [⟨.litInt 0, (alg [] [] [] [.resolve "V"])⟩, ⟨.bind "n", (alg [] [] [] [(.binary .add (.param "n") (.resolve "V"))])⟩]))) [.num 0])])] [])))] [] [.resolve "Run"]))
#guard obs hp_13h == "ok raw=1 n=1"
#guard structural hp_13h == some "kl-struct-v1:1:n3:1e0"
#guard cacheEntries hp_13h "Run" == some 1
#guard cacheEntries hp_13h "V" == some 1
#guard cacheTotal hp_13h == some 2
#guard heldPlanEvents hp_13h == some []

-- HP-13i: a pre-wired inline ALIAS callee resolves its target from the caller
def hp_13i : Expr :=
  (.algorithmExpr (alg [] [(.algorithmExpr (Algorithm.withParent (some (ScopeCtx.mk none [] [] [privateProp "V" (alg [] [] [] [.num 1]), privateProp "Inc" (alg ["x"] [] [] [(.binary .add (.param "x") (.num 1))])] [] [] none (some (.host 1)))) (alg [] [] [publicProp "Run" (alg [] [] [] [(.call (.algorithmExpr (Algorithm.withParent (some (ScopeCtx.mk none [] [] [privateProp "V" (alg [] [] [] [.num 99]), privateProp "Inc" (alg ["x"] [] [] [(.binary .add (.param "x") (.num 100))])] [] [] none (some (.host 0)))) (.alias none [] [] (.resolve "Inc")))) [.num 2])])] [])))] [] [.resolve "Run"]))
#guard obs hp_13i == "ok raw=3 n=1"
#guard structural hp_13i == some "kl-struct-v1:1:n3:3e0"
#guard cacheEntries hp_13i "Run" == some 1
#guard cacheTotal hp_13i == some 1
#guard heldPlanEvents hp_13i == some []

-- HP-13j: a pre-wired property value of the BLOCK itself is replaced by the block's wiring
def hp_13j : Expr :=
  (.algorithmExpr (alg [] [(.algorithmExpr (Algorithm.withParent (some (ScopeCtx.mk none [] [] [privateProp "V" (alg [] [] [] [.num 1]), privateProp "Inc" (alg ["x"] [] [] [(.binary .add (.param "x") (.num 1))])] [] [] none (some (.host 1)))) (alg [] [] [publicProp "Run" (alg [] [] [] [.resolve "U"]), privateProp "U" (Algorithm.withParent (some (ScopeCtx.mk none [] [] [privateProp "V" (alg [] [] [] [.num 99]), privateProp "Inc" (alg ["x"] [] [] [(.binary .add (.param "x") (.num 100))])] [] [] none (some (.host 0)))) (alg [] [] [] [.resolve "V"]))] [])))] [] [.resolve "Run"]))
#guard obs hp_13j == "ok raw=1 n=1"
#guard structural hp_13j == some "kl-struct-v1:1:n3:1e0"
#guard cacheEntries hp_13j "Run" == some 1
#guard cacheEntries hp_13j "U" == some 1
#guard cacheEntries hp_13j "V" == some 1
#guard cacheTotal hp_13j == some 3
#guard heldPlanEvents hp_13j == some []

-- HP-13k: a structural receiver block with a pre-wired parent is wired to its caller
def hp_13k : Expr :=
  (.algorithmExpr (alg [] [(.algorithmExpr (Algorithm.withParent (some (ScopeCtx.mk none [] [] [privateProp "V" (alg [] [] [] [.num 1]), privateProp "Inc" (alg ["x"] [] [] [(.binary .add (.param "x") (.num 1))])] [] [] none (some (.host 1)))) (alg [] [] [publicProp "Run" (alg [] [] [] [(.dotCall (.algorithmExpr (Algorithm.withParent (some (ScopeCtx.mk none [] [] [privateProp "V" (alg [] [] [] [.num 99]), privateProp "Inc" (alg ["x"] [] [] [(.binary .add (.param "x") (.num 100))])] [] [] none (some (.host 0)))) (alg [] [] [publicProp "W" (alg [] [] [] [.resolve "V"])] []))) "W" none)])] [])))] [] [.resolve "Run"]))
#guard obs hp_13k == "ok raw=1 n=1"
#guard structural hp_13k == some "kl-struct-v1:1:n3:1e0"
#guard cacheEntries hp_13k "Run" == some 1
#guard cacheEntries hp_13k "V" == some 1
#guard cacheEntries hp_13k "W" == some 1
#guard cacheTotal hp_13k == some 3
#guard heldPlanEvents hp_13k == some []

-- HP-13l: an explicitly wired module open preserves its host root instead of taking the caller's V
def hp_13l : Expr :=
  (.algorithmExpr (alg [] [(.algorithmExpr (Algorithm.withDeclarationId (some (.module 0)) (Algorithm.withParent (some (ScopeCtx.mk none [] [] [privateProp "V" (alg [] [] [] [.num 99]), privateProp "Inc" (alg ["x"] [] [] [(.binary .add (.param "x") (.num 100))])] [] [] none (some (.host 0)))) (alg [] [] [publicProp "Run" (alg [] [] [] [.resolve "V"])] []))))] [privateProp "V" (alg [] [] [] [.num 1])] [.resolve "Run"]))
#guard obs hp_13l == "ok raw=99 n=1"
#guard structural hp_13l == some "kl-struct-v1:1:n4:99e0"
#guard cacheEntries hp_13l "Run" == some 1
#guard cacheEntries hp_13l "V" == some 1
#guard cacheTotal hp_13l == some 2
#guard heldPlanEvents hp_13l == some []

-- HP-13m: a module property roots at the supplied host chain, which has no implicit prelude count
def hp_13m : Expr :=
  (.algorithmExpr (alg [] [(.algorithmExpr (Algorithm.withParent (some (ScopeCtx.mk none [] [] [privateProp "M" (Algorithm.withDeclarationId (some (.module 0)) (Algorithm.withParent (some (ScopeCtx.mk none [] [] [privateProp "count" (alg ["x"] [] [] [.num 99])] [] [] none (some (.host 1)))) (alg [] [] [] [(.call (.resolve "count") [(.listLiteral [])])])))] [] [] none (some (.host 0)))) (alg [] [] [publicProp "Run" (alg [] [] [] [.resolve "M"])] [])))] [] [.resolve "Run"]))
#guard obs hp_13m == "err unknownName"
#guard errorObs hp_13m == .matched (some { kind := "unknownName", names := ["count"], counts := [] })
#guard cacheEntries hp_13m "M" == some 0
#guard cacheTotal hp_13m == some 0
#guard heldPlanEvents hp_13m == some []

-- HP-14a: control: one declaration opened twice under ONE empty host level object is one provider
def hp_14a : Expr :=
  (.algorithmExpr (alg [] [(.algorithmExpr (Algorithm.withDeclarationId (some (.shared 1)) (Algorithm.withParent (some (ScopeCtx.mk none [] [] [] [] [] none (some (.host 0)))) (alg [] [] [{ (publicProp "F" (Algorithm.withDeclarationId (some (.shared 0)) (alg [] [] [] [.num 7]))) with identity := some (.shared 0) }] [])))), (.algorithmExpr (Algorithm.withDeclarationId (some (.shared 1)) (Algorithm.withParent (some (ScopeCtx.mk none [] [] [] [] [] none (some (.host 0)))) (alg [] [] [{ (publicProp "F" (Algorithm.withDeclarationId (some (.shared 0)) (alg [] [] [] [.num 7]))) with identity := some (.shared 0) }] []))))] [] [.resolve "F"]))
#guard obs hp_14a == "ok raw=7 n=1"
#guard structural hp_14a == some "kl-struct-v1:1:n3:7e0"
#guard cacheEntries hp_14a "F" == some 1
#guard cacheTotal hp_14a == some 1
#guard heldPlanEvents hp_14a == some []

-- HP-14b: Q-19: one declaration opened twice under two DISTINCT empty host level objects is two providers
def hp_14b : Expr :=
  (.algorithmExpr (alg [] [(.algorithmExpr (Algorithm.withDeclarationId (some (.shared 1)) (Algorithm.withParent (some (ScopeCtx.mk none [] [] [] [] [] none (some (.host 0)))) (alg [] [] [{ (publicProp "F" (Algorithm.withDeclarationId (some (.shared 0)) (alg [] [] [] [.num 7]))) with identity := some (.shared 0) }] [])))), (.algorithmExpr (Algorithm.withDeclarationId (some (.shared 1)) (Algorithm.withParent (some (ScopeCtx.mk none [] [] [] [] [] none (some (.host 1)))) (alg [] [] [{ (publicProp "F" (Algorithm.withDeclarationId (some (.shared 0)) (alg [] [] [] [.num 7]))) with identity := some (.shared 1) }] []))))] [] [.resolve "F"]))
#guard obs hp_14b == "err ambiguousOpen"
#guard errorObs hp_14b == .matched (some { kind := "ambiguousOpen", names := ["F"], counts := [] })
#guard cacheEntries hp_14b "F" == some 0
#guard cacheTotal hp_14b == some 0
#guard heldPlanEvents hp_14b == some []

-- HP-14c: control: fresh host levels with their own nested declarations keep (S, P.Q) per level
def hp_14c : Expr :=
  (.algorithmExpr (alg [] [(.algorithmExpr (Algorithm.withParent (some (ScopeCtx.mk none [] [] [privateProp "S" (alg [] [] [] [(.call (.algorithmExpr (Algorithm.builtin .tickBuiltin)) [])]), privateProp "P" (alg [] [] [publicProp "Q" (alg [] [] [] [.resolve "S"])] [])] [] [] none (some (.host 0)))) (alg [] [] [publicProp "RunA" (alg [] [] [] [(.call (.resolve "G") [.num 1])]), publicProp "G" (alg ["x"] [] [] [.resolve "S", (.dotCall (.resolve "P") "Q" none)])] []))), (.algorithmExpr (Algorithm.withParent (some (ScopeCtx.mk none [] [] [privateProp "S" (alg [] [] [] [(.call (.algorithmExpr (Algorithm.builtin .tickBuiltin)) [])]), privateProp "P" (alg [] [] [publicProp "Q" (alg [] [] [] [.resolve "S"])] [])] [] [] none (some (.host 1)))) (alg [] [] [publicProp "RunB" (alg [] [] [] [(.call (.resolve "G") [.num 2])]), publicProp "G" (alg ["x"] [] [] [.resolve "S", (.dotCall (.resolve "P") "Q" none)])] [])))] [] [.resolve "RunA", .resolve "RunB"]))
#guard obs hp_14c == "ok raw=S[S[1, 1], S[2, 2]] n=2"
#guard structural hp_14c == some "kl-struct-v1:5:n3:1e0s2:0,0,;n3:2e0s2:2,2,;s2:1,3,;"
#guard ((runCountedM hp_14c).runState EvalState.empty).2.tickCounter == 2
#guard cacheEntries hp_14c "Q" == some 2
#guard cacheEntries hp_14c "RunA" == some 1
#guard cacheEntries hp_14c "RunB" == some 1
#guard cacheEntries hp_14c "S" == some 2
#guard cacheTotal hp_14c == some 6
#guard heldPlanEvents hp_14c == some []

-- HP-14d: an owned Q nested under two record-equal host levels that share ONE property list keeps (S, P.Q) per level
def hp_14d : Expr :=
  (.algorithmExpr (alg [] [(.algorithmExpr (Algorithm.withParent (some (ScopeCtx.mk none [] [] [{ (privateProp "S" (Algorithm.withDeclarationId (some (.shared 0)) (alg [] [] [] [(.call (.algorithmExpr (Algorithm.builtin .tickBuiltin)) [])]))) with identity := some (.shared 0) }, { (privateProp "P" (Algorithm.withDeclarationId (some (.shared 2)) (alg [] [] [{ (publicProp "Q" (Algorithm.withDeclarationId (some (.shared 1)) (alg [] [] [] [.resolve "S"]))) with identity := some (.shared 2) }] []))) with identity := some (.shared 1) }] [] [] none (some (.host 0)))) (alg [] [] [publicProp "RunA" (alg [] [] [] [(.call (.resolve "G") [.num 1])]), publicProp "G" (alg ["x"] [] [] [.resolve "S", (.dotCall (.resolve "P") "Q" none)])] []))), (.algorithmExpr (Algorithm.withParent (some (ScopeCtx.mk none [] [] [{ (privateProp "S" (Algorithm.withDeclarationId (some (.shared 0)) (alg [] [] [] [(.call (.algorithmExpr (Algorithm.builtin .tickBuiltin)) [])]))) with identity := some (.shared 0) }, { (privateProp "P" (Algorithm.withDeclarationId (some (.shared 2)) (alg [] [] [{ (publicProp "Q" (Algorithm.withDeclarationId (some (.shared 1)) (alg [] [] [] [.resolve "S"]))) with identity := some (.shared 3) }] []))) with identity := some (.shared 1) }] [] [] none (some (.host 1)))) (alg [] [] [publicProp "RunB" (alg [] [] [] [(.call (.resolve "G") [.num 2])]), publicProp "G" (alg ["x"] [] [] [.resolve "S", (.dotCall (.resolve "P") "Q" none)])] [])))] [] [.resolve "RunA", .resolve "RunB"]))
#guard obs hp_14d == "ok raw=S[S[1, 1], S[2, 2]] n=2"
#guard structural hp_14d == some "kl-struct-v1:5:n3:1e0s2:0,0,;n3:2e0s2:2,2,;s2:1,3,;"
#guard ((runCountedM hp_14d).runState EvalState.empty).2.tickCounter == 2
#guard cacheEntries hp_14d "Q" == some 2
#guard cacheEntries hp_14d "RunA" == some 1
#guard cacheEntries hp_14d "RunB" == some 1
#guard cacheEntries hp_14d "S" == some 2
#guard cacheTotal hp_14d == some 6
#guard heldPlanEvents hp_14d == some []

-- HP-14e: an owned P under two DISTINCT empty host ancestors is two cache owners (one evaluation per owner)
def hp_14e : Expr :=
  (.algorithmExpr (alg [] [(.algorithmExpr (alg [] [(.algorithmExpr (Algorithm.withDeclarationId (some (.shared 2)) (Algorithm.withParent (some (ScopeCtx.mk none [] [] [] [] [] none (some (.host 0)))) (alg [] [] [{ (privateProp "P" (Algorithm.withDeclarationId (some (.shared 0)) (alg [] [] [] [(.call (.algorithmExpr (Algorithm.builtin .tickBuiltin)) [])]))) with identity := some (.shared 0) }, { (publicProp "G" (Algorithm.withDeclarationId (some (.shared 1)) (alg ["x"] [] [] [.resolve "P"]))) with identity := some (.shared 1) }] []))))] [publicProp "RunA" (alg [] [] [] [(.call (.resolve "G") [.num 1])])] [])), (.algorithmExpr (alg [] [(.algorithmExpr (Algorithm.withDeclarationId (some (.shared 2)) (Algorithm.withParent (some (ScopeCtx.mk none [] [] [] [] [] none (some (.host 1)))) (alg [] [] [{ (privateProp "P" (Algorithm.withDeclarationId (some (.shared 0)) (alg [] [] [] [(.call (.algorithmExpr (Algorithm.builtin .tickBuiltin)) [])]))) with identity := some (.shared 2) }, { (publicProp "G" (Algorithm.withDeclarationId (some (.shared 1)) (alg ["x"] [] [] [.resolve "P"]))) with identity := some (.shared 3) }] []))))] [publicProp "RunB" (alg [] [] [] [(.call (.resolve "G") [.num 2])])] []))] [] [.resolve "RunA", .resolve "RunB"]))
#guard obs hp_14e == "ok raw=S[1, 2] n=2"
#guard structural hp_14e == some "kl-struct-v1:3:n3:1e0n3:2e0s2:0,1,;"
#guard ((runCountedM hp_14e).runState EvalState.empty).2.tickCounter == 2
#guard cacheEntries hp_14e "P" == some 2
#guard cacheEntries hp_14e "RunA" == some 1
#guard cacheEntries hp_14e "RunB" == some 1
#guard cacheTotal hp_14e == some 4
#guard heldPlanEvents hp_14e == some []

-- HP-14f: control: the owned P under ONE empty host ancestor object reached twice is one cache owner
def hp_14f : Expr :=
  (.algorithmExpr (alg [] [(.algorithmExpr (alg [] [(.algorithmExpr (Algorithm.withDeclarationId (some (.shared 2)) (Algorithm.withParent (some (ScopeCtx.mk none [] [] [] [] [] none (some (.host 0)))) (alg [] [] [{ (privateProp "P" (Algorithm.withDeclarationId (some (.shared 0)) (alg [] [] [] [(.call (.algorithmExpr (Algorithm.builtin .tickBuiltin)) [])]))) with identity := some (.shared 0) }, { (publicProp "G" (Algorithm.withDeclarationId (some (.shared 1)) (alg ["x"] [] [] [.resolve "P"]))) with identity := some (.shared 1) }] []))))] [publicProp "RunA" (alg [] [] [] [(.call (.resolve "G") [.num 1])])] [])), (.algorithmExpr (alg [] [(.algorithmExpr (Algorithm.withDeclarationId (some (.shared 2)) (Algorithm.withParent (some (ScopeCtx.mk none [] [] [] [] [] none (some (.host 0)))) (alg [] [] [{ (privateProp "P" (Algorithm.withDeclarationId (some (.shared 0)) (alg [] [] [] [(.call (.algorithmExpr (Algorithm.builtin .tickBuiltin)) [])]))) with identity := some (.shared 0) }, { (publicProp "G" (Algorithm.withDeclarationId (some (.shared 1)) (alg ["x"] [] [] [.resolve "P"]))) with identity := some (.shared 1) }] []))))] [publicProp "RunB" (alg [] [] [] [(.call (.resolve "G") [.num 2])])] []))] [] [.resolve "RunA", .resolve "RunB"]))
#guard obs hp_14f == "ok raw=S[1, 1] n=2"
#guard structural hp_14f == some "kl-struct-v1:2:n3:1e0s2:0,0,;"
#guard ((runCountedM hp_14f).runState EvalState.empty).2.tickCounter == 1
#guard cacheEntries hp_14f "P" == some 1
#guard cacheEntries hp_14f "RunA" == some 1
#guard cacheEntries hp_14f "RunB" == some 1
#guard cacheTotal hp_14f == some 3
#guard heldPlanEvents hp_14f == some []

-- HP-14g: NEED-04: one F declaration under two DISTINCT empty host ancestors is two callables
def hp_14g : Expr :=
  (.algorithmExpr (alg [] [(.algorithmExpr (alg [] [(.algorithmExpr (Algorithm.withDeclarationId (some (.shared 1)) (Algorithm.withParent (some (ScopeCtx.mk none [] [] [] [] [] none (some (.host 0)))) (alg [] [] [{ (publicProp "F" (Algorithm.withDeclarationId (some (.shared 0)) (algWithParameters [{ name := "xs", kind := .collecting }] [] [] [.num 7]))) with identity := some (.shared 0) }] []))))] [publicProp "FA" (.alias none [] [] (.resolve "F"))] [])), (.algorithmExpr (alg [] [(.algorithmExpr (Algorithm.withDeclarationId (some (.shared 1)) (Algorithm.withParent (some (ScopeCtx.mk none [] [] [] [] [] none (some (.host 1)))) (alg [] [] [{ (publicProp "F" (Algorithm.withDeclarationId (some (.shared 0)) (algWithParameters [{ name := "xs", kind := .collecting }] [] [] [.num 7]))) with identity := some (.shared 1) }] []))))] [publicProp "FB" (.alias none [] [] (.resolve "F"))] []))] [privateProp "P" (alg ["f", "f"] [] [] [.num 0])] [(.call (.resolve "P") [.resolve "FA", .resolve "FB"])]))
#guard obs hp_14g == "err type"
#guard cacheTotal hp_14g == some 0
#guard heldPlanEvents hp_14g == some []

-- HP-14h: NEED-04 control: one F declaration under ONE empty host ancestor object is one callable
def hp_14h : Expr :=
  (.algorithmExpr (alg [] [(.algorithmExpr (alg [] [(.algorithmExpr (Algorithm.withDeclarationId (some (.shared 1)) (Algorithm.withParent (some (ScopeCtx.mk none [] [] [] [] [] none (some (.host 0)))) (alg [] [] [{ (publicProp "F" (Algorithm.withDeclarationId (some (.shared 0)) (algWithParameters [{ name := "xs", kind := .collecting }] [] [] [.num 7]))) with identity := some (.shared 0) }] []))))] [publicProp "FA" (.alias none [] [] (.resolve "F"))] [])), (.algorithmExpr (alg [] [(.algorithmExpr (Algorithm.withDeclarationId (some (.shared 1)) (Algorithm.withParent (some (ScopeCtx.mk none [] [] [] [] [] none (some (.host 0)))) (alg [] [] [{ (publicProp "F" (Algorithm.withDeclarationId (some (.shared 0)) (algWithParameters [{ name := "xs", kind := .collecting }] [] [] [.num 7]))) with identity := some (.shared 0) }] []))))] [publicProp "FB" (.alias none [] [] (.resolve "F"))] []))] [privateProp "P" (alg ["f", "f"] [] [] [.num 0])] [(.call (.resolve "P") [.resolve "FA", .resolve "FB"])]))
#guard obs hp_14h == "ok raw=0 n=1"
#guard structural hp_14h == some "kl-struct-v1:1:n1:0"
#guard cacheTotal hp_14h == some 0
#guard heldPlanEvents hp_14h == some []

-- HP-14i: runtime alias cells under two DISTINCT empty host ancestors project two callables (NEED-04 refuses)
def hp_14i : Expr :=
  (.algorithmExpr (alg [] [(.algorithmExpr (alg [] [(.algorithmExpr (Algorithm.withDeclarationId (some (.shared 4)) (Algorithm.withParent (some (ScopeCtx.mk none [] [] [] [] [] none (some (.host 0)))) (alg [] [] [{ (privateProp "F" (Algorithm.withDeclarationId (some (.shared 0)) (alg ["v"] [] [] [(.binary .add (.param "v") (.num 1))]))) with identity := some (.shared 0) }, { (privateProp "Capture" (Algorithm.withDeclarationId (some (.shared 1)) (algWithParameters [{ name := "op", kind := .metaRef }] [] [] [.param "op"]))) with identity := some (.shared 1) }, { (privateProp "R" (Algorithm.withDeclarationId (some (.shared 2)) (alg [] [] [] [(.call (.resolve "Capture") [(.call (.resolve "F") [.num 1])])]))) with identity := some (.shared 2) }, { (publicProp "A" (Algorithm.withDeclarationId (some (.shared 3)) (.alias none [] [] ((.dotCall (.resolve "R") "Algorithm" none))))) with identity := some (.shared 3) }] []))))] [publicProp "FA" (.alias none [] [] (.resolve "A"))] [])), (.algorithmExpr (alg [] [(.algorithmExpr (Algorithm.withDeclarationId (some (.shared 4)) (Algorithm.withParent (some (ScopeCtx.mk none [] [] [] [] [] none (some (.host 1)))) (alg [] [] [{ (privateProp "F" (Algorithm.withDeclarationId (some (.shared 0)) (alg ["v"] [] [] [(.binary .add (.param "v") (.num 1))]))) with identity := some (.shared 4) }, { (privateProp "Capture" (Algorithm.withDeclarationId (some (.shared 1)) (algWithParameters [{ name := "op", kind := .metaRef }] [] [] [.param "op"]))) with identity := some (.shared 5) }, { (privateProp "R" (Algorithm.withDeclarationId (some (.shared 2)) (alg [] [] [] [(.call (.resolve "Capture") [(.call (.resolve "F") [.num 1])])]))) with identity := some (.shared 6) }, { (publicProp "A" (Algorithm.withDeclarationId (some (.shared 3)) (.alias none [] [] ((.dotCall (.resolve "R") "Algorithm" none))))) with identity := some (.shared 7) }] []))))] [publicProp "FB" (.alias none [] [] (.resolve "A"))] []))] [privateProp "P" (alg ["f", "f"] [] [] [.num 0])] [(.call (.resolve "P") [.resolve "FA", .resolve "FB"])]))
#guard obs hp_14i == "err type"
#guard cacheEntries hp_14i "R" == some 2
#guard cacheTotal hp_14i == some 2
#guard heldPlanEvents hp_14i == some []

-- HP-14j: control: runtime alias cells under ONE empty host ancestor object project one callable
def hp_14j : Expr :=
  (.algorithmExpr (alg [] [(.algorithmExpr (alg [] [(.algorithmExpr (Algorithm.withDeclarationId (some (.shared 4)) (Algorithm.withParent (some (ScopeCtx.mk none [] [] [] [] [] none (some (.host 0)))) (alg [] [] [{ (privateProp "F" (Algorithm.withDeclarationId (some (.shared 0)) (alg ["v"] [] [] [(.binary .add (.param "v") (.num 1))]))) with identity := some (.shared 0) }, { (privateProp "Capture" (Algorithm.withDeclarationId (some (.shared 1)) (algWithParameters [{ name := "op", kind := .metaRef }] [] [] [.param "op"]))) with identity := some (.shared 1) }, { (privateProp "R" (Algorithm.withDeclarationId (some (.shared 2)) (alg [] [] [] [(.call (.resolve "Capture") [(.call (.resolve "F") [.num 1])])]))) with identity := some (.shared 2) }, { (publicProp "A" (Algorithm.withDeclarationId (some (.shared 3)) (.alias none [] [] ((.dotCall (.resolve "R") "Algorithm" none))))) with identity := some (.shared 3) }] []))))] [publicProp "FA" (.alias none [] [] (.resolve "A"))] [])), (.algorithmExpr (alg [] [(.algorithmExpr (Algorithm.withDeclarationId (some (.shared 4)) (Algorithm.withParent (some (ScopeCtx.mk none [] [] [] [] [] none (some (.host 0)))) (alg [] [] [{ (privateProp "F" (Algorithm.withDeclarationId (some (.shared 0)) (alg ["v"] [] [] [(.binary .add (.param "v") (.num 1))]))) with identity := some (.shared 0) }, { (privateProp "Capture" (Algorithm.withDeclarationId (some (.shared 1)) (algWithParameters [{ name := "op", kind := .metaRef }] [] [] [.param "op"]))) with identity := some (.shared 1) }, { (privateProp "R" (Algorithm.withDeclarationId (some (.shared 2)) (alg [] [] [] [(.call (.resolve "Capture") [(.call (.resolve "F") [.num 1])])]))) with identity := some (.shared 2) }, { (publicProp "A" (Algorithm.withDeclarationId (some (.shared 3)) (.alias none [] [] ((.dotCall (.resolve "R") "Algorithm" none))))) with identity := some (.shared 3) }] []))))] [publicProp "FB" (.alias none [] [] (.resolve "A"))] []))] [privateProp "P" (alg ["f", "f"] [] [] [.num 0])] [(.call (.resolve "P") [.resolve "FA", .resolve "FB"])]))
#guard obs hp_14j == "ok raw=0 n=1"
#guard structural hp_14j == some "kl-struct-v1:1:n1:0"
#guard cacheEntries hp_14j "R" == some 1
#guard cacheTotal hp_14j == some 1
#guard heldPlanEvents hp_14j == some []

-- HP-14k: NEED-04: a copy whose nonempty property list is rebuilt alike is the same declaring scope (one callable)
def hp_14k : Expr :=
  (.algorithmExpr (alg [] [(.algorithmExpr (alg [] [(.algorithmExpr (Algorithm.withDeclarationId (some (.shared 1)) (Algorithm.withParent (some (ScopeCtx.mk none [] [] [] [] [] none (some (.host 0)))) (alg [] [] [{ (publicProp "F" (Algorithm.withDeclarationId (some (.shared 0)) (algWithParameters [{ name := "xs", kind := .collecting }] [] [] [.num 7]))) with identity := some (.shared 0) }] []))))] [publicProp "FA" (.alias none [] [] (.resolve "F"))] [])), (.algorithmExpr (alg [] [(.algorithmExpr (Algorithm.withDeclarationId (some (.shared 1)) (Algorithm.withParent (some (ScopeCtx.mk none [] [] [] [] [] none (some (.host 0)))) (alg [] [] [{ (publicProp "F" (Algorithm.withDeclarationId (some (.shared 0)) (algWithParameters [{ name := "xs", kind := .collecting }] [] [] [.num 7]))) with identity := some (.shared 0) }] []))))] [publicProp "FB" (.alias none [] [] (.resolve "F"))] []))] [privateProp "P" (alg ["f", "f"] [] [] [.num 0])] [(.call (.resolve "P") [.resolve "FA", .resolve "FB"])]))
#guard obs hp_14k == "ok raw=0 n=1"
#guard structural hp_14k == some "kl-struct-v1:1:n1:0"
#guard cacheTotal hp_14k == some 0
#guard heldPlanEvents hp_14k == some []

-- HP-14l: NEED-04: a copy whose nonempty opens list is rebuilt alike is the same declaring scope (one callable)
def hp_14l : Expr :=
  (.algorithmExpr (alg [] [(.algorithmExpr (alg [] [(.algorithmExpr (Algorithm.withDeclarationId (some (.shared 3)) (Algorithm.withParent (some (ScopeCtx.mk none [] [] [] [] [] none (some (.host 0)))) (alg [] [(.algorithmExpr (Algorithm.withDeclarationId (some (.shared 1)) (alg [] [] [{ (publicProp "Unused" (Algorithm.withDeclarationId (some (.shared 0)) (alg [] [] [] [.num 3]))) with identity := some (.shared 0) }] [])))] [{ (publicProp "F" (Algorithm.withDeclarationId (some (.shared 2)) (algWithParameters [{ name := "xs", kind := .collecting }] [] [] [.num 7]))) with identity := some (.shared 1) }] []))))] [publicProp "FA" (.alias none [] [] (.resolve "F"))] [])), (.algorithmExpr (alg [] [(.algorithmExpr (Algorithm.withDeclarationId (some (.shared 3)) (Algorithm.withParent (some (ScopeCtx.mk none [] [] [] [] [] none (some (.host 0)))) (alg [] [(.algorithmExpr (Algorithm.withDeclarationId (some (.shared 1)) (alg [] [] [{ (publicProp "Unused" (Algorithm.withDeclarationId (some (.shared 0)) (alg [] [] [] [.num 3]))) with identity := some (.shared 0) }] [])))] [{ (publicProp "F" (Algorithm.withDeclarationId (some (.shared 2)) (algWithParameters [{ name := "xs", kind := .collecting }] [] [] [.num 7]))) with identity := some (.shared 1) }] []))))] [publicProp "FB" (.alias none [] [] (.resolve "F"))] []))] [privateProp "P" (alg ["f", "f"] [] [] [.num 0])] [(.call (.resolve "P") [.resolve "FA", .resolve "FB"])]))
#guard obs hp_14l == "ok raw=0 n=1"
#guard structural hp_14l == some "kl-struct-v1:1:n1:0"
#guard cacheTotal hp_14l == some 0
#guard heldPlanEvents hp_14l == some []

-- HP-14m: NEED-04 control: copied empty opens lists keep equivalent owned scopes
def hp_14m : Expr :=
  (.algorithmExpr (alg [] [(.algorithmExpr (alg [] [(.algorithmExpr (Algorithm.withDeclarationId (some (.shared 1)) (Algorithm.withParent (some (ScopeCtx.mk none [] [] [] [] [] none (some (.host 0)))) (alg [] [] [{ (publicProp "F" (Algorithm.withDeclarationId (some (.shared 0)) (algWithParameters [{ name := "xs", kind := .collecting }] [] [] [.num 7]))) with identity := some (.shared 0) }] []))))] [publicProp "FA" (.alias none [] [] (.resolve "F"))] [])), (.algorithmExpr (alg [] [(.algorithmExpr (Algorithm.withDeclarationId (some (.shared 1)) (Algorithm.withParent (some (ScopeCtx.mk none [] [] [] [] [] none (some (.host 0)))) (alg [] [] [{ (publicProp "F" (Algorithm.withDeclarationId (some (.shared 0)) (algWithParameters [{ name := "xs", kind := .collecting }] [] [] [.num 7]))) with identity := some (.shared 0) }] []))))] [publicProp "FB" (.alias none [] [] (.resolve "F"))] []))] [privateProp "P" (alg ["f", "f"] [] [] [.num 0])] [(.call (.resolve "P") [.resolve "FA", .resolve "FB"])]))
#guard obs hp_14m == "ok raw=0 n=1"
#guard structural hp_14m == some "kl-struct-v1:1:n1:0"
#guard cacheTotal hp_14m == some 0
#guard heldPlanEvents hp_14m == some []

-- HP-14n: NEED-04: replacing a callable's OWN lists preserves its declaration identity
def hp_14n : Expr :=
  (.algorithmExpr (alg [] [] [privateProp "P" (alg ["f", "f"] [] [] [.num 0])] [(.call (.resolve "P") [(.algorithmExpr (Algorithm.withDeclarationId (some (.shared 1)) (alg [] [] [{ (publicProp "F" (Algorithm.withDeclarationId (some (.shared 0)) (algWithParameters [{ name := "xs", kind := .collecting }] [] [] [.num 7]))) with identity := some (.shared 0) }] []))), (.algorithmExpr (Algorithm.withDeclarationId (some (.shared 1)) (alg [] [] [{ (publicProp "F" (Algorithm.withDeclarationId (some (.shared 0)) (algWithParameters [{ name := "xs", kind := .collecting }] [] [] [.num 7]))) with identity := some (.shared 0) }] [])))])]))
#guard obs hp_14n == "ok raw=0 n=1"
#guard structural hp_14n == some "kl-struct-v1:1:n1:0"
#guard cacheTotal hp_14n == some 0
#guard heldPlanEvents hp_14n == some []

-- HP-14o: Q-19: providers under a holder and its copy with a property list rebuilt alike are one provider (7)
def hp_14o : Expr :=
  (.algorithmExpr (alg [] [(.dotCall (.resolve "A") "Lib" none), (.dotCall (.resolve "B") "Lib" none)] [privateProp "A" (Algorithm.withDeclarationId (some (.shared 2)) (Algorithm.withParent (some (ScopeCtx.mk none [] [] [] [] [] none (some (.host 0)))) (alg [] [] [{ (publicProp "Lib" (Algorithm.withDeclarationId (some (.shared 1)) (alg [] [] [{ (publicProp "F" (Algorithm.withDeclarationId (some (.shared 0)) (alg [] [] [] [.num 7]))) with identity := some (.shared 1) }] []))) with identity := some (.shared 0) }] []))), privateProp "B" (Algorithm.withDeclarationId (some (.shared 2)) (Algorithm.withParent (some (ScopeCtx.mk none [] [] [] [] [] none (some (.host 0)))) (alg [] [] [{ (publicProp "Lib" (Algorithm.withDeclarationId (some (.shared 1)) (alg [] [] [{ (publicProp "F" (Algorithm.withDeclarationId (some (.shared 0)) (alg [] [] [] [.num 7]))) with identity := some (.shared 1) }] []))) with identity := some (.shared 0) }] [])))] [.resolve "F"]))
#guard obs hp_14o == "ok raw=7 n=1"
#guard structural hp_14o == some "kl-struct-v1:1:n3:7e0"
#guard cacheEntries hp_14o "F" == some 1
#guard cacheTotal hp_14o == some 1
#guard heldPlanEvents hp_14o == some []

-- HP-14p: Q-19 control: providers under equivalent owned reconstructions share identity
def hp_14p : Expr :=
  (.algorithmExpr (alg [] [(.dotCall (.resolve "A") "Lib" none), (.dotCall (.resolve "B") "Lib" none)] [privateProp "A" (Algorithm.withDeclarationId (some (.shared 2)) (Algorithm.withParent (some (ScopeCtx.mk none [] [] [] [] [] none (some (.host 0)))) (alg [] [] [{ (publicProp "Lib" (Algorithm.withDeclarationId (some (.shared 1)) (alg [] [] [{ (publicProp "F" (Algorithm.withDeclarationId (some (.shared 0)) (alg [] [] [] [.num 7]))) with identity := some (.shared 1) }] []))) with identity := some (.shared 0) }] []))), privateProp "B" (Algorithm.withDeclarationId (some (.shared 2)) (Algorithm.withParent (some (ScopeCtx.mk none [] [] [] [] [] none (some (.host 0)))) (alg [] [] [{ (publicProp "Lib" (Algorithm.withDeclarationId (some (.shared 1)) (alg [] [] [{ (publicProp "F" (Algorithm.withDeclarationId (some (.shared 0)) (alg [] [] [] [.num 7]))) with identity := some (.shared 1) }] []))) with identity := some (.shared 0) }] [])))] [.resolve "F"]))
#guard obs hp_14p == "ok raw=7 n=1"
#guard structural hp_14p == some "kl-struct-v1:1:n3:7e0"
#guard cacheEntries hp_14p "F" == some 1
#guard cacheTotal hp_14p == some 1
#guard heldPlanEvents hp_14p == some []

-- HP-14q: shared runtime alias literal under property-free owned parents with distinct opens lists
def hp_14q : Expr :=
  (.algorithmExpr (Algorithm.withDeclarationId (some (.sharedView 8 4)) (alg [] [] [{ (privateProp "F" (Algorithm.withDeclarationId (some (.sharedView 0 0)) (alg [] [] [] [.num 7]))) with identity := some (.shared 0) }, { (privateProp "Capture" (Algorithm.withDeclarationId (some (.sharedView 1 0)) (algWithParameters [{ name := "op", kind := .metaRef }] [] [] [.param "op"]))) with identity := some (.shared 1) }, { (privateProp "R" (Algorithm.withDeclarationId (some (.sharedView 2 0)) (alg [] [] [] [(.call (.resolve "Capture") [(.call (.resolve "F") [])])]))) with identity := some (.shared 2) }] [(.algorithmExpr (Algorithm.withDeclarationId (some (.sharedView 6 2)) (Algorithm.withParent (some (ScopeCtx.mk none [] [] [{ (privateProp "F" (Algorithm.withDeclarationId (some (.sharedView 0 0)) (alg [] [] [] [.num 7]))) with identity := some (.shared 4) }, { (privateProp "Capture" (Algorithm.withDeclarationId (some (.sharedView 1 0)) (algWithParameters [{ name := "op", kind := .metaRef }] [] [] [.param "op"]))) with identity := some (.shared 5) }, { (privateProp "R" (Algorithm.withDeclarationId (some (.sharedView 2 0)) (alg [] [] [] [(.call (.resolve "Capture") [(.call (.resolve "F") [])])]))) with identity := some (.shared 6) }] [] [] none (some (.host 0)))) (alg [] [(.algorithmExpr (Algorithm.withDeclarationId (some (.sharedView 4 1)) (alg [] [] [{ (publicProp "Unused" (Algorithm.withDeclarationId (some (.sharedView 3 0)) (alg [] [] [] [.num 3]))) with identity := some (.shared 3) }] [])))] [] [(.algorithmExpr (Algorithm.withDeclarationId (some (.sharedView 5 0)) (.alias none [] [] ((.dotCall (.resolve "R") "Algorithm" none)))))])))), (.algorithmExpr (Algorithm.withDeclarationId (some (.sharedView 7 3)) (Algorithm.withParent (some (ScopeCtx.mk none [] [] [{ (privateProp "F" (Algorithm.withDeclarationId (some (.sharedView 0 0)) (alg [] [] [] [.num 7]))) with identity := some (.shared 4) }, { (privateProp "Capture" (Algorithm.withDeclarationId (some (.sharedView 1 0)) (algWithParameters [{ name := "op", kind := .metaRef }] [] [] [.param "op"]))) with identity := some (.shared 5) }, { (privateProp "R" (Algorithm.withDeclarationId (some (.sharedView 2 0)) (alg [] [] [] [(.call (.resolve "Capture") [(.call (.resolve "F") [])])]))) with identity := some (.shared 6) }] [] [] none (some (.host 0)))) (alg [] [(.algorithmExpr (Algorithm.withDeclarationId (some (.sharedView 4 1)) (alg [] [] [{ (publicProp "Unused" (Algorithm.withDeclarationId (some (.sharedView 3 0)) (alg [] [] [] [.num 3]))) with identity := some (.shared 3) }] [])))] [] [(.algorithmExpr (Algorithm.withDeclarationId (some (.sharedView 5 0)) (.alias none [] [] ((.dotCall (.resolve "R") "Algorithm" none)))))]))))])))
#guard obs hp_14q == "ok raw=S[7, 7] n=2"
#guard structural hp_14q == some "kl-struct-v1:2:n3:7e0s2:0,0,;"
#guard cacheEntries hp_14q "F" == some 1
#guard cacheEntries hp_14q "R" == some 1
#guard cacheTotal hp_14q == some 2
#guard heldPlanEvents hp_14q == some []

-- HP-14r: shared runtime alias literal under property-free owned parents sharing their opens list: two declarations, keyed apart as in HP-14q
def hp_14r : Expr :=
  (.algorithmExpr (Algorithm.withDeclarationId (some (.sharedView 8 4)) (alg [] [] [{ (privateProp "F" (Algorithm.withDeclarationId (some (.sharedView 0 0)) (alg [] [] [] [.num 7]))) with identity := some (.shared 0) }, { (privateProp "Capture" (Algorithm.withDeclarationId (some (.sharedView 1 0)) (algWithParameters [{ name := "op", kind := .metaRef }] [] [] [.param "op"]))) with identity := some (.shared 1) }, { (privateProp "R" (Algorithm.withDeclarationId (some (.sharedView 2 0)) (alg [] [] [] [(.call (.resolve "Capture") [(.call (.resolve "F") [])])]))) with identity := some (.shared 2) }] [(.algorithmExpr (Algorithm.withDeclarationId (some (.sharedView 6 2)) (Algorithm.withParent (some (ScopeCtx.mk none [] [] [{ (privateProp "F" (Algorithm.withDeclarationId (some (.sharedView 0 0)) (alg [] [] [] [.num 7]))) with identity := some (.shared 4) }, { (privateProp "Capture" (Algorithm.withDeclarationId (some (.sharedView 1 0)) (algWithParameters [{ name := "op", kind := .metaRef }] [] [] [.param "op"]))) with identity := some (.shared 5) }, { (privateProp "R" (Algorithm.withDeclarationId (some (.sharedView 2 0)) (alg [] [] [] [(.call (.resolve "Capture") [(.call (.resolve "F") [])])]))) with identity := some (.shared 6) }] [] [] none (some (.host 0)))) (alg [] [(.algorithmExpr (Algorithm.withDeclarationId (some (.sharedView 4 1)) (alg [] [] [{ (publicProp "Unused" (Algorithm.withDeclarationId (some (.sharedView 3 0)) (alg [] [] [] [.num 3]))) with identity := some (.shared 3) }] [])))] [] [(.algorithmExpr (Algorithm.withDeclarationId (some (.sharedView 5 0)) (.alias none [] [] ((.dotCall (.resolve "R") "Algorithm" none)))))])))), (.algorithmExpr (Algorithm.withDeclarationId (some (.sharedView 7 3)) (Algorithm.withParent (some (ScopeCtx.mk none [] [] [{ (privateProp "F" (Algorithm.withDeclarationId (some (.sharedView 0 0)) (alg [] [] [] [.num 7]))) with identity := some (.shared 4) }, { (privateProp "Capture" (Algorithm.withDeclarationId (some (.sharedView 1 0)) (algWithParameters [{ name := "op", kind := .metaRef }] [] [] [.param "op"]))) with identity := some (.shared 5) }, { (privateProp "R" (Algorithm.withDeclarationId (some (.sharedView 2 0)) (alg [] [] [] [(.call (.resolve "Capture") [(.call (.resolve "F") [])])]))) with identity := some (.shared 6) }] [] [] none (some (.host 0)))) (alg [] [(.algorithmExpr (Algorithm.withDeclarationId (some (.sharedView 4 1)) (alg [] [] [{ (publicProp "Unused" (Algorithm.withDeclarationId (some (.sharedView 3 0)) (alg [] [] [] [.num 3]))) with identity := some (.shared 3) }] [])))] [] [(.algorithmExpr (Algorithm.withDeclarationId (some (.sharedView 5 0)) (.alias none [] [] ((.dotCall (.resolve "R") "Algorithm" none)))))]))))])))
#guard obs hp_14r == "ok raw=S[7, 7] n=2"
#guard structural hp_14r == some "kl-struct-v1:2:n3:7e0s2:0,0,;"
#guard cacheEntries hp_14r "F" == some 1
#guard cacheEntries hp_14r "R" == some 1
#guard cacheTotal hp_14r == some 2
#guard heldPlanEvents hp_14r == some []

-- HP-14s: NEED-04: one shared block as an open target and a property is two callables
def hp_14s : Expr :=
  (.algorithmExpr (alg [] [(.algorithmExpr (Algorithm.withDeclarationId (some (.shared 1)) (alg [] [] [{ (publicProp "F" (Algorithm.withDeclarationId (some (.shared 0)) (alg ["x"] [] [] [.param "x"]))) with identity := some (.shared 0) }] [])))] [publicProp "N" (Algorithm.withDeclarationId (some (.shared 1)) (alg [] [] [{ (publicProp "F" (Algorithm.withDeclarationId (some (.shared 0)) (alg ["x"] [] [] [.param "x"]))) with identity := some (.shared 1) }] [])), privateProp "P" (alg ["f", "f", "f"] [] [] [.num 0])] [(.call (.resolve "P") [.resolve "F", (.dotCall (.resolve "N") "F" none), .resolve "F"])]))
#guard obs hp_14s == "err type"
#guard cacheTotal hp_14s == some 0
#guard heldPlanEvents hp_14s == some []

-- HP-14t: NEED-04: one block under two host levels and the prelude, at one depth, is three callables
def hp_14t : Expr :=
  (.algorithmExpr (alg [] [] [publicProp "P" (alg [] [(.algorithmExpr (Algorithm.withDeclarationId (some (.shared 1)) (Algorithm.withParent (some (ScopeCtx.mk none [] [] [] [] [] none (some (.host 0)))) (alg [] [] [{ (publicProp "F" (Algorithm.withDeclarationId (some (.shared 0)) (alg ["x"] [] [] [.param "x"]))) with identity := some (.shared 0) }] []))))] [publicProp "G" (.alias none [] [] (.resolve "F"))] []), publicProp "Q" (alg [] [(.algorithmExpr (Algorithm.withDeclarationId (some (.shared 1)) (alg [] [] [{ (publicProp "F" (Algorithm.withDeclarationId (some (.shared 0)) (alg ["x"] [] [] [.param "x"]))) with identity := some (.shared 1) }] [])))] [publicProp "G" (.alias none [] [] (.resolve "F"))] []), publicProp "R" (alg [] [(.algorithmExpr (Algorithm.withDeclarationId (some (.shared 1)) (Algorithm.withParent (some (ScopeCtx.mk none [] [] [] [] [] none (some (.host 1)))) (alg [] [] [{ (publicProp "F" (Algorithm.withDeclarationId (some (.shared 0)) (alg ["x"] [] [] [.param "x"]))) with identity := some (.shared 2) }] []))))] [publicProp "G" (.alias none [] [] (.resolve "F"))] []), privateProp "Same" (alg ["f", "f", "f"] [] [] [.num 0])] [(.call (.resolve "Same") [(.dotCall (.resolve "P") "G" none), (.dotCall (.resolve "Q") "G" none), (.dotCall (.resolve "R") "G" none)])]))
#guard obs hp_14t == "err type"
#guard cacheTotal hp_14t == some 0
#guard heldPlanEvents hp_14t == some []

-- HP-14u: Q-19: one declaration under two DISTINCT empty host levels, interleaved with another provider and a repeat, stays two providers
def hp_14u : Expr :=
  (.algorithmExpr (alg [] [(.algorithmExpr (Algorithm.withDeclarationId (some (.shared 1)) (Algorithm.withParent (some (ScopeCtx.mk none [] [] [] [] [] none (some (.host 0)))) (alg [] [] [{ (publicProp "F" (Algorithm.withDeclarationId (some (.shared 0)) (alg [] [] [] [.num 7]))) with identity := some (.shared 0) }] [])))), (.algorithmExpr (alg [] [] [publicProp "G" (alg [] [] [] [.num 9])] [])), (.algorithmExpr (Algorithm.withDeclarationId (some (.shared 1)) (Algorithm.withParent (some (ScopeCtx.mk none [] [] [] [] [] none (some (.host 1)))) (alg [] [] [{ (publicProp "F" (Algorithm.withDeclarationId (some (.shared 0)) (alg [] [] [] [.num 7]))) with identity := some (.shared 1) }] [])))), (.algorithmExpr (Algorithm.withDeclarationId (some (.shared 1)) (Algorithm.withParent (some (ScopeCtx.mk none [] [] [] [] [] none (some (.host 0)))) (alg [] [] [{ (publicProp "F" (Algorithm.withDeclarationId (some (.shared 0)) (alg [] [] [] [.num 7]))) with identity := some (.shared 0) }] []))))] [] [(.binary .add (.resolve "F") (.resolve "G"))]))
#guard obs hp_14u == "err ambiguousOpen"
#guard errorObs hp_14u == .matched (some { kind := "ambiguousOpen", names := ["F"], counts := [] })
#guard cacheTotal hp_14u == some 0
#guard heldPlanEvents hp_14u == some []

-- HP-14v: Q-19 control: the same interleaving under ONE empty host level object is one provider of F
def hp_14v : Expr :=
  (.algorithmExpr (alg [] [(.algorithmExpr (Algorithm.withDeclarationId (some (.shared 1)) (Algorithm.withParent (some (ScopeCtx.mk none [] [] [] [] [] none (some (.host 0)))) (alg [] [] [{ (publicProp "F" (Algorithm.withDeclarationId (some (.shared 0)) (alg [] [] [] [.num 7]))) with identity := some (.shared 0) }] [])))), (.algorithmExpr (alg [] [] [publicProp "G" (alg [] [] [] [.num 9])] [])), (.algorithmExpr (Algorithm.withDeclarationId (some (.shared 1)) (Algorithm.withParent (some (ScopeCtx.mk none [] [] [] [] [] none (some (.host 0)))) (alg [] [] [{ (publicProp "F" (Algorithm.withDeclarationId (some (.shared 0)) (alg [] [] [] [.num 7]))) with identity := some (.shared 0) }] [])))), (.algorithmExpr (Algorithm.withDeclarationId (some (.shared 1)) (Algorithm.withParent (some (ScopeCtx.mk none [] [] [] [] [] none (some (.host 0)))) (alg [] [] [{ (publicProp "F" (Algorithm.withDeclarationId (some (.shared 0)) (alg [] [] [] [.num 7]))) with identity := some (.shared 0) }] []))))] [] [(.binary .add (.resolve "F") (.resolve "G"))]))
#guard obs hp_14v == "ok raw=16 n=1"
#guard structural hp_14v == some "kl-struct-v1:1:n4:16e0"
#guard cacheEntries hp_14v "F" == some 1
#guard cacheEntries hp_14v "G" == some 1
#guard cacheTotal hp_14v == some 2
#guard heldPlanEvents hp_14v == some []

-- HP-15a: a deconstruction helper copied over another argument, copy read first (H04)
def hp_15a : Expr :=
  (.algorithmExpr (alg [] [] [privateProp "$deconstruct$0" (alg [] [] [] [(.capture [.num 1, .num 2])]), privateProp "a" (Algorithm.withDeclarationId (some (.shared 1)) (alg [] [] [] [(.call (.algorithmExpr (Algorithm.withDeclarationId (some (.shared 0)) (algWithParameterPatterns [.unpacking [.capture { name := "a" }, .capture { name := "b" }]] [] [] [.param "a"]))) [.resolve "$deconstruct$0"])])), privateProp "b" (alg [] [] [] [(.call (.algorithmExpr (algWithParameterPatterns [.unpacking [.capture { name := "a" }, .capture { name := "b" }]] [] [] [.param "b"])) [.resolve "$deconstruct$0"])]), privateProp "q" (alg [] [] [] [(.capture [.num 7, .num 8])]), privateProp "c" (Algorithm.withDeclarationId (some (.shared 1)) (alg [] [] [] [(.call (.algorithmExpr (Algorithm.withDeclarationId (some (.shared 0)) (algWithParameterPatterns [.unpacking [.capture { name := "a" }, .capture { name := "b" }]] [] [] [.param "a"]))) [.resolve "q"])]))] [.resolve "c", .resolve "a"]))
#guard obs hp_15a == "err illegalInEval"
#guard cacheEntries hp_15a "a" == some 0
#guard cacheEntries hp_15a "c" == some 0
#guard cacheTotal hp_15a == some 0
#guard heldPlanEvents hp_15a == some []

-- HP-15b: a deconstruction helper copied over another argument, original read first (H05)
def hp_15b : Expr :=
  (.algorithmExpr (alg [] [] [privateProp "$deconstruct$0" (alg [] [] [] [(.capture [.num 1, .num 2])]), privateProp "a" (Algorithm.withDeclarationId (some (.shared 1)) (alg [] [] [] [(.call (.algorithmExpr (Algorithm.withDeclarationId (some (.shared 0)) (algWithParameterPatterns [.unpacking [.capture { name := "a" }, .capture { name := "b" }]] [] [] [.param "a"]))) [.resolve "$deconstruct$0"])])), privateProp "b" (alg [] [] [] [(.call (.algorithmExpr (algWithParameterPatterns [.unpacking [.capture { name := "a" }, .capture { name := "b" }]] [] [] [.param "b"])) [.resolve "$deconstruct$0"])]), privateProp "q" (alg [] [] [] [(.capture [.num 7, .num 8])]), privateProp "c" (Algorithm.withDeclarationId (some (.shared 1)) (alg [] [] [] [(.call (.algorithmExpr (Algorithm.withDeclarationId (some (.shared 0)) (algWithParameterPatterns [.unpacking [.capture { name := "a" }, .capture { name := "b" }]] [] [] [.param "a"]))) [.resolve "q"])]))] [.resolve "a", .resolve "c"]))
#guard obs hp_15b == "err illegalInEval"
#guard cacheEntries hp_15b "a" == some 0
#guard cacheEntries hp_15b "c" == some 0
#guard cacheTotal hp_15b == some 0
#guard heldPlanEvents hp_15b == some []

-- HP-15c: a deconstruction helper copy with a changed unpacking pattern, copy read first (V05)
def hp_15c : Expr :=
  (.algorithmExpr (alg [] [] [privateProp "$deconstruct$0" (alg [] [] [] [(.capture [(.listLiteral [.num 1]), .num 2])]), privateProp "a" (Algorithm.withDeclarationId (some (.shared 1)) (alg [] [] [] [(.call (.algorithmExpr (Algorithm.withDeclarationId (some (.shared 0)) (algWithParameterPatterns [.unpacking [.capture { name := "a" }, .capture { name := "b" }]] [] [] [.param "a"]))) [.resolve "$deconstruct$0"])])), privateProp "b" (alg [] [] [] [(.call (.algorithmExpr (algWithParameterPatterns [.unpacking [.capture { name := "a" }, .capture { name := "b" }]] [] [] [.param "b"])) [.resolve "$deconstruct$0"])]), privateProp "c" (Algorithm.withDeclarationId (some (.shared 1)) (alg [] [] [] [(.call (.algorithmExpr (Algorithm.withDeclarationId (some (.shared 0)) (algWithParameterPatterns [.unpacking [.listValue [.capture { name := "a" }], .capture { name := "b" }]] [] [] [.param "a"]))) [.resolve "$deconstruct$0"])]))] [.resolve "c", .resolve "a"]))
#guard obs hp_15c == "err illegalInEval"
#guard cacheEntries hp_15c "a" == some 0
#guard cacheEntries hp_15c "c" == some 0
#guard cacheTotal hp_15c == some 0
#guard heldPlanEvents hp_15c == some []

-- HP-15d: a deconstruction helper copy with a changed unpacking pattern, original read first (V06)
def hp_15d : Expr :=
  (.algorithmExpr (alg [] [] [privateProp "$deconstruct$0" (alg [] [] [] [(.capture [(.listLiteral [.num 1]), .num 2])]), privateProp "a" (Algorithm.withDeclarationId (some (.shared 1)) (alg [] [] [] [(.call (.algorithmExpr (Algorithm.withDeclarationId (some (.shared 0)) (algWithParameterPatterns [.unpacking [.capture { name := "a" }, .capture { name := "b" }]] [] [] [.param "a"]))) [.resolve "$deconstruct$0"])])), privateProp "b" (alg [] [] [] [(.call (.algorithmExpr (algWithParameterPatterns [.unpacking [.capture { name := "a" }, .capture { name := "b" }]] [] [] [.param "b"])) [.resolve "$deconstruct$0"])]), privateProp "c" (Algorithm.withDeclarationId (some (.shared 1)) (alg [] [] [] [(.call (.algorithmExpr (Algorithm.withDeclarationId (some (.shared 0)) (algWithParameterPatterns [.unpacking [.listValue [.capture { name := "a" }], .capture { name := "b" }]] [] [] [.param "a"]))) [.resolve "$deconstruct$0"])]))] [.resolve "a", .resolve "c"]))
#guard obs hp_15d == "err illegalInEval"
#guard cacheEntries hp_15d "a" == some 0
#guard cacheEntries hp_15d "c" == some 0
#guard cacheTotal hp_15d == some 0
#guard heldPlanEvents hp_15d == some []

-- HP-15e: a deconstruction target body copied with a local shadowing source (V07)
def hp_15e : Expr :=
  (.algorithmExpr (Algorithm.withDeclarationId (some (.sharedView 5 2)) (alg [] [] [privateProp "$deconstruct$0" (Algorithm.withDeclarationId (some (.sharedView 0 0)) (alg [] [] [] [(.capture [.num 1, .num 2])])), privateProp "a" (Algorithm.withDeclarationId (some (.sharedView 2 0)) (alg [] [] [] [(.call (.algorithmExpr (Algorithm.withDeclarationId (some (.sharedView 1 0)) (algWithParameterPatterns [.unpacking [.capture { name := "a" }, .capture { name := "b" }]] [] [] [.param "a"]))) [.resolve "$deconstruct$0"])])), privateProp "b" (Algorithm.withDeclarationId (some (.sharedView 4 0)) (alg [] [] [] [(.call (.algorithmExpr (Algorithm.withDeclarationId (some (.sharedView 3 0)) (algWithParameterPatterns [.unpacking [.capture { name := "a" }, .capture { name := "b" }]] [] [] [.param "b"]))) [.resolve "$deconstruct$0"])])), privateProp "c" (Algorithm.withDeclarationId (some (.sharedView 2 1)) (alg [] [] [privateProp "$deconstruct$0" (Algorithm.withDeclarationId (some (.sharedView 0 0)) (alg [] [] [] [.num 7, .num 8]))] [(.call (.algorithmExpr (Algorithm.withDeclarationId (some (.sharedView 1 0)) (algWithParameterPatterns [.unpacking [.capture { name := "a" }, .capture { name := "b" }]] [] [] [.param "a"]))) [.resolve "$deconstruct$0"])]))] [.resolve "a", .resolve "c"])))
#guard obs hp_15e == "err illegalInEval"
#guard cacheEntries hp_15e "a" == some 0
#guard cacheEntries hp_15e "c" == some 0
#guard cacheTotal hp_15e == some 0
#guard heldPlanEvents hp_15e == some []

-- HP-15f: HP-15a with the changed target body constructed anew (H04-NEW)
def hp_15f : Expr :=
  (.algorithmExpr (alg [] [] [privateProp "$deconstruct$0" (alg [] [] [] [(.capture [.num 1, .num 2])]), privateProp "a" (alg [] [] [] [(.call (.algorithmExpr (Algorithm.withDeclarationId (some (.shared 0)) (algWithParameterPatterns [.unpacking [.capture { name := "a" }, .capture { name := "b" }]] [] [] [.param "a"]))) [.resolve "$deconstruct$0"])]), privateProp "b" (alg [] [] [] [(.call (.algorithmExpr (algWithParameterPatterns [.unpacking [.capture { name := "a" }, .capture { name := "b" }]] [] [] [.param "b"])) [.resolve "$deconstruct$0"])]), privateProp "q" (alg [] [] [] [(.capture [.num 7, .num 8])]), privateProp "c" (alg [] [] [] [(.call (.algorithmExpr (Algorithm.withDeclarationId (some (.shared 0)) (algWithParameterPatterns [.unpacking [.capture { name := "a" }, .capture { name := "b" }]] [] [] [.param "a"]))) [.resolve "q"])])] [.resolve "c", .resolve "a"]))
#guard obs hp_15f == "ok raw=S[7, 1] n=2"
#guard structural hp_15f == some "kl-struct-v1:3:n3:7e0n3:1e0s2:0,1,;"
#guard cacheEntries hp_15f "$deconstruct$0" == some 1
#guard cacheEntries hp_15f "a" == some 1
#guard cacheEntries hp_15f "c" == some 1
#guard cacheEntries hp_15f "q" == some 1
#guard cacheTotal hp_15f == some 4
#guard heldPlanEvents hp_15f == some []

-- HP-15g: HP-15b with the changed target body constructed anew (H05-NEW)
def hp_15g : Expr :=
  (.algorithmExpr (alg [] [] [privateProp "$deconstruct$0" (alg [] [] [] [(.capture [.num 1, .num 2])]), privateProp "a" (alg [] [] [] [(.call (.algorithmExpr (Algorithm.withDeclarationId (some (.shared 0)) (algWithParameterPatterns [.unpacking [.capture { name := "a" }, .capture { name := "b" }]] [] [] [.param "a"]))) [.resolve "$deconstruct$0"])]), privateProp "b" (alg [] [] [] [(.call (.algorithmExpr (algWithParameterPatterns [.unpacking [.capture { name := "a" }, .capture { name := "b" }]] [] [] [.param "b"])) [.resolve "$deconstruct$0"])]), privateProp "q" (alg [] [] [] [(.capture [.num 7, .num 8])]), privateProp "c" (alg [] [] [] [(.call (.algorithmExpr (Algorithm.withDeclarationId (some (.shared 0)) (algWithParameterPatterns [.unpacking [.capture { name := "a" }, .capture { name := "b" }]] [] [] [.param "a"]))) [.resolve "q"])])] [.resolve "a", .resolve "c"]))
#guard obs hp_15g == "ok raw=S[1, 7] n=2"
#guard structural hp_15g == some "kl-struct-v1:3:n3:1e0n3:7e0s2:0,1,;"
#guard cacheEntries hp_15g "$deconstruct$0" == some 1
#guard cacheEntries hp_15g "a" == some 1
#guard cacheEntries hp_15g "c" == some 1
#guard cacheEntries hp_15g "q" == some 1
#guard cacheTotal hp_15g == some 4
#guard heldPlanEvents hp_15g == some []

-- HP-15h: HP-15c with the changed helper and its caller constructed anew (V05-NEW)
def hp_15h : Expr :=
  (.algorithmExpr (alg [] [] [privateProp "$deconstruct$0" (alg [] [] [] [(.capture [(.listLiteral [.num 1]), .num 2])]), privateProp "a" (alg [] [] [] [(.call (.algorithmExpr (algWithParameterPatterns [.unpacking [.capture { name := "a" }, .capture { name := "b" }]] [] [] [.param "a"])) [.resolve "$deconstruct$0"])]), privateProp "b" (alg [] [] [] [(.call (.algorithmExpr (algWithParameterPatterns [.unpacking [.capture { name := "a" }, .capture { name := "b" }]] [] [] [.param "b"])) [.resolve "$deconstruct$0"])]), privateProp "c" (alg [] [] [] [(.call (.algorithmExpr (algWithParameterPatterns [.unpacking [.listValue [.capture { name := "a" }], .capture { name := "b" }]] [] [] [.param "a"])) [.resolve "$deconstruct$0"])])] [.resolve "c", .resolve "a"]))
#guard obs hp_15h == "ok raw=S[1, L[1]] n=2"
#guard structural hp_15h == some "kl-struct-v1:3:n3:1e0l1:0,;s2:0,1,;"
#guard cacheEntries hp_15h "$deconstruct$0" == some 1
#guard cacheEntries hp_15h "a" == some 1
#guard cacheEntries hp_15h "c" == some 1
#guard cacheTotal hp_15h == some 3
#guard heldPlanEvents hp_15h == some []

-- HP-15i: HP-15d with the changed helper and its caller constructed anew (V06-NEW)
def hp_15i : Expr :=
  (.algorithmExpr (alg [] [] [privateProp "$deconstruct$0" (alg [] [] [] [(.capture [(.listLiteral [.num 1]), .num 2])]), privateProp "a" (alg [] [] [] [(.call (.algorithmExpr (algWithParameterPatterns [.unpacking [.capture { name := "a" }, .capture { name := "b" }]] [] [] [.param "a"])) [.resolve "$deconstruct$0"])]), privateProp "b" (alg [] [] [] [(.call (.algorithmExpr (algWithParameterPatterns [.unpacking [.capture { name := "a" }, .capture { name := "b" }]] [] [] [.param "b"])) [.resolve "$deconstruct$0"])]), privateProp "c" (alg [] [] [] [(.call (.algorithmExpr (algWithParameterPatterns [.unpacking [.listValue [.capture { name := "a" }], .capture { name := "b" }]] [] [] [.param "a"])) [.resolve "$deconstruct$0"])])] [.resolve "a", .resolve "c"]))
#guard obs hp_15i == "ok raw=S[L[1], 1] n=2"
#guard structural hp_15i == some "kl-struct-v1:3:n3:1e0l1:0,;s2:1,0,;"
#guard cacheEntries hp_15i "$deconstruct$0" == some 1
#guard cacheEntries hp_15i "a" == some 1
#guard cacheEntries hp_15i "c" == some 1
#guard cacheTotal hp_15i == some 3
#guard heldPlanEvents hp_15i == some []

-- HP-15j: HP-15e with the local shadowing source constructed anew (V07-NEW)
def hp_15j : Expr :=
  (.algorithmExpr (alg [] [] [privateProp "$deconstruct$0" (alg [] [] [] [(.capture [.num 1, .num 2])]), privateProp "a" (alg [] [] [] [(.call (.algorithmExpr (Algorithm.withDeclarationId (some (.shared 0)) (algWithParameterPatterns [.unpacking [.capture { name := "a" }, .capture { name := "b" }]] [] [] [.param "a"]))) [.resolve "$deconstruct$0"])]), privateProp "b" (alg [] [] [] [(.call (.algorithmExpr (algWithParameterPatterns [.unpacking [.capture { name := "a" }, .capture { name := "b" }]] [] [] [.param "b"])) [.resolve "$deconstruct$0"])]), privateProp "c" (alg [] [] [privateProp "$deconstruct$0" (alg [] [] [] [.num 7, .num 8])] [(.call (.algorithmExpr (Algorithm.withDeclarationId (some (.shared 0)) (algWithParameterPatterns [.unpacking [.capture { name := "a" }, .capture { name := "b" }]] [] [] [.param "a"]))) [.resolve "$deconstruct$0"])])] [.resolve "a", .resolve "c"]))
#guard obs hp_15j == "ok raw=S[1, 7] n=2"
#guard structural hp_15j == some "kl-struct-v1:3:n3:1e0n3:7e0s2:0,1,;"
#guard cacheEntries hp_15j "$deconstruct$0" == some 2
#guard cacheEntries hp_15j "a" == some 1
#guard cacheEntries hp_15j "c" == some 1
#guard cacheTotal hp_15j == some 4
#guard heldPlanEvents hp_15j == some []

-- HP-16a: a run that fails after X = 7 was published keeps the entry (rows X, 1 / 0)
def hp_16a : Expr :=
  (.algorithmExpr (alg [] [] [privateProp "X" (alg [] [] [] [.num 7])] [.resolve "X", (.binary .div (.num 1) (.num 0))]))
#guard obs hp_16a == "err div0"
#guard errorObs hp_16a == .matched (some { kind := "div0", names := [], counts := [] })
#guard cacheEntries hp_16a "X" == some 1
#guard cacheTotal hp_16a == some 1
#guard heldPlanEvents hp_16a == some []

-- HP-16b: a failing host property and the failing owner reading it publish nothing
def hp_16b : Expr :=
  (.algorithmExpr (alg [] [(.algorithmExpr (Algorithm.withParent (some (ScopeCtx.mk none [] [] [privateProp "P" (alg [] [] [] [(.binary .div (.num 1) (.num 0))])] [] [] none (some (.host 0)))) (alg [] [] [publicProp "Run" (alg [] [] [] [.resolve "P"])] [])))] [] [.resolve "Run"]))
#guard obs hp_16b == "err div0"
#guard errorObs hp_16b == .matched (some { kind := "div0", names := [], counts := [] })
#guard cacheEntries hp_16b "P" == some 0
#guard cacheEntries hp_16b "Run" == some 0
#guard cacheTotal hp_16b == some 0
#guard heldPlanEvents hp_16b == some []

-- HP-16c: a failed owner publishes nothing while its host dependency P stays published
def hp_16c : Expr :=
  (.algorithmExpr (alg [] [(.algorithmExpr (Algorithm.withParent (some (ScopeCtx.mk none [] [] [privateProp "P" (alg [] [] [] [.num 7])] [] [] none (some (.host 0)))) (alg [] [] [publicProp "Run" (alg [] [] [] [.resolve "P", (.binary .div (.num 1) (.num 0))])] [])))] [] [.resolve "Run"]))
#guard obs hp_16c == "err div0"
#guard errorObs hp_16c == .matched (some { kind := "div0", names := [], counts := [] })
#guard cacheEntries hp_16c "P" == some 1
#guard cacheEntries hp_16c "Run" == some 0
#guard cacheTotal hp_16c == some 1
#guard heldPlanEvents hp_16c == some []

-- HP-17a: KL-07: a host property holding the list of the two strings a and b
def hp_17a : Expr :=
  (.algorithmExpr (alg [] [(.algorithmExpr (Algorithm.withParent (some (ScopeCtx.mk none [] [] [privateProp "P" (alg [] [] [] [(.listLiteral [.stringLiteral "a", .stringLiteral "b"])])] [] [] none (some (.host 0)))) (alg [] [] [publicProp "Run" (alg [] [] [] [.resolve "P"])] [])))] [] [.resolve "Run"]))
#guard obs hp_17a == "ok raw=L['a', 'b'] n=1"
#guard structural hp_17a == some "kl-struct-v1:3:t1:at1:bl2:0,1,;"
#guard cacheEntries hp_17a "P" == some 1
#guard cacheEntries hp_17a "Run" == some 1
#guard cacheTotal hp_17a == some 2
#guard heldPlanEvents hp_17a == some []

-- HP-17b: KL-07: a host property holding the list of the ONE host-built string a', 'b
def hp_17b : Expr :=
  (.algorithmExpr (alg [] [(.algorithmExpr (Algorithm.withParent (some (ScopeCtx.mk none [] [] [privateProp "P" (alg [] [] [] [(.listLiteral [.stringLiteral "a', 'b"])])] [] [] none (some (.host 0)))) (alg [] [] [publicProp "Run" (alg [] [] [] [.resolve "P"])] [])))] [] [.resolve "Run"]))
#guard obs hp_17b == "ok raw=L['a', 'b'] n=1"
#guard structural hp_17b == some "kl-struct-v1:2:t6:a', 'bl1:0,;"
#guard cacheEntries hp_17b "P" == some 1
#guard cacheEntries hp_17b "Run" == some 1
#guard cacheTotal hp_17b == some 2
#guard heldPlanEvents hp_17b == some []

-- HP-18a: an exported host property reading a name it does not bind is refused, whoever reads it
def hp_18a : Expr :=
  (.algorithmExpr (alg [] [(.algorithmExpr (Algorithm.withParent (some (ScopeCtx.mk none [] [] [privateProp "P" (alg [] [] [] [.param "x"])] [] [] none (some (.host 0)))) (alg [] [] [publicProp "Run" (alg [] [] [] [(.call (.resolve "G") [.num 1]), (.call (.resolve "G") [.num 2])]), publicProp "G" (alg ["x"] [] [] [.resolve "P"])] [])))] [] [.resolve "Run"]))
#guard obs hp_18a == "err unknownName"
#guard errorObs hp_18a == .matched (some { kind := "unknownName", names := ["x"], counts := [] })
#guard cacheEntries hp_18a "P" == some 0
#guard cacheTotal hp_18a == some 0
#guard heldPlanEvents hp_18a == some []

-- HP-18b: the same exported property declared by the evaluator-owned block is refused
def hp_18b : Expr :=
  (.algorithmExpr (alg [] [(.algorithmExpr (Algorithm.withParent (some (ScopeCtx.mk none [] [] [] [] [] none (some (.host 0)))) (alg [] [] [publicProp "Run" (alg [] [] [] [(.call (.resolve "G") [.num 1]), (.call (.resolve "G") [.num 2])]), publicProp "G" (alg ["x"] [] [] [.resolve "P"]), privateProp "P" (alg [] [] [] [.param "x"])] [])))] [] [.resolve "Run"]))
#guard obs hp_18b == "err unknownName"
#guard errorObs hp_18b == .matched (some { kind := "unknownName", names := ["x"], counts := [] })
#guard cacheEntries hp_18b "P" == some 0
#guard cacheTotal hp_18b == some 0
#guard heldPlanEvents hp_18b == some []

-- HP-18c: a local-only host property reading a parameter its unactivated host level names is refused
def hp_18c : Expr :=
  (.algorithmExpr (alg [] [(.algorithmExpr (Algorithm.withParent (some (ScopeCtx.mk none ["x"] [] [privateLocalProp "P" (.localCapturedAncestorParams ["x"]) (alg [] [] [] [.param "x"])] [] [] none (some (.host 0)))) (alg [] [] [publicProp "Run" (alg [] [] [] [(.call (.resolve "G") [.num 1]), (.call (.resolve "G") [.num 2])]), publicProp "G" (alg ["x"] [] [] [.resolve "P"])] [])))] [] [.resolve "Run"]))
#guard obs hp_18c == "err unknownName"
#guard errorObs hp_18c == .matched (some { kind := "unknownName", names := ["x"], counts := [] })
#guard cacheEntries hp_18c "P" == some 0
#guard cacheTotal hp_18c == some 0
#guard heldPlanEvents hp_18c == some []

-- HP-18d: a falsely exported P = y * 10 is refused in ONE call (formerly 10)
def hp_18d : Expr :=
  (.algorithmExpr (alg [] [(.algorithmExpr (Algorithm.withParent (some (ScopeCtx.mk none [] [] [publicProp "F" (alg ["y"] [] [privateProp "P" (alg [] [] [] [(.binary .mul (.param "y") (.num 10))])] [.resolve "P"])] [] [] none (some (.host 0)))) (alg [] [] [publicProp "Run" (alg [] [] [] [(.call (.resolve "F") [.num 1])])] [])))] [] [.resolve "Run"]))
#guard obs hp_18d == "err unknownName"
#guard errorObs hp_18d == .matched (some { kind := "unknownName", names := ["y"], counts := [] })
#guard cacheEntries hp_18d "P" == some 0
#guard cacheTotal hp_18d == some 0
#guard heldPlanEvents hp_18d == some []

-- HP-18e: the same P is refused in TWO calls (formerly S[10, 10]: the first call's value twice)
def hp_18e : Expr :=
  (.algorithmExpr (alg [] [(.algorithmExpr (Algorithm.withParent (some (ScopeCtx.mk none [] [] [publicProp "F" (alg ["y"] [] [privateProp "P" (alg [] [] [] [(.binary .mul (.param "y") (.num 10))])] [.resolve "P"])] [] [] none (some (.host 0)))) (alg [] [] [publicProp "Run" (alg [] [] [] [(.call (.resolve "F") [.num 1]), (.call (.resolve "F") [.num 2])])] [])))] [] [.resolve "Run"]))
#guard obs hp_18e == "err unknownName"
#guard errorObs hp_18e == .matched (some { kind := "unknownName", names := ["y"], counts := [] })
#guard cacheEntries hp_18e "P" == some 0
#guard cacheTotal hp_18e == some 0
#guard heldPlanEvents hp_18e == some []

-- HP-18f: an explicit P() of the falsely exported P is refused (formerly it published the first call's value)
def hp_18f : Expr :=
  (.algorithmExpr (alg [] [(.algorithmExpr (Algorithm.withParent (some (ScopeCtx.mk none [] [] [publicProp "F" (alg ["y"] [] [privateProp "P" (alg [] [] [] [(.binary .mul (.param "y") (.num 10))])] [(.binary .add (.call (.resolve "P") []) (.resolve "P"))])] [] [] none (some (.host 0)))) (alg [] [] [publicProp "Run" (alg [] [] [] [(.call (.resolve "F") [.num 1]), (.call (.resolve "F") [.num 2])])] [])))] [] [.resolve "Run"]))
#guard obs hp_18f == "err unknownName"
#guard errorObs hp_18f == .matched (some { kind := "unknownName", names := ["y"], counts := [] })
#guard cacheEntries hp_18f "P" == some 0
#guard cacheTotal hp_18f == some 0
#guard heldPlanEvents hp_18f == some []

-- HP-18g: a falsely exported P navigating a local-only member is refused when the owner's call comes first (formerly S[10, 10])
def hp_18g : Expr :=
  (.algorithmExpr (alg [] [(.algorithmExpr (Algorithm.withParent (some (ScopeCtx.mk none [] [] [publicProp "F" (alg ["y"] [] [privateProp "Box" (alg [] [] [publicLocalProp "Q" (.localCapturedAncestorParams ["y"]) (alg [] [] [] [(.binary .mul (.param "y") (.num 10))])] []), privateProp "P" (alg [] [] [] [(.binary .add (.dotCall (.resolve "Box") "Q" none) (.num 0))])] [.resolve "P"])] [] [] none (some (.host 0)))) (alg [] [] [publicProp "Run" (alg [] [] [] [(.call (.resolve "F") [.num 1]), (.dotCall (.resolve "F") "P" none)])] [])))] [] [.resolve "Run"]))
#guard obs hp_18g == "err localOnlyProperty"
#guard errorObs hp_18g == .matched (some { kind := "localOnlyProperty", names := ["Q", "captured"], counts := [] })
#guard cacheEntries hp_18g "P" == some 0
#guard cacheEntries hp_18g "Q" == some 0
#guard cacheTotal hp_18g == some 0
#guard heldPlanEvents hp_18g == some []

-- HP-18h: the same navigation is refused when the outside read comes first
def hp_18h : Expr :=
  (.algorithmExpr (alg [] [(.algorithmExpr (Algorithm.withParent (some (ScopeCtx.mk none [] [] [publicProp "F" (alg ["y"] [] [privateProp "Box" (alg [] [] [publicLocalProp "Q" (.localCapturedAncestorParams ["y"]) (alg [] [] [] [(.binary .mul (.param "y") (.num 10))])] []), privateProp "P" (alg [] [] [] [(.binary .add (.dotCall (.resolve "Box") "Q" none) (.num 0))])] [.resolve "P"])] [] [] none (some (.host 0)))) (alg [] [] [publicProp "Run" (alg [] [] [] [(.dotCall (.resolve "F") "P" none), (.call (.resolve "F") [.num 1])])] [])))] [] [.resolve "Run"]))
#guard obs hp_18h == "err localOnlyProperty"
#guard errorObs hp_18h == .matched (some { kind := "localOnlyProperty", names := ["Q", "captured"], counts := [] })
#guard cacheEntries hp_18h "P" == some 0
#guard cacheEntries hp_18h "Q" == some 0
#guard cacheTotal hp_18h == some 0
#guard heldPlanEvents hp_18h == some []

-- HP-18i: a falsely exported P reading an ESTABLISHED local-only entry is refused (formerly S[21, 31])
def hp_18i : Expr :=
  (.algorithmExpr (alg [] [(.algorithmExpr (Algorithm.withParent (some (ScopeCtx.mk none [] [] [publicProp "F" (alg ["y"] [] [privateLocalProp "L" (.localCapturedAncestorParams ["y"]) (alg [] [] [] [(.binary .mul (.param "y") (.num 10))]), privateProp "P" (alg [] [] [] [(.binary .add (.resolve "L") (.num 1))])] [(.binary .add (.resolve "L") (.resolve "P"))])] [] [] none (some (.host 0)))) (alg [] [] [publicProp "Run" (alg [] [] [] [(.call (.resolve "F") [.num 1]), (.call (.resolve "F") [.num 2])])] [])))] [] [.resolve "Run"]))
#guard obs hp_18i == "err localOnlyProperty"
#guard errorObs hp_18i == .matched (some { kind := "localOnlyProperty", names := ["L", "captured"], counts := [] })
#guard cacheEntries hp_18i "L" == some 1
#guard cacheEntries hp_18i "P" == some 0
#guard cacheTotal hp_18i == some 1
#guard heldPlanEvents hp_18i == some []

-- HP-18j: control: the same P declared local-only keeps one value per call
def hp_18j : Expr :=
  (.algorithmExpr (alg [] [(.algorithmExpr (Algorithm.withParent (some (ScopeCtx.mk none [] [] [publicProp "F" (alg ["y"] [] [privateLocalProp "P" (.localCapturedAncestorParams ["y"]) (alg [] [] [] [(.binary .mul (.param "y") (.num 10))])] [.resolve "P"])] [] [] none (some (.host 0)))) (alg [] [] [publicProp "Run" (alg [] [] [] [(.call (.resolve "F") [.num 1]), (.call (.resolve "F") [.num 2])])] [])))] [] [.resolve "Run"]))
#guard obs hp_18j == "ok raw=S[10, 20] n=1"
#guard structural hp_18j == some "kl-struct-v1:3:n3:1e1n3:2e1s2:0,1,;"
#guard cacheEntries hp_18j "P" == some 2
#guard cacheEntries hp_18j "Run" == some 1
#guard cacheTotal hp_18j == some 3
#guard heldPlanEvents hp_18j == some []

-- HP-18k: control: a self-contained exported member of a called owner is evaluated once in each call of the owner
def hp_18k : Expr :=
  (.algorithmExpr (alg [] [(.algorithmExpr (Algorithm.withParent (some (ScopeCtx.mk none [] [] [publicProp "F" (alg ["y"] [] [privateProp "T" (alg [] [] [] [(.call (.algorithmExpr (Algorithm.builtin .tickBuiltin)) [])])] [(.binary .add (.resolve "T") (.param "y"))])] [] [] none (some (.host 0)))) (alg [] [] [publicProp "Run" (alg [] [] [] [(.call (.resolve "F") [.num 1]), (.call (.resolve "F") [.num 2])])] [])))] [] [.resolve "Run"]))
#guard obs hp_18k == "ok raw=S[2, 4] n=1"
#guard structural hp_18k == some "kl-struct-v1:3:n3:2e0n3:4e0s2:0,1,;"
#guard ((runCountedM hp_18k).runState EvalState.empty).2.tickCounter == 2
#guard cacheEntries hp_18k "Run" == some 1
#guard cacheEntries hp_18k "T" == some 2
#guard cacheTotal hp_18k == some 3
#guard heldPlanEvents hp_18k == some []

-- HP-18l: a falsely exported P = y(5) + 0 is refused where the parameter is INVOKED (formerly notAnAlgorithm)
def hp_18l : Expr :=
  (.algorithmExpr (alg [] [(.algorithmExpr (Algorithm.withParent (some (ScopeCtx.mk none [] [] [publicProp "Inc" (alg ["n"] [] [] [(.binary .add (.param "n") (.num 1))]), publicProp "F" (alg ["y"] [] [privateProp "P" (alg [] [] [] [(.binary .add (.call (.param "y") [.num 5]) (.num 0))])] [.resolve "P"])] [] [] none (some (.host 0)))) (alg [] [] [publicProp "Run" (alg [] [] [] [(.call (.resolve "F") [.resolve "Inc"])])] [])))] [] [.resolve "Run"]))
#guard obs hp_18l == "err unknownName"
#guard errorObs hp_18l == .matched (some { kind := "unknownName", names := ["y"], counts := [] })
#guard cacheEntries hp_18l "P" == some 0
#guard cacheTotal hp_18l == some 0
#guard heldPlanEvents hp_18l == some []

-- HP-18m: control: the same P declared local-only invokes the supplied callable
def hp_18m : Expr :=
  (.algorithmExpr (alg [] [(.algorithmExpr (Algorithm.withParent (some (ScopeCtx.mk none [] [] [publicProp "Inc" (alg ["n"] [] [] [(.binary .add (.param "n") (.num 1))]), publicProp "F" (alg ["y"] [] [privateLocalProp "P" (.localCapturedAncestorParams ["y"]) (alg [] [] [] [(.binary .add (.call (.param "y") [.num 5]) (.num 0))])] [.resolve "P"])] [] [] none (some (.host 0)))) (alg [] [] [publicProp "Run" (alg [] [] [] [(.call (.resolve "F") [.resolve "Inc"])])] [])))] [] [.resolve "Run"]))
#guard obs hp_18m == "ok raw=6 n=1"
#guard structural hp_18m == some "kl-struct-v1:1:n3:6e0"
#guard cacheEntries hp_18m "P" == some 1
#guard cacheEntries hp_18m "Run" == some 1
#guard cacheTotal hp_18m == some 2
#guard heldPlanEvents hp_18m == some []

-- HP-18n: a falsely exported P = Ignore(y) + 0 is refused where the parameter is TRANSPORTED, although the callee ignores it (formerly 42)
def hp_18n : Expr :=
  (.algorithmExpr (alg [] [(.algorithmExpr (Algorithm.withParent (some (ScopeCtx.mk none [] [] [publicProp "Ignore" (alg ["z"] [] [] [.num 42]), publicProp "F" (alg ["y"] [] [privateProp "P" (alg [] [] [] [(.binary .add (.call (.resolve "Ignore") [.param "y"]) (.num 0))])] [.resolve "P"])] [] [] none (some (.host 0)))) (alg [] [] [publicProp "Run" (alg [] [] [] [(.call (.resolve "F") [.num 7])])] [])))] [] [.resolve "Run"]))
#guard obs hp_18n == "err unknownName"
#guard errorObs hp_18n == .matched (some { kind := "unknownName", names := ["y"], counts := [] })
#guard cacheEntries hp_18n "P" == some 0
#guard cacheTotal hp_18n == some 0
#guard heldPlanEvents hp_18n == some []

-- HP-18o: control: the same P declared local-only transports the parameter and the callee ignores it
def hp_18o : Expr :=
  (.algorithmExpr (alg [] [(.algorithmExpr (Algorithm.withParent (some (ScopeCtx.mk none [] [] [publicProp "Ignore" (alg ["z"] [] [] [.num 42]), publicProp "F" (alg ["y"] [] [privateLocalProp "P" (.localCapturedAncestorParams ["y"]) (alg [] [] [] [(.binary .add (.call (.resolve "Ignore") [.param "y"]) (.num 0))])] [.resolve "P"])] [] [] none (some (.host 0)))) (alg [] [] [publicProp "Run" (alg [] [] [] [(.call (.resolve "F") [.num 7])])] [])))] [] [.resolve "Run"]))
#guard obs hp_18o == "ok raw=42 n=1"
#guard structural hp_18o == some "kl-struct-v1:1:n4:42e0"
#guard cacheEntries hp_18o "P" == some 1
#guard cacheEntries hp_18o "Run" == some 1
#guard cacheTotal hp_18o == some 2
#guard heldPlanEvents hp_18o == some []

-- HP-18p: a static owner's parameter is refused where a navigated member INVOKES it, never the caller's same-named callable (formerly 2)
def hp_18p : Expr :=
  (.algorithmExpr (alg [] [(.algorithmExpr (Algorithm.withParent (some (ScopeCtx.mk none [] [] [publicProp "Inc" (alg ["n"] [] [] [(.binary .add (.param "n") (.num 1))]), publicProp "G" (alg ["y"] [] [publicProp "F" (alg ["n"] [] [] [(.call (.param "y") [.param "n"])])] [.num 0]), publicProp "H" (alg ["y"] [] [] [(.call (.dotCall (.resolve "G") "F" none) [.num 1])])] [] [] none (some (.host 0)))) (alg [] [] [publicProp "Run" (alg [] [] [] [(.call (.resolve "H") [.resolve "Inc"])])] [])))] [] [.resolve "Run"]))
#guard obs hp_18p == "err unknownName"
#guard errorObs hp_18p == .matched (some { kind := "unknownName", names := ["y"], counts := [] })
#guard cacheTotal hp_18p == some 0
#guard heldPlanEvents hp_18p == some []

-- HP-18q: a static owner's parameter is refused where a navigated member TRANSPORTS it (formerly 43)
def hp_18q : Expr :=
  (.algorithmExpr (alg [] [(.algorithmExpr (Algorithm.withParent (some (ScopeCtx.mk none [] [] [publicProp "Ignore" (alg ["z"] [] [] [.num 42]), publicProp "G" (alg ["y"] [] [publicProp "F" (alg ["n"] [] [] [(.binary .add (.call (.resolve "Ignore") [.param "y"]) (.param "n"))])] [.num 0]), publicProp "H" (alg ["y"] [] [] [(.call (.dotCall (.resolve "G") "F" none) [.num 1])])] [] [] none (some (.host 0)))) (alg [] [] [publicProp "Run" (alg [] [] [] [(.call (.resolve "H") [.num 7])])] [])))] [] [.resolve "Run"]))
#guard obs hp_18q == "err unknownName"
#guard errorObs hp_18q == .matched (some { kind := "unknownName", names := ["y"], counts := [] })
#guard cacheTotal hp_18q == some 0
#guard heldPlanEvents hp_18q == some []

-- HP-18r: a falsely exported P = y.string is refused at the intrinsic's receiver
def hp_18r : Expr :=
  (.algorithmExpr (alg [] [(.algorithmExpr (Algorithm.withParent (some (ScopeCtx.mk none [] [] [publicProp "F" (alg ["y"] [] [privateProp "P" (alg [] [] [] [(.dotCall (.param "y") "string" none)])] [.resolve "P"])] [] [] none (some (.host 0)))) (alg [] [] [publicProp "Run" (alg [] [] [] [(.call (.resolve "F") [.num 7])])] [])))] [] [.resolve "Run"]))
#guard obs hp_18r == "err unknownName"
#guard errorObs hp_18r == .matched (some { kind := "unknownName", names := ["y"], counts := [] })
#guard cacheEntries hp_18r "P" == some 0
#guard cacheTotal hp_18r == some 0
#guard heldPlanEvents hp_18r == some []

-- HP-18s: control: the same P declared local-only reads the receiver's text
def hp_18s : Expr :=
  (.algorithmExpr (alg [] [(.algorithmExpr (Algorithm.withParent (some (ScopeCtx.mk none [] [] [publicProp "F" (alg ["y"] [] [privateLocalProp "P" (.localCapturedAncestorParams ["y"]) (alg [] [] [] [(.dotCall (.param "y") "string" none)])] [.resolve "P"])] [] [] none (some (.host 0)))) (alg [] [] [publicProp "Run" (alg [] [] [] [(.call (.resolve "F") [.num 7])])] [])))] [] [.resolve "Run"]))
#guard obs hp_18s == "ok raw='7' n=1"
#guard structural hp_18s == some "kl-struct-v1:1:t1:7"
#guard cacheEntries hp_18s "P" == some 1
#guard cacheEntries hp_18s "Run" == some 1
#guard cacheTotal hp_18s == some 2
#guard heldPlanEvents hp_18s == some []

-- HP-18t: a falsely exported P = Inc(y*) + 0 is refused at the spread operand
def hp_18t : Expr :=
  (.algorithmExpr (alg [] [(.algorithmExpr (Algorithm.withParent (some (ScopeCtx.mk none [] [] [publicProp "Inc" (alg ["n"] [] [] [(.binary .add (.param "n") (.num 1))]), publicProp "F" (alg ["y"] [] [privateProp "P" (alg [] [] [] [(.binary .add (.call (.resolve "Inc") [(.sequenceSpread (.param "y"))]) (.num 0))])] [.resolve "P"])] [] [] none (some (.host 0)))) (alg [] [] [publicProp "Run" (alg [] [] [] [(.call (.resolve "F") [.num 7])])] [])))] [] [.resolve "Run"]))
#guard obs hp_18t == "err unknownName"
#guard errorObs hp_18t == .matched (some { kind := "unknownName", names := ["y"], counts := [] })
#guard cacheEntries hp_18t "P" == some 0
#guard cacheTotal hp_18t == some 0
#guard heldPlanEvents hp_18t == some []

-- HP-18u: control: the same P declared local-only spreads the parameter
def hp_18u : Expr :=
  (.algorithmExpr (alg [] [(.algorithmExpr (Algorithm.withParent (some (ScopeCtx.mk none [] [] [publicProp "Inc" (alg ["n"] [] [] [(.binary .add (.param "n") (.num 1))]), publicProp "F" (alg ["y"] [] [privateLocalProp "P" (.localCapturedAncestorParams ["y"]) (alg [] [] [] [(.binary .add (.call (.resolve "Inc") [(.sequenceSpread (.param "y"))]) (.num 0))])] [.resolve "P"])] [] [] none (some (.host 0)))) (alg [] [] [publicProp "Run" (alg [] [] [] [(.call (.resolve "F") [.num 7])])] [])))] [] [.resolve "Run"]))
#guard obs hp_18u == "ok raw=8 n=1"
#guard structural hp_18u == some "kl-struct-v1:1:n3:8e0"
#guard cacheEntries hp_18u "P" == some 1
#guard cacheEntries hp_18u "Run" == some 1
#guard cacheTotal hp_18u == some 2
#guard heldPlanEvents hp_18u == some []

-- HP-19a: R-1: a falsely exported sibling reusing the call's established alias cell is refused with the alias's localOnlyProperty (formerly S[S[6, 6], S[10, 10]], unrefused)
def hp_19a : Expr :=
  (.algorithmExpr (alg [] [] [privateProp "Cap" (algWithParameters [{ name := "r", kind := .metaRef }] [] [] [.param "r"]), privateProp "Inc" (alg ["n"] [] [] [(.binary .add (.param "n") (.num 1))]), privateProp "Dbl" (alg ["n"] [] [] [(.binary .mul (.param "n") (.num 2))]), privateProp "Sel" (alg ["k"] [] [] [(.call (.resolve "if") [(.comparison (.param "k") [{ op := .eq, operand := (.num 1) }]), (.call (.resolve "Cap") [(.call (.resolve "Inc") [.num 0])]), (.call (.resolve "Cap") [(.call (.resolve "Dbl") [.num 0])])])]), privateProp "F" (alg ["y"] [] [{ (privateLocalProp "A" (.localCapturedAncestorParams ["y"]) (.alias none [] [] ((.dotCall (.call (.resolve "Sel") [.param "y"]) "Algorithm" none)))) with requiredOwnerDepths := some [("y", some 0)] }, privateProp "P" (alg [] [] [] [(.binary .add (.call (.resolve "A") [.num 5]) (.num 0))])] [(.call (.resolve "A") [.num 5]), .resolve "P"])] [(.call (.resolve "F") [.num 1]), (.call (.resolve "F") [.num 2])]))
#guard obs hp_19a == "err localOnlyProperty"
#guard errorObs hp_19a == .matched (some { kind := "localOnlyProperty", names := ["A", "captured", "namedAliasReuse"], counts := [] })
#guard cacheEntries hp_19a "P" == some 0
#guard cacheTotal hp_19a == some 0
#guard openConsumptions hp_19a == some []
#guard openReceiverConsumptions hp_19a == some []
#guard openInvocationReceiverConsumptions hp_19a == some []
#guard openReceiverHeadConsumptions hp_19a == some []
#guard openReceiverHeadRepeats hp_19a == some []
#guard openPlainCallConsumptions hp_19a == some []
#guard openPlainRouteConsumptions hp_19a == some []
#guard openInvokeCalleeConsumptions hp_19a == some []
#guard heldPlanEvents hp_19a == some []

-- HP-19b: R-1: the same sibling establishing the cell itself is refused at the written y, the direct read's unknownName (the other row order)
def hp_19b : Expr :=
  (.algorithmExpr (alg [] [] [privateProp "Cap" (algWithParameters [{ name := "r", kind := .metaRef }] [] [] [.param "r"]), privateProp "Inc" (alg ["n"] [] [] [(.binary .add (.param "n") (.num 1))]), privateProp "Dbl" (alg ["n"] [] [] [(.binary .mul (.param "n") (.num 2))]), privateProp "Sel" (alg ["k"] [] [] [(.call (.resolve "if") [(.comparison (.param "k") [{ op := .eq, operand := (.num 1) }]), (.call (.resolve "Cap") [(.call (.resolve "Inc") [.num 0])]), (.call (.resolve "Cap") [(.call (.resolve "Dbl") [.num 0])])])]), privateProp "F" (alg ["y"] [] [{ (privateLocalProp "A" (.localCapturedAncestorParams ["y"]) (.alias none [] [] ((.dotCall (.call (.resolve "Sel") [.param "y"]) "Algorithm" none)))) with requiredOwnerDepths := some [("y", some 0)] }, privateProp "P" (alg [] [] [] [(.binary .add (.call (.resolve "A") [.num 5]) (.num 0))])] [.resolve "P", (.call (.resolve "A") [.num 5])])] [(.call (.resolve "F") [.num 1]), (.call (.resolve "F") [.num 2])]))
#guard obs hp_19b == "err unknownName"
#guard errorObs hp_19b == .matched (some { kind := "unknownName", names := ["y"], counts := [] })
#guard cacheEntries hp_19b "P" == some 0
#guard cacheTotal hp_19b == some 0
#guard openConsumptions hp_19b == some []
#guard openReceiverConsumptions hp_19b == some []
#guard openInvocationReceiverConsumptions hp_19b == some []
#guard openReceiverHeadConsumptions hp_19b == some []
#guard openReceiverHeadRepeats hp_19b == some []
#guard openPlainCallConsumptions hp_19b == some []
#guard openPlainRouteConsumptions hp_19b == some []
#guard openInvokeCalleeConsumptions hp_19b == some []
#guard heldPlanEvents hp_19b == some []

-- HP-19c: R-1: a falsely exported bare read of a parameter-rooted path alias after an attached read is refused (the value route)
def hp_19c : Expr :=
  (.algorithmExpr (alg [] [] [privateProp "G" (alg ["v"] [] [] [(.binary .add (.param "v") (.num 1))]), privateProp "F" (alg ["y"] [] [{ (privateLocalProp "A" (.localCapturedAncestorParams ["y"]) (.alias none [] [] ((.dotCall (.param "y") "G" none)))) with requiredOwnerDepths := some [("y", some 0)] }, privateProp "P" (alg [] [] [] [(.binary .add (.resolve "A") (.num 0))])] [(.binary .add (.resolve "A") (.num 0)), .resolve "P"])] [(.call (.resolve "F") [.num 1]), (.call (.resolve "F") [.num 2])]))
#guard obs hp_19c == "err localOnlyProperty"
#guard errorObs hp_19c == .matched (some { kind := "localOnlyProperty", names := ["A", "captured", "namedAliasReuse"], counts := [] })
#guard cacheEntries hp_19c "P" == some 0
#guard cacheTotal hp_19c == some 0
#guard openConsumptions hp_19c == some []
#guard openReceiverConsumptions hp_19c == some []
#guard openInvocationReceiverConsumptions hp_19c == some []
#guard openReceiverHeadConsumptions hp_19c == some []
#guard openReceiverHeadRepeats hp_19c == some []
#guard openPlainCallConsumptions hp_19c == some []
#guard openPlainRouteConsumptions hp_19c == some []
#guard openInvokeCalleeConsumptions hp_19c == some []
#guard heldPlanEvents hp_19c == some []

-- HP-19d: R-1: a local-only HIT inside the cell's computation is recorded, so the reuse is refused
def hp_19d : Expr :=
  (.algorithmExpr (alg [] [] [privateProp "Cap" (algWithParameters [{ name := "r", kind := .metaRef }] [] [] [.param "r"]), privateProp "Inc" (alg ["n"] [] [] [(.binary .add (.param "n") (.num 1))]), privateProp "Dbl" (alg ["n"] [] [] [(.binary .mul (.param "n") (.num 2))]), privateProp "Sel" (alg ["k"] [] [] [(.call (.resolve "if") [(.comparison (.param "k") [{ op := .eq, operand := (.num 1) }]), (.call (.resolve "Cap") [(.call (.resolve "Inc") [.num 0])]), (.call (.resolve "Cap") [(.call (.resolve "Dbl") [.num 0])])])]), privateProp "F" (alg ["y"] [] [{ (privateLocalProp "L" (.localCapturedAncestorParams ["y"]) (alg [] [] [] [(.call (.resolve "Sel") [.param "y"])])) with requiredOwnerDepths := some [("y", some 0)] }, { (privateLocalProp "A" (.localCapturedAncestorParams ["y"]) (.alias none [] [] ((.dotCall (.resolve "L") "Algorithm" none)))) with requiredOwnerDepths := some [("y", some 0)] }, privateProp "P" (alg [] [] [] [(.binary .add (.call (.resolve "A") [.num 5]) (.num 0))])] [(.dotCall (.resolve "L") "Algorithm" (some [.num 5])), (.call (.resolve "A") [.num 5]), .resolve "P"])] [(.call (.resolve "F") [.num 1]), (.call (.resolve "F") [.num 2])]))
#guard obs hp_19d == "err localOnlyProperty"
#guard errorObs hp_19d == .matched (some { kind := "localOnlyProperty", names := ["A", "captured", "namedAliasReuse"], counts := [] })
#guard cacheEntries hp_19d "L" == some 1
#guard cacheEntries hp_19d "P" == some 0
#guard cacheTotal hp_19d == some 1
#guard openConsumptions hp_19d == some []
#guard openReceiverConsumptions hp_19d == some []
#guard openInvocationReceiverConsumptions hp_19d == some []
#guard openReceiverHeadConsumptions hp_19d == some []
#guard openReceiverHeadRepeats hp_19d == some []
#guard openPlainCallConsumptions hp_19d == some []
#guard openPlainRouteConsumptions hp_19d == some []
#guard openInvokeCalleeConsumptions hp_19d == some []
#guard heldPlanEvents hp_19d == some []

-- HP-19e: R-1: a cell whose computation reuses another retained cell takes its read, so the reuse is refused
def hp_19e : Expr :=
  (.algorithmExpr (alg [] [] [privateProp "Cap" (algWithParameters [{ name := "r", kind := .metaRef }] [] [] [.param "r"]), privateProp "Inc" (alg ["n"] [] [] [(.binary .add (.param "n") (.num 1))]), privateProp "Dbl" (alg ["n"] [] [] [(.binary .mul (.param "n") (.num 2))]), privateProp "Sel" (alg ["k"] [] [] [(.call (.resolve "if") [(.comparison (.param "k") [{ op := .eq, operand := (.num 1) }]), (.call (.resolve "Cap") [(.call (.resolve "Inc") [.num 0])]), (.call (.resolve "Cap") [(.call (.resolve "Dbl") [.num 0])])])]), privateProp "F" (alg ["y"] [] [{ (privateLocalProp "B" (.localCapturedAncestorParams ["y"]) (.alias none [] [] ((.dotCall (.call (.resolve "Sel") [.param "y"]) "Algorithm" none)))) with requiredOwnerDepths := some [("y", some 0)] }, { (privateLocalProp "A" (.localCapturedAncestorParams ["y"]) (.alias none [] [] ((.dotCall (.call (.resolve "Cap") [(.call (.resolve "B") [.num 0])]) "Algorithm" none)))) with requiredOwnerDepths := some [("y", some 0)] }, privateProp "P" (alg [] [] [] [(.binary .add (.call (.resolve "A") [.num 5]) (.num 0))])] [(.call (.resolve "B") [.num 5]), (.call (.resolve "A") [.num 5]), .resolve "P"])] [(.call (.resolve "F") [.num 1]), (.call (.resolve "F") [.num 2])]))
#guard obs hp_19e == "err localOnlyProperty"
#guard errorObs hp_19e == .matched (some { kind := "localOnlyProperty", names := ["A", "captured", "namedAliasReuse"], counts := [] })
#guard cacheEntries hp_19e "P" == some 0
#guard cacheTotal hp_19e == some 0
#guard openConsumptions hp_19e == some []
#guard openReceiverConsumptions hp_19e == some []
#guard openInvocationReceiverConsumptions hp_19e == some []
#guard openReceiverHeadConsumptions hp_19e == some []
#guard openReceiverHeadRepeats hp_19e == some []
#guard openPlainCallConsumptions hp_19e == some []
#guard openPlainRouteConsumptions hp_19e == some []
#guard openInvokeCalleeConsumptions hp_19e == some []
#guard heldPlanEvents hp_19e == some []

-- HP-19f: R-1 control: an INDEPENDENT local-only alias cell is shared with the falsely exported sibling
def hp_19f : Expr :=
  (.algorithmExpr (alg [] [] [privateProp "Cap" (algWithParameters [{ name := "r", kind := .metaRef }] [] [] [.param "r"]), privateProp "Inc" (alg ["n"] [] [] [(.binary .add (.param "n") (.num 1))]), privateProp "Dbl" (alg ["n"] [] [] [(.binary .mul (.param "n") (.num 2))]), privateProp "F" (alg ["y"] [] [{ (privateLocalProp "A" (.localCapturedAncestorParams ["y"]) (.alias none [] [] ((.dotCall (.call (.resolve "if") [.boolLiteral true, (.call (.resolve "Cap") [(.call (.resolve "Inc") [.num 0])]), (.call (.resolve "Cap") [(.call (.resolve "Dbl") [.param "y"])])]) "Algorithm" none)))) with requiredOwnerDepths := some [("y", some 0)] }, privateProp "P" (alg [] [] [] [(.binary .add (.call (.resolve "A") [.num 5]) (.num 0))])] [(.call (.resolve "A") [.num 5]), .resolve "P"])] [(.call (.resolve "F") [.num 1]), (.call (.resolve "F") [.num 2])]))
#guard obs hp_19f == "ok raw=S[S[6, 6], S[6, 6]] n=2"
#guard structural hp_19f == some "kl-struct-v1:3:n3:6e0s2:0,0,;s2:1,1,;"
#guard cacheEntries hp_19f "P" == some 2
#guard cacheTotal hp_19f == some 2
#guard openConsumptions hp_19f == some []
#guard openReceiverConsumptions hp_19f == some []
#guard openInvocationReceiverConsumptions hp_19f == some []
#guard openReceiverHeadConsumptions hp_19f == some []
#guard openReceiverHeadRepeats hp_19f == some []
#guard openPlainCallConsumptions hp_19f == some []
#guard openPlainRouteConsumptions hp_19f == some []
#guard openInvokeCalleeConsumptions hp_19f == some []
#guard heldPlanEvents hp_19f == some []

-- HP-19g: R-1 control: the witness correctly classified keeps S[S[6, 6], S[10, 10]]
def hp_19g : Expr :=
  (.algorithmExpr (alg [] [] [privateProp "Cap" (algWithParameters [{ name := "r", kind := .metaRef }] [] [] [.param "r"]), privateProp "Inc" (alg ["n"] [] [] [(.binary .add (.param "n") (.num 1))]), privateProp "Dbl" (alg ["n"] [] [] [(.binary .mul (.param "n") (.num 2))]), privateProp "Sel" (alg ["k"] [] [] [(.call (.resolve "if") [(.comparison (.param "k") [{ op := .eq, operand := (.num 1) }]), (.call (.resolve "Cap") [(.call (.resolve "Inc") [.num 0])]), (.call (.resolve "Cap") [(.call (.resolve "Dbl") [.num 0])])])]), privateProp "F" (alg ["y"] [] [{ (privateLocalProp "A" (.localCapturedAncestorParams ["y"]) (.alias none [] [] ((.dotCall (.call (.resolve "Sel") [.param "y"]) "Algorithm" none)))) with requiredOwnerDepths := some [("y", some 0)] }, { (privateLocalProp "P" (.localCapturedAncestorParams ["y"]) (alg [] [] [] [(.binary .add (.call (.resolve "A") [.num 5]) (.num 0))])) with requiredOwnerDepths := some [("y", some 0)] }] [(.call (.resolve "A") [.num 5]), .resolve "P"])] [(.call (.resolve "F") [.num 1]), (.call (.resolve "F") [.num 2])]))
#guard obs hp_19g == "ok raw=S[S[6, 6], S[10, 10]] n=2"
#guard structural hp_19g == some "kl-struct-v1:5:n3:6e0s2:0,0,;n3:1e1s2:2,2,;s2:1,3,;"
#guard exposureAgrees hp_19g
#guard !exposureAgrees (eraseExposure hp_19g)
#guard cacheEntries hp_19g "P" == some 2
#guard cacheTotal hp_19g == some 2
#guard openConsumptions hp_19g == some []
#guard openReceiverConsumptions hp_19g == some []
#guard openInvocationReceiverConsumptions hp_19g == some []
#guard openReceiverHeadConsumptions hp_19g == some []
#guard openReceiverHeadRepeats hp_19g == some []
#guard openPlainCallConsumptions hp_19g == some []
#guard openPlainRouteConsumptions hp_19g == some []
#guard openInvokeCalleeConsumptions hp_19g == some []
#guard heldPlanEvents hp_19g == some []

-- HP-19h: R-1: a falsely exported sibling reading a lazy position of a reused cell is refused at the deferred read (formerly S[S[2, 2], S[2, 3]], unrefused)
def hp_19h : Expr :=
  (.algorithmExpr (alg [] [] [privateProp "Cap" (algWithParameters [{ name := "r", kind := .metaRef }] [] [] [.param "r"]), privateProp "F" (alg ["y"] [] [{ (privateLocalProp "A" (.localCapturedAncestorParams ["y"]) (.alias none [] [] ((.dotCall (.call (.resolve "Mk") [.num 5]) "Algorithm" none)))) with requiredOwnerDepths := some [("y", some 0)] }, privateProp "P" (alg [] [] [] [(.binary .add (.index (.resolve "A") [.num 0]) (.num 0))]), { (privateLocalProp "Q" (.localCapturedAncestorParams ["y"]) (alg [] [] [] [(.binary .add (.index (.resolve "P") [.num 0]) (.num 0))])) with requiredOwnerDepths := some [("y", some 0)] }, { (privateLocalProp "Mk" (.localCapturedAncestorParams ["y"]) (alg ["v"] [] [{ (privateLocalProp "Z" (.localCapturedAncestorParams ["y"]) (algWithParameters [{ name := "xs", kind := .collecting }] [] [] [(.dotCall (.listLiteral [.num 1, .num 2]) "map" (some [(.algorithmExpr (alg ["n"] [] [] [(.binary .add (.param "n") (.param "y"))]))]))])) with requiredOwnerDepths := some [("y", some 1)] }] [(.call (.resolve "Cap") [(.call (.resolve "Z") [])])])) with requiredOwnerDepths := some [("y", some 0)] }] [(.dotCall (.resolve "A") "count" none), .resolve "P"])] [(.call (.resolve "F") [.num 1]), (.call (.resolve "F") [.num 2])]))
#guard obs hp_19h == "err unknownName"
#guard errorObs hp_19h == .matched (some { kind := "unknownName", names := ["y"], counts := [] })
#guard cacheEntries hp_19h "P" == some 0
#guard cacheEntries hp_19h "Z" == some 1
#guard cacheTotal hp_19h == some 1
#guard openConsumptions hp_19h == some []
#guard openReceiverConsumptions hp_19h == some []
#guard openInvocationReceiverConsumptions hp_19h == some []
#guard openReceiverHeadConsumptions hp_19h == some []
#guard openReceiverHeadRepeats hp_19h == some []
#guard openPlainCallConsumptions hp_19h == some []
#guard openPlainRouteConsumptions hp_19h == some []
#guard openInvokeCalleeConsumptions hp_19h == some []
#guard heldPlanEvents hp_19h == some []

-- HP-19i: R-1: the same sibling establishing the cell itself is refused at the same deferred read (the other row order)
def hp_19i : Expr :=
  (.algorithmExpr (alg [] [] [privateProp "Cap" (algWithParameters [{ name := "r", kind := .metaRef }] [] [] [.param "r"]), privateProp "F" (alg ["y"] [] [{ (privateLocalProp "A" (.localCapturedAncestorParams ["y"]) (.alias none [] [] ((.dotCall (.call (.resolve "Mk") [.num 5]) "Algorithm" none)))) with requiredOwnerDepths := some [("y", some 0)] }, privateProp "P" (alg [] [] [] [(.binary .add (.index (.resolve "A") [.num 0]) (.num 0))]), { (privateLocalProp "Q" (.localCapturedAncestorParams ["y"]) (alg [] [] [] [(.binary .add (.index (.resolve "P") [.num 0]) (.num 0))])) with requiredOwnerDepths := some [("y", some 0)] }, { (privateLocalProp "Mk" (.localCapturedAncestorParams ["y"]) (alg ["v"] [] [{ (privateLocalProp "Z" (.localCapturedAncestorParams ["y"]) (algWithParameters [{ name := "xs", kind := .collecting }] [] [] [(.dotCall (.listLiteral [.num 1, .num 2]) "map" (some [(.algorithmExpr (alg ["n"] [] [] [(.binary .add (.param "n") (.param "y"))]))]))])) with requiredOwnerDepths := some [("y", some 1)] }] [(.call (.resolve "Cap") [(.call (.resolve "Z") [])])])) with requiredOwnerDepths := some [("y", some 0)] }] [.resolve "P", (.dotCall (.resolve "A") "count" none)])] [(.call (.resolve "F") [.num 1]), (.call (.resolve "F") [.num 2])]))
#guard obs hp_19i == "err unknownName"
#guard errorObs hp_19i == .matched (some { kind := "unknownName", names := ["y"], counts := [] })
#guard cacheEntries hp_19i "P" == some 0
#guard cacheEntries hp_19i "Z" == some 1
#guard cacheTotal hp_19i == some 1
#guard openConsumptions hp_19i == some []
#guard openReceiverConsumptions hp_19i == some []
#guard openInvocationReceiverConsumptions hp_19i == some []
#guard openReceiverHeadConsumptions hp_19i == some []
#guard openReceiverHeadRepeats hp_19i == some []
#guard openPlainCallConsumptions hp_19i == some []
#guard openPlainRouteConsumptions hp_19i == some []
#guard openInvokeCalleeConsumptions hp_19i == some []
#guard heldPlanEvents hp_19i == some []

-- HP-19j: R-1 (owner decision): after the sibling read only the count, the attached row's later read of a position uses the row's own input
def hp_19j : Expr :=
  (.algorithmExpr (alg [] [] [privateProp "Cap" (algWithParameters [{ name := "r", kind := .metaRef }] [] [] [.param "r"]), privateProp "F" (alg ["y"] [] [{ (privateLocalProp "A" (.localCapturedAncestorParams ["y"]) (.alias none [] [] ((.dotCall (.call (.resolve "Mk") [.num 5]) "Algorithm" none)))) with requiredOwnerDepths := some [("y", some 0)] }, privateProp "P" (alg [] [] [] [(.binary .add (.dotCall (.resolve "A") "count" none) (.num 0))]), { (privateLocalProp "Q" (.localCapturedAncestorParams ["y"]) (alg [] [] [] [(.binary .add (.index (.resolve "P") [.num 0]) (.num 0))])) with requiredOwnerDepths := some [("y", some 0)] }, { (privateLocalProp "Mk" (.localCapturedAncestorParams ["y"]) (alg ["v"] [] [{ (privateLocalProp "Z" (.localCapturedAncestorParams ["y"]) (algWithParameters [{ name := "xs", kind := .collecting }] [] [] [(.dotCall (.listLiteral [.num 1, .num 2]) "map" (some [(.algorithmExpr (alg ["n"] [] [] [(.binary .add (.param "n") (.param "y"))]))]))])) with requiredOwnerDepths := some [("y", some 1)] }] [(.call (.resolve "Cap") [(.call (.resolve "Z") [])])])) with requiredOwnerDepths := some [("y", some 0)] }] [(.dotCall (.resolve "A") "count" none), .resolve "P", (.index (.resolve "A") [.num 1])])] [(.call (.resolve "F") [.num 1]), (.call (.resolve "F") [.num 2])]))
#guard obs hp_19j == "ok raw=S[S[2, 2, 3], S[2, 2, 4]] n=2"
#guard structural hp_19j == some "kl-struct-v1:6:n3:2e0n3:3e0s3:0,0,1,;n3:4e0s3:0,0,3,;s2:2,4,;"
#guard cacheEntries hp_19j "P" == some 2
#guard cacheEntries hp_19j "Z" == some 2
#guard cacheTotal hp_19j == some 4
#guard openConsumptions hp_19j == some []
#guard openReceiverConsumptions hp_19j == some []
#guard openInvocationReceiverConsumptions hp_19j == some []
#guard openReceiverHeadConsumptions hp_19j == some []
#guard openReceiverHeadRepeats hp_19j == some []
#guard openPlainCallConsumptions hp_19j == some []
#guard openPlainRouteConsumptions hp_19j == some []
#guard openInvokeCalleeConsumptions hp_19j == some []
#guard heldPlanEvents hp_19j == some []

-- HP-19k: R-1: a lazy value carried out of the sibling unread and read by the ROW is the row's own read
def hp_19k : Expr :=
  (.algorithmExpr (alg [] [] [privateProp "Cap" (algWithParameters [{ name := "r", kind := .metaRef }] [] [] [.param "r"]), privateProp "F" (alg ["y"] [] [{ (privateLocalProp "A" (.localCapturedAncestorParams ["y"]) (.alias none [] [] ((.dotCall (.call (.resolve "Mk") [.num 5]) "Algorithm" none)))) with requiredOwnerDepths := some [("y", some 0)] }, privateProp "P" (alg [] [] [] [(.dotCall (.resolve "A") "take" (some [.num 2]))]), { (privateLocalProp "Q" (.localCapturedAncestorParams ["y"]) (alg [] [] [] [(.binary .add (.index (.resolve "P") [.num 0]) (.num 0))])) with requiredOwnerDepths := some [("y", some 0)] }, { (privateLocalProp "Mk" (.localCapturedAncestorParams ["y"]) (alg ["v"] [] [{ (privateLocalProp "Z" (.localCapturedAncestorParams ["y"]) (algWithParameters [{ name := "xs", kind := .collecting }] [] [] [(.dotCall (.listLiteral [.num 1, .num 2]) "map" (some [(.algorithmExpr (alg ["n"] [] [] [(.binary .add (.param "n") (.param "y"))]))]))])) with requiredOwnerDepths := some [("y", some 1)] }] [(.call (.resolve "Cap") [(.call (.resolve "Z") [])])])) with requiredOwnerDepths := some [("y", some 0)] }] [(.dotCall (.resolve "A") "count" none), (.index (.resolve "P") [.num 0])])] [(.call (.resolve "F") [.num 1]), (.call (.resolve "F") [.num 2])]))
#guard obs hp_19k == "ok raw=S[S[2, 2], S[2, 3]] n=2"
#guard structural hp_19k == some "kl-struct-v1:5:n3:2e0s2:0,0,;n3:3e0s2:0,2,;s2:1,3,;"
#guard cacheEntries hp_19k "P" == some 2
#guard cacheEntries hp_19k "Z" == some 2
#guard cacheTotal hp_19k == some 4
#guard openConsumptions hp_19k == some []
#guard openReceiverConsumptions hp_19k == some []
#guard openInvocationReceiverConsumptions hp_19k == some []
#guard openReceiverHeadConsumptions hp_19k == some []
#guard openReceiverHeadRepeats hp_19k == some []
#guard openPlainCallConsumptions hp_19k == some []
#guard openPlainRouteConsumptions hp_19k == some []
#guard openInvokeCalleeConsumptions hp_19k == some []
#guard heldPlanEvents hp_19k == some []

-- HP-19l: R-1: a cell whose VALUE is another cell's lazy value is refused at the deferred read
def hp_19l : Expr :=
  (.algorithmExpr (alg [] [] [privateProp "Cap" (algWithParameters [{ name := "r", kind := .metaRef }] [] [] [.param "r"]), privateProp "F" (alg ["y"] [] [{ (privateLocalProp "B" (.localCapturedAncestorParams ["y"]) (.alias none [] [] ((.dotCall (.call (.resolve "Mk") [.num 5]) "Algorithm" none)))) with requiredOwnerDepths := some [("y", some 0)] }, { (privateLocalProp "A" (.localCapturedAncestorParams ["y"]) (.alias none [] [] ((.dotCall (.call (.resolve "Mk2") [.num 0]) "Algorithm" none)))) with requiredOwnerDepths := some [("y", some 0)] }, privateProp "P" (alg [] [] [] [(.binary .add (.index (.resolve "A") [.num 0]) (.num 0))]), { (privateLocalProp "Mk" (.localCapturedAncestorParams ["y"]) (alg ["v"] [] [{ (privateLocalProp "Z" (.localCapturedAncestorParams ["y"]) (algWithParameters [{ name := "xs", kind := .collecting }] [] [] [(.dotCall (.listLiteral [.num 1, .num 2]) "map" (some [(.algorithmExpr (alg ["n"] [] [] [(.binary .add (.param "n") (.param "y"))]))]))])) with requiredOwnerDepths := some [("y", some 1)] }] [(.call (.resolve "Cap") [(.call (.resolve "Z") [])])])) with requiredOwnerDepths := some [("y", some 0)] }, { (privateLocalProp "Mk2" (.localCapturedAncestorParams ["y"]) (alg ["v"] [] [{ (privateLocalProp "W" (.localCapturedAncestorParams ["y"]) (algWithParameters [{ name := "xs", kind := .collecting }] [] [] [.resolve "B"])) with requiredOwnerDepths := some [("y", some 1)] }] [(.call (.resolve "Cap") [(.call (.resolve "W") [])])])) with requiredOwnerDepths := some [("y", some 0)] }] [(.dotCall (.resolve "B") "count" none), (.dotCall (.resolve "A") "count" none), .resolve "P"])] [(.call (.resolve "F") [.num 1]), (.call (.resolve "F") [.num 2])]))
#guard obs hp_19l == "err unknownName"
#guard errorObs hp_19l == .matched (some { kind := "unknownName", names := ["y"], counts := [] })
#guard cacheEntries hp_19l "P" == some 0
#guard cacheEntries hp_19l "W" == some 1
#guard cacheEntries hp_19l "Z" == some 1
#guard cacheTotal hp_19l == some 2
#guard openConsumptions hp_19l == some []
#guard openReceiverConsumptions hp_19l == some []
#guard openInvocationReceiverConsumptions hp_19l == some []
#guard openReceiverHeadConsumptions hp_19l == some []
#guard openReceiverHeadRepeats hp_19l == some []
#guard openPlainCallConsumptions hp_19l == some []
#guard openPlainRouteConsumptions hp_19l == some []
#guard openInvokeCalleeConsumptions hp_19l == some []
#guard heldPlanEvents hp_19l == some []

-- HP-19m: R-1 control: an INDEPENDENT lazy value is shared with the falsely exported sibling
def hp_19m : Expr :=
  (.algorithmExpr (alg [] [] [privateProp "Cap" (algWithParameters [{ name := "r", kind := .metaRef }] [] [] [.param "r"]), privateProp "Dbl" (alg ["n"] [] [] [(.binary .mul (.param "n") (.num 2))]), privateProp "Z0" (algWithParameters [{ name := "xs", kind := .collecting }] [] [] [(.dotCall (.listLiteral [.num 1, .num 2]) "map" (some [(.algorithmExpr (alg ["n"] [] [] [(.binary .add (.param "n") (.num 1))]))]))]), privateProp "F" (alg ["y"] [] [{ (privateLocalProp "A" (.localCapturedAncestorParams ["y"]) (.alias none [] [] ((.dotCall (.call (.resolve "if") [.boolLiteral true, (.call (.resolve "Cap") [(.call (.resolve "Z0") [])]), (.call (.resolve "Cap") [(.call (.resolve "Dbl") [.param "y"])])]) "Algorithm" none)))) with requiredOwnerDepths := some [("y", some 0)] }, privateProp "P" (alg [] [] [] [(.binary .add (.index (.resolve "A") [.num 0]) (.num 0))])] [(.dotCall (.resolve "A") "count" none), .resolve "P"])] [(.call (.resolve "F") [.num 1]), (.call (.resolve "F") [.num 2])]))
#guard obs hp_19m == "ok raw=S[S[2, 2], S[2, 2]] n=2"
#guard structural hp_19m == some "kl-struct-v1:3:n3:2e0s2:0,0,;s2:1,1,;"
#guard cacheEntries hp_19m "P" == some 2
#guard cacheEntries hp_19m "Z0" == some 1
#guard cacheTotal hp_19m == some 3
#guard openConsumptions hp_19m == some []
#guard openReceiverConsumptions hp_19m == some []
#guard openInvocationReceiverConsumptions hp_19m == some []
#guard openReceiverHeadConsumptions hp_19m == some []
#guard openReceiverHeadRepeats hp_19m == some []
#guard openPlainCallConsumptions hp_19m == some []
#guard openPlainRouteConsumptions hp_19m == some []
#guard openInvokeCalleeConsumptions hp_19m == some []
#guard heldPlanEvents hp_19m == some []

-- HP-19n: R-1 control: the lazy witness correctly classified keeps S[S[2, 2], S[2, 3]]
def hp_19n : Expr :=
  (.algorithmExpr (alg [] [] [privateProp "Cap" (algWithParameters [{ name := "r", kind := .metaRef }] [] [] [.param "r"]), privateProp "F" (alg ["y"] [] [{ (privateLocalProp "A" (.localCapturedAncestorParams ["y"]) (.alias none [] [] ((.dotCall (.call (.resolve "Mk") [.num 5]) "Algorithm" none)))) with requiredOwnerDepths := some [("y", some 0)] }, { (privateLocalProp "P" (.localCapturedAncestorParams ["y"]) (alg [] [] [] [(.binary .add (.index (.resolve "A") [.num 0]) (.num 0))])) with requiredOwnerDepths := some [("y", some 0)] }, { (privateLocalProp "Q" (.localCapturedAncestorParams ["y"]) (alg [] [] [] [(.binary .add (.index (.resolve "P") [.num 0]) (.num 0))])) with requiredOwnerDepths := some [("y", some 0)] }, { (privateLocalProp "Mk" (.localCapturedAncestorParams ["y"]) (alg ["v"] [] [{ (privateLocalProp "Z" (.localCapturedAncestorParams ["y"]) (algWithParameters [{ name := "xs", kind := .collecting }] [] [] [(.dotCall (.listLiteral [.num 1, .num 2]) "map" (some [(.algorithmExpr (alg ["n"] [] [] [(.binary .add (.param "n") (.param "y"))]))]))])) with requiredOwnerDepths := some [("y", some 1)] }] [(.call (.resolve "Cap") [(.call (.resolve "Z") [])])])) with requiredOwnerDepths := some [("y", some 0)] }] [(.dotCall (.resolve "A") "count" none), .resolve "P"])] [(.call (.resolve "F") [.num 1]), (.call (.resolve "F") [.num 2])]))
#guard obs hp_19n == "ok raw=S[S[2, 2], S[2, 3]] n=2"
#guard structural hp_19n == some "kl-struct-v1:5:n3:2e0s2:0,0,;n3:3e0s2:0,2,;s2:1,3,;"
#guard exposureAgrees hp_19n
#guard !exposureAgrees (eraseExposure hp_19n)
#guard cacheEntries hp_19n "P" == some 2
#guard cacheEntries hp_19n "Z" == some 2
#guard cacheTotal hp_19n == some 4
#guard openConsumptions hp_19n == some []
#guard openReceiverConsumptions hp_19n == some []
#guard openInvocationReceiverConsumptions hp_19n == some []
#guard openReceiverHeadConsumptions hp_19n == some []
#guard openReceiverHeadRepeats hp_19n == some []
#guard openPlainCallConsumptions hp_19n == some []
#guard openPlainRouteConsumptions hp_19n == some []
#guard openInvokeCalleeConsumptions hp_19n == some []
#guard heldPlanEvents hp_19n == some []

-- HP-19o: R-1 (owner decision): the count-only sibling FIRST establishes the cell at the call's own watermark, and the row's later position read uses the row's own input
def hp_19o : Expr :=
  (.algorithmExpr (alg [] [] [privateProp "Cap" (algWithParameters [{ name := "r", kind := .metaRef }] [] [] [.param "r"]), privateProp "F" (alg ["y"] [] [{ (privateLocalProp "A" (.localCapturedAncestorParams ["y"]) (.alias none [] [] ((.dotCall (.call (.resolve "Mk") [.num 5]) "Algorithm" none)))) with requiredOwnerDepths := some [("y", some 0)] }, privateProp "P" (alg [] [] [] [(.binary .add (.dotCall (.resolve "A") "count" none) (.num 0))]), { (privateLocalProp "Q" (.localCapturedAncestorParams ["y"]) (alg [] [] [] [(.binary .add (.index (.resolve "P") [.num 0]) (.num 0))])) with requiredOwnerDepths := some [("y", some 0)] }, { (privateLocalProp "Mk" (.localCapturedAncestorParams ["y"]) (alg ["v"] [] [{ (privateLocalProp "Z" (.localCapturedAncestorParams ["y"]) (algWithParameters [{ name := "xs", kind := .collecting }] [] [] [(.dotCall (.listLiteral [.num 1, .num 2]) "map" (some [(.algorithmExpr (alg ["n"] [] [] [(.binary .add (.param "n") (.param "y"))]))]))])) with requiredOwnerDepths := some [("y", some 1)] }] [(.call (.resolve "Cap") [(.call (.resolve "Z") [])])])) with requiredOwnerDepths := some [("y", some 0)] }] [.resolve "P", (.dotCall (.resolve "A") "count" none), (.index (.resolve "A") [.num 1])])] [(.call (.resolve "F") [.num 1]), (.call (.resolve "F") [.num 2])]))
#guard obs hp_19o == "ok raw=S[S[2, 2, 3], S[2, 2, 4]] n=2"
#guard structural hp_19o == some "kl-struct-v1:6:n3:2e0n3:3e0s3:0,0,1,;n3:4e0s3:0,0,3,;s2:2,4,;"
#guard cacheEntries hp_19o "P" == some 2
#guard cacheEntries hp_19o "Z" == some 2
#guard cacheTotal hp_19o == some 4
#guard openConsumptions hp_19o == some []
#guard openReceiverConsumptions hp_19o == some []
#guard openInvocationReceiverConsumptions hp_19o == some []
#guard openReceiverHeadConsumptions hp_19o == some []
#guard openReceiverHeadRepeats hp_19o == some []
#guard openPlainCallConsumptions hp_19o == some []
#guard openPlainRouteConsumptions hp_19o == some []
#guard openInvokeCalleeConsumptions hp_19o == some []
#guard heldPlanEvents hp_19o == some []

-- HP-19p: R-1: a warm cell still enforces the reader's access — the sibling demands a position the row already read, and its reuse is refused
def hp_19p : Expr :=
  (.algorithmExpr (alg [] [] [privateProp "Cap" (algWithParameters [{ name := "r", kind := .metaRef }] [] [] [.param "r"]), privateProp "F" (alg ["y"] [] [{ (privateLocalProp "A" (.localCapturedAncestorParams ["y"]) (.alias none [] [] ((.dotCall (.call (.resolve "Mk") [.num 5]) "Algorithm" none)))) with requiredOwnerDepths := some [("y", some 0)] }, privateProp "P" (alg [] [] [] [(.binary .add (.index (.resolve "A") [.num 1]) (.num 0))]), { (privateLocalProp "Q" (.localCapturedAncestorParams ["y"]) (alg [] [] [] [(.binary .add (.index (.resolve "P") [.num 0]) (.num 0))])) with requiredOwnerDepths := some [("y", some 0)] }, { (privateLocalProp "Mk" (.localCapturedAncestorParams ["y"]) (alg ["v"] [] [{ (privateLocalProp "Z" (.localCapturedAncestorParams ["y"]) (algWithParameters [{ name := "xs", kind := .collecting }] [] [] [(.dotCall (.listLiteral [.num 1, .num 2]) "map" (some [(.algorithmExpr (alg ["n"] [] [] [(.binary .add (.param "n") (.param "y"))]))]))])) with requiredOwnerDepths := some [("y", some 1)] }] [(.call (.resolve "Cap") [(.call (.resolve "Z") [])])])) with requiredOwnerDepths := some [("y", some 0)] }] [(.dotCall (.resolve "A") "count" none), (.index (.resolve "A") [.num 1]), .resolve "P"])] [(.call (.resolve "F") [.num 1]), (.call (.resolve "F") [.num 2])]))
#guard obs hp_19p == "err localOnlyProperty"
#guard errorObs hp_19p == .matched (some { kind := "localOnlyProperty", names := ["A", "captured", "namedAliasReuse"], counts := [] })
#guard cacheEntries hp_19p "P" == some 0
#guard cacheEntries hp_19p "Z" == some 1
#guard cacheTotal hp_19p == some 1
#guard openConsumptions hp_19p == some []
#guard openReceiverConsumptions hp_19p == some []
#guard openInvocationReceiverConsumptions hp_19p == some []
#guard openReceiverHeadConsumptions hp_19p == some []
#guard openReceiverHeadRepeats hp_19p == some []
#guard openPlainCallConsumptions hp_19p == some []
#guard openPlainRouteConsumptions hp_19p == some []
#guard openInvokeCalleeConsumptions hp_19p == some []
#guard heldPlanEvents hp_19p == some []

-- HP-19q: R-1: a second falsely exported sibling that demands the escaped position is refused at the deferred read
def hp_19q : Expr :=
  (.algorithmExpr (alg [] [] [privateProp "Cap" (algWithParameters [{ name := "r", kind := .metaRef }] [] [] [.param "r"]), privateProp "F" (alg ["y"] [] [{ (privateLocalProp "A" (.localCapturedAncestorParams ["y"]) (.alias none [] [] ((.dotCall (.call (.resolve "Mk") [.num 5]) "Algorithm" none)))) with requiredOwnerDepths := some [("y", some 0)] }, privateProp "P" (alg [] [] [] [(.dotCall (.resolve "A") "take" (some [.num 2]))]), privateProp "Q" (alg [] [] [] [(.binary .add (.index (.resolve "P") [.num 0]) (.num 0))]), { (privateLocalProp "Mk" (.localCapturedAncestorParams ["y"]) (alg ["v"] [] [{ (privateLocalProp "Z" (.localCapturedAncestorParams ["y"]) (algWithParameters [{ name := "xs", kind := .collecting }] [] [] [(.dotCall (.listLiteral [.num 1, .num 2]) "map" (some [(.algorithmExpr (alg ["n"] [] [] [(.binary .add (.param "n") (.param "y"))]))]))])) with requiredOwnerDepths := some [("y", some 1)] }] [(.call (.resolve "Cap") [(.call (.resolve "Z") [])])])) with requiredOwnerDepths := some [("y", some 0)] }] [(.dotCall (.resolve "A") "count" none), .resolve "Q"])] [(.call (.resolve "F") [.num 1]), (.call (.resolve "F") [.num 2])]))
#guard obs hp_19q == "err unknownName"
#guard errorObs hp_19q == .matched (some { kind := "unknownName", names := ["y"], counts := [] })
#guard cacheEntries hp_19q "P" == some 1
#guard cacheEntries hp_19q "Q" == some 0
#guard cacheEntries hp_19q "Z" == some 1
#guard cacheTotal hp_19q == some 2
#guard openConsumptions hp_19q == some []
#guard openReceiverConsumptions hp_19q == some []
#guard openInvocationReceiverConsumptions hp_19q == some []
#guard openReceiverHeadConsumptions hp_19q == some []
#guard openReceiverHeadRepeats hp_19q == some []
#guard openPlainCallConsumptions hp_19q == some []
#guard openPlainRouteConsumptions hp_19q == some []
#guard openInvokeCalleeConsumptions hp_19q == some []
#guard heldPlanEvents hp_19q == some []

-- HP-19r: R-1 control (correctly classified): a list forwarded through a second root alias keeps its freshly owned input
def hp_19r : Expr :=
  (.algorithmExpr (alg [] [] [privateProp "B" (.alias none [] [] ((.dotCall (.call (.resolve "Build") [.num 5]) "Algorithm" none))), privateProp "A" (.alias none [] [] ((.dotCall (.call (.resolve "Build2") [.num 0]) "Algorithm" none))), privateProp "Observe" (alg [] [] [] [(.binary .add (.dotCall (.resolve "A") "count" none) (.num 0))]), privateProp "Cap" (algWithParameters [{ name := "r", kind := .metaRef }] [] [] [.param "r"]), privateProp "Build" (alg ["z"] [] [{ (privateLocalProp "Z" (.localCapturedAncestorParams ["z"]) (algWithParameters [{ name := "xs", kind := .collecting }] [] [] [(.dotCall (.listLiteral [.num 1, .num 2]) "map" (some [(.algorithmExpr (alg ["n"] [] [] [(.binary .add (.param "n") (.param "z"))]))]))])) with requiredOwnerDepths := some [("z", some 0)] }] [(.call (.resolve "Cap") [(.call (.resolve "Z") [])])]), privateProp "Build2" (alg ["v"] [] [privateProp "W" (algWithParameters [{ name := "xs", kind := .collecting }] [] [] [.resolve "B"])] [(.call (.resolve "Cap") [(.call (.resolve "W") [])])])] [(.dotCall (.resolve "B") "count" none), (.dotCall (.resolve "A") "count" none), .resolve "Observe", (.index (.resolve "A") [.num 0])]))
#guard obs hp_19r == "ok raw=S[2, 2, 2, 6] n=4"
#guard structural hp_19r == some "kl-struct-v1:3:n3:2e0n3:6e0s4:0,0,0,1,;"
#guard exposureAgrees hp_19r
#guard !exposureAgrees (eraseExposure hp_19r)
#guard cacheEntries hp_19r "Observe" == some 1
#guard cacheEntries hp_19r "W" == some 1
#guard cacheEntries hp_19r "Z" == some 1
#guard cacheTotal hp_19r == some 3
#guard openConsumptions hp_19r == some []
#guard openReceiverConsumptions hp_19r == some []
#guard openInvocationReceiverConsumptions hp_19r == some []
#guard openReceiverHeadConsumptions hp_19r == some []
#guard openReceiverHeadRepeats hp_19r == some []
#guard openPlainCallConsumptions hp_19r == some []
#guard openPlainRouteConsumptions hp_19r == some []
#guard openInvokeCalleeConsumptions hp_19r == some []
#guard heldPlanEvents hp_19r == some []

-- HP-19s: R-1 control (correctly classified): the same with the count reads in the other order
def hp_19s : Expr :=
  (.algorithmExpr (alg [] [] [privateProp "B" (.alias none [] [] ((.dotCall (.call (.resolve "Build") [.num 5]) "Algorithm" none))), privateProp "A" (.alias none [] [] ((.dotCall (.call (.resolve "Build2") [.num 0]) "Algorithm" none))), privateProp "Observe" (alg [] [] [] [(.binary .add (.dotCall (.resolve "A") "count" none) (.num 0))]), privateProp "Cap" (algWithParameters [{ name := "r", kind := .metaRef }] [] [] [.param "r"]), privateProp "Build" (alg ["z"] [] [{ (privateLocalProp "Z" (.localCapturedAncestorParams ["z"]) (algWithParameters [{ name := "xs", kind := .collecting }] [] [] [(.dotCall (.listLiteral [.num 1, .num 2]) "map" (some [(.algorithmExpr (alg ["n"] [] [] [(.binary .add (.param "n") (.param "z"))]))]))])) with requiredOwnerDepths := some [("z", some 0)] }] [(.call (.resolve "Cap") [(.call (.resolve "Z") [])])]), privateProp "Build2" (alg ["v"] [] [privateProp "W" (algWithParameters [{ name := "xs", kind := .collecting }] [] [] [.resolve "B"])] [(.call (.resolve "Cap") [(.call (.resolve "W") [])])])] [(.dotCall (.resolve "A") "count" none), (.dotCall (.resolve "B") "count" none), .resolve "Observe", (.index (.resolve "A") [.num 0])]))
#guard obs hp_19s == "ok raw=S[2, 2, 2, 6] n=4"
#guard structural hp_19s == some "kl-struct-v1:3:n3:2e0n3:6e0s4:0,0,0,1,;"
#guard exposureAgrees hp_19s
#guard !exposureAgrees (eraseExposure hp_19s)
#guard cacheEntries hp_19s "Observe" == some 1
#guard cacheEntries hp_19s "W" == some 1
#guard cacheEntries hp_19s "Z" == some 1
#guard cacheTotal hp_19s == some 3
#guard openConsumptions hp_19s == some []
#guard openReceiverConsumptions hp_19s == some []
#guard openInvocationReceiverConsumptions hp_19s == some []
#guard openReceiverHeadConsumptions hp_19s == some []
#guard openReceiverHeadRepeats hp_19s == some []
#guard openPlainCallConsumptions hp_19s == some []
#guard openPlainRouteConsumptions hp_19s == some []
#guard openInvokeCalleeConsumptions hp_19s == some []
#guard heldPlanEvents hp_19s == some []

-- HP-19t: R-1 control (correctly classified): the same with the exported reader establishing the second alias
def hp_19t : Expr :=
  (.algorithmExpr (alg [] [] [privateProp "B" (.alias none [] [] ((.dotCall (.call (.resolve "Build") [.num 5]) "Algorithm" none))), privateProp "A" (.alias none [] [] ((.dotCall (.call (.resolve "Build2") [.num 0]) "Algorithm" none))), privateProp "Observe" (alg [] [] [] [(.binary .add (.dotCall (.resolve "A") "count" none) (.num 0))]), privateProp "Cap" (algWithParameters [{ name := "r", kind := .metaRef }] [] [] [.param "r"]), privateProp "Build" (alg ["z"] [] [{ (privateLocalProp "Z" (.localCapturedAncestorParams ["z"]) (algWithParameters [{ name := "xs", kind := .collecting }] [] [] [(.dotCall (.listLiteral [.num 1, .num 2]) "map" (some [(.algorithmExpr (alg ["n"] [] [] [(.binary .add (.param "n") (.param "z"))]))]))])) with requiredOwnerDepths := some [("z", some 0)] }] [(.call (.resolve "Cap") [(.call (.resolve "Z") [])])]), privateProp "Build2" (alg ["v"] [] [privateProp "W" (algWithParameters [{ name := "xs", kind := .collecting }] [] [] [.resolve "B"])] [(.call (.resolve "Cap") [(.call (.resolve "W") [])])])] [(.dotCall (.resolve "B") "count" none), .resolve "Observe", (.index (.resolve "A") [.num 0])]))
#guard obs hp_19t == "ok raw=S[2, 2, 6] n=3"
#guard structural hp_19t == some "kl-struct-v1:3:n3:2e0n3:6e0s3:0,0,1,;"
#guard exposureAgrees hp_19t
#guard !exposureAgrees (eraseExposure hp_19t)
#guard cacheEntries hp_19t "Observe" == some 1
#guard cacheEntries hp_19t "W" == some 1
#guard cacheEntries hp_19t "Z" == some 1
#guard cacheTotal hp_19t == some 3
#guard openConsumptions hp_19t == some []
#guard openReceiverConsumptions hp_19t == some []
#guard openInvocationReceiverConsumptions hp_19t == some []
#guard openReceiverHeadConsumptions hp_19t == some []
#guard openReceiverHeadRepeats hp_19t == some []
#guard openPlainCallConsumptions hp_19t == some []
#guard openPlainRouteConsumptions hp_19t == some []
#guard openInvokeCalleeConsumptions hp_19t == some []
#guard heldPlanEvents hp_19t == some []

-- HP-19u: R-1: an admitted access of a local-only member is the cell's input read, so the sibling's reuse is refused although the member's body never reads y
def hp_19u : Expr :=
  (.algorithmExpr (alg [] [] [privateProp "Cap" (algWithParameters [{ name := "r", kind := .metaRef }] [] [] [.param "r"]), privateProp "F" (alg ["y"] [] [privateProp "Box" (alg [] [] [{ (publicLocalProp "G" (.localCapturedAncestorParams ["y"]) (alg ["x"] [] [] [(.call (.resolve "if") [.boolLiteral true, (.binary .add (.param "x") (.num 1)), (.binary .add (.param "y") (.num 0))])])) with requiredOwnerDepths := some [("y", some 1)] }] []), { (privateLocalProp "A" (.localCapturedAncestorParams ["y"]) (.alias none [] [] ((.dotCall (.call (.resolve "Cap") [(.dotCall (.resolve "Box") "G" (some [.num 0]))]) "Algorithm" none)))) with requiredOwnerDepths := some [("y", some 0)] }, privateProp "P" (alg [] [] [] [(.binary .add (.call (.resolve "A") [.num 5]) (.num 0))])] [(.call (.resolve "A") [.num 5]), .resolve "P"])] [(.call (.resolve "F") [.num 1])]))
#guard obs hp_19u == "err localOnlyProperty"
#guard errorObs hp_19u == .matched (some { kind := "localOnlyProperty", names := ["A", "captured", "namedAliasReuse"], counts := [] })
#guard cacheEntries hp_19u "P" == some 0
#guard cacheTotal hp_19u == some 0
#guard openConsumptions hp_19u == some []
#guard openReceiverConsumptions hp_19u == some []
#guard openInvocationReceiverConsumptions hp_19u == some []
#guard openReceiverHeadConsumptions hp_19u == some []
#guard openReceiverHeadRepeats hp_19u == some []
#guard openPlainCallConsumptions hp_19u == some []
#guard openPlainRouteConsumptions hp_19u == some []
#guard openInvokeCalleeConsumptions hp_19u == some []
#guard heldPlanEvents hp_19u == some ["Box.G#1 route attached ok []", "Box.G#1 callee attached ok []"]
#guard heldPlanConsumptions hp_19u == some []

-- HP-19v: R-1: the same sibling establishing the cell is refused at the member access (the other row order)
def hp_19v : Expr :=
  (.algorithmExpr (alg [] [] [privateProp "Cap" (algWithParameters [{ name := "r", kind := .metaRef }] [] [] [.param "r"]), privateProp "F" (alg ["y"] [] [privateProp "Box" (alg [] [] [{ (publicLocalProp "G" (.localCapturedAncestorParams ["y"]) (alg ["x"] [] [] [(.call (.resolve "if") [.boolLiteral true, (.binary .add (.param "x") (.num 1)), (.binary .add (.param "y") (.num 0))])])) with requiredOwnerDepths := some [("y", some 1)] }] []), { (privateLocalProp "A" (.localCapturedAncestorParams ["y"]) (.alias none [] [] ((.dotCall (.call (.resolve "Cap") [(.dotCall (.resolve "Box") "G" (some [.num 0]))]) "Algorithm" none)))) with requiredOwnerDepths := some [("y", some 0)] }, privateProp "P" (alg [] [] [] [(.binary .add (.call (.resolve "A") [.num 5]) (.num 0))])] [.resolve "P", (.call (.resolve "A") [.num 5])])] [(.call (.resolve "F") [.num 1])]))
#guard obs hp_19v == "err localOnlyProperty"
#guard errorObs hp_19v == .matched (some { kind := "localOnlyProperty", names := ["G", "captured"], counts := [] })
#guard cacheEntries hp_19v "P" == some 0
#guard cacheTotal hp_19v == some 0
#guard openConsumptions hp_19v == some []
#guard openReceiverConsumptions hp_19v == some []
#guard openInvocationReceiverConsumptions hp_19v == some []
#guard openReceiverHeadConsumptions hp_19v == some []
#guard openReceiverHeadRepeats hp_19v == some []
#guard openPlainCallConsumptions hp_19v == some []
#guard openPlainRouteConsumptions hp_19v == some []
#guard openInvokeCalleeConsumptions hp_19v == some []
#guard heldPlanEvents hp_19v == some ["Box.G#1 route served refused G []"]
#guard heldPlanConsumptions hp_19v == some []

-- HP-19w: R-1 control: the member witness correctly classified keeps S[6, 6]
def hp_19w : Expr :=
  (.algorithmExpr (alg [] [] [privateProp "Cap" (algWithParameters [{ name := "r", kind := .metaRef }] [] [] [.param "r"]), privateProp "F" (alg ["y"] [] [privateProp "Box" (alg [] [] [{ (publicLocalProp "G" (.localCapturedAncestorParams ["y"]) (alg ["x"] [] [] [(.call (.resolve "if") [.boolLiteral true, (.binary .add (.param "x") (.num 1)), (.binary .add (.param "y") (.num 0))])])) with requiredOwnerDepths := some [("y", some 1)] }] []), { (privateLocalProp "A" (.localCapturedAncestorParams ["y"]) (.alias none [] [] ((.dotCall (.call (.resolve "Cap") [(.dotCall (.resolve "Box") "G" (some [.num 0]))]) "Algorithm" none)))) with requiredOwnerDepths := some [("y", some 0)] }, { (privateLocalProp "P" (.localCapturedAncestorParams ["y"]) (alg [] [] [] [(.binary .add (.call (.resolve "A") [.num 5]) (.num 0))])) with requiredOwnerDepths := some [("y", some 0)] }] [(.call (.resolve "A") [.num 5]), .resolve "P"])] [(.call (.resolve "F") [.num 1])]))
#guard obs hp_19w == "ok raw=S[6, 6] n=1"
#guard structural hp_19w == some "kl-struct-v1:2:n3:6e0s2:0,0,;"
#guard exposureAgrees hp_19w
#guard !exposureAgrees (eraseExposure hp_19w)
#guard cacheEntries hp_19w "P" == some 1
#guard cacheTotal hp_19w == some 1
#guard openConsumptions hp_19w == some []
#guard openReceiverConsumptions hp_19w == some []
#guard openInvocationReceiverConsumptions hp_19w == some []
#guard openReceiverHeadConsumptions hp_19w == some []
#guard openReceiverHeadRepeats hp_19w == some []
#guard openPlainCallConsumptions hp_19w == some []
#guard openPlainRouteConsumptions hp_19w == some []
#guard openInvokeCalleeConsumptions hp_19w == some []
#guard heldPlanEvents hp_19w == some ["Box.G#1 route attached ok []", "Box.G#1 callee attached ok []"]
#guard heldPlanConsumptions hp_19w == some []

-- HP-19x: R-1: the same through a CALL of the local-only member as the cell's receiver
def hp_19x : Expr :=
  (.algorithmExpr (alg [] [] [privateProp "Cap" (algWithParameters [{ name := "r", kind := .metaRef }] [] [] [.param "r"]), privateProp "Inc" (alg ["x"] [] [] [(.binary .add (.param "x") (.num 1))]), privateProp "F" (alg ["y"] [] [privateProp "Box" (alg [] [] [{ (publicLocalProp "Mk" (.localCapturedAncestorParams ["y"]) (alg ["k"] [] [] [(.call (.resolve "if") [.boolLiteral true, (.call (.resolve "Cap") [(.call (.resolve "Inc") [.num 0])]), (.binary .add (.param "y") (.num 0))])])) with requiredOwnerDepths := some [("y", some 1)] }] []), { (privateLocalProp "A" (.localCapturedAncestorParams ["y"]) (.alias none [] [] ((.dotCall (.dotCall (.resolve "Box") "Mk" (some [.num 0])) "Algorithm" none)))) with requiredOwnerDepths := some [("y", some 0)] }, privateProp "P" (alg [] [] [] [(.binary .add (.call (.resolve "A") [.num 5]) (.num 0))])] [(.call (.resolve "A") [.num 5]), .resolve "P"])] [(.call (.resolve "F") [.num 1])]))
#guard obs hp_19x == "err localOnlyProperty"
#guard errorObs hp_19x == .matched (some { kind := "localOnlyProperty", names := ["A", "captured", "namedAliasReuse"], counts := [] })
#guard cacheEntries hp_19x "P" == some 0
#guard cacheTotal hp_19x == some 0
#guard openConsumptions hp_19x == some []
#guard openReceiverConsumptions hp_19x == some []
#guard openInvocationReceiverConsumptions hp_19x == some []
#guard openReceiverHeadConsumptions hp_19x == some []
#guard openReceiverHeadRepeats hp_19x == some []
#guard openPlainCallConsumptions hp_19x == some []
#guard openPlainRouteConsumptions hp_19x == some []
#guard openInvokeCalleeConsumptions hp_19x == some []
#guard heldPlanEvents hp_19x == some []

-- HP-19y: R-1: the member call with the sibling first is refused at the member access
def hp_19y : Expr :=
  (.algorithmExpr (alg [] [] [privateProp "Cap" (algWithParameters [{ name := "r", kind := .metaRef }] [] [] [.param "r"]), privateProp "Inc" (alg ["x"] [] [] [(.binary .add (.param "x") (.num 1))]), privateProp "F" (alg ["y"] [] [privateProp "Box" (alg [] [] [{ (publicLocalProp "Mk" (.localCapturedAncestorParams ["y"]) (alg ["k"] [] [] [(.call (.resolve "if") [.boolLiteral true, (.call (.resolve "Cap") [(.call (.resolve "Inc") [.num 0])]), (.binary .add (.param "y") (.num 0))])])) with requiredOwnerDepths := some [("y", some 1)] }] []), { (privateLocalProp "A" (.localCapturedAncestorParams ["y"]) (.alias none [] [] ((.dotCall (.dotCall (.resolve "Box") "Mk" (some [.num 0])) "Algorithm" none)))) with requiredOwnerDepths := some [("y", some 0)] }, privateProp "P" (alg [] [] [] [(.binary .add (.call (.resolve "A") [.num 5]) (.num 0))])] [.resolve "P", (.call (.resolve "A") [.num 5])])] [(.call (.resolve "F") [.num 1])]))
#guard obs hp_19y == "err localOnlyProperty"
#guard errorObs hp_19y == .matched (some { kind := "localOnlyProperty", names := ["Mk", "captured"], counts := [] })
#guard cacheEntries hp_19y "P" == some 0
#guard cacheTotal hp_19y == some 0
#guard openConsumptions hp_19y == some []
#guard openReceiverConsumptions hp_19y == some []
#guard openInvocationReceiverConsumptions hp_19y == some []
#guard openReceiverHeadConsumptions hp_19y == some []
#guard openReceiverHeadRepeats hp_19y == some []
#guard openPlainCallConsumptions hp_19y == some []
#guard openPlainRouteConsumptions hp_19y == some []
#guard openInvokeCalleeConsumptions hp_19y == some []
#guard heldPlanEvents hp_19y == some []

-- HP-19z: R-1: a cold VALUE channel of a cell known to depend on y is refused before it runs
def hp_19z : Expr :=
  (.algorithmExpr (alg [] [] [privateProp "Cap" (algWithParameters [{ name := "r", kind := .metaRef }] [] [] [.param "r"]), privateProp "Effect" (algWithParameters [{ name := "xs", kind := .collecting }] [] [] [(.call (.resolve "tick") [])]), privateProp "Sel" (alg ["k"] [] [] [(.call (.resolve "if") [(.comparison (.param "k") [{ op := .eq, operand := (.num 1) }]), (.call (.resolve "Cap") [(.call (.resolve "Effect") [])]), (.call (.resolve "Cap") [(.call (.resolve "Effect") [])])])]), privateProp "Same" (alg ["f", "f"] [] [] [.num 0]), privateProp "F" (alg ["y"] [] [{ (privateLocalProp "A" (.localCapturedAncestorParams ["y"]) (.alias none [] [] ((.dotCall (.call (.resolve "Sel") [.param "y"]) "Algorithm" none)))) with requiredOwnerDepths := some [("y", some 0)] }, privateProp "P" (alg [] [] [] [(.binary .add (.resolve "A") (.num 0))])] [(.call (.resolve "Same") [.resolve "A", .resolve "A"]), .resolve "P"])] [(.call (.resolve "F") [.num 1])]))
#guard obs hp_19z == "err localOnlyProperty"
#guard errorObs hp_19z == .matched (some { kind := "localOnlyProperty", names := ["A", "captured", "namedAliasReuse"], counts := [] })
#guard ((runCountedM hp_19z).runState EvalState.empty).2.tickCounter == 0
#guard cacheEntries hp_19z "P" == some 0
#guard cacheTotal hp_19z == some 0
#guard openConsumptions hp_19z == some []
#guard openReceiverConsumptions hp_19z == some []
#guard openInvocationReceiverConsumptions hp_19z == some []
#guard openReceiverHeadConsumptions hp_19z == some []
#guard openReceiverHeadRepeats hp_19z == some []
#guard openPlainCallConsumptions hp_19z == some []
#guard openPlainRouteConsumptions hp_19z == some []
#guard openInvokeCalleeConsumptions hp_19z == some []
#guard heldPlanEvents hp_19z == some []

-- HP-20a: R-1 (open route): an open-provided local-only member's admitted access is the cell's input read, so the sibling's reuse is refused (formerly S[6, 6], unrefused)
def hp_20a : Expr :=
  (.algorithmExpr (alg [] [] [privateProp "Cap" (algWithParameters [{ name := "r", kind := .metaRef }] [] [] [.param "r"]), privateProp "F" (alg ["y"] [.resolve "Box"] [privateProp "Box" (alg [] [] [{ (publicLocalProp "G" (.localCapturedAncestorParams ["y"]) (alg ["x"] [] [] [(.call (.resolve "if") [.boolLiteral true, (.binary .add (.param "x") (.num 1)), (.binary .add (.param "y") (.num 0))])])) with requiredOwnerDepths := some [("y", some 1)] }] []), { (privateLocalProp "A" (.localCapturedAncestorParams ["y"]) (.alias none [] [] ((.dotCall (.call (.resolve "Cap") [(.call (.resolve "G") [.num 0])]) "Algorithm" none)))) with requiredOwnerDepths := some [("y", some 0)] }, privateProp "P" (alg [] [] [] [(.binary .add (.call (.resolve "A") [.num 5]) (.num 0))])] [(.call (.resolve "A") [.num 5]), .resolve "P"])] [(.call (.resolve "F") [.num 1])]))
#guard obs hp_20a == "err localOnlyProperty"
#guard errorObs hp_20a == .matched (some { kind := "localOnlyProperty", names := ["A", "captured", "namedAliasReuse"], counts := [] })
#guard cacheEntries hp_20a "P" == some 0
#guard cacheTotal hp_20a == some 0
#guard openConsumptions hp_20a == some ["A|G|Box|captured(y)@0|"]
#guard openReceiverConsumptions hp_20a == some []
#guard openInvocationReceiverConsumptions hp_20a == some []
#guard openReceiverHeadConsumptions hp_20a == some []
#guard openReceiverHeadRepeats hp_20a == some []
#guard openPlainCallConsumptions hp_20a == some []
#guard openPlainRouteConsumptions hp_20a == some []
#guard openInvokeCalleeConsumptions hp_20a == some []
#guard heldPlanEvents hp_20a == some []

-- HP-20b: R-1 (open route): the same sibling establishing the cell is refused at the member access in the row (the other row order)
def hp_20b : Expr :=
  (.algorithmExpr (alg [] [] [privateProp "Cap" (algWithParameters [{ name := "r", kind := .metaRef }] [] [] [.param "r"]), privateProp "F" (alg ["y"] [.resolve "Box"] [privateProp "Box" (alg [] [] [{ (publicLocalProp "G" (.localCapturedAncestorParams ["y"]) (alg ["x"] [] [] [(.call (.resolve "if") [.boolLiteral true, (.binary .add (.param "x") (.num 1)), (.binary .add (.param "y") (.num 0))])])) with requiredOwnerDepths := some [("y", some 1)] }] []), { (privateLocalProp "A" (.localCapturedAncestorParams ["y"]) (.alias none [] [] ((.dotCall (.call (.resolve "Cap") [(.call (.resolve "G") [.num 0])]) "Algorithm" none)))) with requiredOwnerDepths := some [("y", some 0)] }, privateProp "P" (alg [] [] [] [(.binary .add (.call (.resolve "A") [.num 5]) (.num 0))])] [.resolve "P", (.call (.resolve "A") [.num 5])])] [(.call (.resolve "F") [.num 1])]))
#guard obs hp_20b == "err localOnlyProperty"
#guard errorObs hp_20b == .matched (some { kind := "localOnlyProperty", names := ["G", "captured"], counts := [] })
#guard cacheEntries hp_20b "P" == some 0
#guard cacheTotal hp_20b == some 0
#guard openConsumptions hp_20b == some ["A|G|Box|captured(y)@0|"]
#guard openReceiverConsumptions hp_20b == some []
#guard openInvocationReceiverConsumptions hp_20b == some []
#guard openReceiverHeadConsumptions hp_20b == some []
#guard openReceiverHeadRepeats hp_20b == some []
#guard openPlainCallConsumptions hp_20b == some []
#guard openPlainRouteConsumptions hp_20b == some []
#guard openInvokeCalleeConsumptions hp_20b == some []
#guard heldPlanEvents hp_20b == some []

-- HP-20c: R-1 control: the open witness correctly classified keeps S[6, 6]
def hp_20c : Expr :=
  (.algorithmExpr (alg [] [] [privateProp "Cap" (algWithParameters [{ name := "r", kind := .metaRef }] [] [] [.param "r"]), privateProp "F" (alg ["y"] [.resolve "Box"] [privateProp "Box" (alg [] [] [{ (publicLocalProp "G" (.localCapturedAncestorParams ["y"]) (alg ["x"] [] [] [(.call (.resolve "if") [.boolLiteral true, (.binary .add (.param "x") (.num 1)), (.binary .add (.param "y") (.num 0))])])) with requiredOwnerDepths := some [("y", some 1)] }] []), { (privateLocalProp "A" (.localCapturedAncestorParams ["y"]) (.alias none [] [] ((.dotCall (.call (.resolve "Cap") [(.call (.resolve "G") [.num 0])]) "Algorithm" none)))) with requiredOwnerDepths := some [("y", some 0)] }, { (privateLocalProp "P" (.localCapturedAncestorParams ["y"]) (alg [] [] [] [(.binary .add (.call (.resolve "A") [.num 5]) (.num 0))])) with requiredOwnerDepths := some [("y", some 0)] }] [.resolve "P", (.call (.resolve "A") [.num 5])])] [(.call (.resolve "F") [.num 1])]))
#guard obs hp_20c == "ok raw=S[6, 6] n=1"
#guard structural hp_20c == some "kl-struct-v1:2:n3:6e0s2:0,0,;"
#guard exposureAgrees hp_20c
#guard !exposureAgrees (eraseExposure hp_20c)
#guard cacheEntries hp_20c "P" == some 1
#guard cacheTotal hp_20c == some 1
#guard openConsumptions hp_20c == some ["A|G|Box|captured(y)@0|"]
#guard openReceiverConsumptions hp_20c == some []
#guard openInvocationReceiverConsumptions hp_20c == some []
#guard openReceiverHeadConsumptions hp_20c == some []
#guard openReceiverHeadRepeats hp_20c == some []
#guard openPlainCallConsumptions hp_20c == some []
#guard openPlainRouteConsumptions hp_20c == some []
#guard openInvokeCalleeConsumptions hp_20c == some []
#guard heldPlanEvents hp_20c == some []

-- HP-20d: R-1 (open route): the access recorded on a cell whose reuse the row's cell makes is forwarded, so the sibling's reuse is refused
def hp_20d : Expr :=
  (.algorithmExpr (alg [] [] [privateProp "Cap" (algWithParameters [{ name := "r", kind := .metaRef }] [] [] [.param "r"]), privateProp "F" (alg ["y"] [.resolve "Box"] [privateProp "Box" (alg [] [] [{ (publicLocalProp "G" (.localCapturedAncestorParams ["y"]) (alg ["x"] [] [] [(.call (.resolve "if") [.boolLiteral true, (.binary .add (.param "x") (.num 1)), (.binary .add (.param "y") (.num 0))])])) with requiredOwnerDepths := some [("y", some 1)] }] []), { (privateLocalProp "B" (.localCapturedAncestorParams ["y"]) (.alias none [] [] ((.dotCall (.call (.resolve "Cap") [(.call (.resolve "G") [.num 0])]) "Algorithm" none)))) with requiredOwnerDepths := some [("y", some 0)] }, { (privateLocalProp "A" (.localCapturedAncestorParams ["y"]) (.alias none [] [] ((.dotCall (.call (.resolve "Cap") [(.call (.resolve "B") [.num 0])]) "Algorithm" none)))) with requiredOwnerDepths := some [("y", some 0)] }, privateProp "P" (alg [] [] [] [(.binary .add (.call (.resolve "A") [.num 5]) (.num 0))])] [(.call (.resolve "B") [.num 5]), (.call (.resolve "A") [.num 5]), .resolve "P"])] [(.call (.resolve "F") [.num 1])]))
#guard obs hp_20d == "err localOnlyProperty"
#guard errorObs hp_20d == .matched (some { kind := "localOnlyProperty", names := ["A", "captured", "namedAliasReuse"], counts := [] })
#guard cacheEntries hp_20d "P" == some 0
#guard cacheTotal hp_20d == some 0
#guard openConsumptions hp_20d == some ["B|G|Box|captured(y)@0|"]
#guard openReceiverConsumptions hp_20d == some []
#guard openInvocationReceiverConsumptions hp_20d == some []
#guard openReceiverHeadConsumptions hp_20d == some []
#guard openReceiverHeadRepeats hp_20d == some []
#guard openPlainCallConsumptions hp_20d == some []
#guard openPlainRouteConsumptions hp_20d == some []
#guard openInvokeCalleeConsumptions hp_20d == some []
#guard heldPlanEvents hp_20d == some []

-- HP-20e: R-1 (open route): the forwarded shape with the sibling first is refused at the member access
def hp_20e : Expr :=
  (.algorithmExpr (alg [] [] [privateProp "Cap" (algWithParameters [{ name := "r", kind := .metaRef }] [] [] [.param "r"]), privateProp "F" (alg ["y"] [.resolve "Box"] [privateProp "Box" (alg [] [] [{ (publicLocalProp "G" (.localCapturedAncestorParams ["y"]) (alg ["x"] [] [] [(.call (.resolve "if") [.boolLiteral true, (.binary .add (.param "x") (.num 1)), (.binary .add (.param "y") (.num 0))])])) with requiredOwnerDepths := some [("y", some 1)] }] []), { (privateLocalProp "B" (.localCapturedAncestorParams ["y"]) (.alias none [] [] ((.dotCall (.call (.resolve "Cap") [(.call (.resolve "G") [.num 0])]) "Algorithm" none)))) with requiredOwnerDepths := some [("y", some 0)] }, { (privateLocalProp "A" (.localCapturedAncestorParams ["y"]) (.alias none [] [] ((.dotCall (.call (.resolve "Cap") [(.call (.resolve "B") [.num 0])]) "Algorithm" none)))) with requiredOwnerDepths := some [("y", some 0)] }, privateProp "P" (alg [] [] [] [(.binary .add (.call (.resolve "A") [.num 5]) (.num 0))])] [.resolve "P", (.call (.resolve "B") [.num 5]), (.call (.resolve "A") [.num 5])])] [(.call (.resolve "F") [.num 1])]))
#guard obs hp_20e == "err localOnlyProperty"
#guard errorObs hp_20e == .matched (some { kind := "localOnlyProperty", names := ["G", "captured"], counts := [] })
#guard cacheEntries hp_20e "P" == some 0
#guard cacheTotal hp_20e == some 0
#guard openConsumptions hp_20e == some ["B|G|Box|captured(y)@0|"]
#guard openReceiverConsumptions hp_20e == some []
#guard openInvocationReceiverConsumptions hp_20e == some []
#guard openReceiverHeadConsumptions hp_20e == some []
#guard openReceiverHeadRepeats hp_20e == some []
#guard openPlainCallConsumptions hp_20e == some []
#guard openPlainRouteConsumptions hp_20e == some []
#guard openInvokeCalleeConsumptions hp_20e == some []
#guard heldPlanEvents hp_20e == some []

-- HP-20f: R-1 (open route): a cold VALUE channel of a cell known to depend on an open access is refused before its effect runs
def hp_20f : Expr :=
  (.algorithmExpr (alg [] [] [privateProp "Cap" (algWithParameters [{ name := "r", kind := .metaRef }] [] [] [.param "r"]), privateProp "Effect" (algWithParameters [{ name := "xs", kind := .collecting }] [] [] [(.call (.resolve "tick") [])]), privateProp "Same" (alg ["f", "f"] [] [] [.num 0]), privateProp "F" (alg ["y"] [.resolve "Box"] [privateProp "Box" (alg [] [] [{ (publicLocalProp "Sel" (.localCapturedAncestorParams ["y"]) (alg ["k"] [] [] [(.call (.resolve "if") [.boolLiteral true, (.call (.resolve "Cap") [(.call (.resolve "Effect") [])]), (.binary .add (.param "y") (.num 0))])])) with requiredOwnerDepths := some [("y", some 1)] }] []), { (privateLocalProp "A" (.localCapturedAncestorParams ["y"]) (.alias none [] [] ((.dotCall (.call (.resolve "Sel") [.num 1]) "Algorithm" none)))) with requiredOwnerDepths := some [("y", some 0)] }, privateProp "P" (alg [] [] [] [(.binary .add (.resolve "A") (.num 0))])] [(.call (.resolve "Same") [.resolve "A", .resolve "A"]), .resolve "P"])] [(.call (.resolve "F") [.num 1])]))
#guard obs hp_20f == "err localOnlyProperty"
#guard errorObs hp_20f == .matched (some { kind := "localOnlyProperty", names := ["A", "captured", "namedAliasReuse"], counts := [] })
#guard ((runCountedM hp_20f).runState EvalState.empty).2.tickCounter == 0
#guard cacheEntries hp_20f "P" == some 0
#guard cacheTotal hp_20f == some 0
#guard openConsumptions hp_20f == some []
#guard openReceiverConsumptions hp_20f == some ["A|Sel|Box|captured(y)@0|"]
#guard openInvocationReceiverConsumptions hp_20f == some []
#guard openReceiverHeadConsumptions hp_20f == some []
#guard openReceiverHeadRepeats hp_20f == some []
#guard openPlainCallConsumptions hp_20f == some []
#guard openPlainRouteConsumptions hp_20f == some []
#guard openInvokeCalleeConsumptions hp_20f == some []
#guard heldPlanEvents hp_20f == some []

-- HP-20g: R-1 control: an EXPORTED member of a local-only provider is no input; the exported sibling shares the cell
def hp_20g : Expr :=
  (.algorithmExpr (alg [] [] [privateProp "Cap" (algWithParameters [{ name := "r", kind := .metaRef }] [] [] [.param "r"]), privateProp "F" (alg ["y"] [.resolve "Box"] [privateProp "Box" (alg [] [] [{ (publicLocalProp "H" (.localCapturedAncestorParams ["y"]) (alg [] [] [] [(.binary .add (.param "y") (.num 0))])) with requiredOwnerDepths := some [("y", some 1)] }, publicProp "G" (alg ["x"] [] [] [(.binary .add (.param "x") (.num 1))])] []), privateProp "A" (.alias none [] [] ((.dotCall (.call (.resolve "Cap") [(.call (.resolve "G") [.num 0])]) "Algorithm" none))), privateProp "P" (alg [] [] [] [(.binary .add (.call (.resolve "A") [.num 5]) (.num 0))])] [.resolve "P", (.call (.resolve "A") [.num 5])])] [(.call (.resolve "F") [.num 1])]))
#guard obs hp_20g == "ok raw=S[6, 6] n=1"
#guard structural hp_20g == some "kl-struct-v1:2:n3:6e0s2:0,0,;"
#guard exposureAgrees hp_20g
#guard !exposureAgrees (eraseExposure hp_20g)
#guard cacheEntries hp_20g "P" == some 1
#guard cacheTotal hp_20g == some 1
#guard openConsumptions hp_20g == some ["A|G|Box|exported@|"]
#guard openReceiverConsumptions hp_20g == some []
#guard openInvocationReceiverConsumptions hp_20g == some []
#guard openReceiverHeadConsumptions hp_20g == some []
#guard openReceiverHeadRepeats hp_20g == some []
#guard openPlainCallConsumptions hp_20g == some []
#guard openPlainRouteConsumptions hp_20g == some []
#guard openInvokeCalleeConsumptions hp_20g == some []
#guard heldPlanEvents hp_20g == some []

-- HP-20h: R-1 open-target rule: a local-only open target's path step is the cell's input read, so the sibling's reuse is refused (attached read first; formerly S[6, 6], unrefused)
def hp_20h : Expr :=
  (.algorithmExpr (alg [] [] [privateProp "Cap" (algWithParameters [{ name := "r", kind := .metaRef }] [] [] [.param "r"]), privateProp "F" (alg ["y"] [(.dotCall (.resolve "Box") "Sub" none)] [privateProp "Box" (alg [] [] [{ (publicLocalProp "Sub" (.localCapturedAncestorParams ["y"]) (.alias none [] [publicProp "G" (alg ["x"] [] [] [(.binary .add (.param "x") (.num 1))])] (.param "y") none false)) with requiredOwnerDepths := some [("y", some 1)] }] [.num 0]), { (privateLocalProp "A" (.localCapturedAncestorParams ["y"]) (.alias none [] [] ((.dotCall (.call (.resolve "Cap") [(.call (.resolve "G") [.num 0])]) "Algorithm" none)))) with requiredOwnerDepths := some [("y", some 0)] }, privateProp "P" (alg [] [] [] [(.binary .add (.call (.resolve "A") [.num 5]) (.num 0))])] [(.call (.resolve "A") [.num 5]), .resolve "P"])] [(.call (.resolve "F") [.num 1])]))
#guard obs hp_20h == "err localOnlyProperty"
#guard errorObs hp_20h == .matched (some { kind := "localOnlyProperty", names := ["A", "captured", "namedAliasReuse"], counts := [] })
#guard cacheEntries hp_20h "P" == some 0
#guard cacheTotal hp_20h == some 0
#guard openConsumptions hp_20h == some ["A|G|Box.Sub|exported@|Box.Sub:Box.Sub[captured(y)]@0"]
#guard openReceiverConsumptions hp_20h == some []
#guard openInvocationReceiverConsumptions hp_20h == some []
#guard openReceiverHeadConsumptions hp_20h == some []
#guard openReceiverHeadRepeats hp_20h == some []
#guard openPlainCallConsumptions hp_20h == some []
#guard openPlainRouteConsumptions hp_20h == some []
#guard openInvokeCalleeConsumptions hp_20h == some []
#guard heldPlanEvents hp_20h == some []

-- HP-20i: R-1 open-target rule: the sibling first is refused at the target's step Sub (formerly S[6, 6], unrefused)
def hp_20i : Expr :=
  (.algorithmExpr (alg [] [] [privateProp "Cap" (algWithParameters [{ name := "r", kind := .metaRef }] [] [] [.param "r"]), privateProp "F" (alg ["y"] [(.dotCall (.resolve "Box") "Sub" none)] [privateProp "Box" (alg [] [] [{ (publicLocalProp "Sub" (.localCapturedAncestorParams ["y"]) (.alias none [] [publicProp "G" (alg ["x"] [] [] [(.binary .add (.param "x") (.num 1))])] (.param "y") none false)) with requiredOwnerDepths := some [("y", some 1)] }] [.num 0]), { (privateLocalProp "A" (.localCapturedAncestorParams ["y"]) (.alias none [] [] ((.dotCall (.call (.resolve "Cap") [(.call (.resolve "G") [.num 0])]) "Algorithm" none)))) with requiredOwnerDepths := some [("y", some 0)] }, privateProp "P" (alg [] [] [] [(.binary .add (.call (.resolve "A") [.num 5]) (.num 0))])] [.resolve "P", (.call (.resolve "A") [.num 5])])] [(.call (.resolve "F") [.num 1])]))
#guard obs hp_20i == "err localOnlyProperty"
#guard errorObs hp_20i == .matched (some { kind := "localOnlyProperty", names := ["Sub", "captured"], counts := [] })
#guard cacheEntries hp_20i "P" == some 0
#guard cacheTotal hp_20i == some 0
#guard openConsumptions hp_20i == some ["A|G|Box.Sub|exported@|Box.Sub:Box.Sub[captured(y)]@0"]
#guard openReceiverConsumptions hp_20i == some []
#guard openInvocationReceiverConsumptions hp_20i == some []
#guard openReceiverHeadConsumptions hp_20i == some []
#guard openReceiverHeadRepeats hp_20i == some []
#guard openPlainCallConsumptions hp_20i == some []
#guard openPlainRouteConsumptions hp_20i == some []
#guard openInvokeCalleeConsumptions hp_20i == some []
#guard heldPlanEvents hp_20i == some []

-- HP-22a: R-1 open-target rule: the sibling's own direct use through open Box.Sub is refused at the step Sub
def hp_22a : Expr :=
  (.algorithmExpr (alg [] [] [privateProp "Cap" (algWithParameters [{ name := "r", kind := .metaRef }] [] [] [.param "r"]), privateProp "F" (alg ["y"] [(.dotCall (.resolve "Box") "Sub" none)] [privateProp "Box" (alg [] [] [{ (publicLocalProp "Sub" (.localCapturedAncestorParams ["y"]) (.alias none [] [publicProp "G" (alg ["x"] [] [] [(.binary .add (.param "x") (.num 1))])] (.param "y") none false)) with requiredOwnerDepths := some [("y", some 1)] }] [.num 0]), privateProp "Other" (alg [] [] [publicProp "K" (alg ["x"] [] [] [(.binary .add (.param "x") (.num 1))])] []), { (privateLocalProp "A" (.localCapturedAncestorParams ["y"]) (.alias none [] [] ((.dotCall (.call (.resolve "Cap") [(.call (.resolve "G") [.num 0])]) "Algorithm" none)))) with requiredOwnerDepths := some [("y", some 0)] }, privateProp "P" (alg [] [] [] [(.binary .add (.call (.resolve "G") [.num 5]) (.num 0))])] [.resolve "P"])] [(.call (.resolve "F") [.num 1])]))
#guard obs hp_22a == "err localOnlyProperty"
#guard errorObs hp_22a == .matched (some { kind := "localOnlyProperty", names := ["Sub", "captured"], counts := [] })
#guard cacheEntries hp_22a "P" == some 0
#guard cacheTotal hp_22a == some 0
#guard openConsumptions hp_22a == some []
#guard openReceiverConsumptions hp_22a == some []
#guard openInvocationReceiverConsumptions hp_22a == some []
#guard openReceiverHeadConsumptions hp_22a == some []
#guard openReceiverHeadRepeats hp_22a == some []
#guard openPlainCallConsumptions hp_22a == some []
#guard openPlainRouteConsumptions hp_22a == some []
#guard openInvokeCalleeConsumptions hp_22a == some []
#guard heldPlanEvents hp_22a == some []

-- HP-22b: R-1 open-target rule: open L with L = Box.Sub, attached read first — the reuse is refused (formerly unrefused)
def hp_22b : Expr :=
  (.algorithmExpr (alg [] [] [privateProp "Cap" (algWithParameters [{ name := "r", kind := .metaRef }] [] [] [.param "r"]), privateProp "F" (alg ["y"] [.resolve "L"] [privateProp "Box" (alg [] [] [{ (publicLocalProp "Sub" (.localCapturedAncestorParams ["y"]) (.alias none [] [publicProp "G" (alg ["x"] [] [] [(.binary .add (.param "x") (.num 1))])] (.param "y") none false)) with requiredOwnerDepths := some [("y", some 1)] }] [.num 0]), privateProp "Other" (alg [] [] [publicProp "K" (alg ["x"] [] [] [(.binary .add (.param "x") (.num 1))])] []), { (privateLocalProp "L" (.localCapturedAncestorParams ["y"]) (.alias none [] [] ((.dotCall (.resolve "Box") "Sub" none)))) with requiredOwnerDepths := some [("y", some 0)] }, { (privateLocalProp "A" (.localCapturedAncestorParams ["y"]) (.alias none [] [] ((.dotCall (.call (.resolve "Cap") [(.call (.resolve "G") [.num 0])]) "Algorithm" none)))) with requiredOwnerDepths := some [("y", some 0)] }, privateProp "P" (alg [] [] [] [(.binary .add (.call (.resolve "A") [.num 5]) (.num 0))])] [(.call (.resolve "A") [.num 5]), .resolve "P"])] [(.call (.resolve "F") [.num 1])]))
#guard obs hp_22b == "err localOnlyProperty"
#guard errorObs hp_22b == .matched (some { kind := "localOnlyProperty", names := ["A", "captured", "namedAliasReuse"], counts := [] })
#guard cacheEntries hp_22b "P" == some 0
#guard cacheTotal hp_22b == some 0
#guard openConsumptions hp_22b == some ["A|G|L|exported@|L:Box.Sub[captured(y)]@0"]
#guard openReceiverConsumptions hp_22b == some []
#guard openInvocationReceiverConsumptions hp_22b == some []
#guard openReceiverHeadConsumptions hp_22b == some []
#guard openReceiverHeadRepeats hp_22b == some []
#guard openPlainCallConsumptions hp_22b == some []
#guard openPlainRouteConsumptions hp_22b == some []
#guard openInvokeCalleeConsumptions hp_22b == some []
#guard heldPlanEvents hp_22b == some []

-- HP-22c: R-1 open-target rule: open L with L = Box.Sub, the sibling first — refused at the reference's step Sub (formerly unrefused)
def hp_22c : Expr :=
  (.algorithmExpr (alg [] [] [privateProp "Cap" (algWithParameters [{ name := "r", kind := .metaRef }] [] [] [.param "r"]), privateProp "F" (alg ["y"] [.resolve "L"] [privateProp "Box" (alg [] [] [{ (publicLocalProp "Sub" (.localCapturedAncestorParams ["y"]) (.alias none [] [publicProp "G" (alg ["x"] [] [] [(.binary .add (.param "x") (.num 1))])] (.param "y") none false)) with requiredOwnerDepths := some [("y", some 1)] }] [.num 0]), privateProp "Other" (alg [] [] [publicProp "K" (alg ["x"] [] [] [(.binary .add (.param "x") (.num 1))])] []), { (privateLocalProp "L" (.localCapturedAncestorParams ["y"]) (.alias none [] [] ((.dotCall (.resolve "Box") "Sub" none)))) with requiredOwnerDepths := some [("y", some 0)] }, { (privateLocalProp "A" (.localCapturedAncestorParams ["y"]) (.alias none [] [] ((.dotCall (.call (.resolve "Cap") [(.call (.resolve "G") [.num 0])]) "Algorithm" none)))) with requiredOwnerDepths := some [("y", some 0)] }, privateProp "P" (alg [] [] [] [(.binary .add (.call (.resolve "A") [.num 5]) (.num 0))])] [.resolve "P", (.call (.resolve "A") [.num 5])])] [(.call (.resolve "F") [.num 1])]))
#guard obs hp_22c == "err localOnlyProperty"
#guard errorObs hp_22c == .matched (some { kind := "localOnlyProperty", names := ["Sub", "captured"], counts := [] })
#guard cacheEntries hp_22c "P" == some 0
#guard cacheTotal hp_22c == some 0
#guard openConsumptions hp_22c == some ["A|G|L|exported@|L:Box.Sub[captured(y)]@0"]
#guard openReceiverConsumptions hp_22c == some []
#guard openInvocationReceiverConsumptions hp_22c == some []
#guard openReceiverHeadConsumptions hp_22c == some []
#guard openReceiverHeadRepeats hp_22c == some []
#guard openPlainCallConsumptions hp_22c == some []
#guard openPlainRouteConsumptions hp_22c == some []
#guard openInvokeCalleeConsumptions hp_22c == some []
#guard heldPlanEvents hp_22c == some []

-- HP-22d: R-1 open-target rule: the sibling's own direct use through open L is refused at the reference's step Sub
def hp_22d : Expr :=
  (.algorithmExpr (alg [] [] [privateProp "Cap" (algWithParameters [{ name := "r", kind := .metaRef }] [] [] [.param "r"]), privateProp "F" (alg ["y"] [.resolve "L"] [privateProp "Box" (alg [] [] [{ (publicLocalProp "Sub" (.localCapturedAncestorParams ["y"]) (.alias none [] [publicProp "G" (alg ["x"] [] [] [(.binary .add (.param "x") (.num 1))])] (.param "y") none false)) with requiredOwnerDepths := some [("y", some 1)] }] [.num 0]), privateProp "Other" (alg [] [] [publicProp "K" (alg ["x"] [] [] [(.binary .add (.param "x") (.num 1))])] []), { (privateLocalProp "L" (.localCapturedAncestorParams ["y"]) (.alias none [] [] ((.dotCall (.resolve "Box") "Sub" none)))) with requiredOwnerDepths := some [("y", some 0)] }, { (privateLocalProp "A" (.localCapturedAncestorParams ["y"]) (.alias none [] [] ((.dotCall (.call (.resolve "Cap") [(.call (.resolve "G") [.num 0])]) "Algorithm" none)))) with requiredOwnerDepths := some [("y", some 0)] }, privateProp "P" (alg [] [] [] [(.binary .add (.call (.resolve "G") [.num 5]) (.num 0))])] [.resolve "P"])] [(.call (.resolve "F") [.num 1])]))
#guard obs hp_22d == "err localOnlyProperty"
#guard errorObs hp_22d == .matched (some { kind := "localOnlyProperty", names := ["Sub", "captured"], counts := [] })
#guard cacheEntries hp_22d "P" == some 0
#guard cacheTotal hp_22d == some 0
#guard openConsumptions hp_22d == some []
#guard openReceiverConsumptions hp_22d == some []
#guard openInvocationReceiverConsumptions hp_22d == some []
#guard openReceiverHeadConsumptions hp_22d == some []
#guard openReceiverHeadRepeats hp_22d == some []
#guard openPlainCallConsumptions hp_22d == some []
#guard openPlainRouteConsumptions hp_22d == some []
#guard openInvokeCalleeConsumptions hp_22d == some []
#guard heldPlanEvents hp_22d == some []

-- HP-22e: R-1 open-target rule: the row reads through the level first (memoized in C#), attached read of the cell next — the reuse is refused, as from a cold level
def hp_22e : Expr :=
  (.algorithmExpr (alg [] [] [privateProp "Cap" (algWithParameters [{ name := "r", kind := .metaRef }] [] [] [.param "r"]), privateProp "F" (alg ["y"] [(.dotCall (.resolve "Box") "Sub" none)] [privateProp "Box" (alg [] [] [{ (publicLocalProp "Sub" (.localCapturedAncestorParams ["y"]) (.alias none [] [publicProp "G" (alg ["x"] [] [] [(.binary .add (.param "x") (.num 1))])] (.param "y") none false)) with requiredOwnerDepths := some [("y", some 1)] }] [.num 0]), privateProp "Other" (alg [] [] [publicProp "K" (alg ["x"] [] [] [(.binary .add (.param "x") (.num 1))])] []), { (privateLocalProp "A" (.localCapturedAncestorParams ["y"]) (.alias none [] [] ((.dotCall (.call (.resolve "Cap") [(.call (.resolve "G") [.num 0])]) "Algorithm" none)))) with requiredOwnerDepths := some [("y", some 0)] }, privateProp "P" (alg [] [] [] [(.binary .add (.call (.resolve "A") [.num 5]) (.num 0))])] [(.call (.resolve "G") [.num 1]), (.call (.resolve "A") [.num 5]), .resolve "P"])] [(.call (.resolve "F") [.num 1])]))
#guard obs hp_22e == "err localOnlyProperty"
#guard errorObs hp_22e == .matched (some { kind := "localOnlyProperty", names := ["A", "captured", "namedAliasReuse"], counts := [] })
#guard cacheEntries hp_22e "P" == some 0
#guard cacheTotal hp_22e == some 0
#guard openConsumptions hp_22e == some ["A|G|Box.Sub|exported@|Box.Sub:Box.Sub[captured(y)]@0"]
#guard openReceiverConsumptions hp_22e == some []
#guard openInvocationReceiverConsumptions hp_22e == some []
#guard openReceiverHeadConsumptions hp_22e == some []
#guard openReceiverHeadRepeats hp_22e == some []
#guard openPlainCallConsumptions hp_22e == some []
#guard openPlainRouteConsumptions hp_22e == some []
#guard openInvokeCalleeConsumptions hp_22e == some []
#guard heldPlanEvents hp_22e == some []

-- HP-22f: R-1 open-target rule: the row reads through the level first, the sibling establishes the cell — refused at the step, as from a cold level
def hp_22f : Expr :=
  (.algorithmExpr (alg [] [] [privateProp "Cap" (algWithParameters [{ name := "r", kind := .metaRef }] [] [] [.param "r"]), privateProp "F" (alg ["y"] [(.dotCall (.resolve "Box") "Sub" none)] [privateProp "Box" (alg [] [] [{ (publicLocalProp "Sub" (.localCapturedAncestorParams ["y"]) (.alias none [] [publicProp "G" (alg ["x"] [] [] [(.binary .add (.param "x") (.num 1))])] (.param "y") none false)) with requiredOwnerDepths := some [("y", some 1)] }] [.num 0]), privateProp "Other" (alg [] [] [publicProp "K" (alg ["x"] [] [] [(.binary .add (.param "x") (.num 1))])] []), { (privateLocalProp "A" (.localCapturedAncestorParams ["y"]) (.alias none [] [] ((.dotCall (.call (.resolve "Cap") [(.call (.resolve "G") [.num 0])]) "Algorithm" none)))) with requiredOwnerDepths := some [("y", some 0)] }, privateProp "P" (alg [] [] [] [(.binary .add (.call (.resolve "A") [.num 5]) (.num 0))])] [(.call (.resolve "G") [.num 1]), .resolve "P", (.call (.resolve "A") [.num 5])])] [(.call (.resolve "F") [.num 1])]))
#guard obs hp_22f == "err localOnlyProperty"
#guard errorObs hp_22f == .matched (some { kind := "localOnlyProperty", names := ["Sub", "captured"], counts := [] })
#guard cacheEntries hp_22f "P" == some 0
#guard cacheTotal hp_22f == some 0
#guard openConsumptions hp_22f == some ["A|G|Box.Sub|exported@|Box.Sub:Box.Sub[captured(y)]@0"]
#guard openReceiverConsumptions hp_22f == some []
#guard openInvocationReceiverConsumptions hp_22f == some []
#guard openReceiverHeadConsumptions hp_22f == some []
#guard openReceiverHeadRepeats hp_22f == some []
#guard openPlainCallConsumptions hp_22f == some []
#guard openPlainRouteConsumptions hp_22f == some []
#guard openInvokeCalleeConsumptions hp_22f == some []
#guard heldPlanEvents hp_22f == some []

-- HP-22g: R-1 open-target rule: G from the self-contained Other beside a local-only sibling target, attached read first — the unrelated target's admission is recorded, the reuse refused
def hp_22g : Expr :=
  (.algorithmExpr (alg [] [] [privateProp "Cap" (algWithParameters [{ name := "r", kind := .metaRef }] [] [] [.param "r"]), privateProp "F" (alg ["y"] [(.dotCall (.resolve "Box") "Sub" none), .resolve "Other"] [privateProp "Box" (alg [] [] [{ (publicLocalProp "Sub" (.localCapturedAncestorParams ["y"]) (.alias none [] [publicProp "H" (alg ["x"] [] [] [(.binary .add (.param "x") (.num 1))])] (.param "y") none false)) with requiredOwnerDepths := some [("y", some 1)] }] [.num 0]), privateProp "Other" (alg [] [] [publicProp "G" (alg ["x"] [] [] [(.binary .add (.param "x") (.num 1))])] []), { (privateLocalProp "A" (.localCapturedAncestorParams ["y"]) (.alias none [] [] ((.dotCall (.call (.resolve "Cap") [(.call (.resolve "G") [.num 0])]) "Algorithm" none)))) with requiredOwnerDepths := some [("y", some 0)] }, privateProp "P" (alg [] [] [] [(.binary .add (.call (.resolve "A") [.num 5]) (.num 0))])] [(.call (.resolve "A") [.num 5]), .resolve "P"])] [(.call (.resolve "F") [.num 1])]))
#guard obs hp_22g == "err localOnlyProperty"
#guard errorObs hp_22g == .matched (some { kind := "localOnlyProperty", names := ["A", "captured", "namedAliasReuse"], counts := [] })
#guard cacheEntries hp_22g "P" == some 0
#guard cacheTotal hp_22g == some 0
#guard openConsumptions hp_22g == some ["A|G|Other|exported@|Box.Sub:Box.Sub[captured(y)]@0"]
#guard openReceiverConsumptions hp_22g == some []
#guard openInvocationReceiverConsumptions hp_22g == some []
#guard openReceiverHeadConsumptions hp_22g == some []
#guard openReceiverHeadRepeats hp_22g == some []
#guard openPlainCallConsumptions hp_22g == some []
#guard openPlainRouteConsumptions hp_22g == some []
#guard openInvokeCalleeConsumptions hp_22g == some []
#guard heldPlanEvents hp_22g == some []

-- HP-22h: R-1 open-target rule: the unrelated local-only sibling target, the sibling first — refused at the unrelated target's step
def hp_22h : Expr :=
  (.algorithmExpr (alg [] [] [privateProp "Cap" (algWithParameters [{ name := "r", kind := .metaRef }] [] [] [.param "r"]), privateProp "F" (alg ["y"] [(.dotCall (.resolve "Box") "Sub" none), .resolve "Other"] [privateProp "Box" (alg [] [] [{ (publicLocalProp "Sub" (.localCapturedAncestorParams ["y"]) (.alias none [] [publicProp "H" (alg ["x"] [] [] [(.binary .add (.param "x") (.num 1))])] (.param "y") none false)) with requiredOwnerDepths := some [("y", some 1)] }] [.num 0]), privateProp "Other" (alg [] [] [publicProp "G" (alg ["x"] [] [] [(.binary .add (.param "x") (.num 1))])] []), { (privateLocalProp "A" (.localCapturedAncestorParams ["y"]) (.alias none [] [] ((.dotCall (.call (.resolve "Cap") [(.call (.resolve "G") [.num 0])]) "Algorithm" none)))) with requiredOwnerDepths := some [("y", some 0)] }, privateProp "P" (alg [] [] [] [(.binary .add (.call (.resolve "A") [.num 5]) (.num 0))])] [.resolve "P", (.call (.resolve "A") [.num 5])])] [(.call (.resolve "F") [.num 1])]))
#guard obs hp_22h == "err localOnlyProperty"
#guard errorObs hp_22h == .matched (some { kind := "localOnlyProperty", names := ["Sub", "captured"], counts := [] })
#guard cacheEntries hp_22h "P" == some 0
#guard cacheTotal hp_22h == some 0
#guard openConsumptions hp_22h == some ["A|G|Other|exported@|Box.Sub:Box.Sub[captured(y)]@0"]
#guard openReceiverConsumptions hp_22h == some []
#guard openInvocationReceiverConsumptions hp_22h == some []
#guard openReceiverHeadConsumptions hp_22h == some []
#guard openReceiverHeadRepeats hp_22h == some []
#guard openPlainCallConsumptions hp_22h == some []
#guard openPlainRouteConsumptions hp_22h == some []
#guard openInvokeCalleeConsumptions hp_22h == some []
#guard heldPlanEvents hp_22h == some []

-- HP-22i: R-1 open-target rule: the sibling's own direct use is refused at the unrelated target's step (fail-fast resolution)
def hp_22i : Expr :=
  (.algorithmExpr (alg [] [] [privateProp "Cap" (algWithParameters [{ name := "r", kind := .metaRef }] [] [] [.param "r"]), privateProp "F" (alg ["y"] [(.dotCall (.resolve "Box") "Sub" none), .resolve "Other"] [privateProp "Box" (alg [] [] [{ (publicLocalProp "Sub" (.localCapturedAncestorParams ["y"]) (.alias none [] [publicProp "H" (alg ["x"] [] [] [(.binary .add (.param "x") (.num 1))])] (.param "y") none false)) with requiredOwnerDepths := some [("y", some 1)] }] [.num 0]), privateProp "Other" (alg [] [] [publicProp "G" (alg ["x"] [] [] [(.binary .add (.param "x") (.num 1))])] []), { (privateLocalProp "A" (.localCapturedAncestorParams ["y"]) (.alias none [] [] ((.dotCall (.call (.resolve "Cap") [(.call (.resolve "G") [.num 0])]) "Algorithm" none)))) with requiredOwnerDepths := some [("y", some 0)] }, privateProp "P" (alg [] [] [] [(.binary .add (.call (.resolve "G") [.num 5]) (.num 0))])] [.resolve "P"])] [(.call (.resolve "F") [.num 1])]))
#guard obs hp_22i == "err localOnlyProperty"
#guard errorObs hp_22i == .matched (some { kind := "localOnlyProperty", names := ["Sub", "captured"], counts := [] })
#guard cacheEntries hp_22i "P" == some 0
#guard cacheTotal hp_22i == some 0
#guard openConsumptions hp_22i == some []
#guard openReceiverConsumptions hp_22i == some []
#guard openInvocationReceiverConsumptions hp_22i == some []
#guard openReceiverHeadConsumptions hp_22i == some []
#guard openReceiverHeadRepeats hp_22i == some []
#guard openPlainCallConsumptions hp_22i == some []
#guard openPlainRouteConsumptions hp_22i == some []
#guard openInvokeCalleeConsumptions hp_22i == some []
#guard heldPlanEvents hp_22i == some []

-- HP-22j: R-1 open-target rule: a consulted level that does not decide the name (the root's open Other does), the sibling first — refused at that level's step
def hp_22j : Expr :=
  (.algorithmExpr (alg [] [.resolve "Other"] [privateProp "Other" (alg [] [] [publicProp "G" (alg ["x"] [] [] [(.binary .add (.param "x") (.num 1))])] []), privateProp "Cap" (algWithParameters [{ name := "r", kind := .metaRef }] [] [] [.param "r"]), privateProp "F" (alg ["y"] [(.dotCall (.resolve "Box") "Sub" none)] [privateProp "Box" (alg [] [] [{ (publicLocalProp "Sub" (.localCapturedAncestorParams ["y"]) (.alias none [] [publicProp "H" (alg ["x"] [] [] [.param "x"])] (.param "y") none false)) with requiredOwnerDepths := some [("y", some 1)] }] [.num 0]), { (privateLocalProp "A" (.localCapturedAncestorParams ["y"]) (.alias none [] [] ((.dotCall (.call (.resolve "Cap") [(.call (.resolve "G") [.num 0])]) "Algorithm" none)))) with requiredOwnerDepths := some [("y", some 0)] }, privateProp "P" (alg [] [] [] [(.binary .add (.call (.resolve "A") [.num 5]) (.num 0))])] [.resolve "P", (.call (.resolve "A") [.num 5])])] [(.call (.resolve "F") [.num 1])]))
#guard obs hp_22j == "err localOnlyProperty"
#guard errorObs hp_22j == .matched (some { kind := "localOnlyProperty", names := ["Sub", "captured"], counts := [] })
#guard cacheEntries hp_22j "P" == some 0
#guard cacheTotal hp_22j == some 0
#guard openConsumptions hp_22j == some ["A|G|Other|exported@|Box.Sub:Box.Sub[captured(y)]@0"]
#guard openReceiverConsumptions hp_22j == some []
#guard openInvocationReceiverConsumptions hp_22j == some []
#guard openReceiverHeadConsumptions hp_22j == some []
#guard openReceiverHeadRepeats hp_22j == some []
#guard openPlainCallConsumptions hp_22j == some []
#guard openPlainRouteConsumptions hp_22j == some []
#guard openInvokeCalleeConsumptions hp_22j == some []
#guard heldPlanEvents hp_22j == some []

-- HP-22k: R-1 open-target rule: the sibling's own direct use is refused at the consulted level's step
def hp_22k : Expr :=
  (.algorithmExpr (alg [] [.resolve "Other"] [privateProp "Other" (alg [] [] [publicProp "G" (alg ["x"] [] [] [(.binary .add (.param "x") (.num 1))])] []), privateProp "Cap" (algWithParameters [{ name := "r", kind := .metaRef }] [] [] [.param "r"]), privateProp "F" (alg ["y"] [(.dotCall (.resolve "Box") "Sub" none)] [privateProp "Box" (alg [] [] [{ (publicLocalProp "Sub" (.localCapturedAncestorParams ["y"]) (.alias none [] [publicProp "H" (alg ["x"] [] [] [.param "x"])] (.param "y") none false)) with requiredOwnerDepths := some [("y", some 1)] }] [.num 0]), { (privateLocalProp "A" (.localCapturedAncestorParams ["y"]) (.alias none [] [] ((.dotCall (.call (.resolve "Cap") [(.call (.resolve "G") [.num 0])]) "Algorithm" none)))) with requiredOwnerDepths := some [("y", some 0)] }, privateProp "P" (alg [] [] [] [(.binary .add (.call (.resolve "G") [.num 5]) (.num 0))])] [.resolve "P"])] [(.call (.resolve "F") [.num 1])]))
#guard obs hp_22k == "err localOnlyProperty"
#guard errorObs hp_22k == .matched (some { kind := "localOnlyProperty", names := ["Sub", "captured"], counts := [] })
#guard cacheEntries hp_22k "P" == some 0
#guard cacheTotal hp_22k == some 0
#guard openConsumptions hp_22k == some []
#guard openReceiverConsumptions hp_22k == some []
#guard openInvocationReceiverConsumptions hp_22k == some []
#guard openReceiverHeadConsumptions hp_22k == some []
#guard openReceiverHeadRepeats hp_22k == some []
#guard openPlainCallConsumptions hp_22k == some []
#guard openPlainRouteConsumptions hp_22k == some []
#guard openInvokeCalleeConsumptions hp_22k == some []
#guard heldPlanEvents hp_22k == some []

-- HP-22l: R-1 open-target rule: a sibling target that can never pass fails every lookup of its level (genuinely exported P; a host tree of source the front end refuses)
def hp_22l : Expr :=
  (.algorithmExpr (alg [] [] [privateProp "Cap" (algWithParameters [{ name := "r", kind := .metaRef }] [] [] [.param "r"]), privateProp "F" (alg ["y"] [.resolve "Other", (.dotCall (.resolve "Lib") "Inner" none)] [privateProp "Other" (alg [] [] [publicProp "G" (alg ["x"] [] [] [(.binary .add (.param "x") (.num 1))])] []), privateProp "A" (.alias none [] [] ((.dotCall (.call (.resolve "Cap") [(.call (.resolve "G") [.num 0])]) "Algorithm" none))), privateProp "P" (alg [] [] [] [(.binary .add (.call (.resolve "A") [.num 5]) (.num 0))]), privateProp "Lib" (alg ["p"] [] [{ (publicLocalProp "Inner" (.localCapturedAncestorParams ["p"]) (.alias none [] [publicProp "Z" (alg [] [] [] [.num 1])] (.param "p") none false)) with requiredOwnerDepths := some [("p", some 0)] }] [.param "p"])] [.resolve "P", (.call (.resolve "A") [.num 5])])] [(.call (.resolve "F") [.num 1])]))
#guard obs hp_22l == "err localOnlyProperty"
#guard errorObs hp_22l == .matched (some { kind := "localOnlyProperty", names := ["Inner", "captured"], counts := [] })
#guard cacheEntries hp_22l "P" == some 0
#guard cacheTotal hp_22l == some 0
#guard openConsumptions hp_22l == some []
#guard openReceiverConsumptions hp_22l == some []
#guard openInvocationReceiverConsumptions hp_22l == some []
#guard openReceiverHeadConsumptions hp_22l == some []
#guard openReceiverHeadRepeats hp_22l == some []
#guard openPlainCallConsumptions hp_22l == some []
#guard openPlainRouteConsumptions hp_22l == some []
#guard openInvokeCalleeConsumptions hp_22l == some []
#guard heldPlanEvents hp_22l == some []

-- HP-22m: R-1 open-target rule control: F's own G shadows the open-provided one, no open is consulted; the genuinely exported sibling shares
def hp_22m : Expr :=
  (.algorithmExpr (alg [] [] [privateProp "Cap" (algWithParameters [{ name := "r", kind := .metaRef }] [] [] [.param "r"]), privateProp "F" (alg ["y"] [(.dotCall (.resolve "Box") "Sub" none)] [privateProp "Box" (alg [] [] [{ (publicLocalProp "Sub" (.localCapturedAncestorParams ["y"]) (.alias none [] [publicProp "G" (alg ["x"] [] [] [(.binary .add (.param "x") (.num 1))])] (.param "y") none false)) with requiredOwnerDepths := some [("y", some 1)] }] [.num 0]), privateProp "Other" (alg [] [] [publicProp "K" (alg ["x"] [] [] [(.binary .add (.param "x") (.num 1))])] []), privateProp "A" (.alias none [] [] ((.dotCall (.call (.resolve "Cap") [(.call (.resolve "G") [.num 0])]) "Algorithm" none))), privateProp "P" (alg [] [] [] [(.binary .add (.call (.resolve "A") [.num 5]) (.num 0))]), privateProp "G" (alg ["x"] [] [] [(.binary .add (.param "x") (.num 1))])] [.resolve "P", (.call (.resolve "A") [.num 5])])] [(.call (.resolve "F") [.num 1])]))
#guard obs hp_22m == "ok raw=S[6, 6] n=1"
#guard structural hp_22m == some "kl-struct-v1:2:n3:6e0s2:0,0,;"
#guard exposureAgrees hp_22m
#guard !exposureAgrees (eraseExposure hp_22m)
#guard cacheEntries hp_22m "P" == some 1
#guard cacheTotal hp_22m == some 1
#guard openConsumptions hp_22m == some []
#guard openReceiverConsumptions hp_22m == some []
#guard openInvocationReceiverConsumptions hp_22m == some []
#guard openReceiverHeadConsumptions hp_22m == some []
#guard openReceiverHeadRepeats hp_22m == some []
#guard openPlainCallConsumptions hp_22m == some []
#guard openPlainRouteConsumptions hp_22m == some []
#guard openInvokeCalleeConsumptions hp_22m == some []
#guard heldPlanEvents hp_22m == some []

-- HP-22n: R-1 open-target rule: two providers offer G (host tree), the sibling first — the lookup's ambiguousOpen
def hp_22n : Expr :=
  (.algorithmExpr (alg [] [] [privateProp "Cap" (algWithParameters [{ name := "r", kind := .metaRef }] [] [] [.param "r"]), privateProp "F" (alg ["y"] [(.dotCall (.resolve "Box") "Sub" none), .resolve "Other"] [privateProp "Box" (alg [] [] [{ (publicLocalProp "Sub" (.localCapturedAncestorParams ["y"]) (.alias none [] [publicProp "G" (alg ["x"] [] [] [(.binary .add (.param "x") (.num 1))])] (.param "y") none false)) with requiredOwnerDepths := some [("y", some 1)] }] [.num 0]), privateProp "Other" (alg [] [] [publicProp "G" (alg ["x"] [] [] [(.binary .add (.param "x") (.num 1))])] []), { (privateLocalProp "A" (.localCapturedAncestorParams ["y"]) (.alias none [] [] ((.dotCall (.call (.resolve "Cap") [(.call (.resolve "G") [.num 0])]) "Algorithm" none)))) with requiredOwnerDepths := some [("y", some 0)] }, privateProp "P" (alg [] [] [] [(.binary .add (.call (.resolve "A") [.num 5]) (.num 0))])] [.resolve "P", (.call (.resolve "A") [.num 5])])] [(.call (.resolve "F") [.num 1])]))
#guard obs hp_22n == "err ambiguousOpen"
#guard errorObs hp_22n == .matched (some { kind := "ambiguousOpen", names := ["G"], counts := [] })
#guard cacheEntries hp_22n "P" == some 0
#guard cacheTotal hp_22n == some 0
#guard openConsumptions hp_22n == some []
#guard openReceiverConsumptions hp_22n == some []
#guard openInvocationReceiverConsumptions hp_22n == some []
#guard openReceiverHeadConsumptions hp_22n == some []
#guard openReceiverHeadRepeats hp_22n == some []
#guard openPlainCallConsumptions hp_22n == some []
#guard openPlainRouteConsumptions hp_22n == some []
#guard openInvokeCalleeConsumptions hp_22n == some []
#guard heldPlanEvents hp_22n == some []

-- HP-22o: R-1 open-target rule: the falsely exported sibling's own direct use on the ambiguous host tree is refused at Sub first
def hp_22o : Expr :=
  (.algorithmExpr (alg [] [] [privateProp "Cap" (algWithParameters [{ name := "r", kind := .metaRef }] [] [] [.param "r"]), privateProp "F" (alg ["y"] [(.dotCall (.resolve "Box") "Sub" none), .resolve "Other"] [privateProp "Box" (alg [] [] [{ (publicLocalProp "Sub" (.localCapturedAncestorParams ["y"]) (.alias none [] [publicProp "G" (alg ["x"] [] [] [(.binary .add (.param "x") (.num 1))])] (.param "y") none false)) with requiredOwnerDepths := some [("y", some 1)] }] [.num 0]), privateProp "Other" (alg [] [] [publicProp "G" (alg ["x"] [] [] [(.binary .add (.param "x") (.num 1))])] []), { (privateLocalProp "A" (.localCapturedAncestorParams ["y"]) (.alias none [] [] ((.dotCall (.call (.resolve "Cap") [(.call (.resolve "G") [.num 0])]) "Algorithm" none)))) with requiredOwnerDepths := some [("y", some 0)] }, privateProp "P" (alg [] [] [] [(.binary .add (.call (.resolve "G") [.num 5]) (.num 0))])] [.resolve "P"])] [(.call (.resolve "F") [.num 1])]))
#guard obs hp_22o == "err localOnlyProperty"
#guard errorObs hp_22o == .matched (some { kind := "localOnlyProperty", names := ["Sub", "captured"], counts := [] })
#guard cacheEntries hp_22o "P" == some 0
#guard cacheTotal hp_22o == some 0
#guard openConsumptions hp_22o == some []
#guard openReceiverConsumptions hp_22o == some []
#guard openInvocationReceiverConsumptions hp_22o == some []
#guard openReceiverHeadConsumptions hp_22o == some []
#guard openReceiverHeadRepeats hp_22o == some []
#guard openPlainCallConsumptions hp_22o == some []
#guard openPlainRouteConsumptions hp_22o == some []
#guard openInvokeCalleeConsumptions hp_22o == some []
#guard heldPlanEvents hp_22o == some []

-- HP-22p: R-1 open-target rule control: an exported target step is admitted through no activation; the genuinely exported sibling shares
def hp_22p : Expr :=
  (.algorithmExpr (alg [] [] [privateProp "Cap" (algWithParameters [{ name := "r", kind := .metaRef }] [] [] [.param "r"]), privateProp "F" (alg ["y"] [(.dotCall (.resolve "Box") "Sub" none)] [privateProp "Box" (alg [] [] [publicProp "Sub" (alg [] [] [publicProp "G" (alg ["x"] [] [] [(.binary .add (.param "x") (.num 1))])] []), { (publicLocalProp "H" (.localCapturedAncestorParams ["y"]) (alg [] [] [] [(.binary .add (.param "y") (.num 0))])) with requiredOwnerDepths := some [("y", some 1)] }] []), privateProp "A" (.alias none [] [] ((.dotCall (.call (.resolve "Cap") [(.call (.resolve "G") [.num 0])]) "Algorithm" none))), privateProp "P" (alg [] [] [] [(.binary .add (.call (.resolve "A") [.num 5]) (.num 0))])] [.resolve "P", (.call (.resolve "A") [.num 5])])] [(.call (.resolve "F") [.num 1])]))
#guard obs hp_22p == "ok raw=S[6, 6] n=1"
#guard structural hp_22p == some "kl-struct-v1:2:n3:6e0s2:0,0,;"
#guard exposureAgrees hp_22p
#guard !exposureAgrees (eraseExposure hp_22p)
#guard cacheEntries hp_22p "P" == some 1
#guard cacheTotal hp_22p == some 1
#guard openConsumptions hp_22p == some ["A|G|Box.Sub|exported@|"]
#guard openReceiverConsumptions hp_22p == some []
#guard openInvocationReceiverConsumptions hp_22p == some []
#guard openReceiverHeadConsumptions hp_22p == some []
#guard openReceiverHeadRepeats hp_22p == some []
#guard openPlainCallConsumptions hp_22p == some []
#guard openPlainRouteConsumptions hp_22p == some []
#guard openInvokeCalleeConsumptions hp_22p == some []
#guard heldPlanEvents hp_22p == some []

-- HP-22q: R-1 open-target rule control: the same exported step through L = Box.Sub
def hp_22q : Expr :=
  (.algorithmExpr (alg [] [] [privateProp "Cap" (algWithParameters [{ name := "r", kind := .metaRef }] [] [] [.param "r"]), privateProp "F" (alg ["y"] [.resolve "L"] [privateProp "Box" (alg [] [] [publicProp "Sub" (alg [] [] [publicProp "G" (alg ["x"] [] [] [(.binary .add (.param "x") (.num 1))])] []), { (publicLocalProp "H" (.localCapturedAncestorParams ["y"]) (alg [] [] [] [(.binary .add (.param "y") (.num 0))])) with requiredOwnerDepths := some [("y", some 1)] }] []), privateProp "L" (.alias none [] [] ((.dotCall (.resolve "Box") "Sub" none))), privateProp "A" (.alias none [] [] ((.dotCall (.call (.resolve "Cap") [(.call (.resolve "G") [.num 0])]) "Algorithm" none))), privateProp "P" (alg [] [] [] [(.binary .add (.call (.resolve "A") [.num 5]) (.num 0))])] [.resolve "P", (.call (.resolve "A") [.num 5])])] [(.call (.resolve "F") [.num 1])]))
#guard obs hp_22q == "ok raw=S[6, 6] n=1"
#guard structural hp_22q == some "kl-struct-v1:2:n3:6e0s2:0,0,;"
#guard exposureAgrees hp_22q
#guard !exposureAgrees (eraseExposure hp_22q)
#guard cacheEntries hp_22q "P" == some 1
#guard cacheTotal hp_22q == some 1
#guard openConsumptions hp_22q == some ["A|G|L|exported@|"]
#guard openReceiverConsumptions hp_22q == some []
#guard openInvocationReceiverConsumptions hp_22q == some []
#guard openReceiverHeadConsumptions hp_22q == some []
#guard openReceiverHeadRepeats hp_22q == some []
#guard openPlainCallConsumptions hp_22q == some []
#guard openPlainRouteConsumptions hp_22q == some []
#guard openInvokeCalleeConsumptions hp_22q == some []
#guard heldPlanEvents hp_22q == some []

-- HP-22r: R-1 open-target rule control: a nearer level decides the name, F's local-only target is never consulted; the genuinely exported sibling shares
def hp_22r : Expr :=
  (.algorithmExpr (alg [] [] [privateProp "Cap" (algWithParameters [{ name := "r", kind := .metaRef }] [] [] [.param "r"]), privateProp "F" (alg ["y"] [(.dotCall (.resolve "Box") "Sub" none)] [privateProp "Box" (alg [] [] [{ (publicLocalProp "Sub" (.localCapturedAncestorParams ["y"]) (.alias none [] [publicProp "G" (alg ["x"] [] [] [(.binary .add (.param "x") (.num 1))])] (.param "y") none false)) with requiredOwnerDepths := some [("y", some 1)] }] [.num 0]), privateProp "Other" (alg [] [] [publicProp "G" (alg ["x"] [] [] [(.binary .add (.param "x") (.num 1))])] []), privateProp "A" (.alias none [] [] ((.dotCall (.call (.resolve "Mk") [.num 0]) "Algorithm" none))), privateProp "P" (alg [] [] [] [(.binary .add (.call (.resolve "A") [.num 5]) (.num 0))]), privateProp "Mk" (alg ["k"] [.resolve "Other"] [] [(.call (.resolve "Cap") [(.call (.resolve "G") [.param "k"])])])] [.resolve "P", (.call (.resolve "A") [.num 5])])] [(.call (.resolve "F") [.num 1])]))
#guard obs hp_22r == "ok raw=S[6, 6] n=1"
#guard structural hp_22r == some "kl-struct-v1:2:n3:6e0s2:0,0,;"
#guard exposureAgrees hp_22r
#guard !exposureAgrees (eraseExposure hp_22r)
#guard cacheEntries hp_22r "P" == some 1
#guard cacheTotal hp_22r == some 1
#guard openConsumptions hp_22r == some ["A|G|Other|exported@|"]
#guard openReceiverConsumptions hp_22r == some []
#guard openInvocationReceiverConsumptions hp_22r == some []
#guard openReceiverHeadConsumptions hp_22r == some []
#guard openReceiverHeadRepeats hp_22r == some []
#guard openPlainCallConsumptions hp_22r == some []
#guard openPlainRouteConsumptions hp_22r == some []
#guard openInvokeCalleeConsumptions hp_22r == some []
#guard heldPlanEvents hp_22r == some []

-- HP-22s: R-1 open-target rule control: correctly classified, the local-only sibling reads the cell through open L attached
def hp_22s : Expr :=
  (.algorithmExpr (alg [] [] [privateProp "Cap" (algWithParameters [{ name := "r", kind := .metaRef }] [] [] [.param "r"]), privateProp "F" (alg ["y"] [.resolve "L"] [privateProp "Box" (alg [] [] [{ (publicLocalProp "Sub" (.localCapturedAncestorParams ["y"]) (.alias none [] [publicProp "G" (alg ["x"] [] [] [(.binary .add (.param "x") (.num 1))])] (.param "y") none false)) with requiredOwnerDepths := some [("y", some 1)] }] [.num 0]), privateProp "Other" (alg [] [] [publicProp "K" (alg ["x"] [] [] [(.binary .add (.param "x") (.num 1))])] []), { (privateLocalProp "L" (.localCapturedAncestorParams ["y"]) (.alias none [] [] ((.dotCall (.resolve "Box") "Sub" none)))) with requiredOwnerDepths := some [("y", some 0)] }, { (privateLocalProp "A" (.localCapturedAncestorParams ["y"]) (.alias none [] [] ((.dotCall (.call (.resolve "Cap") [(.call (.resolve "G") [.num 0])]) "Algorithm" none)))) with requiredOwnerDepths := some [("y", some 0)] }, { (privateLocalProp "P" (.localCapturedAncestorParams ["y"]) (alg [] [] [] [(.binary .add (.call (.resolve "A") [.num 5]) (.num 0))])) with requiredOwnerDepths := some [("y", some 0)] }] [.resolve "P", (.call (.resolve "A") [.num 5])])] [(.call (.resolve "F") [.num 1])]))
#guard obs hp_22s == "ok raw=S[6, 6] n=1"
#guard structural hp_22s == some "kl-struct-v1:2:n3:6e0s2:0,0,;"
#guard exposureAgrees hp_22s
#guard !exposureAgrees (eraseExposure hp_22s)
#guard cacheEntries hp_22s "P" == some 1
#guard cacheTotal hp_22s == some 1
#guard openConsumptions hp_22s == some ["A|G|L|exported@|L:Box.Sub[captured(y)]@0"]
#guard openReceiverConsumptions hp_22s == some []
#guard openInvocationReceiverConsumptions hp_22s == some []
#guard openReceiverHeadConsumptions hp_22s == some []
#guard openReceiverHeadRepeats hp_22s == some []
#guard openPlainCallConsumptions hp_22s == some []
#guard openPlainRouteConsumptions hp_22s == some []
#guard openInvokeCalleeConsumptions hp_22s == some []
#guard heldPlanEvents hp_22s == some []

-- HP-22t: R-1 admission evidence: open L, M, N over one reference path Box.Sub.Bin — six steps, each later target's walk replayed under its own frame
def hp_22t : Expr :=
  (.algorithmExpr (alg [] [] [privateProp "Cap" (algWithParameters [{ name := "r", kind := .metaRef }] [] [] [.param "r"]), privateProp "F" (alg ["y"] [.resolve "L", .resolve "M", .resolve "N"] [privateProp "Box" (alg [] [] [{ (publicLocalProp "Sub" (.localCapturedAncestorParams ["y"]) (.alias none [] [{ (publicLocalProp "Bin" (.localCapturedAncestorParams ["y"]) (.alias none [] [publicProp "G" (alg ["x"] [] [] [(.binary .add (.param "x") (.num 1))])] (.param "y") none false)) with requiredOwnerDepths := some [("y", some 2)] }] (.param "y") none false)) with requiredOwnerDepths := some [("y", some 1)] }] [.num 0]), privateProp "Other" (alg [] [] [publicProp "K" (alg ["x"] [] [] [(.binary .add (.param "x") (.num 1))])] []), { (privateLocalProp "L" (.localCapturedAncestorParams ["y"]) (.alias none [] [] ((.dotCall (.dotCall (.resolve "Box") "Sub" none) "Bin" none)))) with requiredOwnerDepths := some [("y", some 0)] }, { (privateLocalProp "M" (.localCapturedAncestorParams ["y"]) (.alias none [] [] (.resolve "L"))) with requiredOwnerDepths := some [("y", some 0)] }, { (privateLocalProp "N" (.localCapturedAncestorParams ["y"]) (.alias none [] [] (.resolve "L"))) with requiredOwnerDepths := some [("y", some 0)] }, { (privateLocalProp "A" (.localCapturedAncestorParams ["y"]) (.alias none [] [] ((.dotCall (.call (.resolve "Cap") [(.call (.resolve "G") [.num 0])]) "Algorithm" none)))) with requiredOwnerDepths := some [("y", some 0)] }, { (privateLocalProp "P" (.localCapturedAncestorParams ["y"]) (alg [] [] [] [(.binary .add (.call (.resolve "A") [.num 5]) (.num 0))])) with requiredOwnerDepths := some [("y", some 0)] }] [(.call (.resolve "A") [.num 5]), .resolve "P"])] [(.call (.resolve "F") [.num 1])]))
#guard obs hp_22t == "ok raw=S[6, 6] n=1"
#guard structural hp_22t == some "kl-struct-v1:2:n3:6e0s2:0,0,;"
#guard exposureAgrees hp_22t
#guard !exposureAgrees (eraseExposure hp_22t)
#guard cacheEntries hp_22t "P" == some 1
#guard cacheTotal hp_22t == some 1
#guard openConsumptions hp_22t == some ["A|G|L|exported@|L:Box.Sub[captured(y)]@0;L:Box.Sub.Bin[captured(y)]@0;M:Box.Sub[captured(y)]@0;M:Box.Sub.Bin[captured(y)]@0;N:Box.Sub[captured(y)]@0;N:Box.Sub.Bin[captured(y)]@0"]
#guard openReceiverConsumptions hp_22t == some []
#guard openInvocationReceiverConsumptions hp_22t == some []
#guard openReceiverHeadConsumptions hp_22t == some []
#guard openReceiverHeadRepeats hp_22t == some []
#guard openPlainCallConsumptions hp_22t == some []
#guard openPlainRouteConsumptions hp_22t == some []
#guard openInvokeCalleeConsumptions hp_22t == some []
#guard heldPlanEvents hp_22t == some []

-- HP-22u: R-1 admission evidence: a nested shared prefix (M = L.Next, N = M) beside the self-contained provider Other — eight steps
def hp_22u : Expr :=
  (.algorithmExpr (alg [] [] [privateProp "Cap" (algWithParameters [{ name := "r", kind := .metaRef }] [] [] [.param "r"]), privateProp "F" (alg ["y"] [.resolve "L", .resolve "M", .resolve "N", .resolve "Other"] [privateProp "Box" (alg [] [] [{ (publicLocalProp "Sub" (.localCapturedAncestorParams ["y"]) (.alias none [] [{ (publicLocalProp "Bin" (.localCapturedAncestorParams ["y"]) (.alias none [] [{ (publicLocalProp "Next" (.localCapturedAncestorParams ["y"]) (.alias none [] [] (.param "y") none false)) with requiredOwnerDepths := some [("y", some 3)] }] (.param "y") none false)) with requiredOwnerDepths := some [("y", some 2)] }] (.param "y") none false)) with requiredOwnerDepths := some [("y", some 1)] }] [.num 0]), privateProp "Other" (alg [] [] [publicProp "G" (alg ["x"] [] [] [(.binary .add (.param "x") (.num 1))])] []), { (privateLocalProp "L" (.localCapturedAncestorParams ["y"]) (.alias none [] [] ((.dotCall (.dotCall (.resolve "Box") "Sub" none) "Bin" none)))) with requiredOwnerDepths := some [("y", some 0)] }, { (privateLocalProp "M" (.localCapturedAncestorParams ["y"]) (.alias none [] [] ((.dotCall (.resolve "L") "Next" none)))) with requiredOwnerDepths := some [("y", some 0)] }, { (privateLocalProp "N" (.localCapturedAncestorParams ["y"]) (.alias none [] [] (.resolve "M"))) with requiredOwnerDepths := some [("y", some 0)] }, { (privateLocalProp "A" (.localCapturedAncestorParams ["y"]) (.alias none [] [] ((.dotCall (.call (.resolve "Cap") [(.call (.resolve "G") [.num 0])]) "Algorithm" none)))) with requiredOwnerDepths := some [("y", some 0)] }, { (privateLocalProp "P" (.localCapturedAncestorParams ["y"]) (alg [] [] [] [(.binary .add (.call (.resolve "A") [.num 5]) (.num 0))])) with requiredOwnerDepths := some [("y", some 0)] }] [(.call (.resolve "A") [.num 5]), .resolve "P"])] [(.call (.resolve "F") [.num 1])]))
#guard obs hp_22u == "ok raw=S[6, 6] n=1"
#guard structural hp_22u == some "kl-struct-v1:2:n3:6e0s2:0,0,;"
#guard exposureAgrees hp_22u
#guard !exposureAgrees (eraseExposure hp_22u)
#guard cacheEntries hp_22u "P" == some 1
#guard cacheTotal hp_22u == some 1
#guard openConsumptions hp_22u == some ["A|G|Other|exported@|L:Box.Sub[captured(y)]@0;L:Box.Sub.Bin[captured(y)]@0;M:Box.Sub[captured(y)]@0;M:Box.Sub.Bin[captured(y)]@0;M:L.Next[captured(y)]@0;N:Box.Sub[captured(y)]@0;N:Box.Sub.Bin[captured(y)]@0;N:L.Next[captured(y)]@0"]
#guard openReceiverConsumptions hp_22u == some []
#guard openInvocationReceiverConsumptions hp_22u == some []
#guard openReceiverHeadConsumptions hp_22u == some []
#guard openReceiverHeadRepeats hp_22u == some []
#guard openPlainCallConsumptions hp_22u == some []
#guard openPlainRouteConsumptions hp_22u == some []
#guard openInvokeCalleeConsumptions hp_22u == some []
#guard heldPlanEvents hp_22u == some []

-- HP-22v: R-1 admission evidence: Inner's Lib.Sub (owner z) before Outer's Box.Sub (owner y); the consuming lookup resolves the host's open Other
def hp_22v : Expr :=
  (.algorithmExpr (alg [] [(.algorithmExpr (Algorithm.withParent (some (ScopeCtx.mk none [] [.resolve "Other"] [privateProp "Other" (alg [] [] [publicProp "G" (alg ["x"] [] [] [(.binary .add (.param "x") (.num 1))])] [])] [] [] none (some (.host 0)))) (alg [] [] [publicProp "Run" (alg [] [] [] [(.call (.resolve "Outer") [.num 1])]), privateProp "Cap" (algWithParameters [{ name := "r", kind := .metaRef }] [] [] [.param "r"]), privateProp "Outer" (alg ["y"] [(.dotCall (.resolve "Box") "Sub" none)] [privateProp "Box" (alg [] [] [{ (publicLocalProp "Sub" (.localCapturedAncestorParams ["y"]) (.alias none [] [] (.param "y") none false)) with requiredOwnerDepths := some [("y", some 1)] }] []), { (privateLocalProp "Inner" (.localCapturedAncestorParams ["y"]) (alg ["z"] [(.dotCall (.resolve "Lib") "Sub" none)] [privateProp "Lib" (alg [] [] [{ (publicLocalProp "Sub" (.localCapturedAncestorParams ["z"]) (.alias none [] [] (.param "z") none false)) with requiredOwnerDepths := some [("z", some 1)] }] []), { (privateLocalProp "A" (.localCapturedAncestorParams ["y", "z"]) (.alias none [] [] ((.dotCall (.call (.resolve "Cap") [(.call (.resolve "G") [.num 0])]) "Algorithm" none)))) with requiredOwnerDepths := some [("y", some 1), ("z", some 0)] }, { (privateLocalProp "P" (.localCapturedAncestorParams ["y", "z"]) (alg [] [] [] [(.binary .add (.call (.resolve "A") [.num 5]) (.num 0))])) with requiredOwnerDepths := some [("y", some 1), ("z", some 0)] }] [(.call (.resolve "A") [.num 5]), .resolve "P"])) with requiredOwnerDepths := some [("y", some 0)] }] [(.call (.resolve "Inner") [.num 2])])] [])))] [] [.resolve "Run"]))
#guard obs hp_22v == "ok raw=S[6, 6] n=1"
#guard structural hp_22v == some "kl-struct-v1:2:n3:6e0s2:0,0,;"
#guard cacheEntries hp_22v "P" == some 1
#guard cacheEntries hp_22v "Run" == some 1
#guard cacheTotal hp_22v == some 2
#guard openConsumptions hp_22v == some ["A|G|Other|exported@|Lib.Sub:Lib.Sub[captured(z)]@1;Box.Sub:Box.Sub[captured(y)]@0"]
#guard openReceiverConsumptions hp_22v == some []
#guard openInvocationReceiverConsumptions hp_22v == some []
#guard openReceiverHeadConsumptions hp_22v == some []
#guard openReceiverHeadRepeats hp_22v == some []
#guard openPlainCallConsumptions hp_22v == some []
#guard openPlainRouteConsumptions hp_22v == some []
#guard openInvokeCalleeConsumptions hp_22v == some []
#guard heldPlanEvents hp_22v == some []

-- HP-22w: R-1 admission evidence: open Box.Sub, L with L = Box.Sub — one provider, the admissions of both walks
def hp_22w : Expr :=
  (.algorithmExpr (alg [] [] [privateProp "Cap" (algWithParameters [{ name := "r", kind := .metaRef }] [] [] [.param "r"]), privateProp "F" (alg ["y"] [(.dotCall (.resolve "Box") "Sub" none), .resolve "L"] [privateProp "Box" (alg [] [] [{ (publicLocalProp "Sub" (.localCapturedAncestorParams ["y"]) (.alias none [] [publicProp "G" (alg ["x"] [] [] [(.binary .add (.param "x") (.num 1))])] (.param "y") none false)) with requiredOwnerDepths := some [("y", some 1)] }] [.num 0]), privateProp "Other" (alg [] [] [publicProp "K" (alg ["x"] [] [] [(.binary .add (.param "x") (.num 1))])] []), { (privateLocalProp "L" (.localCapturedAncestorParams ["y"]) (.alias none [] [] ((.dotCall (.resolve "Box") "Sub" none)))) with requiredOwnerDepths := some [("y", some 0)] }, { (privateLocalProp "A" (.localCapturedAncestorParams ["y"]) (.alias none [] [] ((.dotCall (.call (.resolve "Cap") [(.call (.resolve "G") [.num 0])]) "Algorithm" none)))) with requiredOwnerDepths := some [("y", some 0)] }, { (privateLocalProp "P" (.localCapturedAncestorParams ["y"]) (alg [] [] [] [(.binary .add (.call (.resolve "A") [.num 5]) (.num 0))])) with requiredOwnerDepths := some [("y", some 0)] }] [(.call (.resolve "A") [.num 5]), .resolve "P"])] [(.call (.resolve "F") [.num 1])]))
#guard obs hp_22w == "ok raw=S[6, 6] n=1"
#guard structural hp_22w == some "kl-struct-v1:2:n3:6e0s2:0,0,;"
#guard exposureAgrees hp_22w
#guard !exposureAgrees (eraseExposure hp_22w)
#guard cacheEntries hp_22w "P" == some 1
#guard cacheTotal hp_22w == some 1
#guard openConsumptions hp_22w == some ["A|G|Box.Sub|exported@|Box.Sub:Box.Sub[captured(y)]@0;L:Box.Sub[captured(y)]@0"]
#guard openReceiverConsumptions hp_22w == some []
#guard openInvocationReceiverConsumptions hp_22w == some []
#guard openReceiverHeadConsumptions hp_22w == some []
#guard openReceiverHeadRepeats hp_22w == some []
#guard openPlainCallConsumptions hp_22w == some []
#guard openPlainRouteConsumptions hp_22w == some []
#guard openInvokeCalleeConsumptions hp_22w == some []
#guard heldPlanEvents hp_22w == some []

-- HP-22x: R-1 admission evidence: open L, M with M = L — the second walk jumps to the first's remembered end and replays its step
def hp_22x : Expr :=
  (.algorithmExpr (alg [] [] [privateProp "Cap" (algWithParameters [{ name := "r", kind := .metaRef }] [] [] [.param "r"]), privateProp "F" (alg ["y"] [.resolve "L", .resolve "M"] [privateProp "Box" (alg [] [] [{ (publicLocalProp "Sub" (.localCapturedAncestorParams ["y"]) (.alias none [] [publicProp "G" (alg ["x"] [] [] [(.binary .add (.param "x") (.num 1))])] (.param "y") none false)) with requiredOwnerDepths := some [("y", some 1)] }] [.num 0]), privateProp "Other" (alg [] [] [publicProp "K" (alg ["x"] [] [] [(.binary .add (.param "x") (.num 1))])] []), { (privateLocalProp "L" (.localCapturedAncestorParams ["y"]) (.alias none [] [] ((.dotCall (.resolve "Box") "Sub" none)))) with requiredOwnerDepths := some [("y", some 0)] }, { (privateLocalProp "M" (.localCapturedAncestorParams ["y"]) (.alias none [] [] (.resolve "L"))) with requiredOwnerDepths := some [("y", some 0)] }, { (privateLocalProp "A" (.localCapturedAncestorParams ["y"]) (.alias none [] [] ((.dotCall (.call (.resolve "Cap") [(.call (.resolve "G") [.num 0])]) "Algorithm" none)))) with requiredOwnerDepths := some [("y", some 0)] }, { (privateLocalProp "P" (.localCapturedAncestorParams ["y"]) (alg [] [] [] [(.binary .add (.call (.resolve "A") [.num 5]) (.num 0))])) with requiredOwnerDepths := some [("y", some 0)] }] [(.call (.resolve "A") [.num 5]), .resolve "P"])] [(.call (.resolve "F") [.num 1])]))
#guard obs hp_22x == "ok raw=S[6, 6] n=1"
#guard structural hp_22x == some "kl-struct-v1:2:n3:6e0s2:0,0,;"
#guard exposureAgrees hp_22x
#guard !exposureAgrees (eraseExposure hp_22x)
#guard cacheEntries hp_22x "P" == some 1
#guard cacheTotal hp_22x == some 1
#guard openConsumptions hp_22x == some ["A|G|L|exported@|L:Box.Sub[captured(y)]@0;M:Box.Sub[captured(y)]@0"]
#guard openReceiverConsumptions hp_22x == some []
#guard openInvocationReceiverConsumptions hp_22x == some []
#guard openReceiverHeadConsumptions hp_22x == some []
#guard openReceiverHeadRepeats hp_22x == some []
#guard openPlainCallConsumptions hp_22x == some []
#guard openPlainRouteConsumptions hp_22x == some []
#guard openInvokeCalleeConsumptions hp_22x == some []
#guard heldPlanEvents hp_22x == some []

-- HP-22y: R-1 admission evidence: a repeated written key walks once per lookup; B then A select different providers in each of two activations
def hp_22y : Expr :=
  (.algorithmExpr (alg [] [] [privateProp "Cap" (algWithParameters [{ name := "r", kind := .metaRef }] [] [] [.param "r"]), privateProp "F" (alg ["y"] [(.dotCall (.resolve "Box") "Sub" none), (.dotCall (.resolve "Box") "Sub" none), .resolve "Other"] [privateProp "Box" (alg [] [] [{ (publicLocalProp "Sub" (.localCapturedAncestorParams ["y"]) (.alias none [] [publicProp "G" (alg ["x"] [] [] [(.binary .add (.param "x") (.num 1))])] (.param "y") none false)) with requiredOwnerDepths := some [("y", some 1)] }] [.num 0]), privateProp "Other" (alg [] [] [publicProp "K" (alg ["x"] [] [] [(.binary .add (.param "x") (.num 1))])] []), { (privateLocalProp "B" (.localCapturedAncestorParams ["y"]) (.alias none [] [] ((.dotCall (.call (.resolve "Cap") [(.call (.resolve "K") [.num 0])]) "Algorithm" none)))) with requiredOwnerDepths := some [("y", some 0)] }, { (privateLocalProp "A" (.localCapturedAncestorParams ["y"]) (.alias none [] [] ((.dotCall (.call (.resolve "Cap") [(.call (.resolve "G") [.num 0])]) "Algorithm" none)))) with requiredOwnerDepths := some [("y", some 0)] }, { (privateLocalProp "P" (.localCapturedAncestorParams ["y"]) (alg [] [] [] [(.binary .add (.call (.resolve "A") [.num 5]) (.num 0))])) with requiredOwnerDepths := some [("y", some 0)] }] [(.call (.resolve "B") [.num 5]), (.call (.resolve "A") [.num 5]), .resolve "P"])] [(.call (.resolve "F") [.num 1]), (.call (.resolve "F") [.num 2])]))
#guard obs hp_22y == "ok raw=S[S[6, 6, 6], S[6, 6, 6]] n=2"
#guard structural hp_22y == some "kl-struct-v1:3:n3:6e0s3:0,0,0,;s2:1,1,;"
#guard exposureAgrees hp_22y
#guard !exposureAgrees (eraseExposure hp_22y)
#guard cacheEntries hp_22y "P" == some 2
#guard cacheTotal hp_22y == some 2
#guard openConsumptions hp_22y == some ["B|K|Other|exported@|Box.Sub:Box.Sub[captured(y)]@0", "A|G|Box.Sub|exported@|Box.Sub:Box.Sub[captured(y)]@0", "B|K|Other|exported@|Box.Sub:Box.Sub[captured(y)]@1", "A|G|Box.Sub|exported@|Box.Sub:Box.Sub[captured(y)]@1"]
#guard openReceiverConsumptions hp_22y == some []
#guard openInvocationReceiverConsumptions hp_22y == some []
#guard openReceiverHeadConsumptions hp_22y == some []
#guard openReceiverHeadRepeats hp_22y == some []
#guard openPlainCallConsumptions hp_22y == some []
#guard openPlainRouteConsumptions hp_22y == some []
#guard openInvokeCalleeConsumptions hp_22y == some []
#guard heldPlanEvents hp_22y == some []

-- HP-22z: R-1 admission evidence: the shared paths of HP-22t with a falsely exported P first — the same six-step evidence, refused at its first step
def hp_22z : Expr :=
  (.algorithmExpr (alg [] [] [privateProp "Cap" (algWithParameters [{ name := "r", kind := .metaRef }] [] [] [.param "r"]), privateProp "F" (alg ["y"] [.resolve "L", .resolve "M", .resolve "N"] [privateProp "Box" (alg [] [] [{ (publicLocalProp "Sub" (.localCapturedAncestorParams ["y"]) (.alias none [] [{ (publicLocalProp "Bin" (.localCapturedAncestorParams ["y"]) (.alias none [] [publicProp "G" (alg ["x"] [] [] [(.binary .add (.param "x") (.num 1))])] (.param "y") none false)) with requiredOwnerDepths := some [("y", some 2)] }] (.param "y") none false)) with requiredOwnerDepths := some [("y", some 1)] }] [.num 0]), privateProp "Other" (alg [] [] [publicProp "K" (alg ["x"] [] [] [(.binary .add (.param "x") (.num 1))])] []), { (privateLocalProp "L" (.localCapturedAncestorParams ["y"]) (.alias none [] [] ((.dotCall (.dotCall (.resolve "Box") "Sub" none) "Bin" none)))) with requiredOwnerDepths := some [("y", some 0)] }, { (privateLocalProp "M" (.localCapturedAncestorParams ["y"]) (.alias none [] [] (.resolve "L"))) with requiredOwnerDepths := some [("y", some 0)] }, { (privateLocalProp "N" (.localCapturedAncestorParams ["y"]) (.alias none [] [] (.resolve "L"))) with requiredOwnerDepths := some [("y", some 0)] }, { (privateLocalProp "A" (.localCapturedAncestorParams ["y"]) (.alias none [] [] ((.dotCall (.call (.resolve "Cap") [(.call (.resolve "G") [.num 0])]) "Algorithm" none)))) with requiredOwnerDepths := some [("y", some 0)] }, privateProp "P" (alg [] [] [] [(.binary .add (.call (.resolve "A") [.num 5]) (.num 0))])] [.resolve "P", (.call (.resolve "A") [.num 5])])] [(.call (.resolve "F") [.num 1])]))
#guard obs hp_22z == "err localOnlyProperty"
#guard errorObs hp_22z == .matched (some { kind := "localOnlyProperty", names := ["Sub", "captured"], counts := [] })
#guard cacheEntries hp_22z "P" == some 0
#guard cacheTotal hp_22z == some 0
#guard openConsumptions hp_22z == some ["A|G|L|exported@|L:Box.Sub[captured(y)]@0;L:Box.Sub.Bin[captured(y)]@0;M:Box.Sub[captured(y)]@0;M:Box.Sub.Bin[captured(y)]@0;N:Box.Sub[captured(y)]@0;N:Box.Sub.Bin[captured(y)]@0"]
#guard openReceiverConsumptions hp_22z == some []
#guard openInvocationReceiverConsumptions hp_22z == some []
#guard openReceiverHeadConsumptions hp_22z == some []
#guard openReceiverHeadRepeats hp_22z == some []
#guard openPlainCallConsumptions hp_22z == some []
#guard openPlainRouteConsumptions hp_22z == some []
#guard openInvokeCalleeConsumptions hp_22z == some []
#guard heldPlanEvents hp_22z == some []

-- HP-21a: the escaped element projects its alias under the element's detached watermark and refuses y before tick
def hp_21a : Expr :=
  (.algorithmExpr (alg [] [] [privateProp "Cap" (algWithParameters [{ name := "r", kind := .metaRef }] [] [] [.param "r"]), privateProp "Inc" (alg ["x"] [] [] [(.binary .add (.param "x") (.num 1))]), privateProp "Dbl" (alg ["x"] [] [] [(.binary .mul (.param "x") (.num 2))]), privateProp "Sel" (alg ["k"] [] [] [(.call (.resolve "if") [(.comparison (.binary .add (.param "k") (.call (.resolve "tick") [])) [{ op := .eq, operand := (.num 2) }]), (.call (.resolve "Cap") [(.call (.resolve "Inc") [.num 0])]), (.call (.resolve "Cap") [(.call (.resolve "Dbl") [.num 0])])])]), privateProp "F" (alg ["y"] [] [{ (privateLocalProp "A" (.localCapturedAncestorParams ["y"]) (.alias none [] [] ((.dotCall (.call (.resolve "Sel") [.param "y"]) "Algorithm" none)))) with requiredOwnerDepths := some [("y", some 0)] }, privateProp "P" (alg [] [] [] [(.listLiteral [(.call (.resolve "A") [.num 5])])])] [(.index (.resolve "P") [.num 0])])] [(.call (.resolve "F") [.num 1])]))
#guard obs hp_21a == "err unknownName"
#guard errorObs hp_21a == .matched (some { kind := "unknownName", names := ["y"], counts := [] })
#guard ((runCountedM hp_21a).runState EvalState.empty).2.tickCounter == 0
#guard cacheEntries hp_21a "P" == some 1
#guard cacheTotal hp_21a == some 1
#guard openConsumptions hp_21a == some []
#guard openReceiverConsumptions hp_21a == some []
#guard openInvocationReceiverConsumptions hp_21a == some []
#guard openReceiverHeadConsumptions hp_21a == some []
#guard openReceiverHeadRepeats hp_21a == some []
#guard openPlainCallConsumptions hp_21a == some []
#guard openPlainRouteConsumptions hp_21a == some []
#guard openInvokeCalleeConsumptions hp_21a == some []
#guard heldPlanEvents hp_21a == some []

-- HP-23a: returned callable: the row establishes B first, the detached Observe reads Build's z through it (formerly unknownName z)
def hp_23a : Expr :=
  (.algorithmExpr (alg [] [] [privateProp "B" (.alias none [] [] ((.dotCall (.call (.resolve "Build") [.num 5]) "Algorithm" none))), privateProp "Observe" (alg [] [] [] [(.binary .add (.call (.resolve "B") [.num 1]) (.num 0))]), privateProp "Cap" (algWithParameters [{ name := "r", kind := .metaRef }] [] [] [.param "r"]), privateProp "Build" (alg ["z"] [] [{ (privateLocalProp "G" (.localCapturedAncestorParams ["z"]) (alg ["x"] [] [] [(.binary .add (.param "x") (.param "z"))])) with requiredOwnerDepths := some [("z", some 0)] }] [(.call (.resolve "Cap") [(.call (.resolve "G") [.num 0])])])] [(.call (.resolve "B") [.num 2]), .resolve "Observe"]))
#guard obs hp_23a == "ok raw=S[7, 6] n=2"
#guard structural hp_23a == some "kl-struct-v1:3:n3:7e0n3:6e0s2:0,1,;"
#guard exposureAgrees hp_23a
#guard !exposureAgrees (eraseExposure hp_23a)
#guard cacheEntries hp_23a "Observe" == some 1
#guard cacheTotal hp_23a == some 1
#guard openConsumptions hp_23a == some []
#guard openReceiverConsumptions hp_23a == some []
#guard openInvocationReceiverConsumptions hp_23a == some []
#guard openReceiverHeadConsumptions hp_23a == some []
#guard openReceiverHeadRepeats hp_23a == some []
#guard openPlainCallConsumptions hp_23a == some []
#guard openPlainRouteConsumptions hp_23a == some []
#guard openInvokeCalleeConsumptions hp_23a == some []
#guard heldPlanEvents hp_23a == some []

-- HP-23b: returned callable: the detached Observe first (S[6, 7] before and after)
def hp_23b : Expr :=
  (.algorithmExpr (alg [] [] [privateProp "B" (.alias none [] [] ((.dotCall (.call (.resolve "Build") [.num 5]) "Algorithm" none))), privateProp "Observe" (alg [] [] [] [(.binary .add (.call (.resolve "B") [.num 1]) (.num 0))]), privateProp "Cap" (algWithParameters [{ name := "r", kind := .metaRef }] [] [] [.param "r"]), privateProp "Build" (alg ["z"] [] [{ (privateLocalProp "G" (.localCapturedAncestorParams ["z"]) (alg ["x"] [] [] [(.binary .add (.param "x") (.param "z"))])) with requiredOwnerDepths := some [("z", some 0)] }] [(.call (.resolve "Cap") [(.call (.resolve "G") [.num 0])])])] [.resolve "Observe", (.call (.resolve "B") [.num 2])]))
#guard obs hp_23b == "ok raw=S[6, 7] n=2"
#guard structural hp_23b == some "kl-struct-v1:3:n3:6e0n3:7e0s2:0,1,;"
#guard exposureAgrees hp_23b
#guard !exposureAgrees (eraseExposure hp_23b)
#guard cacheEntries hp_23b "Observe" == some 1
#guard cacheTotal hp_23b == some 1
#guard openConsumptions hp_23b == some []
#guard openReceiverConsumptions hp_23b == some []
#guard openInvocationReceiverConsumptions hp_23b == some []
#guard openReceiverHeadConsumptions hp_23b == some []
#guard openReceiverHeadRepeats hp_23b == some []
#guard openPlainCallConsumptions hp_23b == some []
#guard openPlainRouteConsumptions hp_23b == some []
#guard openInvokeCalleeConsumptions hp_23b == some []
#guard heldPlanEvents hp_23b == some []

-- HP-23c: returned callable inside a call of F, the row first: F's activation encloses Observe, Build's does not
def hp_23c : Expr :=
  (.algorithmExpr (alg [] [] [privateProp "Cap" (algWithParameters [{ name := "r", kind := .metaRef }] [] [] [.param "r"]), privateProp "F" (alg ["y"] [] [privateProp "B" (.alias none [] [] ((.dotCall (.call (.resolve "Build") [.num 5]) "Algorithm" none))), privateProp "Observe" (alg [] [] [] [(.binary .add (.call (.resolve "B") [.num 1]) (.num 0))]), privateProp "Build" (alg ["z"] [] [{ (privateLocalProp "G" (.localCapturedAncestorParams ["z"]) (alg ["x"] [] [] [(.binary .add (.param "x") (.param "z"))])) with requiredOwnerDepths := some [("z", some 0)] }] [(.call (.resolve "Cap") [(.call (.resolve "G") [.num 0])])])] [(.call (.resolve "B") [.num 2]), .resolve "Observe", .param "y"])] [(.call (.resolve "F") [.num 1])]))
#guard obs hp_23c == "ok raw=S[7, 6, 1] n=1"
#guard structural hp_23c == some "kl-struct-v1:4:n3:7e0n3:6e0n3:1e0s3:0,1,2,;"
#guard exposureAgrees hp_23c
#guard !exposureAgrees (eraseExposure hp_23c)
#guard cacheEntries hp_23c "Observe" == some 1
#guard cacheTotal hp_23c == some 1
#guard openConsumptions hp_23c == some []
#guard openReceiverConsumptions hp_23c == some []
#guard openInvocationReceiverConsumptions hp_23c == some []
#guard openReceiverHeadConsumptions hp_23c == some []
#guard openReceiverHeadRepeats hp_23c == some []
#guard openPlainCallConsumptions hp_23c == some []
#guard openPlainRouteConsumptions hp_23c == some []
#guard openInvokeCalleeConsumptions hp_23c == some []
#guard heldPlanEvents hp_23c == some []

-- HP-23d: returned callable inside fresh calls F(1), F(2), the sibling first
def hp_23d : Expr :=
  (.algorithmExpr (alg [] [] [privateProp "Cap" (algWithParameters [{ name := "r", kind := .metaRef }] [] [] [.param "r"]), privateProp "F" (alg ["y"] [] [privateProp "B" (.alias none [] [] ((.dotCall (.call (.resolve "Build") [.num 5]) "Algorithm" none))), privateProp "Observe" (alg [] [] [] [(.binary .add (.call (.resolve "B") [.num 1]) (.num 0))]), privateProp "Build" (alg ["z"] [] [{ (privateLocalProp "G" (.localCapturedAncestorParams ["z"]) (alg ["x"] [] [] [(.binary .add (.param "x") (.param "z"))])) with requiredOwnerDepths := some [("z", some 0)] }] [(.call (.resolve "Cap") [(.call (.resolve "G") [.num 0])])])] [.resolve "Observe", (.call (.resolve "B") [.num 2]), .param "y"])] [(.call (.resolve "F") [.num 1]), (.call (.resolve "F") [.num 2])]))
#guard obs hp_23d == "ok raw=S[S[6, 7, 1], S[6, 7, 2]] n=2"
#guard structural hp_23d == some "kl-struct-v1:7:n3:6e0n3:7e0n3:1e0s3:0,1,2,;n3:2e0s3:0,1,4,;s2:3,5,;"
#guard exposureAgrees hp_23d
#guard !exposureAgrees (eraseExposure hp_23d)
#guard cacheEntries hp_23d "Observe" == some 2
#guard cacheTotal hp_23d == some 2
#guard openConsumptions hp_23d == some []
#guard openReceiverConsumptions hp_23d == some []
#guard openInvocationReceiverConsumptions hp_23d == some []
#guard openReceiverHeadConsumptions hp_23d == some []
#guard openReceiverHeadRepeats hp_23d == some []
#guard openPlainCallConsumptions hp_23d == some []
#guard openPlainRouteConsumptions hp_23d == some []
#guard openInvokeCalleeConsumptions hp_23d == some []
#guard heldPlanEvents hp_23d == some []

-- HP-23e: the callable of a call-reference value, C.Algorithm(2) first
def hp_23e : Expr :=
  (.algorithmExpr (alg [] [] [privateProp "C" (alg [] [] [] [(.call (.resolve "Build") [.num 5])]), privateProp "Observe" (alg [] [] [] [(.binary .add (.dotCall (.resolve "C") "Algorithm" (some [.num 1])) (.num 0))]), privateProp "Cap" (algWithParameters [{ name := "r", kind := .metaRef }] [] [] [.param "r"]), privateProp "Build" (alg ["z"] [] [{ (privateLocalProp "G" (.localCapturedAncestorParams ["z"]) (alg ["x"] [] [] [(.binary .add (.param "x") (.param "z"))])) with requiredOwnerDepths := some [("z", some 0)] }] [(.call (.resolve "Cap") [(.call (.resolve "G") [.num 0])])])] [(.dotCall (.resolve "C") "Algorithm" (some [.num 2])), .resolve "Observe"]))
#guard obs hp_23e == "ok raw=S[7, 6] n=2"
#guard structural hp_23e == some "kl-struct-v1:3:n3:7e0n3:6e0s2:0,1,;"
#guard exposureAgrees hp_23e
#guard !exposureAgrees (eraseExposure hp_23e)
#guard cacheEntries hp_23e "C" == some 1
#guard cacheEntries hp_23e "Observe" == some 1
#guard cacheTotal hp_23e == some 2
#guard openConsumptions hp_23e == some []
#guard openReceiverConsumptions hp_23e == some []
#guard openInvocationReceiverConsumptions hp_23e == some []
#guard openReceiverHeadConsumptions hp_23e == some []
#guard openReceiverHeadRepeats hp_23e == some []
#guard openPlainCallConsumptions hp_23e == some []
#guard openPlainRouteConsumptions hp_23e == some []
#guard openInvokeCalleeConsumptions hp_23e == some []
#guard heldPlanEvents hp_23e == some []

-- HP-23f: a local-only member of the callable's level, keyed on Build's activation, read by the callable for the detached Observe
def hp_23f : Expr :=
  (.algorithmExpr (alg [] [] [privateProp "B" (.alias none [] [] ((.dotCall (.call (.resolve "Build") [.num 5]) "Algorithm" none))), privateProp "Observe" (alg [] [] [] [(.binary .add (.call (.resolve "B") [.num 1]) (.num 0))]), privateProp "Cap" (algWithParameters [{ name := "r", kind := .metaRef }] [] [] [.param "r"]), privateProp "Build" (alg ["z"] [] [{ (privateLocalProp "L" (.localCapturedAncestorParams ["z"]) (alg [] [] [] [(.binary .add (.param "z") (.num 1))])) with requiredOwnerDepths := some [("z", some 0)] }, { (privateLocalProp "G" (.localCapturedAncestorParams ["z"]) (alg ["x"] [] [] [(.binary .add (.param "x") (.resolve "L"))])) with requiredOwnerDepths := some [("z", some 0)] }] [(.call (.resolve "Cap") [(.call (.resolve "G") [.num 0])])])] [(.call (.resolve "B") [.num 2]), .resolve "Observe"]))
#guard obs hp_23f == "ok raw=S[8, 7] n=2"
#guard structural hp_23f == some "kl-struct-v1:3:n3:8e0n3:7e0s2:0,1,;"
#guard exposureAgrees hp_23f
#guard !exposureAgrees (eraseExposure hp_23f)
#guard cacheEntries hp_23f "L" == some 1
#guard cacheEntries hp_23f "Observe" == some 1
#guard cacheTotal hp_23f == some 2
#guard openConsumptions hp_23f == some []
#guard openReceiverConsumptions hp_23f == some []
#guard openInvocationReceiverConsumptions hp_23f == some []
#guard openReceiverHeadConsumptions hp_23f == some []
#guard openReceiverHeadRepeats hp_23f == some []
#guard openPlainCallConsumptions hp_23f == some []
#guard openPlainRouteConsumptions hp_23f == some []
#guard openInvokeCalleeConsumptions hp_23f == some []
#guard heldPlanEvents hp_23f == some []

-- HP-23g: R-1: a local-only alias of the callable's level read Mk's y; the reuse judgment admits the detached Observe (dependsFor)
def hp_23g : Expr :=
  (.algorithmExpr (alg [] [] [privateProp "B" (.alias none [] [] ((.dotCall (.call (.resolve "Mk") [.num 1]) "Algorithm" none))), privateProp "Observe" (alg [] [] [] [(.binary .add (.call (.resolve "B") [.num 5]) (.num 0))]), privateProp "Cap" (algWithParameters [{ name := "r", kind := .metaRef }] [] [] [.param "r"]), privateProp "Inc" (alg ["n"] [] [] [(.binary .add (.param "n") (.num 1))]), privateProp "Dbl" (alg ["n"] [] [] [(.binary .mul (.param "n") (.num 2))]), privateProp "Sel" (alg ["k"] [] [] [(.call (.resolve "if") [(.comparison (.param "k") [{ op := .eq, operand := (.num 1) }]), (.call (.resolve "Cap") [(.call (.resolve "Inc") [.num 0])]), (.call (.resolve "Cap") [(.call (.resolve "Dbl") [.num 0])])])]), privateProp "Mk" (alg ["y"] [] [{ (privateLocalProp "C" (.localCapturedAncestorParams ["y"]) (.alias none [] [] ((.dotCall (.call (.resolve "Sel") [.param "y"]) "Algorithm" none)))) with requiredOwnerDepths := some [("y", some 0)] }, { (privateLocalProp "G" (.localCapturedAncestorParams ["y"]) (alg ["x"] [] [] [(.binary .add (.call (.resolve "C") [.param "x"]) (.num 0))])) with requiredOwnerDepths := some [("y", some 0)] }] [(.call (.resolve "Cap") [(.call (.resolve "G") [.num 0])])])] [(.call (.resolve "B") [.num 5]), .resolve "Observe"]))
#guard obs hp_23g == "ok raw=S[6, 6] n=2"
#guard structural hp_23g == some "kl-struct-v1:2:n3:6e0s2:0,0,;"
#guard exposureAgrees hp_23g
#guard !exposureAgrees (eraseExposure hp_23g)
#guard cacheEntries hp_23g "Observe" == some 1
#guard cacheTotal hp_23g == some 1
#guard openConsumptions hp_23g == some []
#guard openReceiverConsumptions hp_23g == some []
#guard openInvocationReceiverConsumptions hp_23g == some []
#guard openReceiverHeadConsumptions hp_23g == some []
#guard openReceiverHeadRepeats hp_23g == some []
#guard openPlainCallConsumptions hp_23g == some []
#guard openPlainRouteConsumptions hp_23g == some []
#guard openInvokeCalleeConsumptions hp_23g == some []
#guard heldPlanEvents hp_23g == some []

-- HP-23h: R-1: a retained cell's row invokes another cell's returned callable; the detached Observe reuses it
def hp_23h : Expr :=
  (.algorithmExpr (alg [] [] [privateProp "B2" (.alias none [] [] ((.dotCall (.call (.resolve "Build") [.num 5]) "Algorithm" none))), privateProp "B" (.alias none [] [] ((.dotCall (.call (.resolve "Re") [.num 1]) "Algorithm" none))), privateProp "Observe" (alg [] [] [] [(.binary .add (.call (.resolve "B") [.num 1]) (.num 0))]), privateProp "Cap" (algWithParameters [{ name := "r", kind := .metaRef }] [] [] [.param "r"]), privateProp "Build" (alg ["z"] [] [{ (privateLocalProp "G" (.localCapturedAncestorParams ["z"]) (alg ["x"] [] [] [(.binary .add (.param "x") (.param "z"))])) with requiredOwnerDepths := some [("z", some 0)] }] [(.call (.resolve "Cap") [(.call (.resolve "G") [.num 0])])]), privateProp "Re" (alg ["w"] [] [{ (privateLocalProp "u" (.localCapturedAncestorParams ["w"]) (alg [] [] [] [(.call (.resolve "B2") [.param "w"])])) with requiredOwnerDepths := some [("w", some 0)] }, { (privateLocalProp "H" (.localCapturedAncestorParams ["w"]) (alg ["x"] [] [] [(.binary .add (.param "x") (.param "w"))])) with requiredOwnerDepths := some [("w", some 0)] }] [(.call (.resolve "if") [(.comparison (.resolve "u") [{ op := .gt, operand := (.num 0) }]), (.call (.resolve "Cap") [(.call (.resolve "H") [.num 0])]), (.call (.resolve "Cap") [(.call (.resolve "H") [.num 1])])])])] [(.call (.resolve "B2") [.num 1]), (.call (.resolve "B") [.num 2]), .resolve "Observe"]))
#guard obs hp_23h == "ok raw=S[6, 3, 2] n=3"
#guard structural hp_23h == some "kl-struct-v1:4:n3:6e0n3:3e0n3:2e0s3:0,1,2,;"
#guard exposureAgrees hp_23h
#guard !exposureAgrees (eraseExposure hp_23h)
#guard cacheEntries hp_23h "Observe" == some 1
#guard cacheEntries hp_23h "u" == some 1
#guard cacheTotal hp_23h == some 2
#guard openConsumptions hp_23h == some []
#guard openReceiverConsumptions hp_23h == some []
#guard openInvocationReceiverConsumptions hp_23h == some []
#guard openReceiverHeadConsumptions hp_23h == some []
#guard openReceiverHeadRepeats hp_23h == some []
#guard openPlainCallConsumptions hp_23h == some []
#guard openPlainRouteConsumptions hp_23h == some []
#guard openInvokeCalleeConsumptions hp_23h == some []
#guard heldPlanEvents hp_23h == some []

-- HP-23i: the callable reads F's y too: forced exported, the detached Observe is refused at y (the row first)
def hp_23i : Expr :=
  (.algorithmExpr (alg [] [] [privateProp "Cap" (algWithParameters [{ name := "r", kind := .metaRef }] [] [] [.param "r"]), privateProp "F" (alg ["y"] [] [privateProp "B" (.alias none [] [] ((.dotCall (.call (.resolve "Build") [.num 5]) "Algorithm" none))), privateProp "Observe" (alg [] [] [] [(.binary .add (.call (.resolve "B") [.num 1]) (.num 0))]), { (privateLocalProp "Build" (.localCapturedAncestorParams ["y"]) (alg ["z"] [] [{ (privateLocalProp "G" (.localCapturedAncestorParams ["y", "z"]) (alg ["x"] [] [] [(.binary .add (.binary .add (.param "x") (.param "z")) (.param "y"))])) with requiredOwnerDepths := some [("y", some 1), ("z", some 0)] }] [(.call (.resolve "Cap") [(.call (.resolve "G") [.num 0])])])) with requiredOwnerDepths := some [("y", some 0)] }] [(.call (.resolve "B") [.num 2]), .resolve "Observe"])] [(.call (.resolve "F") [.num 1])]))
#guard obs hp_23i == "err unknownName"
#guard errorObs hp_23i == .matched (some { kind := "unknownName", names := ["y"], counts := [] })
#guard cacheEntries hp_23i "Observe" == some 0
#guard cacheTotal hp_23i == some 0
#guard openConsumptions hp_23i == some []
#guard openReceiverConsumptions hp_23i == some []
#guard openInvocationReceiverConsumptions hp_23i == some []
#guard openReceiverHeadConsumptions hp_23i == some []
#guard openReceiverHeadRepeats hp_23i == some []
#guard openPlainCallConsumptions hp_23i == some []
#guard openPlainRouteConsumptions hp_23i == some []
#guard openInvokeCalleeConsumptions hp_23i == some []
#guard heldPlanEvents hp_23i == some []

-- HP-23j: the callable reads F's y too: forced exported, refused at y (the sibling first)
def hp_23j : Expr :=
  (.algorithmExpr (alg [] [] [privateProp "Cap" (algWithParameters [{ name := "r", kind := .metaRef }] [] [] [.param "r"]), privateProp "F" (alg ["y"] [] [privateProp "B" (.alias none [] [] ((.dotCall (.call (.resolve "Build") [.num 5]) "Algorithm" none))), privateProp "Observe" (alg [] [] [] [(.binary .add (.call (.resolve "B") [.num 1]) (.num 0))]), { (privateLocalProp "Build" (.localCapturedAncestorParams ["y"]) (alg ["z"] [] [{ (privateLocalProp "G" (.localCapturedAncestorParams ["y", "z"]) (alg ["x"] [] [] [(.binary .add (.binary .add (.param "x") (.param "z")) (.param "y"))])) with requiredOwnerDepths := some [("y", some 1), ("z", some 0)] }] [(.call (.resolve "Cap") [(.call (.resolve "G") [.num 0])])])) with requiredOwnerDepths := some [("y", some 0)] }] [.resolve "Observe", (.call (.resolve "B") [.num 2])])] [(.call (.resolve "F") [.num 1])]))
#guard obs hp_23j == "err unknownName"
#guard errorObs hp_23j == .matched (some { kind := "unknownName", names := ["y"], counts := [] })
#guard cacheEntries hp_23j "Observe" == some 0
#guard cacheTotal hp_23j == some 0
#guard openConsumptions hp_23j == some []
#guard openReceiverConsumptions hp_23j == some []
#guard openInvocationReceiverConsumptions hp_23j == some []
#guard openReceiverHeadConsumptions hp_23j == some []
#guard openReceiverHeadRepeats hp_23j == some []
#guard openPlainCallConsumptions hp_23j == some []
#guard openPlainRouteConsumptions hp_23j == some []
#guard openInvokeCalleeConsumptions hp_23j == some []
#guard heldPlanEvents hp_23j == some []

-- HP-23k: a falsely exported Q declared in the callable's level, read through the callable, is refused at z
def hp_23k : Expr :=
  (.algorithmExpr (alg [] [] [privateProp "B" (.alias none [] [] ((.dotCall (.call (.resolve "Build") [.num 5]) "Algorithm" none))), privateProp "Observe" (alg [] [] [] [(.binary .add (.call (.resolve "B") [.num 1]) (.num 0))]), privateProp "Cap" (algWithParameters [{ name := "r", kind := .metaRef }] [] [] [.param "r"]), privateProp "Build" (alg ["z"] [] [privateProp "Q" (alg [] [] [] [(.binary .add (.param "z") (.num 1))]), { (privateLocalProp "G" (.localCapturedAncestorParams ["z"]) (alg ["x"] [] [] [(.binary .add (.param "x") (.resolve "Q"))])) with requiredOwnerDepths := some [("z", some 0)] }] [(.call (.resolve "Cap") [(.call (.resolve "G") [.num 0])])])] [(.call (.resolve "B") [.num 2]), .resolve "Observe"]))
#guard obs hp_23k == "err unknownName"
#guard errorObs hp_23k == .matched (some { kind := "unknownName", names := ["z"], counts := [] })
#guard cacheEntries hp_23k "Observe" == some 0
#guard cacheTotal hp_23k == some 0
#guard openConsumptions hp_23k == some []
#guard openReceiverConsumptions hp_23k == some []
#guard openInvocationReceiverConsumptions hp_23k == some []
#guard openReceiverHeadConsumptions hp_23k == some []
#guard openReceiverHeadRepeats hp_23k == some []
#guard openPlainCallConsumptions hp_23k == some []
#guard openPlainRouteConsumptions hp_23k == some []
#guard openInvokeCalleeConsumptions hp_23k == some []
#guard heldPlanEvents hp_23k == some []

-- HP-23l: a deferred position of the returned callable's cell reads its own captured y while Observe is served
def hp_23l : Expr :=
  (.algorithmExpr (alg [] [] [privateProp "B" (.alias none [] [] ((.dotCall (.call (.resolve "Mk") [.num 1]) "Algorithm" none))), privateProp "Observe" (alg [] [] [] [(.binary .add (.call (.resolve "B") [.num 1]) (.num 0))]), privateProp "Cap" (algWithParameters [{ name := "r", kind := .metaRef }] [] [] [.param "r"]), privateProp "Mk" (alg ["y"] [] [{ (privateLocalProp "C" (.localCapturedAncestorParams ["y"]) (.alias none [] [] ((.dotCall (.call (.resolve "Cap") [(.call (.resolve "Z") [])]) "Algorithm" none)))) with requiredOwnerDepths := some [("y", some 0)] }, { (privateLocalProp "Z" (.localCapturedAncestorParams ["y"]) (algWithParameters [{ name := "xs", kind := .collecting }] [] [] [(.dotCall (.listLiteral [.num 1, .num 2]) "map" (some [(.algorithmExpr (alg ["n"] [] [] [(.binary .add (.param "n") (.param "y"))]))]))])) with requiredOwnerDepths := some [("y", some 0)] }, { (privateLocalProp "G" (.localCapturedAncestorParams ["y"]) (alg ["i"] [] [] [(.binary .add (.index (.resolve "C") [.param "i"]) (.num 0))])) with requiredOwnerDepths := some [("y", some 0)] }] [(.call (.resolve "Cap") [(.call (.resolve "G") [.num 0])])])] [(.call (.resolve "B") [.num 0]), .resolve "Observe"]))
#guard obs hp_23l == "ok raw=S[2, 3] n=2"
#guard structural hp_23l == some "kl-struct-v1:3:n3:2e0n3:3e0s2:0,1,;"
#guard exposureAgrees hp_23l
#guard !exposureAgrees (eraseExposure hp_23l)
#guard cacheEntries hp_23l "Observe" == some 1
#guard cacheEntries hp_23l "Z" == some 1
#guard cacheTotal hp_23l == some 2
#guard openConsumptions hp_23l == some []
#guard openReceiverConsumptions hp_23l == some []
#guard openInvocationReceiverConsumptions hp_23l == some []
#guard openReceiverHeadConsumptions hp_23l == some []
#guard openReceiverHeadRepeats hp_23l == some []
#guard openPlainCallConsumptions hp_23l == some []
#guard openPlainRouteConsumptions hp_23l == some []
#guard openInvokeCalleeConsumptions hp_23l == some []
#guard heldPlanEvents hp_23l == some []

-- HP-23n: R-1: the reader's own enclosing call is recorded after the cell's read of Mk's y; the record keeps every read and the reader detaches none
def hp_23n : Expr :=
  (.algorithmExpr (alg [] [] [privateProp "B" (.alias none [] [] ((.dotCall (.call (.resolve "Mk") [.num 1]) "Algorithm" none))), privateProp "Cap" (algWithParameters [{ name := "r", kind := .metaRef }] [] [] [.param "r"]), privateProp "Inc" (alg ["n"] [] [] [(.binary .add (.param "n") (.num 1))]), privateProp "Dbl" (alg ["n"] [] [] [(.binary .mul (.param "n") (.num 2))]), privateProp "Sel" (alg ["k"] [] [] [(.call (.resolve "if") [(.comparison (.param "k") [{ op := .eq, operand := (.num 1) }]), (.call (.resolve "Cap") [(.call (.resolve "Inc") [.num 0])]), (.call (.resolve "Cap") [(.call (.resolve "Dbl") [.num 0])])])]), privateProp "Mk" (alg ["y"] [] [{ (privateLocalProp "C" (.localCapturedAncestorParams ["y"]) (.alias none [] [] ((.dotCall (.call (.resolve "Sel") [.param "y"]) "Algorithm" none)))) with requiredOwnerDepths := some [("y", some 0)] }, { (privateLocalProp "G" (.localCapturedAncestorParams ["y"]) (alg ["x"] [] [] [(.binary .add (.call (.resolve "C") [.param "x"]) (.num 0))])) with requiredOwnerDepths := some [("y", some 0)] }] [(.call (.resolve "Cap") [(.call (.resolve "G") [.num 0])])]), privateProp "K" (alg ["v"] [] [privateProp "Observe" (alg [] [] [] [(.binary .add (.call (.resolve "B") [.num 5]) (.num 0))])] [.resolve "Observe", .param "v"])] [(.call (.resolve "B") [.num 5]), (.call (.resolve "K") [.num 3])]))
#guard obs hp_23n == "ok raw=S[6, S[6, 3]] n=2"
#guard structural hp_23n == some "kl-struct-v1:4:n3:6e0n3:3e0s2:0,1,;s2:0,2,;"
#guard exposureAgrees hp_23n
#guard !exposureAgrees (eraseExposure hp_23n)
#guard cacheEntries hp_23n "Observe" == some 1
#guard cacheTotal hp_23n == some 1
#guard openConsumptions hp_23n == some []
#guard openReceiverConsumptions hp_23n == some []
#guard openInvocationReceiverConsumptions hp_23n == some []
#guard openReceiverHeadConsumptions hp_23n == some []
#guard openReceiverHeadRepeats hp_23n == some []
#guard openPlainCallConsumptions hp_23n == some []
#guard openPlainRouteConsumptions hp_23n == some []
#guard openInvokeCalleeConsumptions hp_23n == some []
#guard heldPlanEvents hp_23n == some []

-- HP-23m: per-call isolation: each call of F has its own activation of Build and its own exported T, shared by the row and Observe
def hp_23m : Expr :=
  (.algorithmExpr (alg [] [] [privateProp "Cap" (algWithParameters [{ name := "r", kind := .metaRef }] [] [] [.param "r"]), privateProp "F" (alg ["y"] [] [privateProp "B" (.alias none [] [] ((.dotCall (.call (.resolve "Build") [.num 5]) "Algorithm" none))), privateProp "Observe" (alg [] [] [] [(.binary .add (.call (.resolve "B") [.num 1]) (.num 0))]), privateProp "Build" (alg ["z"] [] [privateProp "T" (alg [] [] [] [(.call (.resolve "tick") [])]), { (privateLocalProp "G" (.localCapturedAncestorParams ["z"]) (alg ["x"] [] [] [(.binary .add (.binary .add (.param "x") (.param "z")) (.resolve "T"))])) with requiredOwnerDepths := some [("z", some 0)] }] [(.call (.resolve "Cap") [(.call (.resolve "G") [.num 0])])])] [(.call (.resolve "B") [.num 2]), .resolve "Observe", .param "y"])] [(.call (.resolve "F") [.num 1]), (.call (.resolve "F") [.num 2])]))
#guard obs hp_23m == "ok raw=S[S[8, 7, 1], S[9, 8, 2]] n=2"
#guard structural hp_23m == some "kl-struct-v1:8:n3:8e0n3:7e0n3:1e0s3:0,1,2,;n3:9e0n3:2e0s3:4,0,5,;s2:3,6,;"
#guard ((runCountedM hp_23m).runState EvalState.empty).2.tickCounter == 2
#guard exposureAgrees hp_23m
#guard !exposureAgrees (eraseExposure hp_23m)
#guard cacheEntries hp_23m "Observe" == some 2
#guard cacheEntries hp_23m "T" == some 2
#guard cacheTotal hp_23m == some 4
#guard openConsumptions hp_23m == some []
#guard openReceiverConsumptions hp_23m == some []
#guard openInvocationReceiverConsumptions hp_23m == some []
#guard openReceiverHeadConsumptions hp_23m == some []
#guard openReceiverHeadRepeats hp_23m == some []
#guard openPlainCallConsumptions hp_23m == some []
#guard openPlainRouteConsumptions hp_23m == some []
#guard openInvokeCalleeConsumptions hp_23m == some []
#guard heldPlanEvents hp_23m == some []

-- HP-24a: R-1 receiver callee: the receiver Mk(0)'s VALUE selects Mk through open Box.Sub, cold, with the step Sub
def hp_24a : Expr :=
  (.algorithmExpr (alg [] [] [privateProp "Cap" (algWithParameters [{ name := "r", kind := .metaRef }] [] [] [.param "r"]), privateProp "F" (alg ["y"] [(.dotCall (.resolve "Box") "Sub" none)] [privateProp "Box" (alg [] [] [{ (publicLocalProp "Sub" (.localCapturedAncestorParams ["y"]) (.alias none [] [publicProp "Mk" (alg ["k"] [] [] [(.call (.resolve "Cap") [(.call (.resolve "Inc") [.param "k"])])]), publicProp "H" (alg ["k"] [] [] [.param "k"])] (.param "y") none false)) with requiredOwnerDepths := some [("y", some 1)] }] [.num 0]), { (privateLocalProp "A" (.localCapturedAncestorParams ["y"]) (.alias none [] [] ((.dotCall (.call (.resolve "Mk") [.num 0]) "Algorithm" none)))) with requiredOwnerDepths := some [("y", some 0)] }, { (privateLocalProp "P" (.localCapturedAncestorParams ["y"]) (alg [] [] [] [(.binary .add (.call (.resolve "A") [.num 5]) (.num 0))])) with requiredOwnerDepths := some [("y", some 0)] }, privateProp "Inc" (alg ["x"] [] [] [(.binary .add (.param "x") (.num 1))])] [(.call (.resolve "A") [.num 5]), .resolve "P"])] [(.call (.resolve "F") [.num 1])]))
#guard obs hp_24a == "ok raw=S[6, 6] n=1"
#guard structural hp_24a == some "kl-struct-v1:2:n3:6e0s2:0,0,;"
#guard exposureAgrees hp_24a
#guard !exposureAgrees (eraseExposure hp_24a)
#guard cacheEntries hp_24a "P" == some 1
#guard cacheTotal hp_24a == some 1
#guard openConsumptions hp_24a == some []
#guard openReceiverConsumptions hp_24a == some ["A|Mk|Box.Sub|exported@|Box.Sub:Box.Sub[captured(y)]@0"]
#guard openInvocationReceiverConsumptions hp_24a == some []
#guard openReceiverHeadConsumptions hp_24a == some []
#guard openReceiverHeadRepeats hp_24a == some []
#guard openPlainCallConsumptions hp_24a == some []
#guard openPlainRouteConsumptions hp_24a == some []
#guard openInvokeCalleeConsumptions hp_24a == some []
#guard heldPlanEvents hp_24a == some []

-- HP-24b: R-1 receiver callee: the row's H(1) resolves the level first (memoized in C#), the receiver reuses it
def hp_24b : Expr :=
  (.algorithmExpr (alg [] [] [privateProp "Cap" (algWithParameters [{ name := "r", kind := .metaRef }] [] [] [.param "r"]), privateProp "F" (alg ["y"] [(.dotCall (.resolve "Box") "Sub" none)] [privateProp "Box" (alg [] [] [{ (publicLocalProp "Sub" (.localCapturedAncestorParams ["y"]) (.alias none [] [publicProp "Mk" (alg ["k"] [] [] [(.call (.resolve "Cap") [(.call (.resolve "Inc") [.param "k"])])]), publicProp "H" (alg ["k"] [] [] [.param "k"])] (.param "y") none false)) with requiredOwnerDepths := some [("y", some 1)] }] [.num 0]), { (privateLocalProp "A" (.localCapturedAncestorParams ["y"]) (.alias none [] [] ((.dotCall (.call (.resolve "Mk") [.num 0]) "Algorithm" none)))) with requiredOwnerDepths := some [("y", some 0)] }, { (privateLocalProp "P" (.localCapturedAncestorParams ["y"]) (alg [] [] [] [(.binary .add (.call (.resolve "A") [.num 5]) (.num 0))])) with requiredOwnerDepths := some [("y", some 0)] }, privateProp "Inc" (alg ["x"] [] [] [(.binary .add (.param "x") (.num 1))])] [(.call (.resolve "H") [.num 1]), (.call (.resolve "A") [.num 5]), .resolve "P"])] [(.call (.resolve "F") [.num 1])]))
#guard obs hp_24b == "ok raw=S[1, 6, 6] n=1"
#guard structural hp_24b == some "kl-struct-v1:3:n3:1e0n3:6e0s3:0,1,1,;"
#guard exposureAgrees hp_24b
#guard !exposureAgrees (eraseExposure hp_24b)
#guard cacheEntries hp_24b "P" == some 1
#guard cacheTotal hp_24b == some 1
#guard openConsumptions hp_24b == some []
#guard openReceiverConsumptions hp_24b == some ["A|Mk|Box.Sub|exported@|Box.Sub:Box.Sub[captured(y)]@0"]
#guard openInvocationReceiverConsumptions hp_24b == some []
#guard openReceiverHeadConsumptions hp_24b == some []
#guard openReceiverHeadRepeats hp_24b == some []
#guard openPlainCallConsumptions hp_24b == some []
#guard openPlainRouteConsumptions hp_24b == some []
#guard openInvokeCalleeConsumptions hp_24b == some []
#guard heldPlanEvents hp_24b == some []

-- HP-24c: R-1 receiver callee: the falsely exported sibling establishes the cell, refused at the receiver's step Sub
def hp_24c : Expr :=
  (.algorithmExpr (alg [] [] [privateProp "Cap" (algWithParameters [{ name := "r", kind := .metaRef }] [] [] [.param "r"]), privateProp "F" (alg ["y"] [(.dotCall (.resolve "Box") "Sub" none)] [privateProp "Box" (alg [] [] [{ (publicLocalProp "Sub" (.localCapturedAncestorParams ["y"]) (.alias none [] [publicProp "Mk" (alg ["k"] [] [] [(.call (.resolve "Cap") [(.call (.resolve "Inc") [.param "k"])])]), publicProp "H" (alg ["k"] [] [] [.param "k"])] (.param "y") none false)) with requiredOwnerDepths := some [("y", some 1)] }] [.num 0]), { (privateLocalProp "A" (.localCapturedAncestorParams ["y"]) (.alias none [] [] ((.dotCall (.call (.resolve "Mk") [.num 0]) "Algorithm" none)))) with requiredOwnerDepths := some [("y", some 0)] }, privateProp "P" (alg [] [] [] [(.binary .add (.call (.resolve "A") [.num 5]) (.num 0))]), privateProp "Inc" (alg ["x"] [] [] [(.binary .add (.param "x") (.num 1))])] [.resolve "P", (.call (.resolve "A") [.num 5])])] [(.call (.resolve "F") [.num 1])]))
#guard obs hp_24c == "err localOnlyProperty"
#guard errorObs hp_24c == .matched (some { kind := "localOnlyProperty", names := ["Sub", "captured"], counts := [] })
#guard cacheEntries hp_24c "P" == some 0
#guard cacheTotal hp_24c == some 0
#guard openConsumptions hp_24c == some []
#guard openReceiverConsumptions hp_24c == some ["A|Mk|Box.Sub|exported@|Box.Sub:Box.Sub[captured(y)]@0"]
#guard openInvocationReceiverConsumptions hp_24c == some []
#guard openReceiverHeadConsumptions hp_24c == some []
#guard openReceiverHeadRepeats hp_24c == some []
#guard openPlainCallConsumptions hp_24c == some []
#guard openPlainRouteConsumptions hp_24c == some []
#guard openInvokeCalleeConsumptions hp_24c == some []
#guard heldPlanEvents hp_24c == some []

-- HP-24d: R-1 receiver callees: Both(f, g) invokes g first, so Mk2's receiver (decided at Sel's level) starts before Mk's (Sel's level, then F's)
def hp_24d : Expr :=
  (.algorithmExpr (alg [] [] [privateProp "Cap" (algWithParameters [{ name := "r", kind := .metaRef }] [] [] [.param "r"]), privateProp "F" (alg ["y"] [(.dotCall (.resolve "Box") "Sub" none)] [privateProp "Box" (alg [] [] [{ (publicLocalProp "Sub" (.localCapturedAncestorParams ["y"]) (.alias none [] [publicProp "Mk" (alg ["k"] [] [] [(.call (.resolve "Cap") [(.call (.resolve "Inc") [.param "k"])])])] (.param "y") none false)) with requiredOwnerDepths := some [("y", some 1)] }] [.num 0]), { (privateLocalProp "A" (.localCapturedAncestorParams ["y"]) (.alias none [] [] ((.dotCall (.call (.resolve "Sel") [.num 0]) "Algorithm" none)))) with requiredOwnerDepths := some [("y", some 0)] }, { (privateLocalProp "P" (.localCapturedAncestorParams ["y"]) (alg [] [] [] [(.binary .add (.call (.resolve "A") [.num 5]) (.num 0))])) with requiredOwnerDepths := some [("y", some 0)] }, privateProp "Inc" (alg ["x"] [] [] [(.binary .add (.param "x") (.num 1))]), privateProp "Dec" (alg ["x"] [] [] [(.binary .sub (.param "x") (.num 1))]), privateProp "Both" (alg ["f", "g"] [] [] [(.call (.resolve "if") [(.comparison (.binary .add (.call (.param "g") [.num 0]) (.call (.param "f") [.num 0])) [{ op := .gt, operand := (.num 0) }]), (.call (.resolve "Cap") [(.call (.resolve "Inc") [.num 0])]), (.call (.resolve "Cap") [(.call (.resolve "Dec") [.num 0])])])]), { (privateLocalProp "Sel" (.localCapturedAncestorParams ["y"]) (alg ["k"] [(.dotCall (.resolve "Lib") "Inner" none)] [privateProp "Lib" (alg [] [] [{ (publicLocalProp "Inner" (.localCapturedAncestorParams ["k"]) (.alias none [] [publicProp "Mk2" (alg ["j"] [] [] [(.call (.resolve "Cap") [(.call (.resolve "Dec") [.param "j"])])])] (.param "k") none false)) with requiredOwnerDepths := some [("k", some 1)] }] [.num 0])] [(.call (.resolve "Both") [(.dotCall (.call (.resolve "Mk") [.param "k"]) "Algorithm" none), (.dotCall (.call (.resolve "Mk2") [.param "k"]) "Algorithm" none)])])) with requiredOwnerDepths := some [("y", some 0)] }] [(.call (.resolve "A") [.num 5]), .resolve "P"])] [(.call (.resolve "F") [.num 1])]))
#guard obs hp_24d == "ok raw=S[4, 4] n=1"
#guard structural hp_24d == some "kl-struct-v1:2:n3:4e0s2:0,0,;"
#guard exposureAgrees hp_24d
#guard !exposureAgrees (eraseExposure hp_24d)
#guard cacheEntries hp_24d "P" == some 1
#guard cacheTotal hp_24d == some 1
#guard openConsumptions hp_24d == some []
#guard openReceiverConsumptions hp_24d == some ["A|Mk2|Lib.Inner|exported@|Lib.Inner:Lib.Inner[captured(k)]@1", "A|Mk|Box.Sub|exported@|Lib.Inner:Lib.Inner[captured(k)]@1;Box.Sub:Box.Sub[captured(y)]@0"]
#guard openInvocationReceiverConsumptions hp_24d == some []
#guard openReceiverHeadConsumptions hp_24d == some []
#guard openReceiverHeadRepeats hp_24d == some []
#guard openPlainCallConsumptions hp_24d == some []
#guard openPlainRouteConsumptions hp_24d == some []
#guard openInvokeCalleeConsumptions hp_24d == some []
#guard heldPlanEvents hp_24d == some []

-- HP-24e: R-1 receiver callee: HP-20f correctly classified; the same evidence, and the effect runs once
def hp_24e : Expr :=
  (.algorithmExpr (alg [] [] [privateProp "Cap" (algWithParameters [{ name := "r", kind := .metaRef }] [] [] [.param "r"]), privateProp "Effect" (algWithParameters [{ name := "xs", kind := .collecting }] [] [] [(.call (.resolve "tick") [])]), privateProp "Same" (alg ["f", "f"] [] [] [.num 0]), privateProp "F" (alg ["y"] [.resolve "Box"] [privateProp "Box" (alg [] [] [{ (publicLocalProp "Sel" (.localCapturedAncestorParams ["y"]) (alg ["k"] [] [] [(.call (.resolve "if") [.boolLiteral true, (.call (.resolve "Cap") [(.call (.resolve "Effect") [])]), (.binary .add (.param "y") (.num 0))])])) with requiredOwnerDepths := some [("y", some 1)] }] []), { (privateLocalProp "A" (.localCapturedAncestorParams ["y"]) (.alias none [] [] ((.dotCall (.call (.resolve "Sel") [.num 1]) "Algorithm" none)))) with requiredOwnerDepths := some [("y", some 0)] }, { (privateLocalProp "P" (.localCapturedAncestorParams ["y"]) (alg [] [] [] [(.binary .add (.resolve "A") (.num 0))])) with requiredOwnerDepths := some [("y", some 0)] }] [(.call (.resolve "Same") [.resolve "A", .resolve "A"]), .resolve "P"])] [(.call (.resolve "F") [.num 1])]))
#guard obs hp_24e == "ok raw=S[0, 1] n=1"
#guard structural hp_24e == some "kl-struct-v1:3:n1:0n3:1e0s2:0,1,;"
#guard ((runCountedM hp_24e).runState EvalState.empty).2.tickCounter == 1
#guard exposureAgrees hp_24e
#guard !exposureAgrees (eraseExposure hp_24e)
#guard cacheEntries hp_24e "Effect" == some 1
#guard cacheEntries hp_24e "P" == some 1
#guard cacheTotal hp_24e == some 2
#guard openConsumptions hp_24e == some []
#guard openReceiverConsumptions hp_24e == some ["A|Sel|Box|captured(y)@0|"]
#guard openInvocationReceiverConsumptions hp_24e == some []
#guard openReceiverHeadConsumptions hp_24e == some []
#guard openReceiverHeadRepeats hp_24e == some []
#guard openPlainCallConsumptions hp_24e == some []
#guard openPlainRouteConsumptions hp_24e == some []
#guard openInvokeCalleeConsumptions hp_24e == some []
#guard heldPlanEvents hp_24e == some []

-- HP-24f: R-1 plain calls: Pick(a, b) = b + a demands H(k) before G(k), the reverse of their allocation order G, H
def hp_24f : Expr :=
  (.algorithmExpr (alg [] [] [privateProp "Cap" (algWithParameters [{ name := "r", kind := .metaRef }] [] [] [.param "r"]), privateProp "F" (alg ["y"] [(.dotCall (.resolve "Box") "Sub" none)] [privateProp "Box" (alg [] [] [{ (publicLocalProp "Sub" (.localCapturedAncestorParams ["y"]) (.alias none [] [publicProp "G" (alg ["x"] [] [] [(.binary .add (.param "x") (.num 1))]), publicProp "H" (alg ["x"] [] [] [(.binary .add (.param "x") (.num 2))])] (.param "y") none false)) with requiredOwnerDepths := some [("y", some 1)] }] [.num 0]), { (privateLocalProp "A" (.localCapturedAncestorParams ["y"]) (.alias none [] [] ((.dotCall (.call (.resolve "Sel") [.num 0]) "Algorithm" none)))) with requiredOwnerDepths := some [("y", some 0)] }, { (privateLocalProp "P" (.localCapturedAncestorParams ["y"]) (alg [] [] [] [(.binary .add (.call (.resolve "A") [.num 5]) (.num 0))])) with requiredOwnerDepths := some [("y", some 0)] }, privateProp "Inc" (alg ["x"] [] [] [(.binary .add (.param "x") (.num 1))]), privateProp "Pick" (alg ["a", "b"] [] [] [(.binary .add (.param "b") (.param "a"))]), { (privateLocalProp "Sel" (.localCapturedAncestorParams ["y"]) (alg ["k"] [] [] [(.call (.resolve "if") [(.comparison (.call (.resolve "Pick") [(.call (.resolve "G") [.param "k"]), (.call (.resolve "H") [.param "k"])]) [{ op := .gt, operand := (.num 0) }]), (.call (.resolve "Cap") [(.call (.resolve "Inc") [.param "k"])]), (.call (.resolve "Cap") [(.call (.resolve "Inc") [.param "k"])])])])) with requiredOwnerDepths := some [("y", some 0)] }] [(.call (.resolve "A") [.num 5]), .resolve "P"])] [(.call (.resolve "F") [.num 1])]))
#guard obs hp_24f == "ok raw=S[6, 6] n=1"
#guard structural hp_24f == some "kl-struct-v1:2:n3:6e0s2:0,0,;"
#guard exposureAgrees hp_24f
#guard !exposureAgrees (eraseExposure hp_24f)
#guard cacheEntries hp_24f "P" == some 1
#guard cacheTotal hp_24f == some 1
#guard openConsumptions hp_24f == some []
#guard openReceiverConsumptions hp_24f == some []
#guard openInvocationReceiverConsumptions hp_24f == some []
#guard openReceiverHeadConsumptions hp_24f == some []
#guard openReceiverHeadRepeats hp_24f == some []
#guard openPlainCallConsumptions hp_24f == some ["A|H|Box.Sub|exported@|Box.Sub:Box.Sub[captured(y)]@0", "A|G|Box.Sub|exported@|Box.Sub:Box.Sub[captured(y)]@0"]
#guard openPlainRouteConsumptions hp_24f == some []
#guard openInvokeCalleeConsumptions hp_24f == some []
#guard heldPlanEvents hp_24f == some []

-- HP-24g: R-1 invocation receiver: Use(Mk(k).Algorithm(5)) demands the plan, whose receiver cell's VALUE selects Mk through open Box.Sub, cold, with the step Sub
def hp_24g : Expr :=
  (.algorithmExpr (alg [] [] [privateProp "Cap" (algWithParameters [{ name := "r", kind := .metaRef }] [] [] [.param "r"]), privateProp "F" (alg ["y"] [(.dotCall (.resolve "Box") "Sub" none)] [privateProp "Box" (alg [] [] [{ (publicLocalProp "Sub" (.localCapturedAncestorParams ["y"]) (.alias none [] [publicProp "Mk" (alg ["k"] [] [] [(.call (.resolve "Cap") [(.call (.resolve "Inc") [.param "k"])])]), publicProp "H" (alg ["k"] [] [] [.param "k"])] (.param "y") none false)) with requiredOwnerDepths := some [("y", some 1)] }] [.num 0]), { (privateLocalProp "A" (.localCapturedAncestorParams ["y"]) (.alias none [] [] ((.dotCall (.call (.resolve "Sel") [.num 0]) "Algorithm" none)))) with requiredOwnerDepths := some [("y", some 0)] }, { (privateLocalProp "P" (.localCapturedAncestorParams ["y"]) (alg [] [] [] [(.binary .add (.call (.resolve "A") [.num 5]) (.num 0))])) with requiredOwnerDepths := some [("y", some 0)] }, privateProp "Inc" (alg ["x"] [] [] [(.binary .add (.param "x") (.num 1))]), privateProp "Use" (alg ["f"] [] [] [(.binary .add (.param "f") (.num 0))]), privateProp "Twice" (algWithParameters [{ name := "r", kind := .metaRef }] [] [] [(.binary .add (.dotCall (.param "r") "Invoke" (some [])) (.dotCall (.param "r") "Invoke" (some [])))]), { (privateLocalProp "Sel" (.localCapturedAncestorParams ["y"]) (alg ["k"] [] [] [(.call (.resolve "if") [(.comparison (.call (.resolve "Use") [(.dotCall (.call (.resolve "Mk") [.param "k"]) "Algorithm" (some [.num 5]))]) [{ op := .gt, operand := (.num 0) }]), (.call (.resolve "Cap") [(.call (.resolve "Inc") [.param "k"])]), (.call (.resolve "Cap") [(.call (.resolve "Inc") [.param "k"])])])])) with requiredOwnerDepths := some [("y", some 0)] }] [(.call (.resolve "A") [.num 5]), .resolve "P"])] [(.call (.resolve "F") [.num 1])]))
#guard obs hp_24g == "ok raw=S[6, 6] n=1"
#guard structural hp_24g == some "kl-struct-v1:2:n3:6e0s2:0,0,;"
#guard exposureAgrees hp_24g
#guard !exposureAgrees (eraseExposure hp_24g)
#guard cacheEntries hp_24g "P" == some 1
#guard cacheTotal hp_24g == some 1
#guard openConsumptions hp_24g == some []
#guard openReceiverConsumptions hp_24g == some []
#guard openInvocationReceiverConsumptions hp_24g == some ["A|Mk|Box.Sub|exported@|Box.Sub:Box.Sub[captured(y)]@0"]
#guard openReceiverHeadConsumptions hp_24g == some []
#guard openReceiverHeadRepeats hp_24g == some []
#guard openPlainCallConsumptions hp_24g == some []
#guard openPlainRouteConsumptions hp_24g == some []
#guard openInvokeCalleeConsumptions hp_24g == some []
#guard heldPlanEvents hp_24g == some []

-- HP-24h: R-1 invocation receiver: the call form (Mk(k).Algorithm)(5) reads the same retained receiver cell
def hp_24h : Expr :=
  (.algorithmExpr (alg [] [] [privateProp "Cap" (algWithParameters [{ name := "r", kind := .metaRef }] [] [] [.param "r"]), privateProp "F" (alg ["y"] [(.dotCall (.resolve "Box") "Sub" none)] [privateProp "Box" (alg [] [] [{ (publicLocalProp "Sub" (.localCapturedAncestorParams ["y"]) (.alias none [] [publicProp "Mk" (alg ["k"] [] [] [(.call (.resolve "Cap") [(.call (.resolve "Inc") [.param "k"])])]), publicProp "H" (alg ["k"] [] [] [.param "k"])] (.param "y") none false)) with requiredOwnerDepths := some [("y", some 1)] }] [.num 0]), { (privateLocalProp "A" (.localCapturedAncestorParams ["y"]) (.alias none [] [] ((.dotCall (.call (.resolve "Sel") [.num 0]) "Algorithm" none)))) with requiredOwnerDepths := some [("y", some 0)] }, { (privateLocalProp "P" (.localCapturedAncestorParams ["y"]) (alg [] [] [] [(.binary .add (.call (.resolve "A") [.num 5]) (.num 0))])) with requiredOwnerDepths := some [("y", some 0)] }, privateProp "Inc" (alg ["x"] [] [] [(.binary .add (.param "x") (.num 1))]), privateProp "Use" (alg ["f"] [] [] [(.binary .add (.param "f") (.num 0))]), privateProp "Twice" (algWithParameters [{ name := "r", kind := .metaRef }] [] [] [(.binary .add (.dotCall (.param "r") "Invoke" (some [])) (.dotCall (.param "r") "Invoke" (some [])))]), { (privateLocalProp "Sel" (.localCapturedAncestorParams ["y"]) (alg ["k"] [] [] [(.call (.resolve "if") [(.comparison (.call (.resolve "Use") [(.call (.dotCall (.call (.resolve "Mk") [.param "k"]) "Algorithm" none) [.num 5])]) [{ op := .gt, operand := (.num 0) }]), (.call (.resolve "Cap") [(.call (.resolve "Inc") [.param "k"])]), (.call (.resolve "Cap") [(.call (.resolve "Inc") [.param "k"])])])])) with requiredOwnerDepths := some [("y", some 0)] }] [(.call (.resolve "A") [.num 5]), .resolve "P"])] [(.call (.resolve "F") [.num 1])]))
#guard obs hp_24h == "ok raw=S[6, 6] n=1"
#guard structural hp_24h == some "kl-struct-v1:2:n3:6e0s2:0,0,;"
#guard exposureAgrees hp_24h
#guard !exposureAgrees (eraseExposure hp_24h)
#guard cacheEntries hp_24h "P" == some 1
#guard cacheTotal hp_24h == some 1
#guard openConsumptions hp_24h == some []
#guard openReceiverConsumptions hp_24h == some []
#guard openInvocationReceiverConsumptions hp_24h == some ["A|Mk|Box.Sub|exported@|Box.Sub:Box.Sub[captured(y)]@0"]
#guard openReceiverHeadConsumptions hp_24h == some []
#guard openReceiverHeadRepeats hp_24h == some []
#guard openPlainCallConsumptions hp_24h == some []
#guard openPlainRouteConsumptions hp_24h == some []
#guard openInvokeCalleeConsumptions hp_24h == some []
#guard heldPlanEvents hp_24h == some []

-- HP-24i: R-1 invocation receiver: A's CALLABLE is the plan's callee link, whose own channel establishes and demands the receiver cell
def hp_24i : Expr :=
  (.algorithmExpr (alg [] [] [privateProp "Cap" (algWithParameters [{ name := "r", kind := .metaRef }] [] [] [.param "r"]), privateProp "F" (alg ["y"] [(.dotCall (.resolve "Box") "Sub" none)] [privateProp "Box" (alg [] [] [{ (publicLocalProp "Sub" (.localCapturedAncestorParams ["y"]) (.alias none [] [publicProp "Mk" (alg ["k"] [] [] [(.call (.resolve "Cap") [(.call (.resolve "Inc") [.param "k"])])])] (.param "y") none false)) with requiredOwnerDepths := some [("y", some 1)] }] [.num 0]), { (privateLocalProp "A" (.localCapturedAncestorParams ["y"]) (.alias none [] [] ((.dotCall (.call (.resolve "M") [.num 0]) "Algorithm" none)))) with requiredOwnerDepths := some [("y", some 0)] }, { (privateLocalProp "P" (.localCapturedAncestorParams ["y"]) (alg [] [] [] [(.binary .add (.call (.resolve "A") [.num 5]) (.num 0))])) with requiredOwnerDepths := some [("y", some 0)] }, privateProp "Inc" (alg ["x"] [] [] [(.binary .add (.param "x") (.num 1))]), { (privateLocalProp "M" (.localCapturedAncestorParams ["y"]) (alg ["k"] [] [] [(.call (.resolve "Cap") [(.dotCall (.call (.resolve "Mk") [.param "k"]) "Algorithm" (some [.num 5]))])])) with requiredOwnerDepths := some [("y", some 0)] }] [(.call (.resolve "A") [.num 5]), .resolve "P"])] [(.call (.resolve "F") [.num 1])]))
#guard obs hp_24i == "ok raw=S[6, 6] n=1"
#guard structural hp_24i == some "kl-struct-v1:2:n3:6e0s2:0,0,;"
#guard exposureAgrees hp_24i
#guard !exposureAgrees (eraseExposure hp_24i)
#guard cacheEntries hp_24i "P" == some 1
#guard cacheTotal hp_24i == some 1
#guard openConsumptions hp_24i == some []
#guard openReceiverConsumptions hp_24i == some []
#guard openInvocationReceiverConsumptions hp_24i == some ["A|Mk|Box.Sub|exported@|Box.Sub:Box.Sub[captured(y)]@0"]
#guard openReceiverHeadConsumptions hp_24i == some []
#guard openReceiverHeadRepeats hp_24i == some []
#guard openPlainCallConsumptions hp_24i == some []
#guard openPlainRouteConsumptions hp_24i == some []
#guard openInvokeCalleeConsumptions hp_24i == some []
#guard heldPlanEvents hp_24i == some []

-- HP-24j: R-1 invocation receiver: the falsely exported sibling establishes the cell, refused at the receiver's step Sub
def hp_24j : Expr :=
  (.algorithmExpr (alg [] [] [privateProp "Cap" (algWithParameters [{ name := "r", kind := .metaRef }] [] [] [.param "r"]), privateProp "F" (alg ["y"] [(.dotCall (.resolve "Box") "Sub" none)] [privateProp "Box" (alg [] [] [{ (publicLocalProp "Sub" (.localCapturedAncestorParams ["y"]) (.alias none [] [publicProp "Mk" (alg ["k"] [] [] [(.call (.resolve "Cap") [(.call (.resolve "Inc") [.param "k"])])]), publicProp "H" (alg ["k"] [] [] [.param "k"])] (.param "y") none false)) with requiredOwnerDepths := some [("y", some 1)] }] [.num 0]), { (privateLocalProp "A" (.localCapturedAncestorParams ["y"]) (.alias none [] [] ((.dotCall (.call (.resolve "Sel") [.num 0]) "Algorithm" none)))) with requiredOwnerDepths := some [("y", some 0)] }, privateProp "P" (alg [] [] [] [(.binary .add (.call (.resolve "A") [.num 5]) (.num 0))]), privateProp "Inc" (alg ["x"] [] [] [(.binary .add (.param "x") (.num 1))]), privateProp "Use" (alg ["f"] [] [] [(.binary .add (.param "f") (.num 0))]), privateProp "Twice" (algWithParameters [{ name := "r", kind := .metaRef }] [] [] [(.binary .add (.dotCall (.param "r") "Invoke" (some [])) (.dotCall (.param "r") "Invoke" (some [])))]), { (privateLocalProp "Sel" (.localCapturedAncestorParams ["y"]) (alg ["k"] [] [] [(.call (.resolve "if") [(.comparison (.call (.resolve "Use") [(.dotCall (.call (.resolve "Mk") [.param "k"]) "Algorithm" (some [.num 5]))]) [{ op := .gt, operand := (.num 0) }]), (.call (.resolve "Cap") [(.call (.resolve "Inc") [.param "k"])]), (.call (.resolve "Cap") [(.call (.resolve "Inc") [.param "k"])])])])) with requiredOwnerDepths := some [("y", some 0)] }] [.resolve "P", (.call (.resolve "A") [.num 5])])] [(.call (.resolve "F") [.num 1])]))
#guard obs hp_24j == "err localOnlyProperty"
#guard errorObs hp_24j == .matched (some { kind := "localOnlyProperty", names := ["Sub", "captured"], counts := [] })
#guard cacheEntries hp_24j "P" == some 0
#guard cacheTotal hp_24j == some 0
#guard openConsumptions hp_24j == some []
#guard openReceiverConsumptions hp_24j == some []
#guard openInvocationReceiverConsumptions hp_24j == some ["A|Mk|Box.Sub|exported@|Box.Sub:Box.Sub[captured(y)]@0"]
#guard openReceiverHeadConsumptions hp_24j == some []
#guard openReceiverHeadRepeats hp_24j == some []
#guard openPlainCallConsumptions hp_24j == some []
#guard openPlainRouteConsumptions hp_24j == some []
#guard openInvokeCalleeConsumptions hp_24j == some []
#guard heldPlanEvents hp_24j == some []

-- HP-24k: R-1 invocation receivers: Both(f, g) = g + f demands Mk2's plan first, so its receiver (decided at Sel's level) starts before Mk's (Sel's level, then F's)
def hp_24k : Expr :=
  (.algorithmExpr (alg [] [] [privateProp "Cap" (algWithParameters [{ name := "r", kind := .metaRef }] [] [] [.param "r"]), privateProp "F" (alg ["y"] [(.dotCall (.resolve "Box") "Sub" none)] [privateProp "Box" (alg [] [] [{ (publicLocalProp "Sub" (.localCapturedAncestorParams ["y"]) (.alias none [] [publicProp "Mk" (alg ["k"] [] [] [(.call (.resolve "Cap") [(.call (.resolve "Inc") [.param "k"])])])] (.param "y") none false)) with requiredOwnerDepths := some [("y", some 1)] }] [.num 0]), { (privateLocalProp "A" (.localCapturedAncestorParams ["y"]) (.alias none [] [] ((.dotCall (.call (.resolve "Sel") [.num 0]) "Algorithm" none)))) with requiredOwnerDepths := some [("y", some 0)] }, { (privateLocalProp "P" (.localCapturedAncestorParams ["y"]) (alg [] [] [] [(.binary .add (.call (.resolve "A") [.num 5]) (.num 0))])) with requiredOwnerDepths := some [("y", some 0)] }, privateProp "Inc" (alg ["x"] [] [] [(.binary .add (.param "x") (.num 1))]), privateProp "Dec" (alg ["x"] [] [] [(.binary .sub (.param "x") (.num 1))]), privateProp "Both" (alg ["f", "g"] [] [] [(.binary .add (.param "g") (.param "f"))]), { (privateLocalProp "Sel" (.localCapturedAncestorParams ["y"]) (alg ["k"] [(.dotCall (.resolve "Lib") "Inner" none)] [privateProp "Lib" (alg [] [] [{ (publicLocalProp "Inner" (.localCapturedAncestorParams ["k"]) (.alias none [] [publicProp "Mk2" (alg ["j"] [] [] [(.call (.resolve "Cap") [(.call (.resolve "Dec") [.param "j"])])])] (.param "k") none false)) with requiredOwnerDepths := some [("k", some 1)] }] [.num 0])] [(.call (.resolve "if") [(.comparison (.call (.resolve "Both") [(.dotCall (.call (.resolve "Mk") [.param "k"]) "Algorithm" (some [.num 5])), (.dotCall (.call (.resolve "Mk2") [.param "k"]) "Algorithm" (some [.num 5]))]) [{ op := .gt, operand := (.num 0) }]), (.call (.resolve "Cap") [(.call (.resolve "Inc") [.num 0])]), (.call (.resolve "Cap") [(.call (.resolve "Dec") [.num 0])])])])) with requiredOwnerDepths := some [("y", some 0)] }] [(.call (.resolve "A") [.num 5]), .resolve "P"])] [(.call (.resolve "F") [.num 1])]))
#guard obs hp_24k == "ok raw=S[6, 6] n=1"
#guard structural hp_24k == some "kl-struct-v1:2:n3:6e0s2:0,0,;"
#guard exposureAgrees hp_24k
#guard !exposureAgrees (eraseExposure hp_24k)
#guard cacheEntries hp_24k "P" == some 1
#guard cacheTotal hp_24k == some 1
#guard openConsumptions hp_24k == some []
#guard openReceiverConsumptions hp_24k == some []
#guard openInvocationReceiverConsumptions hp_24k == some ["A|Mk2|Lib.Inner|exported@|Lib.Inner:Lib.Inner[captured(k)]@1", "A|Mk|Box.Sub|exported@|Lib.Inner:Lib.Inner[captured(k)]@1;Box.Sub:Box.Sub[captured(y)]@0"]
#guard openReceiverHeadConsumptions hp_24k == some []
#guard openReceiverHeadRepeats hp_24k == some []
#guard openPlainCallConsumptions hp_24k == some []
#guard openPlainRouteConsumptions hp_24k == some []
#guard openInvokeCalleeConsumptions hp_24k == some []
#guard heldPlanEvents hp_24k == some []

-- HP-24l: R-1 invocation receivers: two plans over Mk(k) in each of two activations; Both demands g first; four receivers with pairwise equal evidence
def hp_24l : Expr :=
  (.algorithmExpr (alg [] [] [privateProp "Cap" (algWithParameters [{ name := "r", kind := .metaRef }] [] [] [.param "r"]), privateProp "F" (alg ["y"] [(.dotCall (.resolve "Box") "Sub" none)] [privateProp "Box" (alg [] [] [{ (publicLocalProp "Sub" (.localCapturedAncestorParams ["y"]) (.alias none [] [publicProp "Mk" (alg ["k"] [] [] [(.call (.resolve "Cap") [(.call (.resolve "Inc") [.param "k"])])])] (.param "y") none false)) with requiredOwnerDepths := some [("y", some 1)] }] [.num 0]), { (privateLocalProp "A" (.localCapturedAncestorParams ["y"]) (.alias none [] [] ((.dotCall (.call (.resolve "Sel") [.num 0]) "Algorithm" none)))) with requiredOwnerDepths := some [("y", some 0)] }, { (privateLocalProp "P" (.localCapturedAncestorParams ["y"]) (alg [] [] [] [(.binary .add (.call (.resolve "A") [.num 5]) (.num 0))])) with requiredOwnerDepths := some [("y", some 0)] }, privateProp "Inc" (alg ["x"] [] [] [(.binary .add (.param "x") (.num 1))]), privateProp "Both" (alg ["f", "g"] [] [] [(.binary .add (.param "g") (.param "f"))]), { (privateLocalProp "Sel" (.localCapturedAncestorParams ["y"]) (alg ["k"] [] [] [(.call (.resolve "if") [(.comparison (.call (.resolve "Both") [(.dotCall (.call (.resolve "Mk") [.param "k"]) "Algorithm" (some [.num 5])), (.dotCall (.call (.resolve "Mk") [.param "k"]) "Algorithm" (some [.num 6]))]) [{ op := .gt, operand := (.num 0) }]), (.call (.resolve "Cap") [(.call (.resolve "Inc") [.param "k"])]), (.call (.resolve "Cap") [(.call (.resolve "Inc") [.param "k"])])])])) with requiredOwnerDepths := some [("y", some 0)] }] [(.call (.resolve "A") [.num 5]), .resolve "P"])] [(.call (.resolve "F") [.num 1]), (.call (.resolve "F") [.num 2])]))
#guard obs hp_24l == "ok raw=S[S[6, 6], S[6, 6]] n=2"
#guard structural hp_24l == some "kl-struct-v1:3:n3:6e0s2:0,0,;s2:1,1,;"
#guard exposureAgrees hp_24l
#guard !exposureAgrees (eraseExposure hp_24l)
#guard cacheEntries hp_24l "P" == some 2
#guard cacheTotal hp_24l == some 2
#guard openConsumptions hp_24l == some []
#guard openReceiverConsumptions hp_24l == some []
#guard openInvocationReceiverConsumptions hp_24l == some ["A|Mk|Box.Sub|exported@|Box.Sub:Box.Sub[captured(y)]@0", "A|Mk|Box.Sub|exported@|Box.Sub:Box.Sub[captured(y)]@0", "A|Mk|Box.Sub|exported@|Box.Sub:Box.Sub[captured(y)]@1", "A|Mk|Box.Sub|exported@|Box.Sub:Box.Sub[captured(y)]@1"]
#guard openReceiverHeadConsumptions hp_24l == some []
#guard openReceiverHeadRepeats hp_24l == some []
#guard openPlainCallConsumptions hp_24l == some []
#guard openPlainRouteConsumptions hp_24l == some []
#guard openInvokeCalleeConsumptions hp_24l == some []
#guard heldPlanEvents hp_24l == some []

-- HP-24m: R-1 invocation receiver: Twice invokes one captured plan twice; its one retained receiver cell is read once (one tick)
def hp_24m : Expr :=
  (.algorithmExpr (alg [] [] [privateProp "Cap" (algWithParameters [{ name := "r", kind := .metaRef }] [] [] [.param "r"]), privateProp "F" (alg ["y"] [(.dotCall (.resolve "Box") "Sub" none)] [privateProp "Box" (alg [] [] [{ (publicLocalProp "Sub" (.localCapturedAncestorParams ["y"]) (.alias none [] [publicProp "Mk" (alg ["k"] [] [] [(.call (.resolve "if") [(.comparison (.call (.resolve "tick") []) [{ op := .ge, operand := (.num 0) }]), (.call (.resolve "Cap") [(.call (.resolve "Inc") [.param "k"])]), (.call (.resolve "Cap") [(.call (.resolve "Inc") [.param "k"])])])]), publicProp "H" (alg ["k"] [] [] [.param "k"])] (.param "y") none false)) with requiredOwnerDepths := some [("y", some 1)] }] [.num 0]), { (privateLocalProp "A" (.localCapturedAncestorParams ["y"]) (.alias none [] [] ((.dotCall (.call (.resolve "Sel") [.num 0]) "Algorithm" none)))) with requiredOwnerDepths := some [("y", some 0)] }, { (privateLocalProp "P" (.localCapturedAncestorParams ["y"]) (alg [] [] [] [(.binary .add (.call (.resolve "A") [.num 5]) (.num 0))])) with requiredOwnerDepths := some [("y", some 0)] }, privateProp "Inc" (alg ["x"] [] [] [(.binary .add (.param "x") (.num 1))]), privateProp "Use" (alg ["f"] [] [] [(.binary .add (.param "f") (.num 0))]), privateProp "Twice" (algWithParameters [{ name := "r", kind := .metaRef }] [] [] [(.binary .add (.dotCall (.param "r") "Invoke" (some [])) (.dotCall (.param "r") "Invoke" (some [])))]), { (privateLocalProp "Sel" (.localCapturedAncestorParams ["y"]) (alg ["k"] [] [] [(.call (.resolve "if") [(.comparison (.call (.resolve "Twice") [(.dotCall (.call (.resolve "Mk") [.param "k"]) "Algorithm" (some [.num 5]))]) [{ op := .gt, operand := (.num 0) }]), (.call (.resolve "Cap") [(.call (.resolve "Inc") [.param "k"])]), (.call (.resolve "Cap") [(.call (.resolve "Inc") [.param "k"])])])])) with requiredOwnerDepths := some [("y", some 0)] }] [(.call (.resolve "A") [.num 5]), .resolve "P"])] [(.call (.resolve "F") [.num 1])]))
#guard obs hp_24m == "ok raw=S[6, 6] n=1"
#guard structural hp_24m == some "kl-struct-v1:2:n3:6e0s2:0,0,;"
#guard ((runCountedM hp_24m).runState EvalState.empty).2.tickCounter == 1
#guard exposureAgrees hp_24m
#guard !exposureAgrees (eraseExposure hp_24m)
#guard cacheEntries hp_24m "P" == some 1
#guard cacheTotal hp_24m == some 1
#guard openConsumptions hp_24m == some []
#guard openReceiverConsumptions hp_24m == some []
#guard openInvocationReceiverConsumptions hp_24m == some ["A|Mk|Box.Sub|exported@|Box.Sub:Box.Sub[captured(y)]@0"]
#guard openReceiverHeadConsumptions hp_24m == some []
#guard openReceiverHeadRepeats hp_24m == some []
#guard openPlainCallConsumptions hp_24m == some []
#guard openPlainRouteConsumptions hp_24m == some []
#guard openInvokeCalleeConsumptions hp_24m == some []
#guard heldPlanEvents hp_24m == some []

-- HP-24n: R-1 invocation receiver: the row's H(1) resolves the level first (memoized in C#), the receiver reuses it
def hp_24n : Expr :=
  (.algorithmExpr (alg [] [] [privateProp "Cap" (algWithParameters [{ name := "r", kind := .metaRef }] [] [] [.param "r"]), privateProp "F" (alg ["y"] [(.dotCall (.resolve "Box") "Sub" none)] [privateProp "Box" (alg [] [] [{ (publicLocalProp "Sub" (.localCapturedAncestorParams ["y"]) (.alias none [] [publicProp "Mk" (alg ["k"] [] [] [(.call (.resolve "Cap") [(.call (.resolve "Inc") [.param "k"])])]), publicProp "H" (alg ["k"] [] [] [.param "k"])] (.param "y") none false)) with requiredOwnerDepths := some [("y", some 1)] }] [.num 0]), { (privateLocalProp "A" (.localCapturedAncestorParams ["y"]) (.alias none [] [] ((.dotCall (.call (.resolve "Sel") [.num 0]) "Algorithm" none)))) with requiredOwnerDepths := some [("y", some 0)] }, { (privateLocalProp "P" (.localCapturedAncestorParams ["y"]) (alg [] [] [] [(.binary .add (.call (.resolve "A") [.num 5]) (.num 0))])) with requiredOwnerDepths := some [("y", some 0)] }, privateProp "Inc" (alg ["x"] [] [] [(.binary .add (.param "x") (.num 1))]), privateProp "Use" (alg ["f"] [] [] [(.binary .add (.param "f") (.num 0))]), privateProp "Twice" (algWithParameters [{ name := "r", kind := .metaRef }] [] [] [(.binary .add (.dotCall (.param "r") "Invoke" (some [])) (.dotCall (.param "r") "Invoke" (some [])))]), { (privateLocalProp "Sel" (.localCapturedAncestorParams ["y"]) (alg ["k"] [] [] [(.call (.resolve "if") [(.comparison (.call (.resolve "Use") [(.dotCall (.call (.resolve "Mk") [.param "k"]) "Algorithm" (some [.num 5]))]) [{ op := .gt, operand := (.num 0) }]), (.call (.resolve "Cap") [(.call (.resolve "Inc") [.param "k"])]), (.call (.resolve "Cap") [(.call (.resolve "Inc") [.param "k"])])])])) with requiredOwnerDepths := some [("y", some 0)] }] [(.call (.resolve "H") [.num 1]), (.call (.resolve "A") [.num 5]), .resolve "P"])] [(.call (.resolve "F") [.num 1])]))
#guard obs hp_24n == "ok raw=S[1, 6, 6] n=1"
#guard structural hp_24n == some "kl-struct-v1:3:n3:1e0n3:6e0s3:0,1,1,;"
#guard exposureAgrees hp_24n
#guard !exposureAgrees (eraseExposure hp_24n)
#guard cacheEntries hp_24n "P" == some 1
#guard cacheTotal hp_24n == some 1
#guard openConsumptions hp_24n == some []
#guard openReceiverConsumptions hp_24n == some []
#guard openInvocationReceiverConsumptions hp_24n == some ["A|Mk|Box.Sub|exported@|Box.Sub:Box.Sub[captured(y)]@0"]
#guard openReceiverHeadConsumptions hp_24n == some []
#guard openReceiverHeadRepeats hp_24n == some []
#guard openPlainCallConsumptions hp_24n == some []
#guard openPlainRouteConsumptions hp_24n == some []
#guard openInvokeCalleeConsumptions hp_24n == some []
#guard heldPlanEvents hp_24n == some []

-- HP-24o: R-1 receiver head: the receiver Box.Mk(0)'s route resolves Box through open Lib.Sub, cold, with the step Sub
def hp_24o : Expr :=
  (.algorithmExpr (alg [] [] [privateProp "Cap" (algWithParameters [{ name := "r", kind := .metaRef }] [] [] [.param "r"]), privateProp "F" (alg ["y"] [(.dotCall (.resolve "Lib") "Sub" none)] [privateProp "Lib" (alg [] [] [{ (publicLocalProp "Sub" (.localCapturedAncestorParams ["y"]) (.alias none [] [publicProp "Box" (alg [] [] [publicProp "Mk" (alg ["k"] [] [] [(.call (.resolve "Cap") [(.call (.resolve "Inc") [.param "k"])])])] [])] (.param "y") none false)) with requiredOwnerDepths := some [("y", some 1)] }] [.num 0]), { (privateLocalProp "A" (.localCapturedAncestorParams ["y"]) (.alias none [] [] ((.dotCall (.dotCall (.resolve "Box") "Mk" (some [.num 0])) "Algorithm" none)))) with requiredOwnerDepths := some [("y", some 0)] }, { (privateLocalProp "P" (.localCapturedAncestorParams ["y"]) (alg [] [] [] [(.binary .add (.call (.resolve "A") [.num 5]) (.num 0))])) with requiredOwnerDepths := some [("y", some 0)] }, privateProp "Inc" (alg ["x"] [] [] [(.binary .add (.param "x") (.num 1))])] [(.call (.resolve "A") [.num 5]), .resolve "P"])] [(.call (.resolve "F") [.num 1])]))
#guard obs hp_24o == "ok raw=S[6, 6] n=1"
#guard structural hp_24o == some "kl-struct-v1:2:n3:6e0s2:0,0,;"
#guard exposureAgrees hp_24o
#guard !exposureAgrees (eraseExposure hp_24o)
#guard cacheEntries hp_24o "P" == some 1
#guard cacheTotal hp_24o == some 1
#guard openConsumptions hp_24o == some []
#guard openReceiverConsumptions hp_24o == some []
#guard openInvocationReceiverConsumptions hp_24o == some []
#guard openReceiverHeadConsumptions hp_24o == some ["A|Box|Lib.Sub|exported@|Lib.Sub:Lib.Sub[captured(y)]@0"]
#guard openReceiverHeadRepeats hp_24o == some ["A|Box|Lib.Sub|exported@|Lib.Sub:Lib.Sub[captured(y)]@0"]
#guard openPlainCallConsumptions hp_24o == some []
#guard openPlainRouteConsumptions hp_24o == some []
#guard openInvokeCalleeConsumptions hp_24o == some []
#guard heldPlanEvents hp_24o == some []

-- HP-24p: R-1 receiver head: the falsely exported sibling establishes the cell, refused at the head's step Sub
def hp_24p : Expr :=
  (.algorithmExpr (alg [] [] [privateProp "Cap" (algWithParameters [{ name := "r", kind := .metaRef }] [] [] [.param "r"]), privateProp "F" (alg ["y"] [(.dotCall (.resolve "Lib") "Sub" none)] [privateProp "Lib" (alg [] [] [{ (publicLocalProp "Sub" (.localCapturedAncestorParams ["y"]) (.alias none [] [publicProp "Box" (alg [] [] [publicProp "Mk" (alg ["k"] [] [] [(.call (.resolve "Cap") [(.call (.resolve "Inc") [.param "k"])])])] [])] (.param "y") none false)) with requiredOwnerDepths := some [("y", some 1)] }] [.num 0]), { (privateLocalProp "A" (.localCapturedAncestorParams ["y"]) (.alias none [] [] ((.dotCall (.dotCall (.resolve "Box") "Mk" (some [.num 0])) "Algorithm" none)))) with requiredOwnerDepths := some [("y", some 0)] }, privateProp "P" (alg [] [] [] [(.binary .add (.call (.resolve "A") [.num 5]) (.num 0))]), privateProp "Inc" (alg ["x"] [] [] [(.binary .add (.param "x") (.num 1))])] [.resolve "P", (.call (.resolve "A") [.num 5])])] [(.call (.resolve "F") [.num 1])]))
#guard obs hp_24p == "err localOnlyProperty"
#guard errorObs hp_24p == .matched (some { kind := "localOnlyProperty", names := ["Sub", "captured"], counts := [] })
#guard cacheEntries hp_24p "P" == some 0
#guard cacheTotal hp_24p == some 0
#guard openConsumptions hp_24p == some []
#guard openReceiverConsumptions hp_24p == some []
#guard openInvocationReceiverConsumptions hp_24p == some []
#guard openReceiverHeadConsumptions hp_24p == some ["A|Box|Lib.Sub|exported@|Lib.Sub:Lib.Sub[captured(y)]@0"]
#guard openReceiverHeadRepeats hp_24p == some []
#guard openPlainCallConsumptions hp_24p == some []
#guard openPlainRouteConsumptions hp_24p == some []
#guard openInvokeCalleeConsumptions hp_24p == some []
#guard heldPlanEvents hp_24p == some []

-- HP-24q: R-1 receiver heads: Both(f, g) invokes g first, so Kit.Mk2(k)'s route (decided at Sel's level) resolves its head before Box.Mk(k)'s (Sel's level, then F's)
def hp_24q : Expr :=
  (.algorithmExpr (alg [] [] [privateProp "Cap" (algWithParameters [{ name := "r", kind := .metaRef }] [] [] [.param "r"]), privateProp "F" (alg ["y"] [(.dotCall (.resolve "Lib") "Sub" none)] [privateProp "Lib" (alg [] [] [{ (publicLocalProp "Sub" (.localCapturedAncestorParams ["y"]) (.alias none [] [publicProp "Box" (alg [] [] [publicProp "Mk" (alg ["k"] [] [] [(.call (.resolve "Cap") [(.call (.resolve "Inc") [.param "k"])])])] [])] (.param "y") none false)) with requiredOwnerDepths := some [("y", some 1)] }] [.num 0]), { (privateLocalProp "A" (.localCapturedAncestorParams ["y"]) (.alias none [] [] ((.dotCall (.call (.resolve "Sel") [.num 0]) "Algorithm" none)))) with requiredOwnerDepths := some [("y", some 0)] }, { (privateLocalProp "P" (.localCapturedAncestorParams ["y"]) (alg [] [] [] [(.binary .add (.call (.resolve "A") [.num 5]) (.num 0))])) with requiredOwnerDepths := some [("y", some 0)] }, privateProp "Inc" (alg ["x"] [] [] [(.binary .add (.param "x") (.num 1))]), privateProp "Dec" (alg ["x"] [] [] [(.binary .sub (.param "x") (.num 1))]), privateProp "Both" (alg ["f", "g"] [] [] [(.call (.resolve "if") [(.comparison (.binary .add (.call (.param "g") [.num 0]) (.call (.param "f") [.num 0])) [{ op := .gt, operand := (.num 0) }]), (.call (.resolve "Cap") [(.call (.resolve "Inc") [.num 0])]), (.call (.resolve "Cap") [(.call (.resolve "Dec") [.num 0])])])]), { (privateLocalProp "Sel" (.localCapturedAncestorParams ["y"]) (alg ["k"] [(.dotCall (.resolve "Pkg") "Inner" none)] [privateProp "Pkg" (alg [] [] [{ (publicLocalProp "Inner" (.localCapturedAncestorParams ["k"]) (.alias none [] [publicProp "Kit" (alg [] [] [publicProp "Mk2" (alg ["j"] [] [] [(.call (.resolve "Cap") [(.call (.resolve "Dec") [.param "j"])])])] [])] (.param "k") none false)) with requiredOwnerDepths := some [("k", some 1)] }] [.num 0])] [(.call (.resolve "Both") [(.dotCall (.dotCall (.resolve "Box") "Mk" (some [.param "k"])) "Algorithm" none), (.dotCall (.dotCall (.resolve "Kit") "Mk2" (some [.param "k"])) "Algorithm" none)])])) with requiredOwnerDepths := some [("y", some 0)] }] [(.call (.resolve "A") [.num 5]), .resolve "P"])] [(.call (.resolve "F") [.num 1])]))
#guard obs hp_24q == "ok raw=S[4, 4] n=1"
#guard structural hp_24q == some "kl-struct-v1:2:n3:4e0s2:0,0,;"
#guard exposureAgrees hp_24q
#guard !exposureAgrees (eraseExposure hp_24q)
#guard cacheEntries hp_24q "P" == some 1
#guard cacheTotal hp_24q == some 1
#guard openConsumptions hp_24q == some []
#guard openReceiverConsumptions hp_24q == some []
#guard openInvocationReceiverConsumptions hp_24q == some []
#guard openReceiverHeadConsumptions hp_24q == some ["A|Kit|Pkg.Inner|exported@|Pkg.Inner:Pkg.Inner[captured(k)]@1", "A|Box|Lib.Sub|exported@|Pkg.Inner:Pkg.Inner[captured(k)]@1;Lib.Sub:Lib.Sub[captured(y)]@0"]
#guard openReceiverHeadRepeats hp_24q == some ["A|Kit|Pkg.Inner|exported@|Pkg.Inner:Pkg.Inner[captured(k)]@1", "A|Box|Lib.Sub|exported@|Pkg.Inner:Pkg.Inner[captured(k)]@1;Lib.Sub:Lib.Sub[captured(y)]@0"]
#guard openPlainCallConsumptions hp_24q == some []
#guard openPlainRouteConsumptions hp_24q == some []
#guard openInvokeCalleeConsumptions hp_24q == some []
#guard heldPlanEvents hp_24q == some []

-- HP-24r: R-1 receiver heads: two links over Box.Mk(k), each with its own receiver plan; two head lookups with equal evidence
def hp_24r : Expr :=
  (.algorithmExpr (alg [] [] [privateProp "Cap" (algWithParameters [{ name := "r", kind := .metaRef }] [] [] [.param "r"]), privateProp "F" (alg ["y"] [(.dotCall (.resolve "Lib") "Sub" none)] [privateProp "Lib" (alg [] [] [{ (publicLocalProp "Sub" (.localCapturedAncestorParams ["y"]) (.alias none [] [publicProp "Box" (alg [] [] [publicProp "Mk" (alg ["k"] [] [] [(.call (.resolve "Cap") [(.call (.resolve "Inc") [.param "k"])])])] [])] (.param "y") none false)) with requiredOwnerDepths := some [("y", some 1)] }] [.num 0]), { (privateLocalProp "A" (.localCapturedAncestorParams ["y"]) (.alias none [] [] ((.dotCall (.call (.resolve "Sel") [.num 0]) "Algorithm" none)))) with requiredOwnerDepths := some [("y", some 0)] }, { (privateLocalProp "P" (.localCapturedAncestorParams ["y"]) (alg [] [] [] [(.binary .add (.call (.resolve "A") [.num 5]) (.num 0))])) with requiredOwnerDepths := some [("y", some 0)] }, privateProp "Inc" (alg ["x"] [] [] [(.binary .add (.param "x") (.num 1))]), privateProp "Dec" (alg ["x"] [] [] [(.binary .sub (.param "x") (.num 1))]), privateProp "Both" (alg ["f", "g"] [] [] [(.call (.resolve "if") [(.comparison (.binary .add (.call (.param "g") [.num 0]) (.call (.param "f") [.num 0])) [{ op := .gt, operand := (.num 0) }]), (.call (.resolve "Cap") [(.call (.resolve "Inc") [.num 0])]), (.call (.resolve "Cap") [(.call (.resolve "Dec") [.num 0])])])]), { (privateLocalProp "Sel" (.localCapturedAncestorParams ["y"]) (alg ["k"] [(.dotCall (.resolve "Pkg") "Inner" none)] [privateProp "Pkg" (alg [] [] [{ (publicLocalProp "Inner" (.localCapturedAncestorParams ["k"]) (.alias none [] [publicProp "Kit" (alg [] [] [publicProp "Mk2" (alg ["j"] [] [] [(.call (.resolve "Cap") [(.call (.resolve "Dec") [.param "j"])])])] [])] (.param "k") none false)) with requiredOwnerDepths := some [("k", some 1)] }] [.num 0])] [(.call (.resolve "Both") [(.dotCall (.dotCall (.resolve "Box") "Mk" (some [.param "k"])) "Algorithm" none), (.dotCall (.dotCall (.resolve "Box") "Mk" (some [.param "k"])) "Algorithm" none)])])) with requiredOwnerDepths := some [("y", some 0)] }] [(.call (.resolve "A") [.num 5]), .resolve "P"])] [(.call (.resolve "F") [.num 1])]))
#guard obs hp_24r == "ok raw=S[6, 6] n=1"
#guard structural hp_24r == some "kl-struct-v1:2:n3:6e0s2:0,0,;"
#guard exposureAgrees hp_24r
#guard !exposureAgrees (eraseExposure hp_24r)
#guard cacheEntries hp_24r "P" == some 1
#guard cacheTotal hp_24r == some 1
#guard openConsumptions hp_24r == some []
#guard openReceiverConsumptions hp_24r == some []
#guard openInvocationReceiverConsumptions hp_24r == some []
#guard openReceiverHeadConsumptions hp_24r == some ["A|Box|Lib.Sub|exported@|Pkg.Inner:Pkg.Inner[captured(k)]@1;Lib.Sub:Lib.Sub[captured(y)]@0", "A|Box|Lib.Sub|exported@|Pkg.Inner:Pkg.Inner[captured(k)]@1;Lib.Sub:Lib.Sub[captured(y)]@0"]
#guard openReceiverHeadRepeats hp_24r == some ["A|Box|Lib.Sub|exported@|Pkg.Inner:Pkg.Inner[captured(k)]@1;Lib.Sub:Lib.Sub[captured(y)]@0", "A|Box|Lib.Sub|exported@|Pkg.Inner:Pkg.Inner[captured(k)]@1;Lib.Sub:Lib.Sub[captured(y)]@0"]
#guard openPlainCallConsumptions hp_24r == some []
#guard openPlainRouteConsumptions hp_24r == some []
#guard openInvokeCalleeConsumptions hp_24r == some []
#guard heldPlanEvents hp_24r == some []

-- HP-25a: R-1 held member call: A(1) reads the held plan's .Arguments early (route decided, Box consumed); Q's demand of P's position runs the plan's VALUE, which selects Box again and is refused at Sub
def hp_25a : Expr :=
  (.algorithmExpr (alg [] [] [privateProp "Cap" (algWithParameters [{ name := "r", kind := .metaRef }] [] [] [.param "r"]), privateProp "F" (alg ["y"] [(.dotCall (.resolve "Lib") "Sub" none)] [privateProp "Lib" (alg [] [] [{ (publicLocalProp "Sub" (.localCapturedAncestorParams ["y"]) (.alias none [] [publicProp "Box" (alg [] [] [publicProp "Mk" (alg ["k"] [] [] [(.binary .add (.param "k") (.num 1))])] [])] (.param "y") none false)) with requiredOwnerDepths := some [("y", some 1)] }] [.num 0]), { (privateLocalProp "A" (.localCapturedAncestorParams ["y"]) (.alias none [] [] ((.dotCall (.call (.resolve "Hold") [(.dotCall (.resolve "Box") "Mk" (some [.num 0]))]) "Algorithm" none)))) with requiredOwnerDepths := some [("y", some 0)] }, privateProp "P" (alg [] [] [] [(.call (.resolve "A") [.num 0])]), privateProp "Q" (alg [] [] [] [(.binary .add (.index (.resolve "P") [.num 0]) (.num 0))]), privateProp "Hold" (alg ["v"] [] [{ (privateLocalProp "G" (.localCapturedAncestorParams ["v"]) (alg ["x"] [] [] [(.call (.resolve "if") [(.comparison (.param "x") [{ op := .eq, operand := (.num 0) }]), (.dotCall (.listLiteral [.num 1]) "map" (some [(.algorithmExpr (alg ["n"] [] [] [(.binary .add (.param "n") (.param "v"))]))])), (.call (.resolve "if") [(.comparison (.param "x") [{ op := .eq, operand := (.num 1) }]), (.dotCall (.dotCall (.call (.resolve "Cap") [.param "v"]) "Arguments" none) "count" none), .num 7])])])) with requiredOwnerDepths := some [("v", some 0)] }] [(.call (.resolve "Cap") [(.call (.resolve "G") [.num 0])])])] [.resolve "P", (.call (.resolve "A") [.num 1]), .resolve "Q"])] [(.call (.resolve "F") [.num 1])]))
#guard obs hp_25a == "err localOnlyProperty"
#guard errorObs hp_25a == .matched (some { kind := "localOnlyProperty", names := ["Sub", "captured"], counts := [] })
#guard cacheEntries hp_25a "P" == some 1
#guard cacheEntries hp_25a "Q" == some 0
#guard cacheTotal hp_25a == some 1
#guard openConsumptions hp_25a == some []
#guard openReceiverConsumptions hp_25a == some []
#guard openInvocationReceiverConsumptions hp_25a == some []
#guard openReceiverHeadConsumptions hp_25a == some []
#guard openReceiverHeadRepeats hp_25a == some []
#guard openPlainCallConsumptions hp_25a == some []
#guard openPlainRouteConsumptions hp_25a == some ["A|Box|Lib.Sub|exported@|Lib.Sub:Lib.Sub[captured(y)]@0"]
#guard openInvokeCalleeConsumptions hp_25a == some []
#guard heldPlanEvents hp_25a == some ["Box.Mk#1 route attached ok [P=1]", "Box.Mk#1 exec served refused Sub [P=1]"]
#guard heldPlanConsumptions hp_25a == some ["Box.Mk#1 route|A|Box|Lib.Sub|exported@|Lib.Sub:Lib.Sub[captured(y)]@0", "Box.Mk#1 exec|A|Box|Lib.Sub|exported@|Lib.Sub:Lib.Sub[captured(y)]@0"]
-- R-1 early route, LEAN ONLY (openPlanRouteStates): each held plan's recorded route and VALUE state.
#guard openPlanRouteStates hp_25a == some ["Box.Mk route=call value=err localOnlyProperty"]

-- HP-25b: R-1 held member call: the same early .Arguments; Q's demand runs Invoke() of the held plan, refused at Sub
def hp_25b : Expr :=
  (.algorithmExpr (alg [] [] [privateProp "Cap" (algWithParameters [{ name := "r", kind := .metaRef }] [] [] [.param "r"]), privateProp "F" (alg ["y"] [(.dotCall (.resolve "Lib") "Sub" none)] [privateProp "Lib" (alg [] [] [{ (publicLocalProp "Sub" (.localCapturedAncestorParams ["y"]) (.alias none [] [publicProp "Box" (alg [] [] [publicProp "Mk" (alg ["k"] [] [] [(.binary .add (.param "k") (.num 1))])] [])] (.param "y") none false)) with requiredOwnerDepths := some [("y", some 1)] }] [.num 0]), { (privateLocalProp "A" (.localCapturedAncestorParams ["y"]) (.alias none [] [] ((.dotCall (.call (.resolve "Hold") [(.dotCall (.resolve "Box") "Mk" (some [.num 0]))]) "Algorithm" none)))) with requiredOwnerDepths := some [("y", some 0)] }, privateProp "P" (alg [] [] [] [(.call (.resolve "A") [.num 0])]), privateProp "Q" (alg [] [] [] [(.binary .add (.index (.resolve "P") [.num 0]) (.num 0))]), privateProp "Hold" (alg ["v"] [] [{ (privateLocalProp "G" (.localCapturedAncestorParams ["v"]) (alg ["x"] [] [] [(.call (.resolve "if") [(.comparison (.param "x") [{ op := .eq, operand := (.num 0) }]), (.dotCall (.listLiteral [.num 1]) "map" (some [(.algorithmExpr (alg ["n"] [] [] [(.binary .add (.param "n") (.dotCall (.call (.resolve "Cap") [.param "v"]) "Invoke" (some [])))]))])), (.call (.resolve "if") [(.comparison (.param "x") [{ op := .eq, operand := (.num 1) }]), (.dotCall (.dotCall (.call (.resolve "Cap") [.param "v"]) "Arguments" none) "count" none), .num 7])])])) with requiredOwnerDepths := some [("v", some 0)] }] [(.call (.resolve "Cap") [(.call (.resolve "G") [.num 0])])])] [.resolve "P", (.call (.resolve "A") [.num 1]), .resolve "Q"])] [(.call (.resolve "F") [.num 1])]))
#guard obs hp_25b == "err localOnlyProperty"
#guard errorObs hp_25b == .matched (some { kind := "localOnlyProperty", names := ["Sub", "captured"], counts := [] })
#guard cacheEntries hp_25b "P" == some 1
#guard cacheEntries hp_25b "Q" == some 0
#guard cacheTotal hp_25b == some 1
#guard openConsumptions hp_25b == some []
#guard openReceiverConsumptions hp_25b == some []
#guard openInvocationReceiverConsumptions hp_25b == some []
#guard openReceiverHeadConsumptions hp_25b == some []
#guard openReceiverHeadRepeats hp_25b == some []
#guard openPlainCallConsumptions hp_25b == some []
#guard openPlainRouteConsumptions hp_25b == some ["A|Box|Lib.Sub|exported@|Lib.Sub:Lib.Sub[captured(y)]@0"]
#guard openInvokeCalleeConsumptions hp_25b == some []
#guard heldPlanEvents hp_25b == some ["Box.Mk#1 route attached ok [P=1]", "Box.Mk#1 exec served refused Sub [P=1]"]
#guard heldPlanConsumptions hp_25b == some ["Box.Mk#1 route|A|Box|Lib.Sub|exported@|Lib.Sub:Lib.Sub[captured(y)]@0", "Box.Mk#1 exec|A|Box|Lib.Sub|exported@|Lib.Sub:Lib.Sub[captured(y)]@0"]
-- R-1 early route, LEAN ONLY (openPlanRouteStates): each held plan's recorded route and VALUE state.
#guard openPlanRouteStates hp_25b == some ["Box.Mk route=call value=suspended"]

-- HP-25c: R-1 held member call: A(1) invokes the held plan's .Algorithm early (route, then its callee cell's projection); Q runs the plan's VALUE, refused at Sub
def hp_25c : Expr :=
  (.algorithmExpr (alg [] [] [privateProp "Cap" (algWithParameters [{ name := "r", kind := .metaRef }] [] [] [.param "r"]), privateProp "F" (alg ["y"] [(.dotCall (.resolve "Lib") "Sub" none)] [privateProp "Lib" (alg [] [] [{ (publicLocalProp "Sub" (.localCapturedAncestorParams ["y"]) (.alias none [] [publicProp "Box" (alg [] [] [publicProp "Mk" (alg ["k"] [] [] [(.binary .add (.param "k") (.num 1))])] [])] (.param "y") none false)) with requiredOwnerDepths := some [("y", some 1)] }] [.num 0]), { (privateLocalProp "A" (.localCapturedAncestorParams ["y"]) (.alias none [] [] ((.dotCall (.call (.resolve "Hold") [(.dotCall (.resolve "Box") "Mk" (some [.num 0]))]) "Algorithm" none)))) with requiredOwnerDepths := some [("y", some 0)] }, privateProp "P" (alg [] [] [] [(.call (.resolve "A") [.num 0])]), privateProp "Q" (alg [] [] [] [(.binary .add (.index (.resolve "P") [.num 0]) (.num 0))]), privateProp "Hold" (alg ["v"] [] [{ (privateLocalProp "G" (.localCapturedAncestorParams ["v"]) (alg ["x"] [] [] [(.call (.resolve "if") [(.comparison (.param "x") [{ op := .eq, operand := (.num 0) }]), (.dotCall (.listLiteral [.num 1]) "map" (some [(.algorithmExpr (alg ["n"] [] [] [(.binary .add (.param "n") (.param "v"))]))])), (.call (.resolve "if") [(.comparison (.param "x") [{ op := .eq, operand := (.num 1) }]), (.dotCall (.call (.resolve "Cap") [.param "v"]) "Algorithm" (some [.num 5])), .num 7])])])) with requiredOwnerDepths := some [("v", some 0)] }] [(.call (.resolve "Cap") [(.call (.resolve "G") [.num 0])])])] [.resolve "P", (.call (.resolve "A") [.num 1]), .resolve "Q"])] [(.call (.resolve "F") [.num 1])]))
#guard obs hp_25c == "err localOnlyProperty"
#guard errorObs hp_25c == .matched (some { kind := "localOnlyProperty", names := ["Sub", "captured"], counts := [] })
#guard cacheEntries hp_25c "P" == some 1
#guard cacheEntries hp_25c "Q" == some 0
#guard cacheTotal hp_25c == some 1
#guard openConsumptions hp_25c == some []
#guard openReceiverConsumptions hp_25c == some []
#guard openInvocationReceiverConsumptions hp_25c == some []
#guard openReceiverHeadConsumptions hp_25c == some []
#guard openReceiverHeadRepeats hp_25c == some []
#guard openPlainCallConsumptions hp_25c == some []
#guard openPlainRouteConsumptions hp_25c == some ["A|Box|Lib.Sub|exported@|Lib.Sub:Lib.Sub[captured(y)]@0"]
#guard openInvokeCalleeConsumptions hp_25c == some []
#guard heldPlanEvents hp_25c == some ["Box.Mk#1 route attached ok [P=1]", "Box.Mk#1 callee attached ok [P=1]", "Box.Mk#1 exec served refused Sub [P=1]"]
#guard heldPlanConsumptions hp_25c == some ["Box.Mk#1 route|A|Box|Lib.Sub|exported@|Lib.Sub:Lib.Sub[captured(y)]@0", "Box.Mk#1 callee|A|Box|Lib.Sub|exported@|Lib.Sub:Lib.Sub[captured(y)]@0", "Box.Mk#1 exec|A|Box|Lib.Sub|exported@|Lib.Sub:Lib.Sub[captured(y)]@0"]
-- R-1 early route, LEAN ONLY (openPlanRouteStates): each held plan's recorded route and VALUE state.
#guard openPlanRouteStates hp_25c == some ["Box.Mk route=call value=err localOnlyProperty"]

-- HP-25d: R-1 held member call: the same early .Algorithm; Q runs Invoke(), refused at Sub
def hp_25d : Expr :=
  (.algorithmExpr (alg [] [] [privateProp "Cap" (algWithParameters [{ name := "r", kind := .metaRef }] [] [] [.param "r"]), privateProp "F" (alg ["y"] [(.dotCall (.resolve "Lib") "Sub" none)] [privateProp "Lib" (alg [] [] [{ (publicLocalProp "Sub" (.localCapturedAncestorParams ["y"]) (.alias none [] [publicProp "Box" (alg [] [] [publicProp "Mk" (alg ["k"] [] [] [(.binary .add (.param "k") (.num 1))])] [])] (.param "y") none false)) with requiredOwnerDepths := some [("y", some 1)] }] [.num 0]), { (privateLocalProp "A" (.localCapturedAncestorParams ["y"]) (.alias none [] [] ((.dotCall (.call (.resolve "Hold") [(.dotCall (.resolve "Box") "Mk" (some [.num 0]))]) "Algorithm" none)))) with requiredOwnerDepths := some [("y", some 0)] }, privateProp "P" (alg [] [] [] [(.call (.resolve "A") [.num 0])]), privateProp "Q" (alg [] [] [] [(.binary .add (.index (.resolve "P") [.num 0]) (.num 0))]), privateProp "Hold" (alg ["v"] [] [{ (privateLocalProp "G" (.localCapturedAncestorParams ["v"]) (alg ["x"] [] [] [(.call (.resolve "if") [(.comparison (.param "x") [{ op := .eq, operand := (.num 0) }]), (.dotCall (.listLiteral [.num 1]) "map" (some [(.algorithmExpr (alg ["n"] [] [] [(.binary .add (.param "n") (.dotCall (.call (.resolve "Cap") [.param "v"]) "Invoke" (some [])))]))])), (.call (.resolve "if") [(.comparison (.param "x") [{ op := .eq, operand := (.num 1) }]), (.dotCall (.call (.resolve "Cap") [.param "v"]) "Algorithm" (some [.num 5])), .num 7])])])) with requiredOwnerDepths := some [("v", some 0)] }] [(.call (.resolve "Cap") [(.call (.resolve "G") [.num 0])])])] [.resolve "P", (.call (.resolve "A") [.num 1]), .resolve "Q"])] [(.call (.resolve "F") [.num 1])]))
#guard obs hp_25d == "err localOnlyProperty"
#guard errorObs hp_25d == .matched (some { kind := "localOnlyProperty", names := ["Sub", "captured"], counts := [] })
#guard cacheEntries hp_25d "P" == some 1
#guard cacheEntries hp_25d "Q" == some 0
#guard cacheTotal hp_25d == some 1
#guard openConsumptions hp_25d == some []
#guard openReceiverConsumptions hp_25d == some []
#guard openInvocationReceiverConsumptions hp_25d == some []
#guard openReceiverHeadConsumptions hp_25d == some []
#guard openReceiverHeadRepeats hp_25d == some []
#guard openPlainCallConsumptions hp_25d == some []
#guard openPlainRouteConsumptions hp_25d == some ["A|Box|Lib.Sub|exported@|Lib.Sub:Lib.Sub[captured(y)]@0"]
#guard openInvokeCalleeConsumptions hp_25d == some []
#guard heldPlanEvents hp_25d == some ["Box.Mk#1 route attached ok [P=1]", "Box.Mk#1 callee attached ok [P=1]", "Box.Mk#1 exec served refused Sub [P=1]"]
#guard heldPlanConsumptions hp_25d == some ["Box.Mk#1 route|A|Box|Lib.Sub|exported@|Lib.Sub:Lib.Sub[captured(y)]@0", "Box.Mk#1 callee|A|Box|Lib.Sub|exported@|Lib.Sub:Lib.Sub[captured(y)]@0", "Box.Mk#1 exec|A|Box|Lib.Sub|exported@|Lib.Sub:Lib.Sub[captured(y)]@0"]
-- R-1 early route, LEAN ONLY (openPlanRouteStates): each held plan's recorded route and VALUE state.
#guard openPlanRouteStates hp_25d == some ["Box.Mk route=call value=suspended"]

-- HP-25e: R-1 held member call: A(1) runs repeat(v, 2), whose setup selects the member early without recording the route (C2-1; its rounds project the callee); Q runs the plan's VALUE, refused at Sub
def hp_25e : Expr :=
  (.algorithmExpr (alg [] [] [privateProp "Cap" (algWithParameters [{ name := "r", kind := .metaRef }] [] [] [.param "r"]), privateProp "F" (alg ["y"] [(.dotCall (.resolve "Lib") "Sub" none)] [privateProp "Lib" (alg [] [] [{ (publicLocalProp "Sub" (.localCapturedAncestorParams ["y"]) (.alias none [] [publicProp "Box" (alg [] [] [publicProp "Mk" (alg ["k"] [] [] [(.binary .add (.param "k") (.num 1))])] [])] (.param "y") none false)) with requiredOwnerDepths := some [("y", some 1)] }] [.num 0]), { (privateLocalProp "A" (.localCapturedAncestorParams ["y"]) (.alias none [] [] ((.dotCall (.call (.resolve "Hold") [(.dotCall (.resolve "Box") "Mk" (some [.num 0]))]) "Algorithm" none)))) with requiredOwnerDepths := some [("y", some 0)] }, privateProp "P" (alg [] [] [] [(.call (.resolve "A") [.num 0])]), privateProp "Q" (alg [] [] [] [(.binary .add (.index (.resolve "P") [.num 0]) (.num 0))]), privateProp "Hold" (alg ["v"] [] [{ (privateLocalProp "G" (.localCapturedAncestorParams ["v"]) (alg ["x"] [] [] [(.call (.resolve "if") [(.comparison (.param "x") [{ op := .eq, operand := (.num 0) }]), (.dotCall (.listLiteral [.num 1]) "map" (some [(.algorithmExpr (alg ["n"] [] [] [(.binary .add (.param "n") (.param "v"))]))])), (.call (.resolve "if") [(.comparison (.param "x") [{ op := .eq, operand := (.num 1) }]), (.call (.resolve "repeat") [.param "v", .num 2]), .num 7])])])) with requiredOwnerDepths := some [("v", some 0)] }] [(.call (.resolve "Cap") [(.call (.resolve "G") [.num 0])])])] [.resolve "P", (.call (.resolve "A") [.num 1]), .resolve "Q"])] [(.call (.resolve "F") [.num 1])]))
#guard obs hp_25e == "err localOnlyProperty"
#guard errorObs hp_25e == .matched (some { kind := "localOnlyProperty", names := ["Sub", "captured"], counts := [] })
#guard cacheEntries hp_25e "P" == some 1
#guard cacheEntries hp_25e "Q" == some 0
#guard cacheTotal hp_25e == some 1
#guard openConsumptions hp_25e == some []
#guard openReceiverConsumptions hp_25e == some []
#guard openInvocationReceiverConsumptions hp_25e == some []
#guard openReceiverHeadConsumptions hp_25e == some []
#guard openReceiverHeadRepeats hp_25e == some []
#guard openPlainCallConsumptions hp_25e == some []
#guard openPlainRouteConsumptions hp_25e == some ["A|Box|Lib.Sub|exported@|Lib.Sub:Lib.Sub[captured(y)]@0"]
#guard openInvokeCalleeConsumptions hp_25e == some []
#guard heldPlanEvents hp_25e == some ["Box.Mk#1 route attached ok [P=1]", "Box.Mk#1 callee attached ok [P=1]", "Box.Mk#1 route served refused Sub [P=1]"]
#guard heldPlanConsumptions hp_25e == some ["Box.Mk#1 route|A|Box|Lib.Sub|exported@|Lib.Sub:Lib.Sub[captured(y)]@0", "Box.Mk#1 callee|A|Box|Lib.Sub|exported@|Lib.Sub:Lib.Sub[captured(y)]@0", "Box.Mk#1 route|A|Box|Lib.Sub|exported@|Lib.Sub:Lib.Sub[captured(y)]@0"]
-- R-1 early route, LEAN ONLY (openPlanRouteStates): each held plan's recorded route and VALUE state.
#guard openPlanRouteStates hp_25e == some ["Box.Mk route=none value=err localOnlyProperty"]

-- HP-25f: R-1 held member call: the same early loop setup; Q runs Invoke(), refused at Sub
def hp_25f : Expr :=
  (.algorithmExpr (alg [] [] [privateProp "Cap" (algWithParameters [{ name := "r", kind := .metaRef }] [] [] [.param "r"]), privateProp "F" (alg ["y"] [(.dotCall (.resolve "Lib") "Sub" none)] [privateProp "Lib" (alg [] [] [{ (publicLocalProp "Sub" (.localCapturedAncestorParams ["y"]) (.alias none [] [publicProp "Box" (alg [] [] [publicProp "Mk" (alg ["k"] [] [] [(.binary .add (.param "k") (.num 1))])] [])] (.param "y") none false)) with requiredOwnerDepths := some [("y", some 1)] }] [.num 0]), { (privateLocalProp "A" (.localCapturedAncestorParams ["y"]) (.alias none [] [] ((.dotCall (.call (.resolve "Hold") [(.dotCall (.resolve "Box") "Mk" (some [.num 0]))]) "Algorithm" none)))) with requiredOwnerDepths := some [("y", some 0)] }, privateProp "P" (alg [] [] [] [(.call (.resolve "A") [.num 0])]), privateProp "Q" (alg [] [] [] [(.binary .add (.index (.resolve "P") [.num 0]) (.num 0))]), privateProp "Hold" (alg ["v"] [] [{ (privateLocalProp "G" (.localCapturedAncestorParams ["v"]) (alg ["x"] [] [] [(.call (.resolve "if") [(.comparison (.param "x") [{ op := .eq, operand := (.num 0) }]), (.dotCall (.listLiteral [.num 1]) "map" (some [(.algorithmExpr (alg ["n"] [] [] [(.binary .add (.param "n") (.dotCall (.call (.resolve "Cap") [.param "v"]) "Invoke" (some [])))]))])), (.call (.resolve "if") [(.comparison (.param "x") [{ op := .eq, operand := (.num 1) }]), (.call (.resolve "repeat") [.param "v", .num 2]), .num 7])])])) with requiredOwnerDepths := some [("v", some 0)] }] [(.call (.resolve "Cap") [(.call (.resolve "G") [.num 0])])])] [.resolve "P", (.call (.resolve "A") [.num 1]), .resolve "Q"])] [(.call (.resolve "F") [.num 1])]))
#guard obs hp_25f == "err localOnlyProperty"
#guard errorObs hp_25f == .matched (some { kind := "localOnlyProperty", names := ["Sub", "captured"], counts := [] })
#guard cacheEntries hp_25f "P" == some 1
#guard cacheEntries hp_25f "Q" == some 0
#guard cacheTotal hp_25f == some 1
#guard openConsumptions hp_25f == some []
#guard openReceiverConsumptions hp_25f == some []
#guard openInvocationReceiverConsumptions hp_25f == some []
#guard openReceiverHeadConsumptions hp_25f == some []
#guard openReceiverHeadRepeats hp_25f == some []
#guard openPlainCallConsumptions hp_25f == some []
#guard openPlainRouteConsumptions hp_25f == some ["A|Box|Lib.Sub|exported@|Lib.Sub:Lib.Sub[captured(y)]@0"]
#guard openInvokeCalleeConsumptions hp_25f == some []
#guard heldPlanEvents hp_25f == some ["Box.Mk#1 route attached ok [P=1]", "Box.Mk#1 callee attached ok [P=1]", "Box.Mk#1 route served refused Sub [P=1]"]
#guard heldPlanConsumptions hp_25f == some ["Box.Mk#1 route|A|Box|Lib.Sub|exported@|Lib.Sub:Lib.Sub[captured(y)]@0", "Box.Mk#1 callee|A|Box|Lib.Sub|exported@|Lib.Sub:Lib.Sub[captured(y)]@0", "Box.Mk#1 route|A|Box|Lib.Sub|exported@|Lib.Sub:Lib.Sub[captured(y)]@0"]
-- R-1 early route, LEAN ONLY (openPlanRouteStates): each held plan's recorded route and VALUE state.
#guard openPlanRouteStates hp_25f == some ["Box.Mk route=none value=suspended"]

-- HP-25g: R-1 held member call through a local-only MEMBER access (Box.Mk, Mk captured y; no open): early .Arguments, the plan's VALUE late, refused at Mk
def hp_25g : Expr :=
  (.algorithmExpr (alg [] [] [privateProp "Cap" (algWithParameters [{ name := "r", kind := .metaRef }] [] [] [.param "r"]), privateProp "F" (alg ["y"] [] [privateProp "Box" (alg [] [] [{ (publicLocalProp "Mk" (.localCapturedAncestorParams ["y"]) (alg ["k"] [] [] [(.call (.resolve "if") [.boolLiteral true, (.binary .add (.param "k") (.num 1)), (.binary .add (.param "y") (.num 0))])])) with requiredOwnerDepths := some [("y", some 1)] }] []), { (privateLocalProp "A" (.localCapturedAncestorParams ["y"]) (.alias none [] [] ((.dotCall (.call (.resolve "Hold") [(.dotCall (.resolve "Box") "Mk" (some [.num 0]))]) "Algorithm" none)))) with requiredOwnerDepths := some [("y", some 0)] }, privateProp "P" (alg [] [] [] [(.call (.resolve "A") [.num 0])]), privateProp "Q" (alg [] [] [] [(.binary .add (.index (.resolve "P") [.num 0]) (.num 0))]), privateProp "Hold" (alg ["v"] [] [{ (privateLocalProp "G" (.localCapturedAncestorParams ["v"]) (alg ["x"] [] [] [(.call (.resolve "if") [(.comparison (.param "x") [{ op := .eq, operand := (.num 0) }]), (.dotCall (.listLiteral [.num 1]) "map" (some [(.algorithmExpr (alg ["n"] [] [] [(.binary .add (.param "n") (.param "v"))]))])), (.call (.resolve "if") [(.comparison (.param "x") [{ op := .eq, operand := (.num 1) }]), (.dotCall (.dotCall (.call (.resolve "Cap") [.param "v"]) "Arguments" none) "count" none), .num 7])])])) with requiredOwnerDepths := some [("v", some 0)] }] [(.call (.resolve "Cap") [(.call (.resolve "G") [.num 0])])])] [.resolve "P", (.call (.resolve "A") [.num 1]), .resolve "Q"])] [(.call (.resolve "F") [.num 1])]))
#guard obs hp_25g == "err localOnlyProperty"
#guard errorObs hp_25g == .matched (some { kind := "localOnlyProperty", names := ["Mk", "captured"], counts := [] })
#guard cacheEntries hp_25g "P" == some 1
#guard cacheEntries hp_25g "Q" == some 0
#guard cacheTotal hp_25g == some 1
#guard openConsumptions hp_25g == some []
#guard openReceiverConsumptions hp_25g == some []
#guard openInvocationReceiverConsumptions hp_25g == some []
#guard openReceiverHeadConsumptions hp_25g == some []
#guard openReceiverHeadRepeats hp_25g == some []
#guard openPlainCallConsumptions hp_25g == some []
#guard openPlainRouteConsumptions hp_25g == some []
#guard openInvokeCalleeConsumptions hp_25g == some []
#guard heldPlanEvents hp_25g == some ["Box.Mk#1 route attached ok [P=1]", "Box.Mk#1 exec served refused Mk [P=1]"]
#guard heldPlanConsumptions hp_25g == some []
-- R-1 early route, LEAN ONLY (openPlanRouteStates): each held plan's recorded route and VALUE state.
#guard openPlanRouteStates hp_25g == some ["Box.Mk route=call value=err localOnlyProperty"]

-- HP-25h: R-1 held member call through the local-only member access: early .Arguments, Invoke() late, refused at Mk
def hp_25h : Expr :=
  (.algorithmExpr (alg [] [] [privateProp "Cap" (algWithParameters [{ name := "r", kind := .metaRef }] [] [] [.param "r"]), privateProp "F" (alg ["y"] [] [privateProp "Box" (alg [] [] [{ (publicLocalProp "Mk" (.localCapturedAncestorParams ["y"]) (alg ["k"] [] [] [(.call (.resolve "if") [.boolLiteral true, (.binary .add (.param "k") (.num 1)), (.binary .add (.param "y") (.num 0))])])) with requiredOwnerDepths := some [("y", some 1)] }] []), { (privateLocalProp "A" (.localCapturedAncestorParams ["y"]) (.alias none [] [] ((.dotCall (.call (.resolve "Hold") [(.dotCall (.resolve "Box") "Mk" (some [.num 0]))]) "Algorithm" none)))) with requiredOwnerDepths := some [("y", some 0)] }, privateProp "P" (alg [] [] [] [(.call (.resolve "A") [.num 0])]), privateProp "Q" (alg [] [] [] [(.binary .add (.index (.resolve "P") [.num 0]) (.num 0))]), privateProp "Hold" (alg ["v"] [] [{ (privateLocalProp "G" (.localCapturedAncestorParams ["v"]) (alg ["x"] [] [] [(.call (.resolve "if") [(.comparison (.param "x") [{ op := .eq, operand := (.num 0) }]), (.dotCall (.listLiteral [.num 1]) "map" (some [(.algorithmExpr (alg ["n"] [] [] [(.binary .add (.param "n") (.dotCall (.call (.resolve "Cap") [.param "v"]) "Invoke" (some [])))]))])), (.call (.resolve "if") [(.comparison (.param "x") [{ op := .eq, operand := (.num 1) }]), (.dotCall (.dotCall (.call (.resolve "Cap") [.param "v"]) "Arguments" none) "count" none), .num 7])])])) with requiredOwnerDepths := some [("v", some 0)] }] [(.call (.resolve "Cap") [(.call (.resolve "G") [.num 0])])])] [.resolve "P", (.call (.resolve "A") [.num 1]), .resolve "Q"])] [(.call (.resolve "F") [.num 1])]))
#guard obs hp_25h == "err localOnlyProperty"
#guard errorObs hp_25h == .matched (some { kind := "localOnlyProperty", names := ["Mk", "captured"], counts := [] })
#guard cacheEntries hp_25h "P" == some 1
#guard cacheEntries hp_25h "Q" == some 0
#guard cacheTotal hp_25h == some 1
#guard openConsumptions hp_25h == some []
#guard openReceiverConsumptions hp_25h == some []
#guard openInvocationReceiverConsumptions hp_25h == some []
#guard openReceiverHeadConsumptions hp_25h == some []
#guard openReceiverHeadRepeats hp_25h == some []
#guard openPlainCallConsumptions hp_25h == some []
#guard openPlainRouteConsumptions hp_25h == some []
#guard openInvokeCalleeConsumptions hp_25h == some []
#guard heldPlanEvents hp_25h == some ["Box.Mk#1 route attached ok [P=1]", "Box.Mk#1 exec served refused Mk [P=1]"]
#guard heldPlanConsumptions hp_25h == some []
-- R-1 early route, LEAN ONLY (openPlanRouteStates): each held plan's recorded route and VALUE state.
#guard openPlanRouteStates hp_25h == some ["Box.Mk route=call value=suspended"]

-- HP-25i: R-1 held member call control: HP-25a correctly classified keeps S[L[2], 1, 2] in both engines
def hp_25i : Expr :=
  (.algorithmExpr (alg [] [] [privateProp "Cap" (algWithParameters [{ name := "r", kind := .metaRef }] [] [] [.param "r"]), privateProp "F" (alg ["y"] [(.dotCall (.resolve "Lib") "Sub" none)] [privateProp "Lib" (alg [] [] [{ (publicLocalProp "Sub" (.localCapturedAncestorParams ["y"]) (.alias none [] [publicProp "Box" (alg [] [] [publicProp "Mk" (alg ["k"] [] [] [(.binary .add (.param "k") (.num 1))])] [])] (.param "y") none false)) with requiredOwnerDepths := some [("y", some 1)] }] [.num 0]), { (privateLocalProp "A" (.localCapturedAncestorParams ["y"]) (.alias none [] [] ((.dotCall (.call (.resolve "Hold") [(.dotCall (.resolve "Box") "Mk" (some [.num 0]))]) "Algorithm" none)))) with requiredOwnerDepths := some [("y", some 0)] }, { (privateLocalProp "P" (.localCapturedAncestorParams ["y"]) (alg [] [] [] [(.call (.resolve "A") [.num 0])])) with requiredOwnerDepths := some [("y", some 0)] }, { (privateLocalProp "Q" (.localCapturedAncestorParams ["y"]) (alg [] [] [] [(.binary .add (.index (.resolve "P") [.num 0]) (.num 0))])) with requiredOwnerDepths := some [("y", some 0)] }, privateProp "Hold" (alg ["v"] [] [{ (privateLocalProp "G" (.localCapturedAncestorParams ["v"]) (alg ["x"] [] [] [(.call (.resolve "if") [(.comparison (.param "x") [{ op := .eq, operand := (.num 0) }]), (.dotCall (.listLiteral [.num 1]) "map" (some [(.algorithmExpr (alg ["n"] [] [] [(.binary .add (.param "n") (.param "v"))]))])), (.call (.resolve "if") [(.comparison (.param "x") [{ op := .eq, operand := (.num 1) }]), (.dotCall (.dotCall (.call (.resolve "Cap") [.param "v"]) "Arguments" none) "count" none), .num 7])])])) with requiredOwnerDepths := some [("v", some 0)] }] [(.call (.resolve "Cap") [(.call (.resolve "G") [.num 0])])])] [.resolve "P", (.call (.resolve "A") [.num 1]), .resolve "Q"])] [(.call (.resolve "F") [.num 1])]))
#guard obs hp_25i == "ok raw=S[L[2], 1, 2] n=1"
#guard structural hp_25i == some "kl-struct-v1:4:n3:2e0l1:0,;n3:1e0s3:1,2,0,;"
#guard exposureAgrees hp_25i
#guard !exposureAgrees (eraseExposure hp_25i)
#guard cacheEntries hp_25i "P" == some 1
#guard cacheEntries hp_25i "Q" == some 1
#guard cacheTotal hp_25i == some 2
#guard openConsumptions hp_25i == some []
#guard openReceiverConsumptions hp_25i == some []
#guard openInvocationReceiverConsumptions hp_25i == some []
#guard openReceiverHeadConsumptions hp_25i == some []
#guard openReceiverHeadRepeats hp_25i == some []
#guard openPlainCallConsumptions hp_25i == some []
#guard openPlainRouteConsumptions hp_25i == some ["A|Box|Lib.Sub|exported@|Lib.Sub:Lib.Sub[captured(y)]@0"]
#guard openInvokeCalleeConsumptions hp_25i == some []
#guard heldPlanEvents hp_25i == some ["Box.Mk#1 route attached ok [P=1]", "Box.Mk#1 exec attached ok [P=1]"]
#guard heldPlanConsumptions hp_25i == some ["Box.Mk#1 route|A|Box|Lib.Sub|exported@|Lib.Sub:Lib.Sub[captured(y)]@0", "Box.Mk#1 exec|A|Box|Lib.Sub|exported@|Lib.Sub:Lib.Sub[captured(y)]@0"]
-- R-1 early route, LEAN ONLY (openPlanRouteStates): each held plan's recorded route and VALUE state.
#guard openPlanRouteStates hp_25i == some ["Box.Mk route=call value=ok"]

-- HP-25j: R-1 held member call control: no early route; Q's demand classifies the route itself, and both engines refuse that first consumption at Sub
def hp_25j : Expr :=
  (.algorithmExpr (alg [] [] [privateProp "Cap" (algWithParameters [{ name := "r", kind := .metaRef }] [] [] [.param "r"]), privateProp "F" (alg ["y"] [(.dotCall (.resolve "Lib") "Sub" none)] [privateProp "Lib" (alg [] [] [{ (publicLocalProp "Sub" (.localCapturedAncestorParams ["y"]) (.alias none [] [publicProp "Box" (alg [] [] [publicProp "Mk" (alg ["k"] [] [] [(.binary .add (.param "k") (.num 1))])] [])] (.param "y") none false)) with requiredOwnerDepths := some [("y", some 1)] }] [.num 0]), { (privateLocalProp "A" (.localCapturedAncestorParams ["y"]) (.alias none [] [] ((.dotCall (.call (.resolve "Hold") [(.dotCall (.resolve "Box") "Mk" (some [.num 0]))]) "Algorithm" none)))) with requiredOwnerDepths := some [("y", some 0)] }, privateProp "P" (alg [] [] [] [(.call (.resolve "A") [.num 0])]), privateProp "Q" (alg [] [] [] [(.binary .add (.index (.resolve "P") [.num 0]) (.num 0))]), privateProp "Hold" (alg ["v"] [] [{ (privateLocalProp "G" (.localCapturedAncestorParams ["v"]) (alg ["x"] [] [] [(.call (.resolve "if") [(.comparison (.param "x") [{ op := .eq, operand := (.num 0) }]), (.dotCall (.listLiteral [.num 1]) "map" (some [(.algorithmExpr (alg ["n"] [] [] [(.binary .add (.param "n") (.param "v"))]))])), (.call (.resolve "if") [(.comparison (.param "x") [{ op := .eq, operand := (.num 1) }]), .num 7, .num 7])])])) with requiredOwnerDepths := some [("v", some 0)] }] [(.call (.resolve "Cap") [(.call (.resolve "G") [.num 0])])])] [.resolve "P", (.call (.resolve "A") [.num 1]), .resolve "Q"])] [(.call (.resolve "F") [.num 1])]))
#guard obs hp_25j == "err localOnlyProperty"
#guard errorObs hp_25j == .matched (some { kind := "localOnlyProperty", names := ["Sub", "captured"], counts := [] })
#guard cacheEntries hp_25j "P" == some 1
#guard cacheEntries hp_25j "Q" == some 0
#guard cacheTotal hp_25j == some 1
#guard openConsumptions hp_25j == some []
#guard openReceiverConsumptions hp_25j == some []
#guard openInvocationReceiverConsumptions hp_25j == some []
#guard openReceiverHeadConsumptions hp_25j == some []
#guard openReceiverHeadRepeats hp_25j == some []
#guard openPlainCallConsumptions hp_25j == some []
#guard openPlainRouteConsumptions hp_25j == some ["A|Box|Lib.Sub|exported@|Lib.Sub:Lib.Sub[captured(y)]@0"]
#guard openInvokeCalleeConsumptions hp_25j == some []
#guard heldPlanEvents hp_25j == some ["Box.Mk#1 route served refused Sub [P=1]"]
#guard heldPlanConsumptions hp_25j == some ["Box.Mk#1 route|A|Box|Lib.Sub|exported@|Lib.Sub:Lib.Sub[captured(y)]@0"]
-- R-1 early route, LEAN ONLY (openPlanRouteStates): each held plan's recorded route and VALUE state.
#guard openPlanRouteStates hp_25j == some ["Box.Mk route=none value=err localOnlyProperty"]

-- HP-25k: R-1 held member call control: the early route, then the ROW demands P's position attached; nothing detached is served and both engines return S[L[2], 1, 2]
def hp_25k : Expr :=
  (.algorithmExpr (alg [] [] [privateProp "Cap" (algWithParameters [{ name := "r", kind := .metaRef }] [] [] [.param "r"]), privateProp "F" (alg ["y"] [(.dotCall (.resolve "Lib") "Sub" none)] [privateProp "Lib" (alg [] [] [{ (publicLocalProp "Sub" (.localCapturedAncestorParams ["y"]) (.alias none [] [publicProp "Box" (alg [] [] [publicProp "Mk" (alg ["k"] [] [] [(.binary .add (.param "k") (.num 1))])] [])] (.param "y") none false)) with requiredOwnerDepths := some [("y", some 1)] }] [.num 0]), { (privateLocalProp "A" (.localCapturedAncestorParams ["y"]) (.alias none [] [] ((.dotCall (.call (.resolve "Hold") [(.dotCall (.resolve "Box") "Mk" (some [.num 0]))]) "Algorithm" none)))) with requiredOwnerDepths := some [("y", some 0)] }, privateProp "P" (alg [] [] [] [(.call (.resolve "A") [.num 0])]), privateProp "Q" (alg [] [] [] [(.binary .add (.index (.resolve "P") [.num 0]) (.num 0))]), privateProp "Hold" (alg ["v"] [] [{ (privateLocalProp "G" (.localCapturedAncestorParams ["v"]) (alg ["x"] [] [] [(.call (.resolve "if") [(.comparison (.param "x") [{ op := .eq, operand := (.num 0) }]), (.dotCall (.listLiteral [.num 1]) "map" (some [(.algorithmExpr (alg ["n"] [] [] [(.binary .add (.param "n") (.param "v"))]))])), (.call (.resolve "if") [(.comparison (.param "x") [{ op := .eq, operand := (.num 1) }]), (.dotCall (.dotCall (.call (.resolve "Cap") [.param "v"]) "Arguments" none) "count" none), .num 7])])])) with requiredOwnerDepths := some [("v", some 0)] }] [(.call (.resolve "Cap") [(.call (.resolve "G") [.num 0])])])] [.resolve "P", (.call (.resolve "A") [.num 1]), (.index (.resolve "P") [.num 0])])] [(.call (.resolve "F") [.num 1])]))
#guard obs hp_25k == "ok raw=S[L[2], 1, 2] n=1"
#guard structural hp_25k == some "kl-struct-v1:4:n3:2e0l1:0,;n3:1e0s3:1,2,0,;"
#guard cacheEntries hp_25k "P" == some 1
#guard cacheEntries hp_25k "Q" == some 0
#guard cacheTotal hp_25k == some 1
#guard openConsumptions hp_25k == some []
#guard openReceiverConsumptions hp_25k == some []
#guard openInvocationReceiverConsumptions hp_25k == some []
#guard openReceiverHeadConsumptions hp_25k == some []
#guard openReceiverHeadRepeats hp_25k == some []
#guard openPlainCallConsumptions hp_25k == some []
#guard openPlainRouteConsumptions hp_25k == some ["A|Box|Lib.Sub|exported@|Lib.Sub:Lib.Sub[captured(y)]@0"]
#guard openInvokeCalleeConsumptions hp_25k == some []
#guard heldPlanEvents hp_25k == some ["Box.Mk#1 route attached ok [P=1]", "Box.Mk#1 exec attached ok [P=1]"]
#guard heldPlanConsumptions hp_25k == some ["Box.Mk#1 route|A|Box|Lib.Sub|exported@|Lib.Sub:Lib.Sub[captured(y)]@0", "Box.Mk#1 exec|A|Box|Lib.Sub|exported@|Lib.Sub:Lib.Sub[captured(y)]@0"]
-- R-1 early route, LEAN ONLY (openPlanRouteStates): each held plan's recorded route and VALUE state.
#guard openPlanRouteStates hp_25k == some ["Box.Mk route=call value=ok"]

-- HP-25l: R-1 held member call control: no early route through the member access; both engines refuse the classification at Mk
def hp_25l : Expr :=
  (.algorithmExpr (alg [] [] [privateProp "Cap" (algWithParameters [{ name := "r", kind := .metaRef }] [] [] [.param "r"]), privateProp "F" (alg ["y"] [] [privateProp "Box" (alg [] [] [{ (publicLocalProp "Mk" (.localCapturedAncestorParams ["y"]) (alg ["k"] [] [] [(.call (.resolve "if") [.boolLiteral true, (.binary .add (.param "k") (.num 1)), (.binary .add (.param "y") (.num 0))])])) with requiredOwnerDepths := some [("y", some 1)] }] []), { (privateLocalProp "A" (.localCapturedAncestorParams ["y"]) (.alias none [] [] ((.dotCall (.call (.resolve "Hold") [(.dotCall (.resolve "Box") "Mk" (some [.num 0]))]) "Algorithm" none)))) with requiredOwnerDepths := some [("y", some 0)] }, privateProp "P" (alg [] [] [] [(.call (.resolve "A") [.num 0])]), privateProp "Q" (alg [] [] [] [(.binary .add (.index (.resolve "P") [.num 0]) (.num 0))]), privateProp "Hold" (alg ["v"] [] [{ (privateLocalProp "G" (.localCapturedAncestorParams ["v"]) (alg ["x"] [] [] [(.call (.resolve "if") [(.comparison (.param "x") [{ op := .eq, operand := (.num 0) }]), (.dotCall (.listLiteral [.num 1]) "map" (some [(.algorithmExpr (alg ["n"] [] [] [(.binary .add (.param "n") (.param "v"))]))])), (.call (.resolve "if") [(.comparison (.param "x") [{ op := .eq, operand := (.num 1) }]), .num 7, .num 7])])])) with requiredOwnerDepths := some [("v", some 0)] }] [(.call (.resolve "Cap") [(.call (.resolve "G") [.num 0])])])] [.resolve "P", (.call (.resolve "A") [.num 1]), .resolve "Q"])] [(.call (.resolve "F") [.num 1])]))
#guard obs hp_25l == "err localOnlyProperty"
#guard errorObs hp_25l == .matched (some { kind := "localOnlyProperty", names := ["Mk", "captured"], counts := [] })
#guard cacheEntries hp_25l "P" == some 1
#guard cacheEntries hp_25l "Q" == some 0
#guard cacheTotal hp_25l == some 1
#guard openConsumptions hp_25l == some []
#guard openReceiverConsumptions hp_25l == some []
#guard openInvocationReceiverConsumptions hp_25l == some []
#guard openReceiverHeadConsumptions hp_25l == some []
#guard openReceiverHeadRepeats hp_25l == some []
#guard openPlainCallConsumptions hp_25l == some []
#guard openPlainRouteConsumptions hp_25l == some []
#guard openInvokeCalleeConsumptions hp_25l == some []
#guard heldPlanEvents hp_25l == some ["Box.Mk#1 route served refused Mk [P=1]"]
#guard heldPlanConsumptions hp_25l == some []
-- R-1 early route, LEAN ONLY (openPlanRouteStates): each held plan's recorded route and VALUE state.
#guard openPlanRouteStates hp_25l == some ["Box.Mk route=none value=err localOnlyProperty"]

-- HP-25m: R-1 early route over a NAME receiver (R.Algorithm(5)): both engines read the receiver R at the late execution, and both refuse it at Sub
def hp_25m : Expr :=
  (.algorithmExpr (alg [] [] [privateProp "Cap" (algWithParameters [{ name := "r", kind := .metaRef }] [] [] [.param "r"]), privateProp "F" (alg ["y"] [(.dotCall (.resolve "Lib") "Sub" none)] [privateProp "Lib" (alg [] [] [{ (publicLocalProp "Sub" (.localCapturedAncestorParams ["y"]) (.alias none [] [publicProp "R" (alg [] [] [] [(.call (.resolve "Cap") [(.call (.resolve "Inc") [.num 1])])])] (.param "y") none false)) with requiredOwnerDepths := some [("y", some 1)] }] [.num 0]), { (privateLocalProp "A" (.localCapturedAncestorParams ["y"]) (.alias none [] [] ((.dotCall (.call (.resolve "Hold") [(.dotCall (.resolve "R") "Algorithm" (some [.num 5]))]) "Algorithm" none)))) with requiredOwnerDepths := some [("y", some 0)] }, privateProp "P" (alg [] [] [] [(.call (.resolve "A") [.num 0])]), privateProp "Q" (alg [] [] [] [(.binary .add (.index (.resolve "P") [.num 0]) (.num 0))]), privateProp "Inc" (alg ["x"] [] [] [(.binary .add (.param "x") (.num 1))]), privateProp "Hold" (alg ["v"] [] [{ (privateLocalProp "G" (.localCapturedAncestorParams ["v"]) (alg ["x"] [] [] [(.call (.resolve "if") [(.comparison (.param "x") [{ op := .eq, operand := (.num 0) }]), (.dotCall (.listLiteral [.num 1]) "map" (some [(.algorithmExpr (alg ["n"] [] [] [(.binary .add (.param "n") (.param "v"))]))])), (.call (.resolve "if") [(.comparison (.param "x") [{ op := .eq, operand := (.num 1) }]), (.dotCall (.dotCall (.call (.resolve "Cap") [.param "v"]) "Arguments" none) "count" none), .num 7])])])) with requiredOwnerDepths := some [("v", some 0)] }] [(.call (.resolve "Cap") [(.call (.resolve "G") [.num 0])])])] [.resolve "P", (.call (.resolve "A") [.num 1]), .resolve "Q"])] [(.call (.resolve "F") [.num 1])]))
#guard obs hp_25m == "err localOnlyProperty"
#guard errorObs hp_25m == .matched (some { kind := "localOnlyProperty", names := ["Sub", "captured"], counts := [] })
#guard cacheEntries hp_25m "P" == some 1
#guard cacheEntries hp_25m "Q" == some 0
#guard cacheTotal hp_25m == some 1
#guard openConsumptions hp_25m == some []
#guard openReceiverConsumptions hp_25m == some []
#guard openInvocationReceiverConsumptions hp_25m == some ["A|R|Lib.Sub|exported@|Lib.Sub:Lib.Sub[captured(y)]@0"]
#guard openReceiverHeadConsumptions hp_25m == some []
#guard openReceiverHeadRepeats hp_25m == some []
#guard openPlainCallConsumptions hp_25m == some []
#guard openPlainRouteConsumptions hp_25m == some ["A|R|Lib.Sub|exported@|Lib.Sub:Lib.Sub[captured(y)]@0"]
#guard openInvokeCalleeConsumptions hp_25m == some []
#guard heldPlanEvents hp_25m == some []
-- R-1 early route, LEAN ONLY (openPlanRouteStates): each held plan's recorded route and VALUE state.
#guard openPlanRouteStates hp_25m == some ["R.Algorithm route=algorithm value=err localOnlyProperty"]

-- HP-25n: R-1 early route over a NAME receiver, correctly classified: S[L[7], 1, 7] in both engines
def hp_25n : Expr :=
  (.algorithmExpr (alg [] [] [privateProp "Cap" (algWithParameters [{ name := "r", kind := .metaRef }] [] [] [.param "r"]), privateProp "F" (alg ["y"] [(.dotCall (.resolve "Lib") "Sub" none)] [privateProp "Lib" (alg [] [] [{ (publicLocalProp "Sub" (.localCapturedAncestorParams ["y"]) (.alias none [] [publicProp "R" (alg [] [] [] [(.call (.resolve "Cap") [(.call (.resolve "Inc") [.num 1])])])] (.param "y") none false)) with requiredOwnerDepths := some [("y", some 1)] }] [.num 0]), { (privateLocalProp "A" (.localCapturedAncestorParams ["y"]) (.alias none [] [] ((.dotCall (.call (.resolve "Hold") [(.dotCall (.resolve "R") "Algorithm" (some [.num 5]))]) "Algorithm" none)))) with requiredOwnerDepths := some [("y", some 0)] }, { (privateLocalProp "P" (.localCapturedAncestorParams ["y"]) (alg [] [] [] [(.call (.resolve "A") [.num 0])])) with requiredOwnerDepths := some [("y", some 0)] }, { (privateLocalProp "Q" (.localCapturedAncestorParams ["y"]) (alg [] [] [] [(.binary .add (.index (.resolve "P") [.num 0]) (.num 0))])) with requiredOwnerDepths := some [("y", some 0)] }, privateProp "Inc" (alg ["x"] [] [] [(.binary .add (.param "x") (.num 1))]), privateProp "Hold" (alg ["v"] [] [{ (privateLocalProp "G" (.localCapturedAncestorParams ["v"]) (alg ["x"] [] [] [(.call (.resolve "if") [(.comparison (.param "x") [{ op := .eq, operand := (.num 0) }]), (.dotCall (.listLiteral [.num 1]) "map" (some [(.algorithmExpr (alg ["n"] [] [] [(.binary .add (.param "n") (.param "v"))]))])), (.call (.resolve "if") [(.comparison (.param "x") [{ op := .eq, operand := (.num 1) }]), (.dotCall (.dotCall (.call (.resolve "Cap") [.param "v"]) "Arguments" none) "count" none), .num 7])])])) with requiredOwnerDepths := some [("v", some 0)] }] [(.call (.resolve "Cap") [(.call (.resolve "G") [.num 0])])])] [.resolve "P", (.call (.resolve "A") [.num 1]), .resolve "Q"])] [(.call (.resolve "F") [.num 1])]))
#guard obs hp_25n == "ok raw=S[L[7], 1, 7] n=1"
#guard structural hp_25n == some "kl-struct-v1:4:n3:7e0l1:0,;n3:1e0s3:1,2,0,;"
#guard exposureAgrees hp_25n
#guard !exposureAgrees (eraseExposure hp_25n)
#guard cacheEntries hp_25n "P" == some 1
#guard cacheEntries hp_25n "Q" == some 1
#guard cacheEntries hp_25n "R" == some 1
#guard cacheTotal hp_25n == some 3
#guard openConsumptions hp_25n == some []
#guard openReceiverConsumptions hp_25n == some []
#guard openInvocationReceiverConsumptions hp_25n == some ["A|R|Lib.Sub|exported@|Lib.Sub:Lib.Sub[captured(y)]@0", "A|R|Lib.Sub|exported@|Lib.Sub:Lib.Sub[captured(y)]@0"]
#guard openReceiverHeadConsumptions hp_25n == some []
#guard openReceiverHeadRepeats hp_25n == some []
#guard openPlainCallConsumptions hp_25n == some []
#guard openPlainRouteConsumptions hp_25n == some ["A|R|Lib.Sub|exported@|Lib.Sub:Lib.Sub[captured(y)]@0"]
#guard openInvokeCalleeConsumptions hp_25n == some []
#guard heldPlanEvents hp_25n == some []
-- R-1 early route, LEAN ONLY (openPlanRouteStates): each held plan's recorded route and VALUE state.
#guard openPlanRouteStates hp_25n == some ["R.Algorithm route=algorithm value=ok"]

-- HP-25o: R-1 held member call W (ordinary source): A(1) selects Box.Mk attached; B(2)'s Q executes the held call and its own selection of Mk is refused
def hp_25o : Expr :=
  (.algorithmExpr (alg [] [] [privateProp "B" (.alias none [] [] ((.dotCall (.call (.resolve "F") [.num 1]) "Algorithm" none))), privateProp "A" (.alias none [] [] ((.dotCall (.call (.resolve "B") [.num 0]) "Algorithm" none))), privateProp "Cap" (algWithParameters [{ name := "r", kind := .metaRef }] [] [] [.param "r"]), privateProp "Hold" (alg ["v"] [] [{ (privateLocalProp "G" (.localCapturedAncestorParams ["v"]) (alg ["x"] [] [] [(.call (.resolve "if") [(.comparison (.param "x") [{ op := .eq, operand := (.num 0) }]), (.listLiteral [.param "v"]), (.dotCall (.dotCall (.call (.resolve "Cap") [.param "v"]) "Arguments" none) "count" none)])])) with requiredOwnerDepths := some [("v", some 0)] }] [(.call (.resolve "Cap") [(.call (.resolve "G") [.num 0])])]), privateProp "F" (alg ["y"] [] [privateProp "Box" (alg [] [] [{ (publicLocalProp "Mk" (.localCapturedAncestorParams ["y"]) (alg ["k"] [] [] [(.call (.resolve "if") [.boolLiteral true, (.binary .add (.param "k") (.num 1)), (.binary .add (.param "y") (.num 0))])])) with requiredOwnerDepths := some [("y", some 1)] }] []), privateProp "P" (alg [] [] [] [(.call (.resolve "A") [.num 0])]), privateProp "Q" (alg [] [] [] [(.index (.resolve "P") [.num 0])]), { (privateLocalProp "Sel" (.localCapturedAncestorParams ["y"]) (alg ["k"] [] [] [(.call (.resolve "if") [(.comparison (.param "k") [{ op := .eq, operand := (.num 0) }]), (.call (.resolve "Hold") [(.dotCall (.resolve "Box") "Mk" (some [.num 5]))]), (.call (.resolve "if") [(.comparison (.param "k") [{ op := .eq, operand := (.num 1) }]), .resolve "P", (.call (.resolve "if") [(.comparison (.param "k") [{ op := .eq, operand := (.num 2) }]), .resolve "Q", .num 7])])])])) with requiredOwnerDepths := some [("y", some 0)] }] [(.call (.resolve "Cap") [(.call (.resolve "Sel") [.num 0])])])] [(.call (.resolve "B") [.num 7]), (.call (.resolve "A") [.num 0]), (.call (.resolve "B") [.num 1]), (.call (.resolve "A") [.num 1]), (.call (.resolve "B") [.num 2])]))
#guard obs hp_25o == "err localOnlyProperty"
#guard errorObs hp_25o == .matched (some { kind := "localOnlyProperty", names := ["Mk", "captured"], counts := [] })
#guard exposureAgrees hp_25o
#guard !exposureAgrees (eraseExposure hp_25o)
#guard cacheEntries hp_25o "P" == some 1
#guard cacheEntries hp_25o "Q" == some 0
#guard cacheTotal hp_25o == some 1
#guard openConsumptions hp_25o == some []
#guard openReceiverConsumptions hp_25o == some []
#guard openInvocationReceiverConsumptions hp_25o == some []
#guard openReceiverHeadConsumptions hp_25o == some []
#guard openReceiverHeadRepeats hp_25o == some []
#guard openPlainCallConsumptions hp_25o == some []
#guard openPlainRouteConsumptions hp_25o == some []
#guard openInvokeCalleeConsumptions hp_25o == some []
#guard heldPlanEvents hp_25o == some ["Box.Mk#1 route attached ok [P=1]", "Box.Mk#1 exec served refused Mk [P=1]"]
#guard heldPlanConsumptions hp_25o == some []
-- R-1 early route, LEAN ONLY (openPlanRouteStates): each held plan's recorded route and VALUE state.
#guard openPlanRouteStates hp_25o == some ["Box.Mk route=call value=err localOnlyProperty"]

-- HP-25p: R-1 held member call WC1: without the early inspection (A(0) for A(1)) the first selection of Mk, under Q, is refused
def hp_25p : Expr :=
  (.algorithmExpr (alg [] [] [privateProp "B" (.alias none [] [] ((.dotCall (.call (.resolve "F") [.num 1]) "Algorithm" none))), privateProp "A" (.alias none [] [] ((.dotCall (.call (.resolve "B") [.num 0]) "Algorithm" none))), privateProp "Cap" (algWithParameters [{ name := "r", kind := .metaRef }] [] [] [.param "r"]), privateProp "Hold" (alg ["v"] [] [{ (privateLocalProp "G" (.localCapturedAncestorParams ["v"]) (alg ["x"] [] [] [(.call (.resolve "if") [(.comparison (.param "x") [{ op := .eq, operand := (.num 0) }]), (.listLiteral [.param "v"]), (.dotCall (.dotCall (.call (.resolve "Cap") [.param "v"]) "Arguments" none) "count" none)])])) with requiredOwnerDepths := some [("v", some 0)] }] [(.call (.resolve "Cap") [(.call (.resolve "G") [.num 0])])]), privateProp "F" (alg ["y"] [] [privateProp "Box" (alg [] [] [{ (publicLocalProp "Mk" (.localCapturedAncestorParams ["y"]) (alg ["k"] [] [] [(.call (.resolve "if") [.boolLiteral true, (.binary .add (.param "k") (.num 1)), (.binary .add (.param "y") (.num 0))])])) with requiredOwnerDepths := some [("y", some 1)] }] []), privateProp "P" (alg [] [] [] [(.call (.resolve "A") [.num 0])]), privateProp "Q" (alg [] [] [] [(.index (.resolve "P") [.num 0])]), { (privateLocalProp "Sel" (.localCapturedAncestorParams ["y"]) (alg ["k"] [] [] [(.call (.resolve "if") [(.comparison (.param "k") [{ op := .eq, operand := (.num 0) }]), (.call (.resolve "Hold") [(.dotCall (.resolve "Box") "Mk" (some [.num 5]))]), (.call (.resolve "if") [(.comparison (.param "k") [{ op := .eq, operand := (.num 1) }]), .resolve "P", (.call (.resolve "if") [(.comparison (.param "k") [{ op := .eq, operand := (.num 2) }]), .resolve "Q", .num 7])])])])) with requiredOwnerDepths := some [("y", some 0)] }] [(.call (.resolve "Cap") [(.call (.resolve "Sel") [.num 0])])])] [(.call (.resolve "B") [.num 7]), (.call (.resolve "A") [.num 0]), (.call (.resolve "B") [.num 1]), (.call (.resolve "A") [.num 0]), (.call (.resolve "B") [.num 2])]))
#guard obs hp_25p == "err localOnlyProperty"
#guard errorObs hp_25p == .matched (some { kind := "localOnlyProperty", names := ["Mk", "captured"], counts := [] })
#guard exposureAgrees hp_25p
#guard !exposureAgrees (eraseExposure hp_25p)
#guard cacheEntries hp_25p "P" == some 1
#guard cacheEntries hp_25p "Q" == some 0
#guard cacheTotal hp_25p == some 1
#guard openConsumptions hp_25p == some []
#guard openReceiverConsumptions hp_25p == some []
#guard openInvocationReceiverConsumptions hp_25p == some []
#guard openReceiverHeadConsumptions hp_25p == some []
#guard openReceiverHeadRepeats hp_25p == some []
#guard openPlainCallConsumptions hp_25p == some []
#guard openPlainRouteConsumptions hp_25p == some []
#guard openInvokeCalleeConsumptions hp_25p == some []
#guard heldPlanEvents hp_25p == some ["Box.Mk#1 route served refused Mk [P=1]"]
#guard heldPlanConsumptions hp_25p == some []
-- R-1 early route, LEAN ONLY (openPlanRouteStates): each held plan's recorded route and VALUE state.
#guard openPlanRouteStates hp_25p == some ["Box.Mk route=none value=err localOnlyProperty"]

-- HP-25q: R-1 held member call WC2: the final read B(1)[0] executes the held call attached and returns the value
def hp_25q : Expr :=
  (.algorithmExpr (alg [] [] [privateProp "B" (.alias none [] [] ((.dotCall (.call (.resolve "F") [.num 1]) "Algorithm" none))), privateProp "A" (.alias none [] [] ((.dotCall (.call (.resolve "B") [.num 0]) "Algorithm" none))), privateProp "Cap" (algWithParameters [{ name := "r", kind := .metaRef }] [] [] [.param "r"]), privateProp "Hold" (alg ["v"] [] [{ (privateLocalProp "G" (.localCapturedAncestorParams ["v"]) (alg ["x"] [] [] [(.call (.resolve "if") [(.comparison (.param "x") [{ op := .eq, operand := (.num 0) }]), (.listLiteral [.param "v"]), (.dotCall (.dotCall (.call (.resolve "Cap") [.param "v"]) "Arguments" none) "count" none)])])) with requiredOwnerDepths := some [("v", some 0)] }] [(.call (.resolve "Cap") [(.call (.resolve "G") [.num 0])])]), privateProp "F" (alg ["y"] [] [privateProp "Box" (alg [] [] [{ (publicLocalProp "Mk" (.localCapturedAncestorParams ["y"]) (alg ["k"] [] [] [(.call (.resolve "if") [.boolLiteral true, (.binary .add (.param "k") (.num 1)), (.binary .add (.param "y") (.num 0))])])) with requiredOwnerDepths := some [("y", some 1)] }] []), privateProp "P" (alg [] [] [] [(.call (.resolve "A") [.num 0])]), privateProp "Q" (alg [] [] [] [(.index (.resolve "P") [.num 0])]), { (privateLocalProp "Sel" (.localCapturedAncestorParams ["y"]) (alg ["k"] [] [] [(.call (.resolve "if") [(.comparison (.param "k") [{ op := .eq, operand := (.num 0) }]), (.call (.resolve "Hold") [(.dotCall (.resolve "Box") "Mk" (some [.num 5]))]), (.call (.resolve "if") [(.comparison (.param "k") [{ op := .eq, operand := (.num 1) }]), .resolve "P", (.call (.resolve "if") [(.comparison (.param "k") [{ op := .eq, operand := (.num 2) }]), .resolve "Q", .num 7])])])])) with requiredOwnerDepths := some [("y", some 0)] }] [(.call (.resolve "Cap") [(.call (.resolve "Sel") [.num 0])])])] [(.call (.resolve "B") [.num 7]), (.call (.resolve "A") [.num 0]), (.call (.resolve "B") [.num 1]), (.call (.resolve "A") [.num 1]), (.index (.call (.resolve "B") [.num 1]) [.num 0])]))
#guard obs hp_25q == "ok raw=S[7, L[6], L[6], 1, 6] n=5"
#guard structural hp_25q == some "kl-struct-v1:5:n3:7e0n3:6e0l1:1,;n3:1e0s5:0,2,2,3,1,;"
#guard exposureAgrees hp_25q
#guard !exposureAgrees (eraseExposure hp_25q)
#guard cacheEntries hp_25q "P" == some 1
#guard cacheEntries hp_25q "Q" == some 0
#guard cacheTotal hp_25q == some 1
#guard openConsumptions hp_25q == some []
#guard openReceiverConsumptions hp_25q == some []
#guard openInvocationReceiverConsumptions hp_25q == some []
#guard openReceiverHeadConsumptions hp_25q == some []
#guard openReceiverHeadRepeats hp_25q == some []
#guard openPlainCallConsumptions hp_25q == some []
#guard openPlainRouteConsumptions hp_25q == some []
#guard openInvokeCalleeConsumptions hp_25q == some []
#guard heldPlanEvents hp_25q == some ["Box.Mk#1 route attached ok [P=1]", "Box.Mk#1 exec attached ok [P=1]"]
#guard heldPlanConsumptions hp_25q == some []
-- R-1 early route, LEAN ONLY (openPlanRouteStates): each held plan's recorded route and VALUE state.
#guard openPlanRouteStates hp_25q == some ["Box.Mk route=call value=ok"]

-- HP-25r: R-1 held member call, repeated invocation: Invoke() runs the held call attached at A(1), then again under Q, refused at Mk
def hp_25r : Expr :=
  (.algorithmExpr (alg [] [] [privateProp "B" (.alias none [] [] ((.dotCall (.call (.resolve "F") [.num 1]) "Algorithm" none))), privateProp "A" (.alias none [] [] ((.dotCall (.call (.resolve "B") [.num 0]) "Algorithm" none))), privateProp "Cap" (algWithParameters [{ name := "r", kind := .metaRef }] [] [] [.param "r"]), privateProp "Hold" (alg ["v"] [] [{ (privateLocalProp "G" (.localCapturedAncestorParams ["v"]) (alg ["x"] [] [] [(.call (.resolve "if") [(.comparison (.param "x") [{ op := .eq, operand := (.num 0) }]), (.listLiteral [(.dotCall (.call (.resolve "Cap") [.param "v"]) "Invoke" (some []))]), (.dotCall (.call (.resolve "Cap") [.param "v"]) "Invoke" (some []))])])) with requiredOwnerDepths := some [("v", some 0)] }] [(.call (.resolve "Cap") [(.call (.resolve "G") [.num 0])])]), privateProp "F" (alg ["y"] [] [privateProp "Box" (alg [] [] [{ (publicLocalProp "Mk" (.localCapturedAncestorParams ["y"]) (alg ["k"] [] [] [(.call (.resolve "if") [.boolLiteral true, (.binary .add (.param "k") (.num 1)), (.binary .add (.param "y") (.num 0))])])) with requiredOwnerDepths := some [("y", some 1)] }] []), privateProp "P" (alg [] [] [] [(.call (.resolve "A") [.num 0])]), privateProp "Q" (alg [] [] [] [(.index (.resolve "P") [.num 0])]), { (privateLocalProp "Sel" (.localCapturedAncestorParams ["y"]) (alg ["k"] [] [] [(.call (.resolve "if") [(.comparison (.param "k") [{ op := .eq, operand := (.num 0) }]), (.call (.resolve "Hold") [(.dotCall (.resolve "Box") "Mk" (some [.num 5]))]), (.call (.resolve "if") [(.comparison (.param "k") [{ op := .eq, operand := (.num 1) }]), .resolve "P", (.call (.resolve "if") [(.comparison (.param "k") [{ op := .eq, operand := (.num 2) }]), .resolve "Q", .num 7])])])])) with requiredOwnerDepths := some [("y", some 0)] }] [(.call (.resolve "Cap") [(.call (.resolve "Sel") [.num 0])])])] [(.call (.resolve "B") [.num 7]), (.call (.resolve "A") [.num 0]), (.call (.resolve "B") [.num 1]), (.call (.resolve "A") [.num 1]), (.call (.resolve "B") [.num 2])]))
#guard obs hp_25r == "err localOnlyProperty"
#guard errorObs hp_25r == .matched (some { kind := "localOnlyProperty", names := ["Mk", "captured"], counts := [] })
#guard exposureAgrees hp_25r
#guard !exposureAgrees (eraseExposure hp_25r)
#guard cacheEntries hp_25r "P" == some 1
#guard cacheEntries hp_25r "Q" == some 0
#guard cacheTotal hp_25r == some 1
#guard openConsumptions hp_25r == some []
#guard openReceiverConsumptions hp_25r == some []
#guard openInvocationReceiverConsumptions hp_25r == some []
#guard openReceiverHeadConsumptions hp_25r == some []
#guard openReceiverHeadRepeats hp_25r == some []
#guard openPlainCallConsumptions hp_25r == some []
#guard openPlainRouteConsumptions hp_25r == some []
#guard openInvokeCalleeConsumptions hp_25r == some []
#guard heldPlanEvents hp_25r == some ["Box.Mk#1 route attached ok [P=1]", "Box.Mk#1 exec attached ok [P=1]", "Box.Mk#1 exec served refused Mk [P=1]"]
#guard heldPlanConsumptions hp_25r == some []
-- R-1 early route, LEAN ONLY (openPlanRouteStates): each held plan's recorded route and VALUE state.
#guard openPlanRouteStates hp_25r == some ["Box.Mk route=call value=suspended"]

-- HP-25s: R-1 held member call, repeated invocation control: both invocations attached return the value
def hp_25s : Expr :=
  (.algorithmExpr (alg [] [] [privateProp "B" (.alias none [] [] ((.dotCall (.call (.resolve "F") [.num 1]) "Algorithm" none))), privateProp "A" (.alias none [] [] ((.dotCall (.call (.resolve "B") [.num 0]) "Algorithm" none))), privateProp "Cap" (algWithParameters [{ name := "r", kind := .metaRef }] [] [] [.param "r"]), privateProp "Hold" (alg ["v"] [] [{ (privateLocalProp "G" (.localCapturedAncestorParams ["v"]) (alg ["x"] [] [] [(.call (.resolve "if") [(.comparison (.param "x") [{ op := .eq, operand := (.num 0) }]), (.listLiteral [(.dotCall (.call (.resolve "Cap") [.param "v"]) "Invoke" (some []))]), (.dotCall (.call (.resolve "Cap") [.param "v"]) "Invoke" (some []))])])) with requiredOwnerDepths := some [("v", some 0)] }] [(.call (.resolve "Cap") [(.call (.resolve "G") [.num 0])])]), privateProp "F" (alg ["y"] [] [privateProp "Box" (alg [] [] [{ (publicLocalProp "Mk" (.localCapturedAncestorParams ["y"]) (alg ["k"] [] [] [(.call (.resolve "if") [.boolLiteral true, (.binary .add (.param "k") (.num 1)), (.binary .add (.param "y") (.num 0))])])) with requiredOwnerDepths := some [("y", some 1)] }] []), privateProp "P" (alg [] [] [] [(.call (.resolve "A") [.num 0])]), privateProp "Q" (alg [] [] [] [(.index (.resolve "P") [.num 0])]), { (privateLocalProp "Sel" (.localCapturedAncestorParams ["y"]) (alg ["k"] [] [] [(.call (.resolve "if") [(.comparison (.param "k") [{ op := .eq, operand := (.num 0) }]), (.call (.resolve "Hold") [(.dotCall (.resolve "Box") "Mk" (some [.num 5]))]), (.call (.resolve "if") [(.comparison (.param "k") [{ op := .eq, operand := (.num 1) }]), .resolve "P", (.call (.resolve "if") [(.comparison (.param "k") [{ op := .eq, operand := (.num 2) }]), .resolve "Q", .num 7])])])])) with requiredOwnerDepths := some [("y", some 0)] }] [(.call (.resolve "Cap") [(.call (.resolve "Sel") [.num 0])])])] [(.call (.resolve "B") [.num 7]), (.call (.resolve "A") [.num 0]), (.call (.resolve "B") [.num 1]), (.call (.resolve "A") [.num 1]), (.index (.call (.resolve "B") [.num 1]) [.num 0])]))
#guard obs hp_25s == "ok raw=S[7, L[6], L[6], 6, 6] n=5"
#guard structural hp_25s == some "kl-struct-v1:4:n3:7e0n3:6e0l1:1,;s5:0,2,2,1,1,;"
#guard exposureAgrees hp_25s
#guard !exposureAgrees (eraseExposure hp_25s)
#guard cacheEntries hp_25s "P" == some 1
#guard cacheEntries hp_25s "Q" == some 0
#guard cacheTotal hp_25s == some 1
#guard openConsumptions hp_25s == some []
#guard openReceiverConsumptions hp_25s == some []
#guard openInvocationReceiverConsumptions hp_25s == some []
#guard openReceiverHeadConsumptions hp_25s == some []
#guard openReceiverHeadRepeats hp_25s == some []
#guard openPlainCallConsumptions hp_25s == some []
#guard openPlainRouteConsumptions hp_25s == some []
#guard openInvokeCalleeConsumptions hp_25s == some []
#guard heldPlanEvents hp_25s == some ["Box.Mk#1 route attached ok [P=1]", "Box.Mk#1 exec attached ok [P=1]", "Box.Mk#1 exec attached ok [P=1]", "Box.Mk#1 exec attached ok [P=1]"]
#guard heldPlanConsumptions hp_25s == some []
-- R-1 early route, LEAN ONLY (openPlanRouteStates): each held plan's recorded route and VALUE state.
#guard openPlanRouteStates hp_25s == some ["Box.Mk route=call value=suspended"]

-- HP-25t: R-1 held member call, repeated invocation through open Lib.Sub: each execution reads Box again, admitted at A(1), refused at Sub under Q
def hp_25t : Expr :=
  (.algorithmExpr (alg [] [] [privateProp "B" (.alias none [] [] ((.dotCall (.call (.resolve "F") [.num 1]) "Algorithm" none))), privateProp "A" (.alias none [] [] ((.dotCall (.call (.resolve "B") [.num 0]) "Algorithm" none))), privateProp "Cap" (algWithParameters [{ name := "r", kind := .metaRef }] [] [] [.param "r"]), privateProp "Hold" (alg ["v"] [] [{ (privateLocalProp "G" (.localCapturedAncestorParams ["v"]) (alg ["x"] [] [] [(.call (.resolve "if") [(.comparison (.param "x") [{ op := .eq, operand := (.num 0) }]), (.listLiteral [(.dotCall (.call (.resolve "Cap") [.param "v"]) "Invoke" (some []))]), (.dotCall (.call (.resolve "Cap") [.param "v"]) "Invoke" (some []))])])) with requiredOwnerDepths := some [("v", some 0)] }] [(.call (.resolve "Cap") [(.call (.resolve "G") [.num 0])])]), privateProp "F" (alg ["y"] [(.dotCall (.resolve "Lib") "Sub" none)] [privateProp "Lib" (alg [] [] [{ (publicLocalProp "Sub" (.localCapturedAncestorParams ["y"]) (.alias none [] [publicProp "Box" (alg [] [] [publicProp "Mk" (alg ["k"] [] [] [(.binary .add (.param "k") (.num 1))])] [])] (.param "y") none false)) with requiredOwnerDepths := some [("y", some 1)] }] [.num 0]), privateProp "P" (alg [] [] [] [(.call (.resolve "A") [.num 0])]), privateProp "Q" (alg [] [] [] [(.index (.resolve "P") [.num 0])]), { (privateLocalProp "Sel" (.localCapturedAncestorParams ["y"]) (alg ["k"] [] [] [(.call (.resolve "if") [(.comparison (.param "k") [{ op := .eq, operand := (.num 0) }]), (.call (.resolve "Hold") [(.dotCall (.resolve "Box") "Mk" (some [.num 5]))]), (.call (.resolve "if") [(.comparison (.param "k") [{ op := .eq, operand := (.num 1) }]), .resolve "P", (.call (.resolve "if") [(.comparison (.param "k") [{ op := .eq, operand := (.num 2) }]), .resolve "Q", .num 7])])])])) with requiredOwnerDepths := some [("y", some 0)] }] [(.call (.resolve "Cap") [(.call (.resolve "Sel") [.num 0])])])] [(.call (.resolve "B") [.num 7]), (.call (.resolve "A") [.num 0]), (.call (.resolve "B") [.num 1]), (.call (.resolve "A") [.num 1]), (.call (.resolve "B") [.num 2])]))
#guard obs hp_25t == "err localOnlyProperty"
#guard errorObs hp_25t == .matched (some { kind := "localOnlyProperty", names := ["Sub", "captured"], counts := [] })
#guard exposureAgrees hp_25t
#guard !exposureAgrees (eraseExposure hp_25t)
#guard cacheEntries hp_25t "P" == some 1
#guard cacheEntries hp_25t "Q" == some 0
#guard cacheTotal hp_25t == some 1
#guard openConsumptions hp_25t == some []
#guard openReceiverConsumptions hp_25t == some []
#guard openInvocationReceiverConsumptions hp_25t == some []
#guard openReceiverHeadConsumptions hp_25t == some []
#guard openReceiverHeadRepeats hp_25t == some []
#guard openPlainCallConsumptions hp_25t == some []
#guard openPlainRouteConsumptions hp_25t == some ["A|Box|Lib.Sub|exported@|Lib.Sub:Lib.Sub[captured(y)]@0"]
#guard openInvokeCalleeConsumptions hp_25t == some []
#guard heldPlanEvents hp_25t == some ["Box.Mk#1 route attached ok [P=1]", "Box.Mk#1 exec attached ok [P=1]", "Box.Mk#1 exec served refused Sub [P=1]"]
#guard heldPlanConsumptions hp_25t == some ["Box.Mk#1 route|A|Box|Lib.Sub|exported@|Lib.Sub:Lib.Sub[captured(y)]@0", "Box.Mk#1 exec|A|Box|Lib.Sub|exported@|Lib.Sub:Lib.Sub[captured(y)]@0", "Box.Mk#1 exec|A|Box|Lib.Sub|exported@|Lib.Sub:Lib.Sub[captured(y)]@0"]
-- R-1 early route, LEAN ONLY (openPlanRouteStates): each held plan's recorded route and VALUE state.
#guard openPlanRouteStates hp_25t == some ["Box.Mk route=call value=suspended"]

-- HP-25u: R-1 held member call WC4: A(1) selects Box.Mk attached before B(1); P's exported evaluation then reuses A's retained binding, which recorded Mk's read of F(1)'s y, and is refused [A, exported, namedAliasReuse] before any publication
def hp_25u : Expr :=
  (.algorithmExpr (alg [] [] [privateProp "B" (.alias none [] [] ((.dotCall (.call (.resolve "F") [.num 1]) "Algorithm" none))), privateProp "A" (.alias none [] [] ((.dotCall (.call (.resolve "B") [.num 0]) "Algorithm" none))), privateProp "Cap" (algWithParameters [{ name := "r", kind := .metaRef }] [] [] [.param "r"]), privateProp "Hold" (alg ["v"] [] [{ (privateLocalProp "G" (.localCapturedAncestorParams ["v"]) (alg ["x"] [] [] [(.call (.resolve "if") [(.comparison (.param "x") [{ op := .eq, operand := (.num 0) }]), (.listLiteral [.param "v"]), (.dotCall (.dotCall (.call (.resolve "Cap") [.param "v"]) "Arguments" none) "count" none)])])) with requiredOwnerDepths := some [("v", some 0)] }] [(.call (.resolve "Cap") [(.call (.resolve "G") [.num 0])])]), privateProp "F" (alg ["y"] [] [privateProp "Box" (alg [] [] [{ (publicLocalProp "Mk" (.localCapturedAncestorParams ["y"]) (alg ["k"] [] [] [(.call (.resolve "if") [.boolLiteral true, (.binary .add (.param "k") (.num 1)), (.binary .add (.param "y") (.num 0))])])) with requiredOwnerDepths := some [("y", some 1)] }] []), privateProp "P" (alg [] [] [] [(.call (.resolve "A") [.num 0])]), privateProp "Q" (alg [] [] [] [(.index (.resolve "P") [.num 0])]), { (privateLocalProp "Sel" (.localCapturedAncestorParams ["y"]) (alg ["k"] [] [] [(.call (.resolve "if") [(.comparison (.param "k") [{ op := .eq, operand := (.num 0) }]), (.call (.resolve "Hold") [(.dotCall (.resolve "Box") "Mk" (some [.num 5]))]), (.call (.resolve "if") [(.comparison (.param "k") [{ op := .eq, operand := (.num 1) }]), .resolve "P", (.call (.resolve "if") [(.comparison (.param "k") [{ op := .eq, operand := (.num 2) }]), .resolve "Q", .num 7])])])])) with requiredOwnerDepths := some [("y", some 0)] }] [(.call (.resolve "Cap") [(.call (.resolve "Sel") [.num 0])])])] [(.call (.resolve "B") [.num 7]), (.call (.resolve "A") [.num 0]), (.call (.resolve "A") [.num 1]), (.call (.resolve "B") [.num 1]), (.call (.resolve "B") [.num 2])]))
#guard obs hp_25u == "err localOnlyProperty"
#guard errorObs hp_25u == .matched (some { kind := "localOnlyProperty", names := ["A", "exported", "namedAliasReuse"], counts := [] })
#guard exposureAgrees hp_25u
#guard !exposureAgrees (eraseExposure hp_25u)
#guard cacheEntries hp_25u "P" == some 0
#guard cacheEntries hp_25u "Q" == some 0
#guard cacheTotal hp_25u == some 0
#guard openConsumptions hp_25u == some []
#guard openReceiverConsumptions hp_25u == some []
#guard openInvocationReceiverConsumptions hp_25u == some []
#guard openReceiverHeadConsumptions hp_25u == some []
#guard openReceiverHeadRepeats hp_25u == some []
#guard openPlainCallConsumptions hp_25u == some []
#guard openPlainRouteConsumptions hp_25u == some []
#guard openInvokeCalleeConsumptions hp_25u == some []
#guard heldPlanEvents hp_25u == some ["Box.Mk#1 route attached ok []"]
#guard heldPlanConsumptions hp_25u == some []
-- R-1 early route, LEAN ONLY (openPlanRouteStates): each held plan's recorded route and VALUE state.
#guard openPlanRouteStates hp_25u == some ["Box.Mk route=call value=suspended"]

-- HP-25v: R-1 two held plans of identical text in one context: the first's route at A(1), the second's route and execution attached at B(1)[1], the first's execution under Q refused at Mk
def hp_25v : Expr :=
  (.algorithmExpr (alg [] [] [privateProp "B" (.alias none [] [] ((.dotCall (.call (.resolve "F") [.num 1]) "Algorithm" none))), privateProp "A" (.alias none [] [] ((.dotCall (.call (.resolve "B") [.num 0]) "Algorithm" none))), privateProp "Cap" (algWithParameters [{ name := "r", kind := .metaRef }] [] [] [.param "r"]), privateProp "Hold" (alg ["v", "w"] [] [{ (privateLocalProp "G" (.localCapturedAncestorParams ["v", "w"]) (alg ["x"] [] [] [(.call (.resolve "if") [(.comparison (.param "x") [{ op := .eq, operand := (.num 0) }]), (.listLiteral [.param "v", .param "w"]), (.dotCall (.dotCall (.call (.resolve "Cap") [.param "v"]) "Arguments" none) "count" none)])])) with requiredOwnerDepths := some [("v", some 0), ("w", some 0)] }] [(.call (.resolve "Cap") [(.call (.resolve "G") [.num 0])])]), privateProp "F" (alg ["y"] [] [privateProp "Box" (alg [] [] [{ (publicLocalProp "Mk" (.localCapturedAncestorParams ["y"]) (alg ["k"] [] [] [(.call (.resolve "if") [.boolLiteral true, (.binary .add (.param "k") (.num 1)), (.binary .add (.param "y") (.num 0))])])) with requiredOwnerDepths := some [("y", some 1)] }] []), privateProp "P" (alg [] [] [] [(.call (.resolve "A") [.num 0])]), privateProp "Q" (alg [] [] [] [(.index (.resolve "P") [.num 0])]), { (privateLocalProp "Sel" (.localCapturedAncestorParams ["y"]) (alg ["k"] [] [] [(.call (.resolve "if") [(.comparison (.param "k") [{ op := .eq, operand := (.num 0) }]), (.call (.resolve "Hold") [(.dotCall (.resolve "Box") "Mk" (some [.num 5])), (.dotCall (.resolve "Box") "Mk" (some [.num 5]))]), (.call (.resolve "if") [(.comparison (.param "k") [{ op := .eq, operand := (.num 1) }]), .resolve "P", (.call (.resolve "if") [(.comparison (.param "k") [{ op := .eq, operand := (.num 2) }]), .resolve "Q", .num 7])])])])) with requiredOwnerDepths := some [("y", some 0)] }] [(.call (.resolve "Cap") [(.call (.resolve "Sel") [.num 0])])])] [(.call (.resolve "B") [.num 7]), (.call (.resolve "A") [.num 0]), (.call (.resolve "B") [.num 1]), (.call (.resolve "A") [.num 1]), (.index (.call (.resolve "B") [.num 1]) [.num 1]), (.call (.resolve "B") [.num 2])]))
#guard obs hp_25v == "err localOnlyProperty"
#guard errorObs hp_25v == .matched (some { kind := "localOnlyProperty", names := ["Mk", "captured"], counts := [] })
#guard exposureAgrees hp_25v
#guard !exposureAgrees (eraseExposure hp_25v)
#guard cacheEntries hp_25v "P" == some 1
#guard cacheEntries hp_25v "Q" == some 0
#guard cacheTotal hp_25v == some 1
#guard openConsumptions hp_25v == some []
#guard openReceiverConsumptions hp_25v == some []
#guard openInvocationReceiverConsumptions hp_25v == some []
#guard openReceiverHeadConsumptions hp_25v == some []
#guard openReceiverHeadRepeats hp_25v == some []
#guard openPlainCallConsumptions hp_25v == some []
#guard openPlainRouteConsumptions hp_25v == some []
#guard openInvokeCalleeConsumptions hp_25v == some []
#guard heldPlanEvents hp_25v == some ["Box.Mk#1 route attached ok [P=1]", "Box.Mk#2 route attached ok [P=1]", "Box.Mk#2 exec attached ok [P=1]", "Box.Mk#1 exec served refused Mk [P=1]"]
#guard heldPlanConsumptions hp_25v == some []
#guard heldPlanEventsWith false hp_25v == none
-- R-1 early route, LEAN ONLY (openPlanRouteStates): each held plan's recorded route and VALUE state.
#guard openPlanRouteStates hp_25v == some ["Box.Mk route=call value=err localOnlyProperty", "Box.Mk route=call value=ok"]

-- HP-25w: R-1 two held plans of identical text in one context through open Lib.Sub: the same four decisions each consume Box's selection; the first's execution under Q is refused at Sub
def hp_25w : Expr :=
  (.algorithmExpr (alg [] [] [privateProp "B" (.alias none [] [] ((.dotCall (.call (.resolve "F") [.num 1]) "Algorithm" none))), privateProp "A" (.alias none [] [] ((.dotCall (.call (.resolve "B") [.num 0]) "Algorithm" none))), privateProp "Cap" (algWithParameters [{ name := "r", kind := .metaRef }] [] [] [.param "r"]), privateProp "Hold" (alg ["v", "w"] [] [{ (privateLocalProp "G" (.localCapturedAncestorParams ["v", "w"]) (alg ["x"] [] [] [(.call (.resolve "if") [(.comparison (.param "x") [{ op := .eq, operand := (.num 0) }]), (.listLiteral [.param "v", .param "w"]), (.dotCall (.dotCall (.call (.resolve "Cap") [.param "v"]) "Arguments" none) "count" none)])])) with requiredOwnerDepths := some [("v", some 0), ("w", some 0)] }] [(.call (.resolve "Cap") [(.call (.resolve "G") [.num 0])])]), privateProp "F" (alg ["y"] [(.dotCall (.resolve "Lib") "Sub" none)] [privateProp "Lib" (alg [] [] [{ (publicLocalProp "Sub" (.localCapturedAncestorParams ["y"]) (.alias none [] [publicProp "Box" (alg [] [] [publicProp "Mk" (alg ["k"] [] [] [(.binary .add (.param "k") (.num 1))])] [])] (.param "y") none false)) with requiredOwnerDepths := some [("y", some 1)] }] [.num 0]), privateProp "P" (alg [] [] [] [(.call (.resolve "A") [.num 0])]), privateProp "Q" (alg [] [] [] [(.index (.resolve "P") [.num 0])]), { (privateLocalProp "Sel" (.localCapturedAncestorParams ["y"]) (alg ["k"] [] [] [(.call (.resolve "if") [(.comparison (.param "k") [{ op := .eq, operand := (.num 0) }]), (.call (.resolve "Hold") [(.dotCall (.resolve "Box") "Mk" (some [.num 5])), (.dotCall (.resolve "Box") "Mk" (some [.num 5]))]), (.call (.resolve "if") [(.comparison (.param "k") [{ op := .eq, operand := (.num 1) }]), .resolve "P", (.call (.resolve "if") [(.comparison (.param "k") [{ op := .eq, operand := (.num 2) }]), .resolve "Q", .num 7])])])])) with requiredOwnerDepths := some [("y", some 0)] }] [(.call (.resolve "Cap") [(.call (.resolve "Sel") [.num 0])])])] [(.call (.resolve "B") [.num 7]), (.call (.resolve "A") [.num 0]), (.call (.resolve "B") [.num 1]), (.call (.resolve "A") [.num 1]), (.index (.call (.resolve "B") [.num 1]) [.num 1]), (.call (.resolve "B") [.num 2])]))
#guard obs hp_25w == "err localOnlyProperty"
#guard errorObs hp_25w == .matched (some { kind := "localOnlyProperty", names := ["Sub", "captured"], counts := [] })
#guard exposureAgrees hp_25w
#guard !exposureAgrees (eraseExposure hp_25w)
#guard cacheEntries hp_25w "P" == some 1
#guard cacheEntries hp_25w "Q" == some 0
#guard cacheTotal hp_25w == some 1
#guard openConsumptions hp_25w == some []
#guard openReceiverConsumptions hp_25w == some []
#guard openInvocationReceiverConsumptions hp_25w == some []
#guard openReceiverHeadConsumptions hp_25w == some []
#guard openReceiverHeadRepeats hp_25w == some []
#guard openPlainCallConsumptions hp_25w == some []
#guard openPlainRouteConsumptions hp_25w == some ["A|Box|Lib.Sub|exported@|Lib.Sub:Lib.Sub[captured(y)]@0", "A|Box|Lib.Sub|exported@|Lib.Sub:Lib.Sub[captured(y)]@0"]
#guard openInvokeCalleeConsumptions hp_25w == some []
#guard heldPlanEvents hp_25w == some ["Box.Mk#1 route attached ok [P=1]", "Box.Mk#2 route attached ok [P=1]", "Box.Mk#2 exec attached ok [P=1]", "Box.Mk#1 exec served refused Sub [P=1]"]
#guard heldPlanConsumptions hp_25w == some ["Box.Mk#1 route|A|Box|Lib.Sub|exported@|Lib.Sub:Lib.Sub[captured(y)]@0", "Box.Mk#2 route|A|Box|Lib.Sub|exported@|Lib.Sub:Lib.Sub[captured(y)]@0", "Box.Mk#2 exec|A|Box|Lib.Sub|exported@|Lib.Sub:Lib.Sub[captured(y)]@0", "Box.Mk#1 exec|A|Box|Lib.Sub|exported@|Lib.Sub:Lib.Sub[captured(y)]@0"]
#guard heldPlanEventsWith false hp_25w == none
-- R-1 early route, LEAN ONLY (openPlanRouteStates): each held plan's recorded route and VALUE state.
#guard openPlanRouteStates hp_25w == some ["Box.Mk route=call value=err localOnlyProperty", "Box.Mk route=call value=ok"]

-- HP-25x: R-1 held member call through F's own member Box beside an ordinary read of an opened Box in A's computation: the route, the callee projection and the execution under Q, refused at Mk, own no consumption
def hp_25x : Expr :=
  (.algorithmExpr (alg [] [] [privateProp "B" (.alias none [] [] ((.dotCall (.call (.resolve "F") [.num 1]) "Algorithm" none))), privateProp "A" (.alias none [] [] ((.dotCall (.call (.resolve "B") [.num 0]) "Algorithm" none))), privateProp "Cap" (algWithParameters [{ name := "r", kind := .metaRef }] [] [] [.param "r"]), privateProp "Z" (alg ["t"] [(.dotCall (.resolve "Lib") "Sub" none)] [privateProp "Lib" (alg [] [] [publicProp "Sub" (alg [] [] [publicProp "Box" (alg [] [] [publicProp "Mk" (alg ["k"] [] [] [(.binary .add (.param "k") (.num 1))])] [])] [.num 0])] [.num 0])] [(.binary .sub (.binary .sub (.dotCall (.resolve "Box") "Mk" (some [.param "t"])) (.param "t")) (.num 1))]), privateProp "Hold" (alg ["v"] [] [{ (privateLocalProp "G" (.localCapturedAncestorParams ["v"]) (alg ["x"] [] [] [(.call (.resolve "if") [(.comparison (.param "x") [{ op := .eq, operand := (.num 0) }]), (.listLiteral [.param "v"]), (.dotCall (.call (.resolve "Cap") [.param "v"]) "Algorithm" (some [.num 5]))])])) with requiredOwnerDepths := some [("v", some 0)] }] [(.call (.resolve "Cap") [(.call (.resolve "G") [.num 0])])]), privateProp "F" (alg ["y"] [] [privateProp "Box" (alg [] [] [{ (publicLocalProp "Mk" (.localCapturedAncestorParams ["y"]) (alg ["k"] [] [] [(.call (.resolve "if") [.boolLiteral true, (.binary .add (.param "k") (.num 1)), (.binary .add (.param "y") (.num 0))])])) with requiredOwnerDepths := some [("y", some 1)] }] []), privateProp "P" (alg [] [] [] [(.call (.resolve "A") [.num 0])]), privateProp "Q" (alg [] [] [] [(.index (.resolve "P") [.num 0])]), { (privateLocalProp "Sel" (.localCapturedAncestorParams ["y"]) (alg ["k"] [] [] [(.call (.resolve "if") [(.comparison (.param "k") [{ op := .eq, operand := (.call (.resolve "Z") [.num 0]) }]), (.call (.resolve "Hold") [(.dotCall (.resolve "Box") "Mk" (some [.num 5]))]), (.call (.resolve "if") [(.comparison (.param "k") [{ op := .eq, operand := (.num 1) }]), .resolve "P", (.call (.resolve "if") [(.comparison (.param "k") [{ op := .eq, operand := (.num 2) }]), .resolve "Q", .num 7])])])])) with requiredOwnerDepths := some [("y", some 0)] }] [(.call (.resolve "Cap") [(.call (.resolve "Sel") [.num 0])])])] [(.call (.resolve "B") [.num 7]), (.call (.resolve "A") [.num 0]), (.call (.resolve "B") [.num 1]), (.call (.resolve "A") [.num 1]), (.call (.resolve "B") [.num 2])]))
#guard obs hp_25x == "err localOnlyProperty"
#guard errorObs hp_25x == .matched (some { kind := "localOnlyProperty", names := ["Mk", "captured"], counts := [] })
#guard exposureAgrees hp_25x
#guard !exposureAgrees (eraseExposure hp_25x)
#guard cacheEntries hp_25x "P" == some 1
#guard cacheEntries hp_25x "Q" == some 0
#guard cacheTotal hp_25x == some 1
-- C# also consumed 1 open selection(s) inside a retained cell's computation at another site, which these guards do not compare (OpenConsumptionTrace).
#guard openConsumptions hp_25x == some []
#guard openReceiverConsumptions hp_25x == some []
#guard openInvocationReceiverConsumptions hp_25x == some []
#guard openReceiverHeadConsumptions hp_25x == some []
#guard openReceiverHeadRepeats hp_25x == some []
#guard openPlainCallConsumptions hp_25x == some []
#guard openPlainRouteConsumptions hp_25x == some []
#guard openInvokeCalleeConsumptions hp_25x == some []
#guard heldPlanEvents hp_25x == some ["Box.Mk#1 route attached ok [P=1]", "Box.Mk#1 callee attached ok [P=1]", "Box.Mk#1 exec served refused Mk [P=1]"]
#guard heldPlanConsumptions hp_25x == some []

-- HP-26a: R-1 receiver head through a prefix: the route of Lib.Box.Mk(0) resolves the path from Lib through open Pkg.Sub, cold, with the step Sub
def hp_26a : Expr :=
  (.algorithmExpr (alg [] [] [privateProp "Cap" (algWithParameters [{ name := "r", kind := .metaRef }] [] [] [.param "r"]), privateProp "F" (alg ["y"] [(.dotCall (.resolve "Pkg") "Sub" none)] [privateProp "Pkg" (alg [] [] [{ (publicLocalProp "Sub" (.localCapturedAncestorParams ["y"]) (.alias none [] [publicProp "Lib" (alg [] [] [publicProp "Box" (alg [] [] [publicProp "Mk" (alg ["k"] [] [] [(.call (.resolve "Cap") [(.call (.resolve "Inc") [.param "k"])])])] [])] [])] (.param "y") none false)) with requiredOwnerDepths := some [("y", some 1)] }] [.num 0]), { (privateLocalProp "A" (.localCapturedAncestorParams ["y"]) (.alias none [] [] ((.dotCall (.dotCall (.dotCall (.resolve "Lib") "Box" none) "Mk" (some [.num 0])) "Algorithm" none)))) with requiredOwnerDepths := some [("y", some 0)] }, { (privateLocalProp "P" (.localCapturedAncestorParams ["y"]) (alg [] [] [] [(.binary .add (.call (.resolve "A") [.num 5]) (.num 0))])) with requiredOwnerDepths := some [("y", some 0)] }, privateProp "Inc" (alg ["x"] [] [] [(.binary .add (.param "x") (.num 1))])] [(.call (.resolve "A") [.num 5]), .resolve "P"])] [(.call (.resolve "F") [.num 1])]))
#guard obs hp_26a == "ok raw=S[6, 6] n=1"
#guard structural hp_26a == some "kl-struct-v1:2:n3:6e0s2:0,0,;"
#guard exposureAgrees hp_26a
#guard !exposureAgrees (eraseExposure hp_26a)
#guard cacheEntries hp_26a "P" == some 1
#guard cacheTotal hp_26a == some 1
#guard openConsumptions hp_26a == some []
#guard openReceiverConsumptions hp_26a == some []
#guard openInvocationReceiverConsumptions hp_26a == some []
#guard openReceiverHeadConsumptions hp_26a == some ["A|Lib|Pkg.Sub|exported@|Pkg.Sub:Pkg.Sub[captured(y)]@0"]
#guard openReceiverHeadRepeats hp_26a == some ["A|Lib|Pkg.Sub|exported@|Pkg.Sub:Pkg.Sub[captured(y)]@0"]
#guard openPlainCallConsumptions hp_26a == some []
#guard openPlainRouteConsumptions hp_26a == some []
#guard openInvokeCalleeConsumptions hp_26a == some []
#guard heldPlanEvents hp_26a == some []

-- HP-26b: R-1 receiver head through a prefix: the falsely exported sibling establishes the cell, refused at the head's step Sub
def hp_26b : Expr :=
  (.algorithmExpr (alg [] [] [privateProp "Cap" (algWithParameters [{ name := "r", kind := .metaRef }] [] [] [.param "r"]), privateProp "F" (alg ["y"] [(.dotCall (.resolve "Pkg") "Sub" none)] [privateProp "Pkg" (alg [] [] [{ (publicLocalProp "Sub" (.localCapturedAncestorParams ["y"]) (.alias none [] [publicProp "Lib" (alg [] [] [publicProp "Box" (alg [] [] [publicProp "Mk" (alg ["k"] [] [] [(.call (.resolve "Cap") [(.call (.resolve "Inc") [.param "k"])])])] [])] [])] (.param "y") none false)) with requiredOwnerDepths := some [("y", some 1)] }] [.num 0]), { (privateLocalProp "A" (.localCapturedAncestorParams ["y"]) (.alias none [] [] ((.dotCall (.dotCall (.dotCall (.resolve "Lib") "Box" none) "Mk" (some [.num 0])) "Algorithm" none)))) with requiredOwnerDepths := some [("y", some 0)] }, privateProp "P" (alg [] [] [] [(.binary .add (.call (.resolve "A") [.num 5]) (.num 0))]), privateProp "Inc" (alg ["x"] [] [] [(.binary .add (.param "x") (.num 1))])] [.resolve "P", (.call (.resolve "A") [.num 5])])] [(.call (.resolve "F") [.num 1])]))
#guard obs hp_26b == "err localOnlyProperty"
#guard errorObs hp_26b == .matched (some { kind := "localOnlyProperty", names := ["Sub", "captured"], counts := [] })
#guard cacheEntries hp_26b "P" == some 0
#guard cacheTotal hp_26b == some 0
#guard openConsumptions hp_26b == some []
#guard openReceiverConsumptions hp_26b == some []
#guard openInvocationReceiverConsumptions hp_26b == some []
#guard openReceiverHeadConsumptions hp_26b == some ["A|Lib|Pkg.Sub|exported@|Pkg.Sub:Pkg.Sub[captured(y)]@0"]
#guard openReceiverHeadRepeats hp_26b == some []
#guard openPlainCallConsumptions hp_26b == some []
#guard openPlainRouteConsumptions hp_26b == some []
#guard openInvokeCalleeConsumptions hp_26b == some []
#guard heldPlanEvents hp_26b == some []

-- HP-26c: R-1 receiver heads through prefixes: Both(f, g) invokes g first, so Kit.Tool.Mk2(k)'s route (Sel's level) resolves its head before Lib.Box.Mk(k)'s (Sel's level, then F's)
def hp_26c : Expr :=
  (.algorithmExpr (alg [] [] [privateProp "Cap" (algWithParameters [{ name := "r", kind := .metaRef }] [] [] [.param "r"]), privateProp "F" (alg ["y"] [(.dotCall (.resolve "Pkg") "Sub" none)] [privateProp "Pkg" (alg [] [] [{ (publicLocalProp "Sub" (.localCapturedAncestorParams ["y"]) (.alias none [] [publicProp "Lib" (alg [] [] [publicProp "Box" (alg [] [] [publicProp "Mk" (alg ["k"] [] [] [(.call (.resolve "Cap") [(.call (.resolve "Inc") [.param "k"])])])] [])] [])] (.param "y") none false)) with requiredOwnerDepths := some [("y", some 1)] }] [.num 0]), { (privateLocalProp "A" (.localCapturedAncestorParams ["y"]) (.alias none [] [] ((.dotCall (.call (.resolve "Sel") [.num 0]) "Algorithm" none)))) with requiredOwnerDepths := some [("y", some 0)] }, { (privateLocalProp "P" (.localCapturedAncestorParams ["y"]) (alg [] [] [] [(.binary .add (.call (.resolve "A") [.num 5]) (.num 0))])) with requiredOwnerDepths := some [("y", some 0)] }, privateProp "Inc" (alg ["x"] [] [] [(.binary .add (.param "x") (.num 1))]), privateProp "Dec" (alg ["x"] [] [] [(.binary .sub (.param "x") (.num 1))]), privateProp "Both" (alg ["f", "g"] [] [] [(.call (.resolve "if") [(.comparison (.binary .add (.call (.param "g") [.num 0]) (.call (.param "f") [.num 0])) [{ op := .gt, operand := (.num 0) }]), (.call (.resolve "Cap") [(.call (.resolve "Inc") [.num 0])]), (.call (.resolve "Cap") [(.call (.resolve "Dec") [.num 0])])])]), { (privateLocalProp "Sel" (.localCapturedAncestorParams ["y"]) (alg ["k"] [(.dotCall (.resolve "Lib2") "Inner" none)] [privateProp "Lib2" (alg [] [] [{ (publicLocalProp "Inner" (.localCapturedAncestorParams ["k"]) (.alias none [] [publicProp "Kit" (alg [] [] [publicProp "Tool" (alg [] [] [publicProp "Mk2" (alg ["j"] [] [] [(.call (.resolve "Cap") [(.call (.resolve "Dec") [.param "j"])])])] [])] [])] (.param "k") none false)) with requiredOwnerDepths := some [("k", some 1)] }] [.num 0])] [(.call (.resolve "Both") [(.dotCall (.dotCall (.dotCall (.resolve "Lib") "Box" none) "Mk" (some [.param "k"])) "Algorithm" none), (.dotCall (.dotCall (.dotCall (.resolve "Kit") "Tool" none) "Mk2" (some [.param "k"])) "Algorithm" none)])])) with requiredOwnerDepths := some [("y", some 0)] }] [(.call (.resolve "A") [.num 5]), .resolve "P"])] [(.call (.resolve "F") [.num 1])]))
#guard obs hp_26c == "ok raw=S[4, 4] n=1"
#guard structural hp_26c == some "kl-struct-v1:2:n3:4e0s2:0,0,;"
#guard exposureAgrees hp_26c
#guard !exposureAgrees (eraseExposure hp_26c)
#guard cacheEntries hp_26c "P" == some 1
#guard cacheTotal hp_26c == some 1
#guard openConsumptions hp_26c == some []
#guard openReceiverConsumptions hp_26c == some []
#guard openInvocationReceiverConsumptions hp_26c == some []
#guard openReceiverHeadConsumptions hp_26c == some ["A|Kit|Lib2.Inner|exported@|Lib2.Inner:Lib2.Inner[captured(k)]@1", "A|Lib|Pkg.Sub|exported@|Lib2.Inner:Lib2.Inner[captured(k)]@1;Pkg.Sub:Pkg.Sub[captured(y)]@0"]
#guard openReceiverHeadRepeats hp_26c == some ["A|Kit|Lib2.Inner|exported@|Lib2.Inner:Lib2.Inner[captured(k)]@1", "A|Lib|Pkg.Sub|exported@|Lib2.Inner:Lib2.Inner[captured(k)]@1;Pkg.Sub:Pkg.Sub[captured(y)]@0"]
#guard openPlainCallConsumptions hp_26c == some []
#guard openPlainRouteConsumptions hp_26c == some []
#guard openInvokeCalleeConsumptions hp_26c == some []
#guard heldPlanEvents hp_26c == some []

-- HP-26d: R-1 receiver heads through prefixes: two links over Lib.Box.Mk(k), two head lookups with equal evidence
def hp_26d : Expr :=
  (.algorithmExpr (alg [] [] [privateProp "Cap" (algWithParameters [{ name := "r", kind := .metaRef }] [] [] [.param "r"]), privateProp "F" (alg ["y"] [(.dotCall (.resolve "Pkg") "Sub" none)] [privateProp "Pkg" (alg [] [] [{ (publicLocalProp "Sub" (.localCapturedAncestorParams ["y"]) (.alias none [] [publicProp "Lib" (alg [] [] [publicProp "Box" (alg [] [] [publicProp "Mk" (alg ["k"] [] [] [(.call (.resolve "Cap") [(.call (.resolve "Inc") [.param "k"])])])] [])] [])] (.param "y") none false)) with requiredOwnerDepths := some [("y", some 1)] }] [.num 0]), { (privateLocalProp "A" (.localCapturedAncestorParams ["y"]) (.alias none [] [] ((.dotCall (.call (.resolve "Sel") [.num 0]) "Algorithm" none)))) with requiredOwnerDepths := some [("y", some 0)] }, { (privateLocalProp "P" (.localCapturedAncestorParams ["y"]) (alg [] [] [] [(.binary .add (.call (.resolve "A") [.num 5]) (.num 0))])) with requiredOwnerDepths := some [("y", some 0)] }, privateProp "Inc" (alg ["x"] [] [] [(.binary .add (.param "x") (.num 1))]), privateProp "Dec" (alg ["x"] [] [] [(.binary .sub (.param "x") (.num 1))]), privateProp "Both" (alg ["f", "g"] [] [] [(.call (.resolve "if") [(.comparison (.binary .add (.call (.param "g") [.num 0]) (.call (.param "f") [.num 0])) [{ op := .gt, operand := (.num 0) }]), (.call (.resolve "Cap") [(.call (.resolve "Inc") [.num 0])]), (.call (.resolve "Cap") [(.call (.resolve "Dec") [.num 0])])])]), { (privateLocalProp "Sel" (.localCapturedAncestorParams ["y"]) (alg ["k"] [(.dotCall (.resolve "Lib2") "Inner" none)] [privateProp "Lib2" (alg [] [] [{ (publicLocalProp "Inner" (.localCapturedAncestorParams ["k"]) (.alias none [] [publicProp "Kit" (alg [] [] [publicProp "Tool" (alg [] [] [publicProp "Mk2" (alg ["j"] [] [] [(.call (.resolve "Cap") [(.call (.resolve "Dec") [.param "j"])])])] [])] [])] (.param "k") none false)) with requiredOwnerDepths := some [("k", some 1)] }] [.num 0])] [(.call (.resolve "Both") [(.dotCall (.dotCall (.dotCall (.resolve "Lib") "Box" none) "Mk" (some [.param "k"])) "Algorithm" none), (.dotCall (.dotCall (.dotCall (.resolve "Lib") "Box" none) "Mk" (some [.param "k"])) "Algorithm" none)])])) with requiredOwnerDepths := some [("y", some 0)] }] [(.call (.resolve "A") [.num 5]), .resolve "P"])] [(.call (.resolve "F") [.num 1])]))
#guard obs hp_26d == "ok raw=S[6, 6] n=1"
#guard structural hp_26d == some "kl-struct-v1:2:n3:6e0s2:0,0,;"
#guard exposureAgrees hp_26d
#guard !exposureAgrees (eraseExposure hp_26d)
#guard cacheEntries hp_26d "P" == some 1
#guard cacheTotal hp_26d == some 1
#guard openConsumptions hp_26d == some []
#guard openReceiverConsumptions hp_26d == some []
#guard openInvocationReceiverConsumptions hp_26d == some []
#guard openReceiverHeadConsumptions hp_26d == some ["A|Lib|Pkg.Sub|exported@|Lib2.Inner:Lib2.Inner[captured(k)]@1;Pkg.Sub:Pkg.Sub[captured(y)]@0", "A|Lib|Pkg.Sub|exported@|Lib2.Inner:Lib2.Inner[captured(k)]@1;Pkg.Sub:Pkg.Sub[captured(y)]@0"]
#guard openReceiverHeadRepeats hp_26d == some ["A|Lib|Pkg.Sub|exported@|Lib2.Inner:Lib2.Inner[captured(k)]@1;Pkg.Sub:Pkg.Sub[captured(y)]@0", "A|Lib|Pkg.Sub|exported@|Lib2.Inner:Lib2.Inner[captured(k)]@1;Pkg.Sub:Pkg.Sub[captured(y)]@0"]
#guard openPlainCallConsumptions hp_26d == some []
#guard openPlainRouteConsumptions hp_26d == some []
#guard openInvokeCalleeConsumptions hp_26d == some []
#guard heldPlanEvents hp_26d == some []

-- HP-26e: R-1 dotted-call invocation receiver: the receiver Box.Mk(k) is evaluated inside its dot carrier, whose head lookup selects Box through open Lib.Sub, cold, with the step Sub
def hp_26e : Expr :=
  (.algorithmExpr (alg [] [] [privateProp "Cap" (algWithParameters [{ name := "r", kind := .metaRef }] [] [] [.param "r"]), privateProp "F" (alg ["y"] [(.dotCall (.resolve "Lib") "Sub" none)] [privateProp "Lib" (alg [] [] [{ (publicLocalProp "Sub" (.localCapturedAncestorParams ["y"]) (.alias none [] [publicProp "Box" (alg [] [] [publicProp "Mk" (alg ["k"] [] [] [(.call (.resolve "Cap") [(.call (.resolve "Inc") [.param "k"])])])] [])] (.param "y") none false)) with requiredOwnerDepths := some [("y", some 1)] }] [.num 0]), { (privateLocalProp "A" (.localCapturedAncestorParams ["y"]) (.alias none [] [] ((.dotCall (.call (.resolve "Sel") [.num 0]) "Algorithm" none)))) with requiredOwnerDepths := some [("y", some 0)] }, { (privateLocalProp "P" (.localCapturedAncestorParams ["y"]) (alg [] [] [] [(.binary .add (.call (.resolve "A") [.num 5]) (.num 0))])) with requiredOwnerDepths := some [("y", some 0)] }, privateProp "Inc" (alg ["x"] [] [] [(.binary .add (.param "x") (.num 1))]), privateProp "Use" (alg ["f"] [] [] [(.binary .add (.param "f") (.num 0))]), { (privateLocalProp "Sel" (.localCapturedAncestorParams ["y"]) (alg ["k"] [] [] [(.call (.resolve "if") [(.comparison (.call (.resolve "Use") [(.dotCall (.dotCall (.resolve "Box") "Mk" (some [.param "k"])) "Algorithm" (some [.num 5]))]) [{ op := .gt, operand := (.num 0) }]), (.call (.resolve "Cap") [(.call (.resolve "Inc") [.param "k"])]), (.call (.resolve "Cap") [(.call (.resolve "Inc") [.param "k"])])])])) with requiredOwnerDepths := some [("y", some 0)] }] [(.call (.resolve "A") [.num 5]), .resolve "P"])] [(.call (.resolve "F") [.num 1])]))
#guard obs hp_26e == "ok raw=S[6, 6] n=1"
#guard structural hp_26e == some "kl-struct-v1:2:n3:6e0s2:0,0,;"
#guard exposureAgrees hp_26e
#guard !exposureAgrees (eraseExposure hp_26e)
#guard cacheEntries hp_26e "P" == some 1
#guard cacheTotal hp_26e == some 1
#guard openConsumptions hp_26e == some []
#guard openReceiverConsumptions hp_26e == some []
#guard openInvocationReceiverConsumptions hp_26e == some ["A|Box|Lib.Sub|exported@|Lib.Sub:Lib.Sub[captured(y)]@0"]
#guard openReceiverHeadConsumptions hp_26e == some []
#guard openReceiverHeadRepeats hp_26e == some []
#guard openPlainCallConsumptions hp_26e == some []
#guard openPlainRouteConsumptions hp_26e == some []
#guard openInvokeCalleeConsumptions hp_26e == some []
#guard heldPlanEvents hp_26e == some []

-- HP-26f: R-1 dotted-call invocation receiver: the falsely exported sibling establishes the cell, refused at the head's step Sub
def hp_26f : Expr :=
  (.algorithmExpr (alg [] [] [privateProp "Cap" (algWithParameters [{ name := "r", kind := .metaRef }] [] [] [.param "r"]), privateProp "F" (alg ["y"] [(.dotCall (.resolve "Lib") "Sub" none)] [privateProp "Lib" (alg [] [] [{ (publicLocalProp "Sub" (.localCapturedAncestorParams ["y"]) (.alias none [] [publicProp "Box" (alg [] [] [publicProp "Mk" (alg ["k"] [] [] [(.call (.resolve "Cap") [(.call (.resolve "Inc") [.param "k"])])])] [])] (.param "y") none false)) with requiredOwnerDepths := some [("y", some 1)] }] [.num 0]), { (privateLocalProp "A" (.localCapturedAncestorParams ["y"]) (.alias none [] [] ((.dotCall (.call (.resolve "Sel") [.num 0]) "Algorithm" none)))) with requiredOwnerDepths := some [("y", some 0)] }, privateProp "P" (alg [] [] [] [(.binary .add (.call (.resolve "A") [.num 5]) (.num 0))]), privateProp "Inc" (alg ["x"] [] [] [(.binary .add (.param "x") (.num 1))]), privateProp "Use" (alg ["f"] [] [] [(.binary .add (.param "f") (.num 0))]), { (privateLocalProp "Sel" (.localCapturedAncestorParams ["y"]) (alg ["k"] [] [] [(.call (.resolve "if") [(.comparison (.call (.resolve "Use") [(.dotCall (.dotCall (.resolve "Box") "Mk" (some [.param "k"])) "Algorithm" (some [.num 5]))]) [{ op := .gt, operand := (.num 0) }]), (.call (.resolve "Cap") [(.call (.resolve "Inc") [.param "k"])]), (.call (.resolve "Cap") [(.call (.resolve "Inc") [.param "k"])])])])) with requiredOwnerDepths := some [("y", some 0)] }] [.resolve "P", (.call (.resolve "A") [.num 5])])] [(.call (.resolve "F") [.num 1])]))
#guard obs hp_26f == "err localOnlyProperty"
#guard errorObs hp_26f == .matched (some { kind := "localOnlyProperty", names := ["Sub", "captured"], counts := [] })
#guard cacheEntries hp_26f "P" == some 0
#guard cacheTotal hp_26f == some 0
#guard openConsumptions hp_26f == some []
#guard openReceiverConsumptions hp_26f == some []
#guard openInvocationReceiverConsumptions hp_26f == some ["A|Box|Lib.Sub|exported@|Lib.Sub:Lib.Sub[captured(y)]@0"]
#guard openReceiverHeadConsumptions hp_26f == some []
#guard openReceiverHeadRepeats hp_26f == some []
#guard openPlainCallConsumptions hp_26f == some []
#guard openPlainRouteConsumptions hp_26f == some []
#guard openInvokeCalleeConsumptions hp_26f == some []
#guard heldPlanEvents hp_26f == some []

-- HP-26g: R-1 dotted-call invocation receivers: Both(f, g) = g + f demands Kit.Mk2(k)'s plan first, so its receiver (Sel's level) starts before Box.Mk(k)'s (Sel's level, then F's)
def hp_26g : Expr :=
  (.algorithmExpr (alg [] [] [privateProp "Cap" (algWithParameters [{ name := "r", kind := .metaRef }] [] [] [.param "r"]), privateProp "F" (alg ["y"] [(.dotCall (.resolve "Lib") "Sub" none)] [privateProp "Lib" (alg [] [] [{ (publicLocalProp "Sub" (.localCapturedAncestorParams ["y"]) (.alias none [] [publicProp "Box" (alg [] [] [publicProp "Mk" (alg ["k"] [] [] [(.call (.resolve "Cap") [(.call (.resolve "Inc") [.param "k"])])])] []), publicProp "R" (alg [] [] [] [(.call (.resolve "Cap") [(.call (.resolve "Inc") [.num 1])])])] (.param "y") none false)) with requiredOwnerDepths := some [("y", some 1)] }] [.num 0]), { (privateLocalProp "A" (.localCapturedAncestorParams ["y"]) (.alias none [] [] ((.dotCall (.call (.resolve "Sel") [.num 0]) "Algorithm" none)))) with requiredOwnerDepths := some [("y", some 0)] }, { (privateLocalProp "P" (.localCapturedAncestorParams ["y"]) (alg [] [] [] [(.binary .add (.call (.resolve "A") [.num 5]) (.num 0))])) with requiredOwnerDepths := some [("y", some 0)] }, privateProp "Inc" (alg ["x"] [] [] [(.binary .add (.param "x") (.num 1))]), privateProp "Dec" (alg ["x"] [] [] [(.binary .sub (.param "x") (.num 1))]), privateProp "Both" (alg ["f", "g"] [] [] [(.binary .add (.param "g") (.param "f"))]), { (privateLocalProp "Sel" (.localCapturedAncestorParams ["y"]) (alg ["k"] [(.dotCall (.resolve "Pkg") "Inner" none)] [privateProp "Pkg" (alg [] [] [{ (publicLocalProp "Inner" (.localCapturedAncestorParams ["k"]) (.alias none [] [publicProp "Kit" (alg [] [] [publicProp "Mk2" (alg ["j"] [] [] [(.call (.resolve "Cap") [(.call (.resolve "Dec") [.param "j"])])])] []), publicProp "R2" (alg [] [] [] [(.call (.resolve "Cap") [(.call (.resolve "Dec") [.num 1])])])] (.param "k") none false)) with requiredOwnerDepths := some [("k", some 1)] }] [.num 0])] [(.call (.resolve "if") [(.comparison (.call (.resolve "Both") [(.dotCall (.dotCall (.resolve "Box") "Mk" (some [.param "k"])) "Algorithm" (some [.num 5])), (.dotCall (.dotCall (.resolve "Kit") "Mk2" (some [.param "k"])) "Algorithm" (some [.num 6]))]) [{ op := .gt, operand := (.num 0) }]), (.call (.resolve "Cap") [(.call (.resolve "Inc") [.num 0])]), (.call (.resolve "Cap") [(.call (.resolve "Dec") [.num 0])])])])) with requiredOwnerDepths := some [("y", some 0)] }] [(.call (.resolve "A") [.num 5]), .resolve "P"])] [(.call (.resolve "F") [.num 1])]))
#guard obs hp_26g == "ok raw=S[6, 6] n=1"
#guard structural hp_26g == some "kl-struct-v1:2:n3:6e0s2:0,0,;"
#guard exposureAgrees hp_26g
#guard !exposureAgrees (eraseExposure hp_26g)
#guard cacheEntries hp_26g "P" == some 1
#guard cacheTotal hp_26g == some 1
#guard openConsumptions hp_26g == some []
#guard openReceiverConsumptions hp_26g == some []
#guard openInvocationReceiverConsumptions hp_26g == some ["A|Kit|Pkg.Inner|exported@|Pkg.Inner:Pkg.Inner[captured(k)]@1", "A|Box|Lib.Sub|exported@|Pkg.Inner:Pkg.Inner[captured(k)]@1;Lib.Sub:Lib.Sub[captured(y)]@0"]
#guard openReceiverHeadConsumptions hp_26g == some []
#guard openReceiverHeadRepeats hp_26g == some []
#guard openPlainCallConsumptions hp_26g == some []
#guard openPlainRouteConsumptions hp_26g == some []
#guard openInvokeCalleeConsumptions hp_26g == some []
#guard heldPlanEvents hp_26g == some []

-- HP-26h: R-1 dotted-call invocation receiver through a prefix: the carrier of Lib.Box.Mk(k) looks Lib up through open Pkg.Sub
def hp_26h : Expr :=
  (.algorithmExpr (alg [] [] [privateProp "Cap" (algWithParameters [{ name := "r", kind := .metaRef }] [] [] [.param "r"]), privateProp "F" (alg ["y"] [(.dotCall (.resolve "Pkg") "Sub" none)] [privateProp "Pkg" (alg [] [] [{ (publicLocalProp "Sub" (.localCapturedAncestorParams ["y"]) (.alias none [] [publicProp "Lib" (alg [] [] [publicProp "Box" (alg [] [] [publicProp "Mk" (alg ["k"] [] [] [(.call (.resolve "Cap") [(.call (.resolve "Inc") [.param "k"])])])] [])] [])] (.param "y") none false)) with requiredOwnerDepths := some [("y", some 1)] }] [.num 0]), { (privateLocalProp "A" (.localCapturedAncestorParams ["y"]) (.alias none [] [] ((.dotCall (.call (.resolve "Sel") [.num 0]) "Algorithm" none)))) with requiredOwnerDepths := some [("y", some 0)] }, { (privateLocalProp "P" (.localCapturedAncestorParams ["y"]) (alg [] [] [] [(.binary .add (.call (.resolve "A") [.num 5]) (.num 0))])) with requiredOwnerDepths := some [("y", some 0)] }, privateProp "Inc" (alg ["x"] [] [] [(.binary .add (.param "x") (.num 1))]), privateProp "Use" (alg ["f"] [] [] [(.binary .add (.param "f") (.num 0))]), { (privateLocalProp "Sel" (.localCapturedAncestorParams ["y"]) (alg ["k"] [] [] [(.call (.resolve "if") [(.comparison (.call (.resolve "Use") [(.dotCall (.dotCall (.dotCall (.resolve "Lib") "Box" none) "Mk" (some [.param "k"])) "Algorithm" (some [.num 5]))]) [{ op := .gt, operand := (.num 0) }]), (.call (.resolve "Cap") [(.call (.resolve "Inc") [.param "k"])]), (.call (.resolve "Cap") [(.call (.resolve "Inc") [.param "k"])])])])) with requiredOwnerDepths := some [("y", some 0)] }] [(.call (.resolve "A") [.num 5]), .resolve "P"])] [(.call (.resolve "F") [.num 1])]))
#guard obs hp_26h == "ok raw=S[6, 6] n=1"
#guard structural hp_26h == some "kl-struct-v1:2:n3:6e0s2:0,0,;"
#guard exposureAgrees hp_26h
#guard !exposureAgrees (eraseExposure hp_26h)
#guard cacheEntries hp_26h "P" == some 1
#guard cacheTotal hp_26h == some 1
#guard openConsumptions hp_26h == some []
#guard openReceiverConsumptions hp_26h == some []
#guard openInvocationReceiverConsumptions hp_26h == some ["A|Lib|Pkg.Sub|exported@|Pkg.Sub:Pkg.Sub[captured(y)]@0"]
#guard openReceiverHeadConsumptions hp_26h == some []
#guard openReceiverHeadRepeats hp_26h == some []
#guard openPlainCallConsumptions hp_26h == some []
#guard openPlainRouteConsumptions hp_26h == some []
#guard openInvokeCalleeConsumptions hp_26h == some []
#guard heldPlanEvents hp_26h == some []

-- HP-26i: R-1 name invocation receiver: the plan's route consumes R (the plain route-head site), then its receiver read consumes R twice — identity, then value — cold, with the step Sub
def hp_26i : Expr :=
  (.algorithmExpr (alg [] [] [privateProp "Cap" (algWithParameters [{ name := "r", kind := .metaRef }] [] [] [.param "r"]), privateProp "F" (alg ["y"] [(.dotCall (.resolve "Lib") "Sub" none)] [privateProp "Lib" (alg [] [] [{ (publicLocalProp "Sub" (.localCapturedAncestorParams ["y"]) (.alias none [] [publicProp "R" (alg [] [] [] [(.call (.resolve "Cap") [(.call (.resolve "Inc") [.num 1])])])] (.param "y") none false)) with requiredOwnerDepths := some [("y", some 1)] }] [.num 0]), { (privateLocalProp "A" (.localCapturedAncestorParams ["y"]) (.alias none [] [] ((.dotCall (.call (.resolve "Sel") [.num 0]) "Algorithm" none)))) with requiredOwnerDepths := some [("y", some 0)] }, { (privateLocalProp "P" (.localCapturedAncestorParams ["y"]) (alg [] [] [] [(.binary .add (.call (.resolve "A") [.num 5]) (.num 0))])) with requiredOwnerDepths := some [("y", some 0)] }, privateProp "Inc" (alg ["x"] [] [] [(.binary .add (.param "x") (.num 1))]), privateProp "Use" (alg ["f"] [] [] [(.binary .add (.param "f") (.num 0))]), { (privateLocalProp "Sel" (.localCapturedAncestorParams ["y"]) (alg ["k"] [] [] [(.call (.resolve "if") [(.comparison (.call (.resolve "Use") [(.dotCall (.resolve "R") "Algorithm" (some [.num 5]))]) [{ op := .gt, operand := (.num 0) }]), (.call (.resolve "Cap") [(.call (.resolve "Inc") [.param "k"])]), (.call (.resolve "Cap") [(.call (.resolve "Inc") [.param "k"])])])])) with requiredOwnerDepths := some [("y", some 0)] }] [(.call (.resolve "A") [.num 5]), .resolve "P"])] [(.call (.resolve "F") [.num 1])]))
#guard obs hp_26i == "ok raw=S[6, 6] n=1"
#guard structural hp_26i == some "kl-struct-v1:2:n3:6e0s2:0,0,;"
#guard exposureAgrees hp_26i
#guard !exposureAgrees (eraseExposure hp_26i)
#guard cacheEntries hp_26i "P" == some 1
#guard cacheEntries hp_26i "R" == some 1
#guard cacheTotal hp_26i == some 2
#guard openConsumptions hp_26i == some []
#guard openReceiverConsumptions hp_26i == some []
#guard openInvocationReceiverConsumptions hp_26i == some ["A|R|Lib.Sub|exported@|Lib.Sub:Lib.Sub[captured(y)]@0", "A|R|Lib.Sub|exported@|Lib.Sub:Lib.Sub[captured(y)]@0"]
#guard openReceiverHeadConsumptions hp_26i == some []
#guard openReceiverHeadRepeats hp_26i == some []
#guard openPlainCallConsumptions hp_26i == some []
#guard openPlainRouteConsumptions hp_26i == some ["A|R|Lib.Sub|exported@|Lib.Sub:Lib.Sub[captured(y)]@0"]
#guard openInvokeCalleeConsumptions hp_26i == some []
#guard heldPlanEvents hp_26i == some []

-- HP-26j: R-1 name invocation receiver: the falsely exported sibling's plan route is refused at Sub before any receiver read
def hp_26j : Expr :=
  (.algorithmExpr (alg [] [] [privateProp "Cap" (algWithParameters [{ name := "r", kind := .metaRef }] [] [] [.param "r"]), privateProp "F" (alg ["y"] [(.dotCall (.resolve "Lib") "Sub" none)] [privateProp "Lib" (alg [] [] [{ (publicLocalProp "Sub" (.localCapturedAncestorParams ["y"]) (.alias none [] [publicProp "R" (alg [] [] [] [(.call (.resolve "Cap") [(.call (.resolve "Inc") [.num 1])])])] (.param "y") none false)) with requiredOwnerDepths := some [("y", some 1)] }] [.num 0]), { (privateLocalProp "A" (.localCapturedAncestorParams ["y"]) (.alias none [] [] ((.dotCall (.call (.resolve "Sel") [.num 0]) "Algorithm" none)))) with requiredOwnerDepths := some [("y", some 0)] }, privateProp "P" (alg [] [] [] [(.binary .add (.call (.resolve "A") [.num 5]) (.num 0))]), privateProp "Inc" (alg ["x"] [] [] [(.binary .add (.param "x") (.num 1))]), privateProp "Use" (alg ["f"] [] [] [(.binary .add (.param "f") (.num 0))]), { (privateLocalProp "Sel" (.localCapturedAncestorParams ["y"]) (alg ["k"] [] [] [(.call (.resolve "if") [(.comparison (.call (.resolve "Use") [(.dotCall (.resolve "R") "Algorithm" (some [.num 5]))]) [{ op := .gt, operand := (.num 0) }]), (.call (.resolve "Cap") [(.call (.resolve "Inc") [.param "k"])]), (.call (.resolve "Cap") [(.call (.resolve "Inc") [.param "k"])])])])) with requiredOwnerDepths := some [("y", some 0)] }] [.resolve "P", (.call (.resolve "A") [.num 5])])] [(.call (.resolve "F") [.num 1])]))
#guard obs hp_26j == "err localOnlyProperty"
#guard errorObs hp_26j == .matched (some { kind := "localOnlyProperty", names := ["Sub", "captured"], counts := [] })
#guard cacheEntries hp_26j "P" == some 0
#guard cacheEntries hp_26j "R" == some 0
#guard cacheTotal hp_26j == some 0
#guard openConsumptions hp_26j == some []
#guard openReceiverConsumptions hp_26j == some []
#guard openInvocationReceiverConsumptions hp_26j == some []
#guard openReceiverHeadConsumptions hp_26j == some []
#guard openReceiverHeadRepeats hp_26j == some []
#guard openPlainCallConsumptions hp_26j == some []
#guard openPlainRouteConsumptions hp_26j == some ["A|R|Lib.Sub|exported@|Lib.Sub:Lib.Sub[captured(y)]@0"]
#guard openInvokeCalleeConsumptions hp_26j == some []
#guard heldPlanEvents hp_26j == some ["R.Algorithm#1 route served refused Sub []"]
#guard heldPlanConsumptions hp_26j == some ["R.Algorithm#1 route|A|R|Lib.Sub|exported@|Lib.Sub:Lib.Sub[captured(y)]@0"]

-- HP-26k: R-1 name invocation receivers: Both(f, g) = g + f reads R2 (Sel's level) before R (Sel's level, then F's), each twice
def hp_26k : Expr :=
  (.algorithmExpr (alg [] [] [privateProp "Cap" (algWithParameters [{ name := "r", kind := .metaRef }] [] [] [.param "r"]), privateProp "F" (alg ["y"] [(.dotCall (.resolve "Lib") "Sub" none)] [privateProp "Lib" (alg [] [] [{ (publicLocalProp "Sub" (.localCapturedAncestorParams ["y"]) (.alias none [] [publicProp "Box" (alg [] [] [publicProp "Mk" (alg ["k"] [] [] [(.call (.resolve "Cap") [(.call (.resolve "Inc") [.param "k"])])])] []), publicProp "R" (alg [] [] [] [(.call (.resolve "Cap") [(.call (.resolve "Inc") [.num 1])])])] (.param "y") none false)) with requiredOwnerDepths := some [("y", some 1)] }] [.num 0]), { (privateLocalProp "A" (.localCapturedAncestorParams ["y"]) (.alias none [] [] ((.dotCall (.call (.resolve "Sel") [.num 0]) "Algorithm" none)))) with requiredOwnerDepths := some [("y", some 0)] }, { (privateLocalProp "P" (.localCapturedAncestorParams ["y"]) (alg [] [] [] [(.binary .add (.call (.resolve "A") [.num 5]) (.num 0))])) with requiredOwnerDepths := some [("y", some 0)] }, privateProp "Inc" (alg ["x"] [] [] [(.binary .add (.param "x") (.num 1))]), privateProp "Dec" (alg ["x"] [] [] [(.binary .sub (.param "x") (.num 1))]), privateProp "Both" (alg ["f", "g"] [] [] [(.binary .add (.param "g") (.param "f"))]), { (privateLocalProp "Sel" (.localCapturedAncestorParams ["y"]) (alg ["k"] [(.dotCall (.resolve "Pkg") "Inner" none)] [privateProp "Pkg" (alg [] [] [{ (publicLocalProp "Inner" (.localCapturedAncestorParams ["k"]) (.alias none [] [publicProp "Kit" (alg [] [] [publicProp "Mk2" (alg ["j"] [] [] [(.call (.resolve "Cap") [(.call (.resolve "Dec") [.param "j"])])])] []), publicProp "R2" (alg [] [] [] [(.call (.resolve "Cap") [(.call (.resolve "Dec") [.num 1])])])] (.param "k") none false)) with requiredOwnerDepths := some [("k", some 1)] }] [.num 0])] [(.call (.resolve "if") [(.comparison (.call (.resolve "Both") [(.dotCall (.resolve "R") "Algorithm" (some [.num 5])), (.dotCall (.resolve "R2") "Algorithm" (some [.num 6]))]) [{ op := .gt, operand := (.num 0) }]), (.call (.resolve "Cap") [(.call (.resolve "Inc") [.num 0])]), (.call (.resolve "Cap") [(.call (.resolve "Dec") [.num 0])])])])) with requiredOwnerDepths := some [("y", some 0)] }] [(.call (.resolve "A") [.num 5]), .resolve "P"])] [(.call (.resolve "F") [.num 1])]))
#guard obs hp_26k == "ok raw=S[6, 6] n=1"
#guard structural hp_26k == some "kl-struct-v1:2:n3:6e0s2:0,0,;"
#guard exposureAgrees hp_26k
#guard !exposureAgrees (eraseExposure hp_26k)
#guard cacheEntries hp_26k "P" == some 1
#guard cacheEntries hp_26k "R" == some 1
#guard cacheEntries hp_26k "R2" == some 1
#guard cacheTotal hp_26k == some 3
#guard openConsumptions hp_26k == some []
#guard openReceiverConsumptions hp_26k == some []
#guard openInvocationReceiverConsumptions hp_26k == some ["A|R2|Pkg.Inner|exported@|Pkg.Inner:Pkg.Inner[captured(k)]@1", "A|R2|Pkg.Inner|exported@|Pkg.Inner:Pkg.Inner[captured(k)]@1", "A|R|Lib.Sub|exported@|Pkg.Inner:Pkg.Inner[captured(k)]@1;Lib.Sub:Lib.Sub[captured(y)]@0", "A|R|Lib.Sub|exported@|Pkg.Inner:Pkg.Inner[captured(k)]@1;Lib.Sub:Lib.Sub[captured(y)]@0"]
#guard openReceiverHeadConsumptions hp_26k == some []
#guard openReceiverHeadRepeats hp_26k == some []
#guard openPlainCallConsumptions hp_26k == some []
#guard openPlainRouteConsumptions hp_26k == some ["A|R2|Pkg.Inner|exported@|Pkg.Inner:Pkg.Inner[captured(k)]@1", "A|R|Lib.Sub|exported@|Pkg.Inner:Pkg.Inner[captured(k)]@1;Lib.Sub:Lib.Sub[captured(y)]@0"]
#guard openInvokeCalleeConsumptions hp_26k == some []
#guard heldPlanEvents hp_26k == some []

-- HP-26l: R-1 name invocation receiver: both lookups of R are admitted before its VALUE divides by zero
def hp_26l : Expr :=
  (.algorithmExpr (alg [] [] [privateProp "Cap" (algWithParameters [{ name := "r", kind := .metaRef }] [] [] [.param "r"]), privateProp "F" (alg ["y"] [(.dotCall (.resolve "Lib") "Sub" none)] [privateProp "Lib" (alg [] [] [{ (publicLocalProp "Sub" (.localCapturedAncestorParams ["y"]) (.alias none [] [publicProp "R" (alg [] [] [] [(.binary .idiv (.num 1) (.num 0))])] (.param "y") none false)) with requiredOwnerDepths := some [("y", some 1)] }] [.num 0]), { (privateLocalProp "A" (.localCapturedAncestorParams ["y"]) (.alias none [] [] ((.dotCall (.call (.resolve "Sel") [.num 0]) "Algorithm" none)))) with requiredOwnerDepths := some [("y", some 0)] }, { (privateLocalProp "P" (.localCapturedAncestorParams ["y"]) (alg [] [] [] [(.binary .add (.call (.resolve "A") [.num 5]) (.num 0))])) with requiredOwnerDepths := some [("y", some 0)] }, privateProp "Inc" (alg ["x"] [] [] [(.binary .add (.param "x") (.num 1))]), privateProp "Use" (alg ["f"] [] [] [(.binary .add (.param "f") (.num 0))]), { (privateLocalProp "Sel" (.localCapturedAncestorParams ["y"]) (alg ["k"] [] [] [(.call (.resolve "if") [(.comparison (.call (.resolve "Use") [(.dotCall (.resolve "R") "Algorithm" (some [.num 5]))]) [{ op := .gt, operand := (.num 0) }]), (.call (.resolve "Cap") [(.call (.resolve "Inc") [.param "k"])]), (.call (.resolve "Cap") [(.call (.resolve "Inc") [.param "k"])])])])) with requiredOwnerDepths := some [("y", some 0)] }] [(.call (.resolve "A") [.num 5]), .resolve "P"])] [(.call (.resolve "F") [.num 1])]))
#guard obs hp_26l == "err div0"
#guard errorObs hp_26l == .matched (some { kind := "div0", names := [], counts := [] })
#guard exposureAgrees hp_26l
#guard !exposureAgrees (eraseExposure hp_26l)
#guard cacheEntries hp_26l "P" == some 0
#guard cacheEntries hp_26l "R" == some 0
#guard cacheTotal hp_26l == some 0
#guard openConsumptions hp_26l == some []
#guard openReceiverConsumptions hp_26l == some []
#guard openInvocationReceiverConsumptions hp_26l == some ["A|R|Lib.Sub|exported@|Lib.Sub:Lib.Sub[captured(y)]@0", "A|R|Lib.Sub|exported@|Lib.Sub:Lib.Sub[captured(y)]@0"]
#guard openReceiverHeadConsumptions hp_26l == some []
#guard openReceiverHeadRepeats hp_26l == some []
#guard openPlainCallConsumptions hp_26l == some []
#guard openPlainRouteConsumptions hp_26l == some ["A|R|Lib.Sub|exported@|Lib.Sub:Lib.Sub[captured(y)]@0"]
#guard openInvokeCalleeConsumptions hp_26l == some []
#guard heldPlanEvents hp_26l == some []

-- HP-27a: R-1 plain calls: Pick3(a, b, c) = b + c + a demands the second G(k), then H(k), then the first G(k): two equal lookups around H, against the allocation order G, G, H
def hp_27a : Expr :=
  (.algorithmExpr (alg [] [] [privateProp "Cap" (algWithParameters [{ name := "r", kind := .metaRef }] [] [] [.param "r"]), privateProp "F" (alg ["y"] [(.dotCall (.resolve "Box") "Sub" none)] [privateProp "Box" (alg [] [] [{ (publicLocalProp "Sub" (.localCapturedAncestorParams ["y"]) (.alias none [] [publicProp "G" (alg ["x"] [] [] [(.binary .add (.param "x") (.num 1))]), publicProp "H" (alg ["x"] [] [] [(.binary .add (.param "x") (.num 2))])] (.param "y") none false)) with requiredOwnerDepths := some [("y", some 1)] }] [.num 0]), { (privateLocalProp "A" (.localCapturedAncestorParams ["y"]) (.alias none [] [] ((.dotCall (.call (.resolve "Sel") [.num 0]) "Algorithm" none)))) with requiredOwnerDepths := some [("y", some 0)] }, { (privateLocalProp "P" (.localCapturedAncestorParams ["y"]) (alg [] [] [] [(.binary .add (.call (.resolve "A") [.num 5]) (.num 0))])) with requiredOwnerDepths := some [("y", some 0)] }, privateProp "Inc" (alg ["x"] [] [] [(.binary .add (.param "x") (.num 1))]), privateProp "Pick3" (alg ["a", "b", "c"] [] [] [(.binary .add (.binary .add (.param "b") (.param "c")) (.param "a"))]), { (privateLocalProp "Sel" (.localCapturedAncestorParams ["y"]) (alg ["k"] [] [] [(.call (.resolve "if") [(.comparison (.call (.resolve "Pick3") [(.call (.resolve "G") [.param "k"]), (.call (.resolve "G") [.param "k"]), (.call (.resolve "H") [.param "k"])]) [{ op := .gt, operand := (.num 0) }]), (.call (.resolve "Cap") [(.call (.resolve "Inc") [.param "k"])]), (.call (.resolve "Cap") [(.call (.resolve "Inc") [.param "k"])])])])) with requiredOwnerDepths := some [("y", some 0)] }] [(.call (.resolve "A") [.num 5]), .resolve "P"])] [(.call (.resolve "F") [.num 1])]))
#guard obs hp_27a == "ok raw=S[6, 6] n=1"
#guard structural hp_27a == some "kl-struct-v1:2:n3:6e0s2:0,0,;"
#guard exposureAgrees hp_27a
#guard !exposureAgrees (eraseExposure hp_27a)
#guard cacheEntries hp_27a "P" == some 1
#guard cacheTotal hp_27a == some 1
#guard openConsumptions hp_27a == some []
#guard openReceiverConsumptions hp_27a == some []
#guard openInvocationReceiverConsumptions hp_27a == some []
#guard openReceiverHeadConsumptions hp_27a == some []
#guard openReceiverHeadRepeats hp_27a == some []
#guard openPlainCallConsumptions hp_27a == some ["A|G|Box.Sub|exported@|Box.Sub:Box.Sub[captured(y)]@0", "A|H|Box.Sub|exported@|Box.Sub:Box.Sub[captured(y)]@0", "A|G|Box.Sub|exported@|Box.Sub:Box.Sub[captured(y)]@0"]
#guard openPlainRouteConsumptions hp_27a == some []
#guard openInvokeCalleeConsumptions hp_27a == some []
#guard heldPlanEvents hp_27a == some []

-- HP-27b: R-1 plain calls: the falsely exported sibling establishes the cell; H(k), demanded first, is refused at its step Sub and G(k) is never demanded
def hp_27b : Expr :=
  (.algorithmExpr (alg [] [] [privateProp "Cap" (algWithParameters [{ name := "r", kind := .metaRef }] [] [] [.param "r"]), privateProp "F" (alg ["y"] [(.dotCall (.resolve "Box") "Sub" none)] [privateProp "Box" (alg [] [] [{ (publicLocalProp "Sub" (.localCapturedAncestorParams ["y"]) (.alias none [] [publicProp "G" (alg ["x"] [] [] [(.binary .add (.param "x") (.num 1))]), publicProp "H" (alg ["x"] [] [] [(.binary .add (.param "x") (.num 2))])] (.param "y") none false)) with requiredOwnerDepths := some [("y", some 1)] }] [.num 0]), { (privateLocalProp "A" (.localCapturedAncestorParams ["y"]) (.alias none [] [] ((.dotCall (.call (.resolve "Sel") [.num 0]) "Algorithm" none)))) with requiredOwnerDepths := some [("y", some 0)] }, privateProp "P" (alg [] [] [] [(.binary .add (.call (.resolve "A") [.num 5]) (.num 0))]), privateProp "Inc" (alg ["x"] [] [] [(.binary .add (.param "x") (.num 1))]), privateProp "Pick" (alg ["a", "b"] [] [] [(.binary .add (.param "b") (.param "a"))]), { (privateLocalProp "Sel" (.localCapturedAncestorParams ["y"]) (alg ["k"] [] [] [(.call (.resolve "if") [(.comparison (.call (.resolve "Pick") [(.call (.resolve "G") [.param "k"]), (.call (.resolve "H") [.param "k"])]) [{ op := .gt, operand := (.num 0) }]), (.call (.resolve "Cap") [(.call (.resolve "Inc") [.param "k"])]), (.call (.resolve "Cap") [(.call (.resolve "Inc") [.param "k"])])])])) with requiredOwnerDepths := some [("y", some 0)] }] [.resolve "P", (.call (.resolve "A") [.num 5])])] [(.call (.resolve "F") [.num 1])]))
#guard obs hp_27b == "err localOnlyProperty"
#guard errorObs hp_27b == .matched (some { kind := "localOnlyProperty", names := ["Sub", "captured"], counts := [] })
#guard cacheEntries hp_27b "P" == some 0
#guard cacheTotal hp_27b == some 0
#guard openConsumptions hp_27b == some []
#guard openReceiverConsumptions hp_27b == some []
#guard openInvocationReceiverConsumptions hp_27b == some []
#guard openReceiverHeadConsumptions hp_27b == some []
#guard openReceiverHeadRepeats hp_27b == some []
#guard openPlainCallConsumptions hp_27b == some ["A|H|Box.Sub|exported@|Box.Sub:Box.Sub[captured(y)]@0"]
#guard openPlainRouteConsumptions hp_27b == some []
#guard openInvokeCalleeConsumptions hp_27b == some []
#guard heldPlanEvents hp_27b == some []

-- HP-27c: R-1 plain route heads: Tri(f, g, h) = g + h + f classifies R2.Algorithm(6) first, then R.Algorithm(7), then R.Algorithm(5): routes R2, R, R against the allocation order R, R2, R
def hp_27c : Expr :=
  (.algorithmExpr (alg [] [] [privateProp "Cap" (algWithParameters [{ name := "r", kind := .metaRef }] [] [] [.param "r"]), privateProp "F" (alg ["y"] [(.dotCall (.resolve "Lib") "Sub" none)] [privateProp "Lib" (alg [] [] [{ (publicLocalProp "Sub" (.localCapturedAncestorParams ["y"]) (.alias none [] [publicProp "R" (alg [] [] [] [(.call (.resolve "Cap") [(.call (.resolve "Inc") [.num 1])])])] (.param "y") none false)) with requiredOwnerDepths := some [("y", some 1)] }] [.num 0]), { (privateLocalProp "A" (.localCapturedAncestorParams ["y"]) (.alias none [] [] ((.dotCall (.call (.resolve "Sel") [.num 0]) "Algorithm" none)))) with requiredOwnerDepths := some [("y", some 0)] }, { (privateLocalProp "P" (.localCapturedAncestorParams ["y"]) (alg [] [] [] [(.binary .add (.call (.resolve "A") [.num 5]) (.num 0))])) with requiredOwnerDepths := some [("y", some 0)] }, privateProp "Inc" (alg ["x"] [] [] [(.binary .add (.param "x") (.num 1))]), privateProp "Dec" (alg ["x"] [] [] [(.binary .sub (.param "x") (.num 1))]), privateProp "Tri" (alg ["f", "g", "h"] [] [] [(.binary .add (.binary .add (.param "g") (.param "h")) (.param "f"))]), { (privateLocalProp "Sel" (.localCapturedAncestorParams ["y"]) (alg ["k"] [(.dotCall (.resolve "Pkg") "Inner" none)] [privateProp "Pkg" (alg [] [] [{ (publicLocalProp "Inner" (.localCapturedAncestorParams ["k"]) (.alias none [] [publicProp "R2" (alg [] [] [] [(.call (.resolve "Cap") [(.call (.resolve "Dec") [.num 1])])])] (.param "k") none false)) with requiredOwnerDepths := some [("k", some 1)] }] [.num 0])] [(.call (.resolve "if") [(.comparison (.call (.resolve "Tri") [(.dotCall (.resolve "R") "Algorithm" (some [.num 5])), (.dotCall (.resolve "R2") "Algorithm" (some [.num 6])), (.dotCall (.resolve "R") "Algorithm" (some [.num 7]))]) [{ op := .gt, operand := (.num 0) }]), (.call (.resolve "Cap") [(.call (.resolve "Inc") [.num 0])]), (.call (.resolve "Cap") [(.call (.resolve "Dec") [.num 0])])])])) with requiredOwnerDepths := some [("y", some 0)] }] [(.call (.resolve "A") [.num 5]), .resolve "P"])] [(.call (.resolve "F") [.num 1])]))
#guard obs hp_27c == "ok raw=S[6, 6] n=1"
#guard structural hp_27c == some "kl-struct-v1:2:n3:6e0s2:0,0,;"
#guard exposureAgrees hp_27c
#guard !exposureAgrees (eraseExposure hp_27c)
#guard cacheEntries hp_27c "P" == some 1
#guard cacheEntries hp_27c "R" == some 1
#guard cacheEntries hp_27c "R2" == some 1
#guard cacheTotal hp_27c == some 3
#guard openConsumptions hp_27c == some []
#guard openReceiverConsumptions hp_27c == some []
#guard openInvocationReceiverConsumptions hp_27c == some ["A|R2|Pkg.Inner|exported@|Pkg.Inner:Pkg.Inner[captured(k)]@1", "A|R2|Pkg.Inner|exported@|Pkg.Inner:Pkg.Inner[captured(k)]@1", "A|R|Lib.Sub|exported@|Pkg.Inner:Pkg.Inner[captured(k)]@1;Lib.Sub:Lib.Sub[captured(y)]@0", "A|R|Lib.Sub|exported@|Pkg.Inner:Pkg.Inner[captured(k)]@1;Lib.Sub:Lib.Sub[captured(y)]@0", "A|R|Lib.Sub|exported@|Pkg.Inner:Pkg.Inner[captured(k)]@1;Lib.Sub:Lib.Sub[captured(y)]@0", "A|R|Lib.Sub|exported@|Pkg.Inner:Pkg.Inner[captured(k)]@1;Lib.Sub:Lib.Sub[captured(y)]@0"]
#guard openReceiverHeadConsumptions hp_27c == some []
#guard openReceiverHeadRepeats hp_27c == some []
#guard openPlainCallConsumptions hp_27c == some []
#guard openPlainRouteConsumptions hp_27c == some ["A|R2|Pkg.Inner|exported@|Pkg.Inner:Pkg.Inner[captured(k)]@1", "A|R|Lib.Sub|exported@|Pkg.Inner:Pkg.Inner[captured(k)]@1;Lib.Sub:Lib.Sub[captured(y)]@0", "A|R|Lib.Sub|exported@|Pkg.Inner:Pkg.Inner[captured(k)]@1;Lib.Sub:Lib.Sub[captured(y)]@0"]
#guard openInvokeCalleeConsumptions hp_27c == some []
#guard heldPlanEvents hp_27c == some []

-- HP-27d: R-1 name receivers: .Arguments classifies g before f, then f's receiver is read before g's
def hp_27d : Expr :=
  (.algorithmExpr (alg [] [] [privateProp "Cap" (algWithParameters [{ name := "r", kind := .metaRef }] [] [] [.param "r"]), privateProp "F" (alg ["y"] [(.dotCall (.resolve "Lib") "Sub" none)] [privateProp "Lib" (alg [] [] [{ (publicLocalProp "Sub" (.localCapturedAncestorParams ["y"]) (.alias none [] [publicProp "Box" (alg [] [] [publicProp "Mk" (alg ["k"] [] [] [(.call (.resolve "Cap") [(.call (.resolve "Inc") [.param "k"])])])] []), publicProp "R" (alg [] [] [] [(.call (.resolve "Cap") [(.call (.resolve "Inc") [.num 1])])])] (.param "y") none false)) with requiredOwnerDepths := some [("y", some 1)] }] [.num 0]), { (privateLocalProp "A" (.localCapturedAncestorParams ["y"]) (.alias none [] [] ((.dotCall (.call (.resolve "Sel") [.num 0]) "Algorithm" none)))) with requiredOwnerDepths := some [("y", some 0)] }, { (privateLocalProp "P" (.localCapturedAncestorParams ["y"]) (alg [] [] [] [(.binary .add (.call (.resolve "A") [.num 5]) (.num 0))])) with requiredOwnerDepths := some [("y", some 0)] }, privateProp "Inc" (alg ["x"] [] [] [(.binary .add (.param "x") (.num 1))]), privateProp "Dec" (alg ["x"] [] [] [(.binary .sub (.param "x") (.num 1))]), privateProp "Both" (alg ["f", "g"] [] [] [(.binary .add (.binary .add (.dotCall (.dotCall (.call (.resolve "Cap") [.param "g"]) "Arguments" none) "count" none) (.param "f")) (.param "g"))]), { (privateLocalProp "Sel" (.localCapturedAncestorParams ["y"]) (alg ["k"] [(.dotCall (.resolve "Pkg") "Inner" none)] [privateProp "Pkg" (alg [] [] [{ (publicLocalProp "Inner" (.localCapturedAncestorParams ["k"]) (.alias none [] [publicProp "Kit" (alg [] [] [publicProp "Mk2" (alg ["j"] [] [] [(.call (.resolve "Cap") [(.call (.resolve "Dec") [.param "j"])])])] []), publicProp "R2" (alg [] [] [] [(.call (.resolve "Cap") [(.call (.resolve "Dec") [.num 1])])])] (.param "k") none false)) with requiredOwnerDepths := some [("k", some 1)] }] [.num 0])] [(.call (.resolve "if") [(.comparison (.call (.resolve "Both") [(.dotCall (.resolve "R2") "Algorithm" (some [.num 6])), (.dotCall (.resolve "R") "Algorithm" (some [.num 5]))]) [{ op := .gt, operand := (.num 0) }]), (.call (.resolve "Cap") [(.call (.resolve "Inc") [.num 0])]), (.call (.resolve "Cap") [(.call (.resolve "Dec") [.num 0])])])])) with requiredOwnerDepths := some [("y", some 0)] }] [(.call (.resolve "A") [.num 5]), .resolve "P"])] [(.call (.resolve "F") [.num 1])]))
#guard obs hp_27d == "ok raw=S[6, 6] n=1"
#guard structural hp_27d == some "kl-struct-v1:2:n3:6e0s2:0,0,;"
#guard exposureAgrees hp_27d
#guard !exposureAgrees (eraseExposure hp_27d)
#guard cacheEntries hp_27d "P" == some 1
#guard cacheEntries hp_27d "R" == some 1
#guard cacheEntries hp_27d "R2" == some 1
#guard cacheTotal hp_27d == some 3
#guard openConsumptions hp_27d == some []
#guard openReceiverConsumptions hp_27d == some []
#guard openInvocationReceiverConsumptions hp_27d == some ["A|R2|Pkg.Inner|exported@|Pkg.Inner:Pkg.Inner[captured(k)]@1", "A|R2|Pkg.Inner|exported@|Pkg.Inner:Pkg.Inner[captured(k)]@1", "A|R|Lib.Sub|exported@|Pkg.Inner:Pkg.Inner[captured(k)]@1;Lib.Sub:Lib.Sub[captured(y)]@0", "A|R|Lib.Sub|exported@|Pkg.Inner:Pkg.Inner[captured(k)]@1;Lib.Sub:Lib.Sub[captured(y)]@0"]
#guard openReceiverHeadConsumptions hp_27d == some []
#guard openReceiverHeadRepeats hp_27d == some []
#guard openPlainCallConsumptions hp_27d == some []
#guard openPlainRouteConsumptions hp_27d == some ["A|R|Lib.Sub|exported@|Pkg.Inner:Pkg.Inner[captured(k)]@1;Lib.Sub:Lib.Sub[captured(y)]@0", "A|R2|Pkg.Inner|exported@|Pkg.Inner:Pkg.Inner[captured(k)]@1"]
#guard openInvokeCalleeConsumptions hp_27d == some []
#guard heldPlanEvents hp_27d == some []

-- HP-28a: R-1 invoke callee: Twice runs one captured plan G(k) twice; each execution reads G afresh (two equal lookups, two ticks)
def hp_28a : Expr :=
  (.algorithmExpr (alg [] [] [privateProp "Cap" (algWithParameters [{ name := "r", kind := .metaRef }] [] [] [.param "r"]), privateProp "F" (alg ["y"] [(.dotCall (.resolve "Box") "Sub" none)] [privateProp "Box" (alg [] [] [{ (publicLocalProp "Sub" (.localCapturedAncestorParams ["y"]) (.alias none [] [publicProp "V" (alg [] [] [] [.num 7]), publicProp "R" (alg [] [] [] [(.call (.resolve "Cap") [(.call (.resolve "Inc") [.num 1])])]), publicProp "G" (alg ["x"] [] [] [(.binary .add (.param "x") (.call (.resolve "tick") []))]), publicProp "H" (alg ["x"] [] [] [(.binary .add (.binary .add (.param "x") (.num 2)) (.call (.resolve "tick") []))]), publicProp "Ext" (alg ["a", "b"] [] [] [(.binary .add (.param "b") (.call (.resolve "tick") []))])] (.param "y") none false)) with requiredOwnerDepths := some [("y", some 1)] }] [.num 0]), { (privateLocalProp "A" (.localCapturedAncestorParams ["y"]) (.alias none [] [] ((.dotCall (.call (.resolve "Sel") [.num 0]) "Algorithm" none)))) with requiredOwnerDepths := some [("y", some 0)] }, { (privateLocalProp "P" (.localCapturedAncestorParams ["y"]) (alg [] [] [] [(.binary .add (.call (.resolve "A") [.num 5]) (.num 0))])) with requiredOwnerDepths := some [("y", some 0)] }, privateProp "Inc" (alg ["x"] [] [] [(.binary .add (.param "x") (.num 1))]), privateProp "Twice" (algWithParameters [{ name := "r", kind := .metaRef }] [] [] [(.binary .add (.dotCall (.param "r") "Invoke" (some [])) (.dotCall (.param "r") "Invoke" (some [])))]), { (privateLocalProp "Sel" (.localCapturedAncestorParams ["y"]) (alg ["k"] [] [] [(.call (.resolve "if") [(.comparison (.call (.resolve "Twice") [(.call (.resolve "G") [.param "k"])]) [{ op := .gt, operand := (.num 0) }]), (.call (.resolve "Cap") [(.call (.resolve "Inc") [.param "k"])]), (.call (.resolve "Cap") [(.call (.resolve "Inc") [.param "k"])])])])) with requiredOwnerDepths := some [("y", some 0)] }] [(.call (.resolve "A") [.num 5]), .resolve "P"])] [(.call (.resolve "F") [.num 1])]))
#guard obs hp_28a == "ok raw=S[6, 6] n=1"
#guard structural hp_28a == some "kl-struct-v1:2:n3:6e0s2:0,0,;"
#guard ((runCountedM hp_28a).runState EvalState.empty).2.tickCounter == 2
#guard exposureAgrees hp_28a
#guard !exposureAgrees (eraseExposure hp_28a)
#guard cacheEntries hp_28a "P" == some 1
#guard cacheTotal hp_28a == some 1
#guard openConsumptions hp_28a == some []
#guard openReceiverConsumptions hp_28a == some []
#guard openInvocationReceiverConsumptions hp_28a == some []
#guard openReceiverHeadConsumptions hp_28a == some []
#guard openReceiverHeadRepeats hp_28a == some []
#guard openPlainCallConsumptions hp_28a == some []
#guard openPlainRouteConsumptions hp_28a == some []
#guard openInvokeCalleeConsumptions hp_28a == some ["A|G|Box.Sub|exported@|Box.Sub:Box.Sub[captured(y)]@0", "A|G|Box.Sub|exported@|Box.Sub:Box.Sub[captured(y)]@0"]
#guard openInvokeTicks hp_28a == some [0, 1]
#guard heldPlanEvents hp_28a == some []

-- HP-28b: R-1 invoke callee: Invoke(), the VALUE, Invoke(), the VALUE again — G read twice by the executions and once by the memoized VALUE (three ticks)
def hp_28b : Expr :=
  (.algorithmExpr (alg [] [] [privateProp "Cap" (algWithParameters [{ name := "r", kind := .metaRef }] [] [] [.param "r"]), privateProp "F" (alg ["y"] [(.dotCall (.resolve "Box") "Sub" none)] [privateProp "Box" (alg [] [] [{ (publicLocalProp "Sub" (.localCapturedAncestorParams ["y"]) (.alias none [] [publicProp "V" (alg [] [] [] [.num 7]), publicProp "R" (alg [] [] [] [(.call (.resolve "Cap") [(.call (.resolve "Inc") [.num 1])])]), publicProp "G" (alg ["x"] [] [] [(.binary .add (.param "x") (.call (.resolve "tick") []))]), publicProp "H" (alg ["x"] [] [] [(.binary .add (.binary .add (.param "x") (.num 2)) (.call (.resolve "tick") []))]), publicProp "Ext" (alg ["a", "b"] [] [] [(.binary .add (.param "b") (.call (.resolve "tick") []))])] (.param "y") none false)) with requiredOwnerDepths := some [("y", some 1)] }] [.num 0]), { (privateLocalProp "A" (.localCapturedAncestorParams ["y"]) (.alias none [] [] ((.dotCall (.call (.resolve "Sel") [.num 0]) "Algorithm" none)))) with requiredOwnerDepths := some [("y", some 0)] }, { (privateLocalProp "P" (.localCapturedAncestorParams ["y"]) (alg [] [] [] [(.binary .add (.call (.resolve "A") [.num 5]) (.num 0))])) with requiredOwnerDepths := some [("y", some 0)] }, privateProp "Inc" (alg ["x"] [] [] [(.binary .add (.param "x") (.num 1))]), privateProp "Mix" (alg ["v"] [] [] [(.binary .add (.binary .add (.binary .add (.dotCall (.call (.resolve "Cap") [.param "v"]) "Invoke" (some [])) (.param "v")) (.dotCall (.call (.resolve "Cap") [.param "v"]) "Invoke" (some []))) (.param "v"))]), { (privateLocalProp "Sel" (.localCapturedAncestorParams ["y"]) (alg ["k"] [] [] [(.call (.resolve "if") [(.comparison (.call (.resolve "Mix") [(.call (.resolve "G") [.param "k"])]) [{ op := .gt, operand := (.num 0) }]), (.call (.resolve "Cap") [(.call (.resolve "Inc") [.param "k"])]), (.call (.resolve "Cap") [(.call (.resolve "Inc") [.param "k"])])])])) with requiredOwnerDepths := some [("y", some 0)] }] [(.call (.resolve "A") [.num 5]), .resolve "P"])] [(.call (.resolve "F") [.num 1])]))
#guard obs hp_28b == "ok raw=S[6, 6] n=1"
#guard structural hp_28b == some "kl-struct-v1:2:n3:6e0s2:0,0,;"
#guard ((runCountedM hp_28b).runState EvalState.empty).2.tickCounter == 3
#guard exposureAgrees hp_28b
#guard !exposureAgrees (eraseExposure hp_28b)
#guard cacheEntries hp_28b "P" == some 1
#guard cacheTotal hp_28b == some 1
#guard openConsumptions hp_28b == some []
#guard openReceiverConsumptions hp_28b == some []
#guard openInvocationReceiverConsumptions hp_28b == some []
#guard openReceiverHeadConsumptions hp_28b == some []
#guard openReceiverHeadRepeats hp_28b == some []
#guard openPlainCallConsumptions hp_28b == some ["A|G|Box.Sub|exported@|Box.Sub:Box.Sub[captured(y)]@0"]
#guard openPlainRouteConsumptions hp_28b == some []
#guard openInvokeCalleeConsumptions hp_28b == some ["A|G|Box.Sub|exported@|Box.Sub:Box.Sub[captured(y)]@0", "A|G|Box.Sub|exported@|Box.Sub:Box.Sub[captured(y)]@0"]
#guard openInvokeTicks hp_28b == some [0, 2]
#guard heldPlanEvents hp_28b == some []

-- HP-28c: R-1 invoke callees: g, h, g executions of two plans interleave G, H, G against the allocation order G, H
def hp_28c : Expr :=
  (.algorithmExpr (alg [] [] [privateProp "Cap" (algWithParameters [{ name := "r", kind := .metaRef }] [] [] [.param "r"]), privateProp "F" (alg ["y"] [(.dotCall (.resolve "Box") "Sub" none)] [privateProp "Box" (alg [] [] [{ (publicLocalProp "Sub" (.localCapturedAncestorParams ["y"]) (.alias none [] [publicProp "V" (alg [] [] [] [.num 7]), publicProp "R" (alg [] [] [] [(.call (.resolve "Cap") [(.call (.resolve "Inc") [.num 1])])]), publicProp "G" (alg ["x"] [] [] [(.binary .add (.param "x") (.call (.resolve "tick") []))]), publicProp "H" (alg ["x"] [] [] [(.binary .add (.binary .add (.param "x") (.num 2)) (.call (.resolve "tick") []))]), publicProp "Ext" (alg ["a", "b"] [] [] [(.binary .add (.param "b") (.call (.resolve "tick") []))])] (.param "y") none false)) with requiredOwnerDepths := some [("y", some 1)] }] [.num 0]), { (privateLocalProp "A" (.localCapturedAncestorParams ["y"]) (.alias none [] [] ((.dotCall (.call (.resolve "Sel") [.num 0]) "Algorithm" none)))) with requiredOwnerDepths := some [("y", some 0)] }, { (privateLocalProp "P" (.localCapturedAncestorParams ["y"]) (alg [] [] [] [(.binary .add (.call (.resolve "A") [.num 5]) (.num 0))])) with requiredOwnerDepths := some [("y", some 0)] }, privateProp "Inc" (alg ["x"] [] [] [(.binary .add (.param "x") (.num 1))]), privateProp "Inter" (algWithParameters [{ name := "g", kind := .metaRef }, { name := "h", kind := .metaRef }] [] [] [(.binary .add (.binary .add (.dotCall (.param "g") "Invoke" (some [])) (.dotCall (.param "h") "Invoke" (some []))) (.dotCall (.param "g") "Invoke" (some [])))]), { (privateLocalProp "Sel" (.localCapturedAncestorParams ["y"]) (alg ["k"] [] [] [(.call (.resolve "if") [(.comparison (.call (.resolve "Inter") [(.call (.resolve "G") [.param "k"]), (.call (.resolve "H") [.param "k"])]) [{ op := .gt, operand := (.num 0) }]), (.call (.resolve "Cap") [(.call (.resolve "Inc") [.param "k"])]), (.call (.resolve "Cap") [(.call (.resolve "Inc") [.param "k"])])])])) with requiredOwnerDepths := some [("y", some 0)] }] [(.call (.resolve "A") [.num 5]), .resolve "P"])] [(.call (.resolve "F") [.num 1])]))
#guard obs hp_28c == "ok raw=S[6, 6] n=1"
#guard structural hp_28c == some "kl-struct-v1:2:n3:6e0s2:0,0,;"
#guard ((runCountedM hp_28c).runState EvalState.empty).2.tickCounter == 3
#guard exposureAgrees hp_28c
#guard !exposureAgrees (eraseExposure hp_28c)
#guard cacheEntries hp_28c "P" == some 1
#guard cacheTotal hp_28c == some 1
#guard openConsumptions hp_28c == some []
#guard openReceiverConsumptions hp_28c == some []
#guard openInvocationReceiverConsumptions hp_28c == some []
#guard openReceiverHeadConsumptions hp_28c == some []
#guard openReceiverHeadRepeats hp_28c == some []
#guard openPlainCallConsumptions hp_28c == some []
#guard openPlainRouteConsumptions hp_28c == some []
#guard openInvokeCalleeConsumptions hp_28c == some ["A|G|Box.Sub|exported@|Box.Sub:Box.Sub[captured(y)]@0", "A|H|Box.Sub|exported@|Box.Sub:Box.Sub[captured(y)]@0", "A|G|Box.Sub|exported@|Box.Sub:Box.Sub[captured(y)]@0"]
#guard openInvokeTicks hp_28c == some [0, 1, 2]
#guard heldPlanEvents hp_28c == some []

-- HP-28d: R-1 invoke callee: two executions around two calls of the projected callee cell, whose projection reads G once (four ticks)
def hp_28d : Expr :=
  (.algorithmExpr (alg [] [] [privateProp "Cap" (algWithParameters [{ name := "r", kind := .metaRef }] [] [] [.param "r"]), privateProp "F" (alg ["y"] [(.dotCall (.resolve "Box") "Sub" none)] [privateProp "Box" (alg [] [] [{ (publicLocalProp "Sub" (.localCapturedAncestorParams ["y"]) (.alias none [] [publicProp "V" (alg [] [] [] [.num 7]), publicProp "R" (alg [] [] [] [(.call (.resolve "Cap") [(.call (.resolve "Inc") [.num 1])])]), publicProp "G" (alg ["x"] [] [] [(.binary .add (.param "x") (.call (.resolve "tick") []))]), publicProp "H" (alg ["x"] [] [] [(.binary .add (.binary .add (.param "x") (.num 2)) (.call (.resolve "tick") []))]), publicProp "Ext" (alg ["a", "b"] [] [] [(.binary .add (.param "b") (.call (.resolve "tick") []))])] (.param "y") none false)) with requiredOwnerDepths := some [("y", some 1)] }] [.num 0]), { (privateLocalProp "A" (.localCapturedAncestorParams ["y"]) (.alias none [] [] ((.dotCall (.call (.resolve "Sel") [.num 0]) "Algorithm" none)))) with requiredOwnerDepths := some [("y", some 0)] }, { (privateLocalProp "P" (.localCapturedAncestorParams ["y"]) (alg [] [] [] [(.binary .add (.call (.resolve "A") [.num 5]) (.num 0))])) with requiredOwnerDepths := some [("y", some 0)] }, privateProp "Inc" (alg ["x"] [] [] [(.binary .add (.param "x") (.num 1))]), privateProp "Proj" (algWithParameters [{ name := "r", kind := .metaRef }] [] [] [(.binary .add (.binary .add (.binary .add (.dotCall (.param "r") "Invoke" (some [])) (.dotCall (.param "r") "Algorithm" (some [.num 5]))) (.dotCall (.param "r") "Invoke" (some []))) (.dotCall (.param "r") "Algorithm" (some [.num 6])))]), { (privateLocalProp "Sel" (.localCapturedAncestorParams ["y"]) (alg ["k"] [] [] [(.call (.resolve "if") [(.comparison (.call (.resolve "Proj") [(.call (.resolve "G") [.param "k"])]) [{ op := .gt, operand := (.num 0) }]), (.call (.resolve "Cap") [(.call (.resolve "Inc") [.param "k"])]), (.call (.resolve "Cap") [(.call (.resolve "Inc") [.param "k"])])])])) with requiredOwnerDepths := some [("y", some 0)] }] [(.call (.resolve "A") [.num 5]), .resolve "P"])] [(.call (.resolve "F") [.num 1])]))
#guard obs hp_28d == "ok raw=S[6, 6] n=1"
#guard structural hp_28d == some "kl-struct-v1:2:n3:6e0s2:0,0,;"
#guard ((runCountedM hp_28d).runState EvalState.empty).2.tickCounter == 4
#guard exposureAgrees hp_28d
#guard !exposureAgrees (eraseExposure hp_28d)
#guard cacheEntries hp_28d "P" == some 1
#guard cacheTotal hp_28d == some 1
#guard openConsumptions hp_28d == some ["A|G|Box.Sub|exported@|Box.Sub:Box.Sub[captured(y)]@0"]
#guard openReceiverConsumptions hp_28d == some []
#guard openInvocationReceiverConsumptions hp_28d == some []
#guard openReceiverHeadConsumptions hp_28d == some []
#guard openReceiverHeadRepeats hp_28d == some []
#guard openPlainCallConsumptions hp_28d == some []
#guard openPlainRouteConsumptions hp_28d == some []
#guard openInvokeCalleeConsumptions hp_28d == some ["A|G|Box.Sub|exported@|Box.Sub:Box.Sub[captured(y)]@0", "A|G|Box.Sub|exported@|Box.Sub:Box.Sub[captured(y)]@0"]
#guard openInvokeTicks hp_28d == some [0, 2]
#guard heldPlanEvents hp_28d == some []

-- HP-28e: R-1 invoke callee on the extension route: the first execution classifies V.Ext(k) (V once), each execution reads Ext afresh
def hp_28e : Expr :=
  (.algorithmExpr (alg [] [] [privateProp "Cap" (algWithParameters [{ name := "r", kind := .metaRef }] [] [] [.param "r"]), privateProp "F" (alg ["y"] [(.dotCall (.resolve "Box") "Sub" none)] [privateProp "Box" (alg [] [] [{ (publicLocalProp "Sub" (.localCapturedAncestorParams ["y"]) (.alias none [] [publicProp "V" (alg [] [] [] [.num 7]), publicProp "R" (alg [] [] [] [(.call (.resolve "Cap") [(.call (.resolve "Inc") [.num 1])])]), publicProp "G" (alg ["x"] [] [] [(.binary .add (.param "x") (.call (.resolve "tick") []))]), publicProp "H" (alg ["x"] [] [] [(.binary .add (.binary .add (.param "x") (.num 2)) (.call (.resolve "tick") []))]), publicProp "Ext" (alg ["a", "b"] [] [] [(.binary .add (.param "b") (.call (.resolve "tick") []))])] (.param "y") none false)) with requiredOwnerDepths := some [("y", some 1)] }] [.num 0]), { (privateLocalProp "A" (.localCapturedAncestorParams ["y"]) (.alias none [] [] ((.dotCall (.call (.resolve "Sel") [.num 0]) "Algorithm" none)))) with requiredOwnerDepths := some [("y", some 0)] }, { (privateLocalProp "P" (.localCapturedAncestorParams ["y"]) (alg [] [] [] [(.binary .add (.call (.resolve "A") [.num 5]) (.num 0))])) with requiredOwnerDepths := some [("y", some 0)] }, privateProp "Inc" (alg ["x"] [] [] [(.binary .add (.param "x") (.num 1))]), privateProp "Twice" (algWithParameters [{ name := "r", kind := .metaRef }] [] [] [(.binary .add (.dotCall (.param "r") "Invoke" (some [])) (.dotCall (.param "r") "Invoke" (some [])))]), { (privateLocalProp "Sel" (.localCapturedAncestorParams ["y"]) (alg ["k"] [] [] [(.call (.resolve "if") [(.comparison (.call (.resolve "Twice") [(.dotCall (.resolve "V") "Ext" (some [.param "k"]))]) [{ op := .gt, operand := (.num 0) }]), (.call (.resolve "Cap") [(.call (.resolve "Inc") [.param "k"])]), (.call (.resolve "Cap") [(.call (.resolve "Inc") [.param "k"])])])])) with requiredOwnerDepths := some [("y", some 0)] }] [(.call (.resolve "A") [.num 5]), .resolve "P"])] [(.call (.resolve "F") [.num 1])]))
#guard obs hp_28e == "ok raw=S[6, 6] n=1"
#guard structural hp_28e == some "kl-struct-v1:2:n3:6e0s2:0,0,;"
#guard ((runCountedM hp_28e).runState EvalState.empty).2.tickCounter == 2
#guard exposureAgrees hp_28e
#guard !exposureAgrees (eraseExposure hp_28e)
#guard cacheEntries hp_28e "P" == some 1
#guard cacheTotal hp_28e == some 1
#guard openConsumptions hp_28e == some []
#guard openReceiverConsumptions hp_28e == some []
#guard openInvocationReceiverConsumptions hp_28e == some []
#guard openReceiverHeadConsumptions hp_28e == some []
#guard openReceiverHeadRepeats hp_28e == some []
#guard openPlainCallConsumptions hp_28e == some []
#guard openPlainRouteConsumptions hp_28e == some ["A|V|Box.Sub|exported@|Box.Sub:Box.Sub[captured(y)]@0"]
#guard openInvokeCalleeConsumptions hp_28e == some ["A|Ext|Box.Sub|exported@|Box.Sub:Box.Sub[captured(y)]@0", "A|Ext|Box.Sub|exported@|Box.Sub:Box.Sub[captured(y)]@0"]
#guard openInvokeTicks hp_28e == some [0, 1]
#guard heldPlanEvents hp_28e == some []

-- HP-28f: R-1 invoke callee: the falsely exported sibling establishes the cell; the first execution's lookup of G is refused at its step Sub, and no second execution runs
def hp_28f : Expr :=
  (.algorithmExpr (alg [] [] [privateProp "Cap" (algWithParameters [{ name := "r", kind := .metaRef }] [] [] [.param "r"]), privateProp "F" (alg ["y"] [(.dotCall (.resolve "Box") "Sub" none)] [privateProp "Box" (alg [] [] [{ (publicLocalProp "Sub" (.localCapturedAncestorParams ["y"]) (.alias none [] [publicProp "V" (alg [] [] [] [.num 7]), publicProp "R" (alg [] [] [] [(.call (.resolve "Cap") [(.call (.resolve "Inc") [.num 1])])]), publicProp "G" (alg ["x"] [] [] [(.binary .add (.param "x") (.call (.resolve "tick") []))]), publicProp "H" (alg ["x"] [] [] [(.binary .add (.binary .add (.param "x") (.num 2)) (.call (.resolve "tick") []))]), publicProp "Ext" (alg ["a", "b"] [] [] [(.binary .add (.param "b") (.call (.resolve "tick") []))])] (.param "y") none false)) with requiredOwnerDepths := some [("y", some 1)] }] [.num 0]), { (privateLocalProp "A" (.localCapturedAncestorParams ["y"]) (.alias none [] [] ((.dotCall (.call (.resolve "Sel") [.num 0]) "Algorithm" none)))) with requiredOwnerDepths := some [("y", some 0)] }, privateProp "P" (alg [] [] [] [(.binary .add (.call (.resolve "A") [.num 5]) (.num 0))]), privateProp "Inc" (alg ["x"] [] [] [(.binary .add (.param "x") (.num 1))]), privateProp "Twice" (algWithParameters [{ name := "r", kind := .metaRef }] [] [] [(.binary .add (.dotCall (.param "r") "Invoke" (some [])) (.dotCall (.param "r") "Invoke" (some [])))]), { (privateLocalProp "Sel" (.localCapturedAncestorParams ["y"]) (alg ["k"] [] [] [(.call (.resolve "if") [(.comparison (.call (.resolve "Twice") [(.call (.resolve "G") [.param "k"])]) [{ op := .gt, operand := (.num 0) }]), (.call (.resolve "Cap") [(.call (.resolve "Inc") [.param "k"])]), (.call (.resolve "Cap") [(.call (.resolve "Inc") [.param "k"])])])])) with requiredOwnerDepths := some [("y", some 0)] }] [.resolve "P", (.call (.resolve "A") [.num 5])])] [(.call (.resolve "F") [.num 1])]))
#guard obs hp_28f == "err localOnlyProperty"
#guard errorObs hp_28f == .matched (some { kind := "localOnlyProperty", names := ["Sub", "captured"], counts := [] })
#guard ((runCountedM hp_28f).runState EvalState.empty).2.tickCounter == 0
#guard cacheEntries hp_28f "P" == some 0
#guard cacheTotal hp_28f == some 0
#guard openConsumptions hp_28f == some []
#guard openReceiverConsumptions hp_28f == some []
#guard openInvocationReceiverConsumptions hp_28f == some []
#guard openReceiverHeadConsumptions hp_28f == some []
#guard openReceiverHeadRepeats hp_28f == some []
#guard openPlainCallConsumptions hp_28f == some []
#guard openPlainRouteConsumptions hp_28f == some []
#guard openInvokeCalleeConsumptions hp_28f == some ["A|G|Box.Sub|exported@|Box.Sub:Box.Sub[captured(y)]@0"]
#guard openInvokeTicks hp_28f == some [0]
#guard heldPlanEvents hp_28f == some []

-- HP-28g: R-1 invoke control: two executions of an .Algorithm-route plan read no callee afresh; its route reads R once and its retained receiver R twice
def hp_28g : Expr :=
  (.algorithmExpr (alg [] [] [privateProp "Cap" (algWithParameters [{ name := "r", kind := .metaRef }] [] [] [.param "r"]), privateProp "F" (alg ["y"] [(.dotCall (.resolve "Box") "Sub" none)] [privateProp "Box" (alg [] [] [{ (publicLocalProp "Sub" (.localCapturedAncestorParams ["y"]) (.alias none [] [publicProp "V" (alg [] [] [] [.num 7]), publicProp "R" (alg [] [] [] [(.call (.resolve "Cap") [(.call (.resolve "Inc") [.num 1])])]), publicProp "G" (alg ["x"] [] [] [(.binary .add (.param "x") (.call (.resolve "tick") []))]), publicProp "H" (alg ["x"] [] [] [(.binary .add (.binary .add (.param "x") (.num 2)) (.call (.resolve "tick") []))]), publicProp "Ext" (alg ["a", "b"] [] [] [(.binary .add (.param "b") (.call (.resolve "tick") []))])] (.param "y") none false)) with requiredOwnerDepths := some [("y", some 1)] }] [.num 0]), { (privateLocalProp "A" (.localCapturedAncestorParams ["y"]) (.alias none [] [] ((.dotCall (.call (.resolve "Sel") [.num 0]) "Algorithm" none)))) with requiredOwnerDepths := some [("y", some 0)] }, { (privateLocalProp "P" (.localCapturedAncestorParams ["y"]) (alg [] [] [] [(.binary .add (.call (.resolve "A") [.num 5]) (.num 0))])) with requiredOwnerDepths := some [("y", some 0)] }, privateProp "Inc" (alg ["x"] [] [] [(.binary .add (.param "x") (.num 1))]), privateProp "Twice" (algWithParameters [{ name := "r", kind := .metaRef }] [] [] [(.binary .add (.dotCall (.param "r") "Invoke" (some [])) (.dotCall (.param "r") "Invoke" (some [])))]), { (privateLocalProp "Sel" (.localCapturedAncestorParams ["y"]) (alg ["k"] [] [] [(.call (.resolve "if") [(.comparison (.call (.resolve "Twice") [(.dotCall (.resolve "R") "Algorithm" (some [.num 5]))]) [{ op := .gt, operand := (.num 0) }]), (.call (.resolve "Cap") [(.call (.resolve "Inc") [.param "k"])]), (.call (.resolve "Cap") [(.call (.resolve "Inc") [.param "k"])])])])) with requiredOwnerDepths := some [("y", some 0)] }] [(.call (.resolve "A") [.num 5]), .resolve "P"])] [(.call (.resolve "F") [.num 1])]))
#guard obs hp_28g == "ok raw=S[6, 6] n=1"
#guard structural hp_28g == some "kl-struct-v1:2:n3:6e0s2:0,0,;"
#guard ((runCountedM hp_28g).runState EvalState.empty).2.tickCounter == 0
#guard exposureAgrees hp_28g
#guard !exposureAgrees (eraseExposure hp_28g)
#guard cacheEntries hp_28g "P" == some 1
#guard cacheEntries hp_28g "R" == some 1
#guard cacheTotal hp_28g == some 2
#guard openConsumptions hp_28g == some []
#guard openReceiverConsumptions hp_28g == some []
#guard openInvocationReceiverConsumptions hp_28g == some ["A|R|Box.Sub|exported@|Box.Sub:Box.Sub[captured(y)]@0", "A|R|Box.Sub|exported@|Box.Sub:Box.Sub[captured(y)]@0"]
#guard openReceiverHeadConsumptions hp_28g == some []
#guard openReceiverHeadRepeats hp_28g == some []
#guard openPlainCallConsumptions hp_28g == some []
#guard openPlainRouteConsumptions hp_28g == some ["A|R|Box.Sub|exported@|Box.Sub:Box.Sub[captured(y)]@0"]
#guard openInvokeCalleeConsumptions hp_28g == some []
#guard openInvokeTicks hp_28g == some []
#guard heldPlanEvents hp_28g == some []

-- HP-28h: R-1 invoke callee: the VALUE first (G once, memoized), then one execution reads G afresh (two ticks)
def hp_28h : Expr :=
  (.algorithmExpr (alg [] [] [privateProp "Cap" (algWithParameters [{ name := "r", kind := .metaRef }] [] [] [.param "r"]), privateProp "F" (alg ["y"] [(.dotCall (.resolve "Box") "Sub" none)] [privateProp "Box" (alg [] [] [{ (publicLocalProp "Sub" (.localCapturedAncestorParams ["y"]) (.alias none [] [publicProp "V" (alg [] [] [] [.num 7]), publicProp "R" (alg [] [] [] [(.call (.resolve "Cap") [(.call (.resolve "Inc") [.num 1])])]), publicProp "G" (alg ["x"] [] [] [(.binary .add (.param "x") (.call (.resolve "tick") []))]), publicProp "H" (alg ["x"] [] [] [(.binary .add (.binary .add (.param "x") (.num 2)) (.call (.resolve "tick") []))]), publicProp "Ext" (alg ["a", "b"] [] [] [(.binary .add (.param "b") (.call (.resolve "tick") []))])] (.param "y") none false)) with requiredOwnerDepths := some [("y", some 1)] }] [.num 0]), { (privateLocalProp "A" (.localCapturedAncestorParams ["y"]) (.alias none [] [] ((.dotCall (.call (.resolve "Sel") [.num 0]) "Algorithm" none)))) with requiredOwnerDepths := some [("y", some 0)] }, { (privateLocalProp "P" (.localCapturedAncestorParams ["y"]) (alg [] [] [] [(.binary .add (.call (.resolve "A") [.num 5]) (.num 0))])) with requiredOwnerDepths := some [("y", some 0)] }, privateProp "Inc" (alg ["x"] [] [] [(.binary .add (.param "x") (.num 1))]), privateProp "Mix2" (alg ["v"] [] [] [(.binary .add (.binary .add (.param "v") (.dotCall (.call (.resolve "Cap") [.param "v"]) "Invoke" (some []))) (.param "v"))]), { (privateLocalProp "Sel" (.localCapturedAncestorParams ["y"]) (alg ["k"] [] [] [(.call (.resolve "if") [(.comparison (.call (.resolve "Mix2") [(.call (.resolve "G") [.param "k"])]) [{ op := .gt, operand := (.num 0) }]), (.call (.resolve "Cap") [(.call (.resolve "Inc") [.param "k"])]), (.call (.resolve "Cap") [(.call (.resolve "Inc") [.param "k"])])])])) with requiredOwnerDepths := some [("y", some 0)] }] [(.call (.resolve "A") [.num 5]), .resolve "P"])] [(.call (.resolve "F") [.num 1])]))
#guard obs hp_28h == "ok raw=S[6, 6] n=1"
#guard structural hp_28h == some "kl-struct-v1:2:n3:6e0s2:0,0,;"
#guard ((runCountedM hp_28h).runState EvalState.empty).2.tickCounter == 2
#guard exposureAgrees hp_28h
#guard !exposureAgrees (eraseExposure hp_28h)
#guard cacheEntries hp_28h "P" == some 1
#guard cacheTotal hp_28h == some 1
#guard openConsumptions hp_28h == some []
#guard openReceiverConsumptions hp_28h == some []
#guard openInvocationReceiverConsumptions hp_28h == some []
#guard openReceiverHeadConsumptions hp_28h == some []
#guard openReceiverHeadRepeats hp_28h == some []
#guard openPlainCallConsumptions hp_28h == some ["A|G|Box.Sub|exported@|Box.Sub:Box.Sub[captured(y)]@0"]
#guard openPlainRouteConsumptions hp_28h == some []
#guard openInvokeCalleeConsumptions hp_28h == some ["A|G|Box.Sub|exported@|Box.Sub:Box.Sub[captured(y)]@0"]
#guard openInvokeTicks hp_28h == some [1]
#guard heldPlanEvents hp_28h == some []

-- HP-29a: R-1 S6: the detached reader reuses a retained alias cell with no property of its own and receives the placeholder payload (alias, conditional) with the reason unnamedAliasReuse
def hp_29a : Expr :=
  (.algorithmExpr (alg [] [] [privateProp "B" (.alias none [] [] ((.dotCall (.call (.resolve "F") [(.algorithmExpr (alg [] [] [privateProp "M" (alg ["k"] [] [] [(.binary .add (.param "k") (.num 1))])] []))]) "Algorithm" none))), privateProp "X" (alg [] [] [] [(.call (.resolve "B") [.num 0])]), privateProp "Cap" (algWithParameters [{ name := "r", kind := .metaRef }] [] [] [.param "r"]), privateProp "Wrap" (alg ["g"] [] [] [(.call (.resolve "Cap") [(.call (.param "g") [.num 0])])]), privateProp "F" (alg ["y"] [] [privateProp "P" (alg [] [] [] [(.dotCall (.resolve "X") "Algorithm" (some [.num 5]))]), { (privateLocalProp "Sel" (.localCapturedAncestorParams ["y"]) (alg ["k"] [] [] [(.call (.resolve "if") [(.comparison (.param "k") [{ op := .eq, operand := (.num 0) }]), (.call (.resolve "Wrap") [(.algorithmExpr (.alias none [] [] ((.dotCall (.param "y") "M" none)) none false))]), (.call (.resolve "if") [(.comparison (.param "k") [{ op := .eq, operand := (.num 1) }]), .resolve "P", .num 7])])])) with requiredOwnerDepths := some [("y", some 0)] }] [(.call (.resolve "Cap") [(.call (.resolve "Sel") [.num 0])])])] [(.call (.resolve "B") [.num 7]), (.dotCall (.resolve "X") "Algorithm" (some [.num 0])), (.call (.resolve "B") [.num 1])]))
#guard obs hp_29a == "err localOnlyProperty"
#guard errorObs hp_29a == .matched (some { kind := "localOnlyProperty", names := ["alias", "conditional", "unnamedAliasReuse"], counts := [] })
#guard exposureAgrees hp_29a
#guard !exposureAgrees (eraseExposure hp_29a)
#guard cacheEntries hp_29a "P" == some 0
#guard cacheEntries hp_29a "X" == some 1
#guard cacheTotal hp_29a == some 1
#guard openConsumptions hp_29a == some []
#guard openReceiverConsumptions hp_29a == some []
#guard openInvocationReceiverConsumptions hp_29a == some []
#guard openReceiverHeadConsumptions hp_29a == some []
#guard openReceiverHeadRepeats hp_29a == some []
#guard openPlainCallConsumptions hp_29a == some []
#guard openPlainRouteConsumptions hp_29a == some []
#guard openInvokeCalleeConsumptions hp_29a == some []
#guard heldPlanEvents hp_29a == some []

-- HP-29b: R-1 S6 control: the exported reader first establishes the cell itself, and its read of y is refused where it occurs (unknownName y)
def hp_29b : Expr :=
  (.algorithmExpr (alg [] [] [privateProp "B" (.alias none [] [] ((.dotCall (.call (.resolve "F") [(.algorithmExpr (alg [] [] [privateProp "M" (alg ["k"] [] [] [(.binary .add (.param "k") (.num 1))])] []))]) "Algorithm" none))), privateProp "X" (alg [] [] [] [(.call (.resolve "B") [.num 0])]), privateProp "Cap" (algWithParameters [{ name := "r", kind := .metaRef }] [] [] [.param "r"]), privateProp "Wrap" (alg ["g"] [] [] [(.call (.resolve "Cap") [(.call (.param "g") [.num 0])])]), privateProp "F" (alg ["y"] [] [privateProp "P" (alg [] [] [] [(.dotCall (.resolve "X") "Algorithm" (some [.num 5]))]), { (privateLocalProp "Sel" (.localCapturedAncestorParams ["y"]) (alg ["k"] [] [] [(.call (.resolve "if") [(.comparison (.param "k") [{ op := .eq, operand := (.num 0) }]), (.call (.resolve "Wrap") [(.algorithmExpr (.alias none [] [] ((.dotCall (.param "y") "M" none)) none false))]), (.call (.resolve "if") [(.comparison (.param "k") [{ op := .eq, operand := (.num 1) }]), .resolve "P", .num 7])])])) with requiredOwnerDepths := some [("y", some 0)] }] [(.call (.resolve "Cap") [(.call (.resolve "Sel") [.num 0])])])] [(.call (.resolve "B") [.num 7]), (.call (.resolve "B") [.num 1]), (.dotCall (.resolve "X") "Algorithm" (some [.num 0]))]))
#guard obs hp_29b == "err unknownName"
#guard errorObs hp_29b == .matched (some { kind := "unknownName", names := ["y"], counts := [] })
#guard exposureAgrees hp_29b
#guard !exposureAgrees (eraseExposure hp_29b)
#guard cacheEntries hp_29b "P" == some 0
#guard cacheEntries hp_29b "X" == some 1
#guard cacheTotal hp_29b == some 1
#guard openConsumptions hp_29b == some []
#guard openReceiverConsumptions hp_29b == some []
#guard openInvocationReceiverConsumptions hp_29b == some []
#guard openReceiverHeadConsumptions hp_29b == some []
#guard openReceiverHeadRepeats hp_29b == some []
#guard openPlainCallConsumptions hp_29b == some []
#guard openPlainRouteConsumptions hp_29b == some []
#guard openInvokeCalleeConsumptions hp_29b == some []
#guard heldPlanEvents hp_29b == some []

-- HP-29c: R-1 S6 collision control: a host-built conditional family named `an enclosing call` declares `alias` in its branch; reading it is refused with S6's description, name and exposure and the exposure reason (alias, conditional)
def hp_29c : Expr :=
  (.algorithmExpr (alg [] [] [privateProp "an enclosing call" (.conditional none [] [⟨.bind "x", (alg [] [] [privateProp "alias" (alg [] [] [] [.num 1])] [.num 0])⟩])] [(.dotCall (.resolve "an enclosing call") "alias" none)]))
#guard obs hp_29c == "err localOnlyProperty"
#guard errorObs hp_29c == .matched (some { kind := "localOnlyProperty", names := ["alias", "conditional"], counts := [] })
#guard cacheTotal hp_29c == some 0
#guard openConsumptions hp_29c == some []
#guard openReceiverConsumptions hp_29c == some []
#guard openInvocationReceiverConsumptions hp_29c == some []
#guard openReceiverHeadConsumptions hp_29c == some []
#guard openReceiverHeadRepeats hp_29c == some []
#guard openPlainCallConsumptions hp_29c == some []
#guard openPlainRouteConsumptions hp_29c == some []
#guard openInvokeCalleeConsumptions hp_29c == some []
#guard heldPlanEvents hp_29c == some []

-- HP-30a: SRC_STATE: a VALUE read of an .Algorithm alias over the dot-result receiver Box.Mk(5); both chases decide its route
def hp_30a : Expr :=
  (.algorithmExpr (alg [] [] [privateProp "Seven" (alg [] [] [] [.num 7]), privateProp "Box" (alg [] [] [publicProp "Mk" (alg ["k"] [] [] [(.call (.resolve "Cap") [(.call (.resolve "Seven") [])])])] []), privateProp "A" (.alias none [] [] ((.dotCall (.dotCall (.resolve "Box") "Mk" (some [.num 5])) "Algorithm" none))), privateProp "Cap" (algWithParameters [{ name := "r", kind := .metaRef }] [] [] [.param "r"])] [.resolve "A"]))
#guard obs hp_30a == "ok raw=7 n=1"
#guard structural hp_30a == some "kl-struct-v1:1:n3:7e0"
#guard exposureAgrees hp_30a
#guard cacheEntries hp_30a "A" == some 0
#guard cacheEntries hp_30a "Seven" == some 1
#guard cacheTotal hp_30a == some 1
#guard heldPlanEvents hp_30a == some []
-- Lean 18 SRC_STATE, LEAN ONLY (nextRuntimeDeclaration, not compared with C#): runtime algorithms Lean identified in the run.
#guard ((runCountedM hp_30a).runState EvalState.empty).2.nextRuntimeDeclaration == 3

-- HP-30b: SRC_NOSTATE control: the same VALUE read over the call receiver Cap(Seven()), with no runtime declaration minted in Lean
def hp_30b : Expr :=
  (.algorithmExpr (alg [] [] [privateProp "Seven" (alg [] [] [] [.num 7]), privateProp "Box" (alg [] [] [publicProp "Mk" (alg ["k"] [] [] [(.call (.resolve "Cap") [(.call (.resolve "Seven") [])])])] []), privateProp "A" (.alias none [] [] ((.dotCall (.call (.resolve "Cap") [(.call (.resolve "Seven") [])]) "Algorithm" none))), privateProp "Cap" (algWithParameters [{ name := "r", kind := .metaRef }] [] [] [.param "r"])] [.resolve "A"]))
#guard obs hp_30b == "ok raw=7 n=1"
#guard structural hp_30b == some "kl-struct-v1:1:n3:7e0"
#guard exposureAgrees hp_30b
#guard cacheEntries hp_30b "A" == some 0
#guard cacheEntries hp_30b "Seven" == some 1
#guard cacheTotal hp_30b == some 1
#guard heldPlanEvents hp_30b == some []
-- Lean 18 SRC_STATE, LEAN ONLY (nextRuntimeDeclaration, not compared with C#): runtime algorithms Lean identified in the run.
#guard ((runCountedM hp_30b).runState EvalState.empty).2.nextRuntimeDeclaration == 0

-- HP-30c: SRC_STATE read twice: the second VALUE read reuses A's binding cell and repeats only the terminal's two chases
def hp_30c : Expr :=
  (.algorithmExpr (alg [] [] [privateProp "Seven" (alg [] [] [] [.num 7]), privateProp "Box" (alg [] [] [publicProp "Mk" (alg ["k"] [] [] [(.call (.resolve "Cap") [(.call (.resolve "Seven") [])])])] []), privateProp "A" (.alias none [] [] ((.dotCall (.dotCall (.resolve "Box") "Mk" (some [.num 5])) "Algorithm" none))), privateProp "Cap" (algWithParameters [{ name := "r", kind := .metaRef }] [] [] [.param "r"])] [.resolve "A", .resolve "A"]))
#guard obs hp_30c == "ok raw=S[7, 7] n=2"
#guard structural hp_30c == some "kl-struct-v1:2:n3:7e0s2:0,0,;"
#guard exposureAgrees hp_30c
#guard cacheEntries hp_30c "A" == some 0
#guard cacheEntries hp_30c "Seven" == some 1
#guard cacheTotal hp_30c == some 1
#guard heldPlanEvents hp_30c == some []
-- Lean 18 SRC_STATE, LEAN ONLY (nextRuntimeDeclaration, not compared with C#): runtime algorithms Lean identified in the run.
#guard ((runCountedM hp_30c).runState EvalState.empty).2.nextRuntimeDeclaration == 5

-- HP-31a: activation experiment link-chain: five root .Algorithm links over Box, whose V(1) supplies a zero-parameter V (arity)
def hp_31a : Expr :=
  (.algorithmExpr (alg [] [] [privateProp "Box" (alg [] [] [publicProp "M" (.alias none [] [] (.resolve "Box")), publicProp "V" (alg [] [] [] [.num 7])] [(.call (.resolve "V") [.num 1])]), privateProp "A6" (.alias none [] [] (.resolve "Box")), privateProp "A5" (.alias none [] [] ((.dotCall (.resolve "A6") "Algorithm" none))), privateProp "A4" (.alias none [] [] ((.dotCall (.resolve "A5") "Algorithm" none))), privateProp "A3" (.alias none [] [] ((.dotCall (.resolve "A4") "Algorithm" none))), privateProp "A2" (.alias none [] [] ((.dotCall (.resolve "A3") "Algorithm" none))), privateProp "A1" (.alias none [] [] ((.dotCall (.resolve "A2") "Algorithm" none)))] [.resolve "A1"]))
#guard obs hp_31a == "err arity"
#guard errorObs hp_31a == .matched (some { kind := "arity", names := [], counts := [0, 1] })
#guard exposureAgrees hp_31a
#guard cacheEntries hp_31a "Box" == some 0
#guard cacheEntries hp_31a "V" == some 0
#guard cacheTotal hp_31a == some 0
#guard heldPlanEvents hp_31a == some []

-- HP-31b: activation experiment nested-route-reuse: reading the .Algorithm link chain under F(10) and W(1) fails with missing output
def hp_31b : Expr :=
  (.algorithmExpr (alg [] [] [privateProp "Box" (alg [] [] [publicProp "M" (.alias none [] [] (.resolve "Box")), publicProp "V" (alg [] [] [] [.num 7])] []), privateProp "F" (alg ["x"] [] [{ (privateLocalProp "W" (.localCapturedAncestorParams ["x"]) (alg ["k"] [] [privateProp "A3" (.alias none [] [] (.resolve "Box")), privateProp "A2" (.alias none [] [] ((.dotCall (.resolve "A3") "Algorithm" none))), privateProp "A1" (.alias none [] [] ((.dotCall (.resolve "A2") "Algorithm" none)))] [(.binary .add (.binary .add (.dotCall (.resolve "A1") "V" none) (.param "k")) (.param "x"))])) with requiredOwnerDepths := some [("x", some 0)] }] [(.binary .add (.call (.resolve "W") [.num 1]) (.call (.resolve "W") [.num 2]))])] [(.binary .add (.call (.resolve "F") [.num 10]) (.call (.resolve "F") [.num 20]))]))
#guard obs hp_31b == "err missingOutput"
#guard errorObs hp_31b == .matched (some { kind := "missingOutput", names := [], counts := [] })
#guard exposureAgrees hp_31b
#guard !exposureAgrees (eraseExposure hp_31b)
#guard cacheEntries hp_31b "Box" == some 0
#guard cacheEntries hp_31b "V" == some 0
#guard cacheTotal hp_31b == some 0
#guard heldPlanEvents hp_31b == some []

-- HP-31c: activation experiment nested-link-chain: Box and its .Algorithm link chain declared under two activated levels, F(x) and G(y) (missing output)
def hp_31c : Expr :=
  (.algorithmExpr (alg [] [] [privateProp "F" (alg ["x"] [] [{ (privateLocalProp "G" (.localCapturedAncestorParams ["x"]) (alg ["y"] [] [privateProp "Box" (alg [] [] [publicProp "M" (.alias none [] [] (.resolve "Box")), publicProp "V" (alg [] [] [] [.num 7])] []), privateProp "A4" (.alias none [] [] (.resolve "Box")), privateProp "A3" (.alias none [] [] ((.dotCall (.resolve "A4") "Algorithm" none))), privateProp "A2" (.alias none [] [] ((.dotCall (.resolve "A3") "Algorithm" none))), privateProp "A1" (.alias none [] [] ((.dotCall (.resolve "A2") "Algorithm" none)))] [(.binary .add (.binary .add (.dotCall (.resolve "A1") "V" none) (.param "x")) (.param "y"))])) with requiredOwnerDepths := some [("x", some 0)] }] [(.binary .add (.call (.resolve "G") [.num 1]) (.call (.resolve "G") [.num 2]))])] [(.binary .add (.call (.resolve "F") [.num 1]) (.call (.resolve "F") [.num 2]))]))
#guard obs hp_31c == "err missingOutput"
#guard errorObs hp_31c == .matched (some { kind := "missingOutput", names := [], counts := [] })
#guard exposureAgrees hp_31c
#guard !exposureAgrees (eraseExposure hp_31c)
#guard cacheEntries hp_31c "Box" == some 0
#guard cacheEntries hp_31c "V" == some 0
#guard cacheTotal hp_31c == some 0
#guard heldPlanEvents hp_31c == some []

-- HP-31d: activation experiment three-levels: a static block's alias S.A of H(z) under three activated levels, F(x), G(y) and K(w), called twice in eight activations
def hp_31d : Expr :=
  (.algorithmExpr (alg [] [] [privateProp "F" (alg ["x"] [] [{ (privateLocalProp "G" (.localCapturedAncestorParams ["x"]) (alg ["y"] [] [{ (privateLocalProp "K" (.localCapturedAncestorParams ["x", "y"]) (alg ["w"] [] [privateProp "S" (alg [] [] [{ (privateLocalProp "A" (.localCapturedAncestorParams ["w", "x", "y"]) (.alias none [] [] (.resolve "H"))) with requiredOwnerDepths := some [("w", some 1), ("x", some 3), ("y", some 2)] }] []), { (privateLocalProp "H" (.localCapturedAncestorParams ["w", "x", "y"]) (alg ["z"] [] [] [(.binary .add (.binary .add (.binary .add (.param "z") (.param "x")) (.param "y")) (.param "w"))])) with requiredOwnerDepths := some [("w", some 0), ("x", some 2), ("y", some 1)] }] [(.binary .add (.dotCall (.resolve "S") "A" (some [.num 1])) (.dotCall (.resolve "S") "A" (some [.num 2])))])) with requiredOwnerDepths := some [("x", some 1), ("y", some 0)] }] [(.binary .add (.call (.resolve "K") [.num 1]) (.call (.resolve "K") [.num 2]))])) with requiredOwnerDepths := some [("x", some 0)] }] [(.binary .add (.call (.resolve "G") [.num 1]) (.call (.resolve "G") [.num 2]))])] [(.binary .add (.call (.resolve "F") [.num 10]) (.call (.resolve "F") [.num 20]))]))
#guard obs hp_31d == "ok raw=312 n=1"
#guard structural hp_31d == some "kl-struct-v1:1:n5:312e0"
#guard exposureAgrees hp_31d
#guard !exposureAgrees (eraseExposure hp_31d)
#guard cacheEntries hp_31d "S" == some 0
#guard cacheTotal hp_31d == some 0
#guard heldPlanEvents hp_31d == some []

-- HP-32a: AR-R1: the argument count only classifies the held (Box.Algorithm)(5), so the exported P reuses A and is published once
def hp_32a : Expr :=
  (.algorithmExpr (alg [] [] [privateProp "B" (.alias none [] [] ((.dotCall (.call (.resolve "F") [.num 1]) "Algorithm" none))), privateProp "A" (.alias none [] [] ((.dotCall (.call (.resolve "B") [.num 0]) "Algorithm" none))), privateProp "Cap" (algWithParameters [{ name := "r", kind := .metaRef }] [] [] [.param "r"]), privateProp "Hold" (alg ["v"] [] [{ (privateLocalProp "G" (.localCapturedAncestorParams ["v"]) (alg ["x"] [] [] [(.call (.resolve "if") [(.comparison (.param "x") [{ op := .eq, operand := (.num 0) }]), (.listLiteral [.param "v"]), (.dotCall (.dotCall (.call (.resolve "Cap") [.param "v"]) "Arguments" none) "count" none)])])) with requiredOwnerDepths := some [("v", some 0)] }] [(.call (.resolve "Cap") [(.call (.resolve "G") [.num 0])])]), privateProp "F" (alg ["y"] [] [privateProp "Box" (alg [] [] [{ (publicLocalProp "Algorithm" (.localCapturedAncestorParams ["y"]) (alg ["k"] [] [] [(.call (.resolve "if") [.boolLiteral true, (.binary .add (.param "k") (.num 1)), (.binary .add (.param "y") (.num 0))])])) with requiredOwnerDepths := some [("y", some 1)] }] []), privateProp "P" (alg [] [] [] [(.call (.resolve "A") [.num 0])]), privateProp "Q" (alg [] [] [] [(.index (.resolve "P") [.num 0])]), { (privateLocalProp "Sel" (.localCapturedAncestorParams ["y"]) (alg ["k"] [] [] [(.call (.resolve "if") [(.comparison (.param "k") [{ op := .eq, operand := (.num 0) }]), (.call (.resolve "Hold") [(.call (.dotCall (.resolve "Box") "Algorithm" none) [.num 5])]), (.call (.resolve "if") [(.comparison (.param "k") [{ op := .eq, operand := (.num 1) }]), .resolve "P", (.call (.resolve "if") [(.comparison (.param "k") [{ op := .eq, operand := (.num 2) }]), .resolve "Q", .num 7])])])])) with requiredOwnerDepths := some [("y", some 0)] }] [(.call (.resolve "Cap") [(.call (.resolve "Sel") [.num 0])])])] [(.call (.resolve "B") [.num 7]), (.call (.resolve "A") [.num 0]), (.call (.resolve "A") [.num 1]), (.call (.resolve "B") [.num 1])]))
#guard obs hp_32a == "ok raw=S[7, L[6], 1, L[6]] n=4"
#guard structural hp_32a == some "kl-struct-v1:5:n3:7e0n3:6e0l1:1,;n3:1e0s4:0,2,3,2,;"
#guard exposureAgrees hp_32a
#guard !exposureAgrees (eraseExposure hp_32a)
#guard cacheEntries hp_32a "P" == some 1
#guard cacheEntries hp_32a "Q" == some 0
#guard cacheTotal hp_32a == some 1
#guard heldPlanEvents hp_32a == some []

-- HP-32b: AR-R2: B(2) then consumes the captured Algorithm member under Q, refused at Box.Algorithm after P was published
def hp_32b : Expr :=
  (.algorithmExpr (alg [] [] [privateProp "B" (.alias none [] [] ((.dotCall (.call (.resolve "F") [.num 1]) "Algorithm" none))), privateProp "A" (.alias none [] [] ((.dotCall (.call (.resolve "B") [.num 0]) "Algorithm" none))), privateProp "Cap" (algWithParameters [{ name := "r", kind := .metaRef }] [] [] [.param "r"]), privateProp "Hold" (alg ["v"] [] [{ (privateLocalProp "G" (.localCapturedAncestorParams ["v"]) (alg ["x"] [] [] [(.call (.resolve "if") [(.comparison (.param "x") [{ op := .eq, operand := (.num 0) }]), (.listLiteral [.param "v"]), (.dotCall (.dotCall (.call (.resolve "Cap") [.param "v"]) "Arguments" none) "count" none)])])) with requiredOwnerDepths := some [("v", some 0)] }] [(.call (.resolve "Cap") [(.call (.resolve "G") [.num 0])])]), privateProp "F" (alg ["y"] [] [privateProp "Box" (alg [] [] [{ (publicLocalProp "Algorithm" (.localCapturedAncestorParams ["y"]) (alg ["k"] [] [] [(.call (.resolve "if") [.boolLiteral true, (.binary .add (.param "k") (.num 1)), (.binary .add (.param "y") (.num 0))])])) with requiredOwnerDepths := some [("y", some 1)] }] []), privateProp "P" (alg [] [] [] [(.call (.resolve "A") [.num 0])]), privateProp "Q" (alg [] [] [] [(.index (.resolve "P") [.num 0])]), { (privateLocalProp "Sel" (.localCapturedAncestorParams ["y"]) (alg ["k"] [] [] [(.call (.resolve "if") [(.comparison (.param "k") [{ op := .eq, operand := (.num 0) }]), (.call (.resolve "Hold") [(.call (.dotCall (.resolve "Box") "Algorithm" none) [.num 5])]), (.call (.resolve "if") [(.comparison (.param "k") [{ op := .eq, operand := (.num 1) }]), .resolve "P", (.call (.resolve "if") [(.comparison (.param "k") [{ op := .eq, operand := (.num 2) }]), .resolve "Q", .num 7])])])])) with requiredOwnerDepths := some [("y", some 0)] }] [(.call (.resolve "Cap") [(.call (.resolve "Sel") [.num 0])])])] [(.call (.resolve "B") [.num 7]), (.call (.resolve "A") [.num 0]), (.call (.resolve "A") [.num 1]), (.call (.resolve "B") [.num 1]), (.call (.resolve "B") [.num 2])]))
#guard obs hp_32b == "err localOnlyProperty"
#guard errorObs hp_32b == .matched (some { kind := "localOnlyProperty", names := ["Algorithm", "captured"], counts := [] })
#guard exposureAgrees hp_32b
#guard !exposureAgrees (eraseExposure hp_32b)
#guard cacheEntries hp_32b "P" == some 1
#guard cacheEntries hp_32b "Q" == some 0
#guard cacheTotal hp_32b == some 1
#guard heldPlanEvents hp_32b == some []

-- HP-32c: AR-R5: the argument index reads the argument, not the member, so P reuses A and is published once
def hp_32c : Expr :=
  (.algorithmExpr (alg [] [] [privateProp "B" (.alias none [] [] ((.dotCall (.call (.resolve "F") [.num 1]) "Algorithm" none))), privateProp "A" (.alias none [] [] ((.dotCall (.call (.resolve "B") [.num 0]) "Algorithm" none))), privateProp "Cap" (algWithParameters [{ name := "r", kind := .metaRef }] [] [] [.param "r"]), privateProp "Hold" (alg ["v"] [] [{ (privateLocalProp "G" (.localCapturedAncestorParams ["v"]) (alg ["x"] [] [] [(.call (.resolve "if") [(.comparison (.param "x") [{ op := .eq, operand := (.num 0) }]), (.listLiteral [.param "v"]), (.index (.dotCall (.call (.resolve "Cap") [.param "v"]) "Arguments" none) [.num 0])])])) with requiredOwnerDepths := some [("v", some 0)] }] [(.call (.resolve "Cap") [(.call (.resolve "G") [.num 0])])]), privateProp "F" (alg ["y"] [] [privateProp "Box" (alg [] [] [{ (publicLocalProp "Algorithm" (.localCapturedAncestorParams ["y"]) (alg ["k"] [] [] [(.call (.resolve "if") [.boolLiteral true, (.binary .add (.param "k") (.num 1)), (.binary .add (.param "y") (.num 0))])])) with requiredOwnerDepths := some [("y", some 1)] }] []), privateProp "P" (alg [] [] [] [(.call (.resolve "A") [.num 0])]), privateProp "Q" (alg [] [] [] [(.index (.resolve "P") [.num 0])]), { (privateLocalProp "Sel" (.localCapturedAncestorParams ["y"]) (alg ["k"] [] [] [(.call (.resolve "if") [(.comparison (.param "k") [{ op := .eq, operand := (.num 0) }]), (.call (.resolve "Hold") [(.call (.dotCall (.resolve "Box") "Algorithm" none) [.num 5])]), (.call (.resolve "if") [(.comparison (.param "k") [{ op := .eq, operand := (.num 1) }]), .resolve "P", (.call (.resolve "if") [(.comparison (.param "k") [{ op := .eq, operand := (.num 2) }]), .resolve "Q", .num 7])])])])) with requiredOwnerDepths := some [("y", some 0)] }] [(.call (.resolve "Cap") [(.call (.resolve "Sel") [.num 0])])])] [(.call (.resolve "B") [.num 7]), (.call (.resolve "A") [.num 0]), (.call (.resolve "A") [.num 1]), (.call (.resolve "B") [.num 1])]))
#guard obs hp_32c == "ok raw=S[7, L[6], 5, L[6]] n=4"
#guard structural hp_32c == some "kl-struct-v1:5:n3:7e0n3:6e0l1:1,;n3:5e0s4:0,2,3,2,;"
#guard exposureAgrees hp_32c
#guard !exposureAgrees (eraseExposure hp_32c)
#guard cacheEntries hp_32c "P" == some 1
#guard cacheEntries hp_32c "Q" == some 0
#guard cacheTotal hp_32c == some 1
#guard heldPlanEvents hp_32c == some []

-- HP-32d: AR-R7: the loop setup of repeat(v, 0) classifies the step's route and runs no round, so P reuses A
def hp_32d : Expr :=
  (.algorithmExpr (alg [] [] [privateProp "B" (.alias none [] [] ((.dotCall (.call (.resolve "F") [.num 1]) "Algorithm" none))), privateProp "A" (.alias none [] [] ((.dotCall (.call (.resolve "B") [.num 0]) "Algorithm" none))), privateProp "Cap" (algWithParameters [{ name := "r", kind := .metaRef }] [] [] [.param "r"]), privateProp "Hold" (alg ["v"] [] [{ (privateLocalProp "G" (.localCapturedAncestorParams ["v"]) (alg ["x"] [] [] [(.call (.resolve "if") [(.comparison (.param "x") [{ op := .eq, operand := (.num 0) }]), (.listLiteral [.param "v"]), (.call (.resolve "repeat") [.param "v", .num 0])])])) with requiredOwnerDepths := some [("v", some 0)] }] [(.call (.resolve "Cap") [(.call (.resolve "G") [.num 0])])]), privateProp "F" (alg ["y"] [] [privateProp "Box" (alg [] [] [{ (publicLocalProp "Algorithm" (.localCapturedAncestorParams ["y"]) (alg ["k"] [] [] [(.call (.resolve "if") [.boolLiteral true, (.binary .add (.param "k") (.num 1)), (.binary .add (.param "y") (.num 0))])])) with requiredOwnerDepths := some [("y", some 1)] }] []), privateProp "P" (alg [] [] [] [(.call (.resolve "A") [.num 0])]), privateProp "Q" (alg [] [] [] [(.index (.resolve "P") [.num 0])]), { (privateLocalProp "Sel" (.localCapturedAncestorParams ["y"]) (alg ["k"] [] [] [(.call (.resolve "if") [(.comparison (.param "k") [{ op := .eq, operand := (.num 0) }]), (.call (.resolve "Hold") [(.call (.dotCall (.resolve "Box") "Algorithm" none) [.num 5])]), (.call (.resolve "if") [(.comparison (.param "k") [{ op := .eq, operand := (.num 1) }]), .resolve "P", (.call (.resolve "if") [(.comparison (.param "k") [{ op := .eq, operand := (.num 2) }]), .resolve "Q", .num 7])])])])) with requiredOwnerDepths := some [("y", some 0)] }] [(.call (.resolve "Cap") [(.call (.resolve "Sel") [.num 0])])])] [(.call (.resolve "B") [.num 7]), (.call (.resolve "A") [.num 0]), (.call (.resolve "A") [.num 1]), (.call (.resolve "B") [.num 1])]))
#guard obs hp_32d == "ok raw=S[7, L[6], 5, L[6]] n=4"
#guard structural hp_32d == some "kl-struct-v1:5:n3:7e0n3:6e0l1:1,;n3:5e0s4:0,2,3,2,;"
#guard exposureAgrees hp_32d
#guard !exposureAgrees (eraseExposure hp_32d)
#guard cacheEntries hp_32d "P" == some 1
#guard cacheEntries hp_32d "Q" == some 0
#guard cacheTotal hp_32d == some 1
#guard heldPlanEvents hp_32d == some []

-- HP-32e: AR-R6: in the W order the second exported reader P2 = A(0) reuses A after the classification (P and P2 published)
def hp_32e : Expr :=
  (.algorithmExpr (alg [] [] [privateProp "B" (.alias none [] [] ((.dotCall (.call (.resolve "F") [.num 1]) "Algorithm" none))), privateProp "A" (.alias none [] [] ((.dotCall (.call (.resolve "B") [.num 0]) "Algorithm" none))), privateProp "Cap" (algWithParameters [{ name := "r", kind := .metaRef }] [] [] [.param "r"]), privateProp "Hold" (alg ["v"] [] [{ (privateLocalProp "G" (.localCapturedAncestorParams ["v"]) (alg ["x"] [] [] [(.call (.resolve "if") [(.comparison (.param "x") [{ op := .eq, operand := (.num 0) }]), (.listLiteral [.param "v"]), (.dotCall (.dotCall (.call (.resolve "Cap") [.param "v"]) "Arguments" none) "count" none)])])) with requiredOwnerDepths := some [("v", some 0)] }] [(.call (.resolve "Cap") [(.call (.resolve "G") [.num 0])])]), privateProp "F" (alg ["y"] [] [privateProp "Box" (alg [] [] [{ (publicLocalProp "Algorithm" (.localCapturedAncestorParams ["y"]) (alg ["k"] [] [] [(.call (.resolve "if") [.boolLiteral true, (.binary .add (.param "k") (.num 1)), (.binary .add (.param "y") (.num 0))])])) with requiredOwnerDepths := some [("y", some 1)] }] []), privateProp "P" (alg [] [] [] [(.call (.resolve "A") [.num 0])]), privateProp "Q" (alg [] [] [] [(.index (.resolve "P") [.num 0])]), privateProp "P2" (alg [] [] [] [(.call (.resolve "A") [.num 0])]), { (privateLocalProp "Sel" (.localCapturedAncestorParams ["y"]) (alg ["k"] [] [] [(.call (.resolve "if") [(.comparison (.param "k") [{ op := .eq, operand := (.num 0) }]), (.call (.resolve "Hold") [(.call (.dotCall (.resolve "Box") "Algorithm" none) [.num 5])]), (.call (.resolve "if") [(.comparison (.param "k") [{ op := .eq, operand := (.num 1) }]), .resolve "P", (.call (.resolve "if") [(.comparison (.param "k") [{ op := .eq, operand := (.num 2) }]), .resolve "Q", (.call (.resolve "if") [(.comparison (.param "k") [{ op := .eq, operand := (.num 3) }]), .resolve "P2", .num 7])])])])])) with requiredOwnerDepths := some [("y", some 0)] }] [(.call (.resolve "Cap") [(.call (.resolve "Sel") [.num 0])])])] [(.call (.resolve "B") [.num 7]), (.call (.resolve "A") [.num 0]), (.call (.resolve "B") [.num 1]), (.call (.resolve "A") [.num 1]), (.call (.resolve "B") [.num 3])]))
#guard obs hp_32e == "ok raw=S[7, L[6], L[6], 1, L[6]] n=5"
#guard structural hp_32e == some "kl-struct-v1:5:n3:7e0n3:6e0l1:1,;n3:1e0s5:0,2,2,3,2,;"
#guard exposureAgrees hp_32e
#guard !exposureAgrees (eraseExposure hp_32e)
#guard cacheEntries hp_32e "P" == some 1
#guard cacheEntries hp_32e "P2" == some 1
#guard cacheEntries hp_32e "Q" == some 0
#guard cacheTotal hp_32e == some 2
#guard heldPlanEvents hp_32e == some []

-- HP-32f: AR-C1 control: the VALUE v + 0 consumes the member before the judgment, so A's reuse is refused and nothing is published
def hp_32f : Expr :=
  (.algorithmExpr (alg [] [] [privateProp "B" (.alias none [] [] ((.dotCall (.call (.resolve "F") [.num 1]) "Algorithm" none))), privateProp "A" (.alias none [] [] ((.dotCall (.call (.resolve "B") [.num 0]) "Algorithm" none))), privateProp "Cap" (algWithParameters [{ name := "r", kind := .metaRef }] [] [] [.param "r"]), privateProp "Hold" (alg ["v"] [] [{ (privateLocalProp "G" (.localCapturedAncestorParams ["v"]) (alg ["x"] [] [] [(.call (.resolve "if") [(.comparison (.param "x") [{ op := .eq, operand := (.num 0) }]), (.listLiteral [.param "v"]), (.binary .add (.param "v") (.num 0))])])) with requiredOwnerDepths := some [("v", some 0)] }] [(.call (.resolve "Cap") [(.call (.resolve "G") [.num 0])])]), privateProp "F" (alg ["y"] [] [privateProp "Box" (alg [] [] [{ (publicLocalProp "Algorithm" (.localCapturedAncestorParams ["y"]) (alg ["k"] [] [] [(.call (.resolve "if") [.boolLiteral true, (.binary .add (.param "k") (.num 1)), (.binary .add (.param "y") (.num 0))])])) with requiredOwnerDepths := some [("y", some 1)] }] []), privateProp "P" (alg [] [] [] [(.call (.resolve "A") [.num 0])]), privateProp "Q" (alg [] [] [] [(.index (.resolve "P") [.num 0])]), { (privateLocalProp "Sel" (.localCapturedAncestorParams ["y"]) (alg ["k"] [] [] [(.call (.resolve "if") [(.comparison (.param "k") [{ op := .eq, operand := (.num 0) }]), (.call (.resolve "Hold") [(.call (.dotCall (.resolve "Box") "Algorithm" none) [.num 5])]), (.call (.resolve "if") [(.comparison (.param "k") [{ op := .eq, operand := (.num 1) }]), .resolve "P", (.call (.resolve "if") [(.comparison (.param "k") [{ op := .eq, operand := (.num 2) }]), .resolve "Q", .num 7])])])])) with requiredOwnerDepths := some [("y", some 0)] }] [(.call (.resolve "Cap") [(.call (.resolve "Sel") [.num 0])])])] [(.call (.resolve "B") [.num 7]), (.call (.resolve "A") [.num 0]), (.call (.resolve "A") [.num 1]), (.call (.resolve "B") [.num 1])]))
#guard obs hp_32f == "err localOnlyProperty"
#guard errorObs hp_32f == .matched (some { kind := "localOnlyProperty", names := ["A", "exported", "namedAliasReuse"], counts := [] })
#guard exposureAgrees hp_32f
#guard !exposureAgrees (eraseExposure hp_32f)
#guard cacheEntries hp_32f "P" == some 0
#guard cacheEntries hp_32f "Q" == some 0
#guard cacheTotal hp_32f == some 0
#guard heldPlanEvents hp_32f == some []

-- HP-32g: AR-D1 control: the direct dot form Box.Algorithm(5) records the member with its member route, so A's reuse is refused
def hp_32g : Expr :=
  (.algorithmExpr (alg [] [] [privateProp "B" (.alias none [] [] ((.dotCall (.call (.resolve "F") [.num 1]) "Algorithm" none))), privateProp "A" (.alias none [] [] ((.dotCall (.call (.resolve "B") [.num 0]) "Algorithm" none))), privateProp "Cap" (algWithParameters [{ name := "r", kind := .metaRef }] [] [] [.param "r"]), privateProp "Hold" (alg ["v"] [] [{ (privateLocalProp "G" (.localCapturedAncestorParams ["v"]) (alg ["x"] [] [] [(.call (.resolve "if") [(.comparison (.param "x") [{ op := .eq, operand := (.num 0) }]), (.listLiteral [.param "v"]), (.dotCall (.dotCall (.call (.resolve "Cap") [.param "v"]) "Arguments" none) "count" none)])])) with requiredOwnerDepths := some [("v", some 0)] }] [(.call (.resolve "Cap") [(.call (.resolve "G") [.num 0])])]), privateProp "F" (alg ["y"] [] [privateProp "Box" (alg [] [] [{ (publicLocalProp "Algorithm" (.localCapturedAncestorParams ["y"]) (alg ["k"] [] [] [(.call (.resolve "if") [.boolLiteral true, (.binary .add (.param "k") (.num 1)), (.binary .add (.param "y") (.num 0))])])) with requiredOwnerDepths := some [("y", some 1)] }] []), privateProp "P" (alg [] [] [] [(.call (.resolve "A") [.num 0])]), privateProp "Q" (alg [] [] [] [(.index (.resolve "P") [.num 0])]), { (privateLocalProp "Sel" (.localCapturedAncestorParams ["y"]) (alg ["k"] [] [] [(.call (.resolve "if") [(.comparison (.param "k") [{ op := .eq, operand := (.num 0) }]), (.call (.resolve "Hold") [(.dotCall (.resolve "Box") "Algorithm" (some [.num 5]))]), (.call (.resolve "if") [(.comparison (.param "k") [{ op := .eq, operand := (.num 1) }]), .resolve "P", (.call (.resolve "if") [(.comparison (.param "k") [{ op := .eq, operand := (.num 2) }]), .resolve "Q", .num 7])])])])) with requiredOwnerDepths := some [("y", some 0)] }] [(.call (.resolve "Cap") [(.call (.resolve "Sel") [.num 0])])])] [(.call (.resolve "B") [.num 7]), (.call (.resolve "A") [.num 0]), (.call (.resolve "A") [.num 1]), (.call (.resolve "B") [.num 1])]))
#guard obs hp_32g == "err localOnlyProperty"
#guard errorObs hp_32g == .matched (some { kind := "localOnlyProperty", names := ["A", "exported", "namedAliasReuse"], counts := [] })
#guard exposureAgrees hp_32g
#guard !exposureAgrees (eraseExposure hp_32g)
#guard cacheEntries hp_32g "P" == some 0
#guard cacheEntries hp_32g "Q" == some 0
#guard cacheTotal hp_32g == some 0
#guard heldPlanEvents hp_32g == some ["Box.Algorithm#1 route attached ok []"]
#guard heldPlanConsumptions hp_32g == some []

-- HP-32h: Example(y) control: the held (Box.Algorithm)(5) over k / y has one argument at Example(0)
def hp_32h : Expr :=
  (.algorithmExpr (alg [] [] [privateProp "Cap" (algWithParameters [{ name := "r", kind := .metaRef }] [] [] [.param "r"]), privateProp "Example" (alg ["y"] [] [privateProp "Box" (alg [] [] [{ (publicLocalProp "Algorithm" (.localCapturedAncestorParams ["y"]) (alg ["k"] [] [] [(.binary .div (.param "k") (.param "y"))])) with requiredOwnerDepths := some [("y", some 1)] }] []), { (privateLocalProp "Held" (.localCapturedAncestorParams ["y"]) (alg [] [] [] [(.call (.resolve "Cap") [(.call (.dotCall (.resolve "Box") "Algorithm" none) [.num 5])])])) with requiredOwnerDepths := some [("y", some 0)] }] [(.dotCall (.dotCall (.resolve "Held") "Arguments" none) "count" none)])] [(.call (.resolve "Example") [.num 0])]))
#guard obs hp_32h == "ok raw=1 n=1"
#guard structural hp_32h == some "kl-struct-v1:1:n3:1e0"
#guard exposureAgrees hp_32h
#guard !exposureAgrees (eraseExposure hp_32h)
#guard cacheEntries hp_32h "Held" == some 1
#guard cacheTotal hp_32h == some 1
#guard heldPlanEvents hp_32h == some []

-- HP-32i: Example(y) control: after the argument count, Held.Invoke() at Example(0) is the division by zero
def hp_32i : Expr :=
  (.algorithmExpr (alg [] [] [privateProp "Cap" (algWithParameters [{ name := "r", kind := .metaRef }] [] [] [.param "r"]), privateProp "Example" (alg ["y"] [] [privateProp "Box" (alg [] [] [{ (publicLocalProp "Algorithm" (.localCapturedAncestorParams ["y"]) (alg ["k"] [] [] [(.binary .div (.param "k") (.param "y"))])) with requiredOwnerDepths := some [("y", some 1)] }] []), { (privateLocalProp "Held" (.localCapturedAncestorParams ["y"]) (alg [] [] [] [(.call (.resolve "Cap") [(.call (.dotCall (.resolve "Box") "Algorithm" none) [.num 5])])])) with requiredOwnerDepths := some [("y", some 0)] }] [(.dotCall (.dotCall (.resolve "Held") "Arguments" none) "count" none), (.dotCall (.resolve "Held") "Invoke" (some []))])] [(.call (.resolve "Example") [.num 0])]))
#guard obs hp_32i == "err div0"
#guard errorObs hp_32i == .matched (some { kind := "div0", names := [], counts := [] })
#guard exposureAgrees hp_32i
#guard !exposureAgrees (eraseExposure hp_32i)
#guard cacheEntries hp_32i "Held" == some 1
#guard cacheTotal hp_32i == some 1
#guard heldPlanEvents hp_32i == some []

-- HP-33a: duplicate name, VALUE read through the level: Mid = { D = 1 / D = 2 / Leaf = D / 0 } / Mid.Leaf refuses D (a first selection 1, a last 2)
def hp_33a : Expr :=
  (.algorithmExpr (alg [] [] [privateProp "Mid" (alg [] [] [privateProp "D" (alg [] [] [] [.num 1]), privateProp "D" (alg [] [] [] [.num 2]), privateProp "Leaf" (alg [] [] [] [.resolve "D"])] [.num 0])] [(.dotCall (.resolve "Mid") "Leaf" none)]))
#guard obs hp_33a == "err duplicateProperty"
#guard errorObs hp_33a == .matched (some { kind := "duplicateProperty", names := ["D"], counts := [] })
#guard cacheEntries hp_33a "D" == some 0
#guard cacheEntries hp_33a "Leaf" == some 0
#guard cacheTotal hp_33a == some 0
#guard heldPlanEvents hp_33a == some []

-- HP-33b: duplicate name, an open target's head: Mid = { Lib = { public P = 1 } / Lib = { public P = 2 } / Leaf = { open Lib / P } / 0 } / Mid.Leaf refuses Lib
def hp_33b : Expr :=
  (.algorithmExpr (alg [] [] [privateProp "Mid" (alg [] [] [privateProp "Lib" (alg [] [] [publicProp "P" (alg [] [] [] [.num 1])] []), privateProp "Lib" (alg [] [] [publicProp "P" (alg [] [] [] [.num 2])] []), privateProp "Leaf" (alg [] [.resolve "Lib"] [] [.resolve "P"])] [.num 0])] [(.dotCall (.resolve "Mid") "Leaf" none)]))
#guard obs hp_33b == "err duplicateProperty"
#guard errorObs hp_33b == .matched (some { kind := "duplicateProperty", names := ["Lib"], counts := [] })
#guard cacheEntries hp_33b "Lib" == some 0
#guard cacheEntries hp_33b "P" == some 0
#guard cacheTotal hp_33b == some 0
#guard heldPlanEvents hp_33b == some []

-- HP-33c: duplicate name, a static reference's head in an open target's structure: Mid = { Lib / Lib / A = Lib / Leaf = { open A / P } / 0 } / Mid.Leaf refuses Lib
def hp_33c : Expr :=
  (.algorithmExpr (alg [] [] [privateProp "Mid" (alg [] [] [privateProp "Lib" (alg [] [] [publicProp "P" (alg [] [] [] [.num 1])] []), privateProp "Lib" (alg [] [] [publicProp "P" (alg [] [] [] [.num 2])] []), privateProp "A" (.alias none [] [] (.resolve "Lib")), privateProp "Leaf" (alg [] [.resolve "A"] [] [.resolve "P"])] [.num 0])] [(.dotCall (.resolve "Mid") "Leaf" none)]))
#guard obs hp_33c == "err duplicateProperty"
#guard errorObs hp_33c == .matched (some { kind := "duplicateProperty", names := ["Lib"], counts := [] })
#guard cacheEntries hp_33c "Lib" == some 0
#guard cacheEntries hp_33c "P" == some 0
#guard cacheTotal hp_33c == some 0
#guard heldPlanEvents hp_33c == some []

-- HP-33d: duplicate name, VALUE read through a pre-wired host level declaring V twice refuses V
def hp_33d : Expr :=
  (.algorithmExpr (alg [] [(.algorithmExpr (Algorithm.withParent (some (ScopeCtx.mk none [] [] [privateProp "V" (alg [] [] [] [.num 1]), privateProp "V" (alg [] [] [] [.num 2])] [] [] none (some (.host 0)))) (alg [] [] [publicProp "Run" (alg [] [] [] [.resolve "V"])] [])))] [] [.resolve "Run"]))
#guard obs hp_33d == "err duplicateProperty"
#guard errorObs hp_33d == .matched (some { kind := "duplicateProperty", names := ["V"], counts := [] })
#guard cacheEntries hp_33d "V" == some 0
#guard cacheTotal hp_33d == some 0
#guard heldPlanEvents hp_33d == some []

-- HP-33e: duplicate name, an open target's head M declared twice in a pre-wired host level refuses M
def hp_33e : Expr :=
  (.algorithmExpr (alg [] [(.algorithmExpr (Algorithm.withParent (some (ScopeCtx.mk none [] [] [privateProp "M" (alg [] [] [publicProp "A" (alg [] [] [] [.num 1])] []), privateProp "M" (alg [] [] [publicProp "A" (alg [] [] [] [.num 2])] [])] [] [] none (some (.host 0)))) (alg [] [.resolve "M"] [publicProp "Run" (alg [] [] [] [.resolve "A"])] [])))] [] [.resolve "Run"]))
#guard obs hp_33e == "err duplicateProperty"
#guard errorObs hp_33e == .matched (some { kind := "duplicateProperty", names := ["M"], counts := [] })
#guard cacheEntries hp_33e "A" == some 0
#guard cacheTotal hp_33e == some 0
#guard heldPlanEvents hp_33e == some []

-- HP-33f: duplicate name, the head M of the dotted open target M.N declared twice in a pre-wired host level refuses M
def hp_33f : Expr :=
  (.algorithmExpr (alg [] [(.algorithmExpr (Algorithm.withParent (some (ScopeCtx.mk none [] [] [privateProp "M" (alg [] [] [publicProp "N" (alg [] [] [publicProp "K" (alg [] [] [] [.num 4])] [])] []), privateProp "M" (alg [] [] [publicProp "N" (alg [] [] [publicProp "K" (alg [] [] [] [.num 5])] [])] [])] [] [] none (some (.host 0)))) (alg [] [(.dotCall (.resolve "M") "N" none)] [publicProp "Run" (alg [] [] [] [.resolve "K"])] [])))] [] [.resolve "Run"]))
#guard obs hp_33f == "err duplicateProperty"
#guard errorObs hp_33f == .matched (some { kind := "duplicateProperty", names := ["M"], counts := [] })
#guard cacheEntries hp_33f "K" == some 0
#guard cacheTotal hp_33f == some 0
#guard heldPlanEvents hp_33f == some []

-- HP-33g: duplicate name, shadowed: a nearer V answers the read, and the farther level's two Vs refuse V (formerly 3)
def hp_33g : Expr :=
  (.algorithmExpr (alg [] [(.algorithmExpr (Algorithm.withParent (some (ScopeCtx.mk (some (ScopeCtx.mk none [] [] [privateProp "V" (alg [] [] [] [.num 1]), privateProp "V" (alg [] [] [] [.num 2])] [] [] none (some (.host 0)))) [] [] [privateProp "V" (alg [] [] [] [.num 3])] [] [] none (some (.host 1)))) (alg [] [] [publicProp "Run" (alg [] [] [] [.resolve "V"])] [])))] [] [.resolve "Run"]))
#guard obs hp_33g == "err duplicateProperty"
#guard errorObs hp_33g == .matched (some { kind := "duplicateProperty", names := ["V"], counts := [] })
#guard cacheEntries hp_33g "V" == some 0
#guard cacheTotal hp_33g == some 0
#guard heldPlanEvents hp_33g == some []

-- HP-33h: duplicate name beside the name read: the level declares V once and W twice, and reading V refuses W (formerly 5)
def hp_33h : Expr :=
  (.algorithmExpr (alg [] [(.algorithmExpr (Algorithm.withParent (some (ScopeCtx.mk none [] [] [privateProp "W" (alg [] [] [] [.num 1]), privateProp "V" (alg [] [] [] [.num 5]), privateProp "W" (alg [] [] [] [.num 2])] [] [] none (some (.host 0)))) (alg [] [] [publicProp "Run" (alg [] [] [] [.resolve "V"])] [])))] [] [.resolve "Run"]))
#guard obs hp_33h == "err duplicateProperty"
#guard errorObs hp_33h == .matched (some { kind := "duplicateProperty", names := ["W"], counts := [] })
#guard cacheEntries hp_33h "V" == some 0
#guard cacheEntries hp_33h "W" == some 0
#guard cacheTotal hp_33h == some 0
#guard heldPlanEvents hp_33h == some []

-- HP-33i: duplicate name, shadowed: a nearer M answers the open target's head, and the farther level's two Ms refuse M (formerly 3)
def hp_33i : Expr :=
  (.algorithmExpr (alg [] [(.algorithmExpr (Algorithm.withParent (some (ScopeCtx.mk (some (ScopeCtx.mk none [] [] [privateProp "M" (alg [] [] [publicProp "A" (alg [] [] [] [.num 1])] []), privateProp "M" (alg [] [] [publicProp "A" (alg [] [] [] [.num 2])] [])] [] [] none (some (.host 0)))) [] [] [privateProp "M" (alg [] [] [publicProp "A" (alg [] [] [] [.num 3])] [])] [] [] none (some (.host 1)))) (alg [] [.resolve "M"] [publicProp "Run" (alg [] [] [] [.resolve "A"])] [])))] [] [.resolve "Run"]))
#guard obs hp_33i == "err duplicateProperty"
#guard errorObs hp_33i == .matched (some { kind := "duplicateProperty", names := ["M"], counts := [] })
#guard cacheEntries hp_33i "A" == some 0
#guard cacheTotal hp_33i == some 0
#guard heldPlanEvents hp_33i == some []

-- HP-33j: duplicate name, shadowed: Mid = { D = 1 / D = 2 / Inner = { D = 3 / Leaf = D / 0 } / 0 } / Mid.Inner.Leaf refuses Mid's D (formerly the nearer D, 3)
def hp_33j : Expr :=
  (.algorithmExpr (alg [] [] [privateProp "Mid" (alg [] [] [privateProp "D" (alg [] [] [] [.num 1]), privateProp "D" (alg [] [] [] [.num 2]), privateProp "Inner" (alg [] [] [privateProp "D" (alg [] [] [] [.num 3]), privateProp "Leaf" (alg [] [] [] [.resolve "D"])] [.num 0])] [.num 0])] [(.dotCall (.dotCall (.resolve "Mid") "Inner" none) "Leaf" none)]))
#guard obs hp_33j == "err duplicateProperty"
#guard errorObs hp_33j == .matched (some { kind := "duplicateProperty", names := ["D"], counts := [] })
#guard cacheEntries hp_33j "D" == some 0
#guard cacheEntries hp_33j "Leaf" == some 0
#guard cacheTotal hp_33j == some 0
#guard heldPlanEvents hp_33j == some []

-- HP-33k: duplicate name beside the name read: Mid = { E = 1 / E = 2 / D = 5 / Leaf = D / 0 } / Mid.Leaf refuses E (formerly D, 5); Mid's body is never entered
def hp_33k : Expr :=
  (.algorithmExpr (alg [] [] [privateProp "Mid" (alg [] [] [privateProp "E" (alg [] [] [] [.num 1]), privateProp "E" (alg [] [] [] [.num 2]), privateProp "D" (alg [] [] [] [.num 5]), privateProp "Leaf" (alg [] [] [] [.resolve "D"])] [.num 0])] [(.dotCall (.resolve "Mid") "Leaf" none)]))
#guard obs hp_33k == "err duplicateProperty"
#guard errorObs hp_33k == .matched (some { kind := "duplicateProperty", names := ["E"], counts := [] })
#guard cacheEntries hp_33k "D" == some 0
#guard cacheEntries hp_33k "Leaf" == some 0
#guard cacheTotal hp_33k == some 0
#guard heldPlanEvents hp_33k == some []

-- HP-33l: duplicate name, a static reference's head through a pre-wired host level: R = M over a level declaring M twice; open R refuses M
def hp_33l : Expr :=
  (.algorithmExpr (alg [] [(.algorithmExpr (Algorithm.withParent (some (ScopeCtx.mk (some (ScopeCtx.mk none [] [] [privateProp "M" (alg [] [] [publicProp "A" (alg [] [] [] [.num 1])] []), privateProp "M" (alg [] [] [publicProp "A" (alg [] [] [] [.num 2])] [])] [] [] none (some (.host 0)))) [] [] [privateProp "R" (.alias none [] [] (.resolve "M"))] [] [] none (some (.host 1)))) (alg [] [.resolve "R"] [publicProp "Run" (alg [] [] [] [.resolve "A"])] [])))] [] [.resolve "Run"]))
#guard obs hp_33l == "err duplicateProperty"
#guard errorObs hp_33l == .matched (some { kind := "duplicateProperty", names := ["M"], counts := [] })
#guard cacheEntries hp_33l "A" == some 0
#guard cacheTotal hp_33l == some 0
#guard heldPlanEvents hp_33l == some []

-- HP-33m: duplicate name, the head M of the member-path reference R = M.N through a pre-wired host level declaring M twice refuses M
def hp_33m : Expr :=
  (.algorithmExpr (alg [] [(.algorithmExpr (Algorithm.withParent (some (ScopeCtx.mk (some (ScopeCtx.mk none [] [] [privateProp "M" (alg [] [] [publicProp "N" (alg [] [] [publicProp "K" (alg [] [] [] [.num 4])] [])] []), privateProp "M" (alg [] [] [publicProp "N" (alg [] [] [publicProp "K" (alg [] [] [] [.num 5])] [])] [])] [] [] none (some (.host 0)))) [] [] [privateProp "R" (.alias none [] [] ((.dotCall (.resolve "M") "N" none)))] [] [] none (some (.host 1)))) (alg [] [.resolve "R"] [publicProp "Run" (alg [] [] [] [.resolve "K"])] [])))] [] [.resolve "Run"]))
#guard obs hp_33m == "err duplicateProperty"
#guard errorObs hp_33m == .matched (some { kind := "duplicateProperty", names := ["M"], counts := [] })
#guard cacheEntries hp_33m "K" == some 0
#guard cacheTotal hp_33m == some 0
#guard heldPlanEvents hp_33m == some []

-- HP-33n: duplicate name, shadowed: an M declared beside the reference R = M answers its head, and the farther level's two Ms refuse M (formerly 3)
def hp_33n : Expr :=
  (.algorithmExpr (alg [] [(.algorithmExpr (Algorithm.withParent (some (ScopeCtx.mk (some (ScopeCtx.mk none [] [] [privateProp "M" (alg [] [] [publicProp "A" (alg [] [] [] [.num 1])] []), privateProp "M" (alg [] [] [publicProp "A" (alg [] [] [] [.num 2])] [])] [] [] none (some (.host 0)))) [] [] [privateProp "M" (alg [] [] [publicProp "A" (alg [] [] [] [.num 3])] []), privateProp "R" (.alias none [] [] (.resolve "M"))] [] [] none (some (.host 1)))) (alg [] [.resolve "R"] [publicProp "Run" (alg [] [] [] [.resolve "A"])] [])))] [] [.resolve "Run"]))
#guard obs hp_33n == "err duplicateProperty"
#guard errorObs hp_33n == .matched (some { kind := "duplicateProperty", names := ["M"], counts := [] })
#guard cacheEntries hp_33n "A" == some 0
#guard cacheTotal hp_33n == some 0
#guard heldPlanEvents hp_33n == some []

-- HP-33o: duplicate name, the dotted open target R.N whose receiver R = M walks on to M declared twice in a pre-wired host level refuses M
def hp_33o : Expr :=
  (.algorithmExpr (alg [] [(.algorithmExpr (Algorithm.withParent (some (ScopeCtx.mk (some (ScopeCtx.mk none [] [] [privateProp "M" (alg [] [] [publicProp "N" (alg [] [] [publicProp "K" (alg [] [] [] [.num 4])] [])] []), privateProp "M" (alg [] [] [publicProp "N" (alg [] [] [publicProp "K" (alg [] [] [] [.num 5])] [])] [])] [] [] none (some (.host 0)))) [] [] [privateProp "R" (.alias none [] [] (.resolve "M"))] [] [] none (some (.host 1)))) (alg [] [(.dotCall (.resolve "R") "N" none)] [publicProp "Run" (alg [] [] [] [.resolve "K"])] [])))] [] [.resolve "Run"]))
#guard obs hp_33o == "err duplicateProperty"
#guard errorObs hp_33o == .matched (some { kind := "duplicateProperty", names := ["M"], counts := [] })
#guard cacheEntries hp_33o "K" == some 0
#guard cacheTotal hp_33o == some 0
#guard heldPlanEvents hp_33o == some []

-- HP-34a: SYN_W: R copied from A with a changed target; the bare read A
def hp_34a : Expr :=
  (.algorithmExpr (alg [] [] [privateProp "A" (Algorithm.withDeclarationId (some (.shared 0)) (.alias none [] [] ((.dotCall (.resolve "R") "m" none)))), privateProp "R" (Algorithm.withDeclarationId (some (.shared 0)) (.alias none [] [] (.resolve "C"))), privateProp "C" (alg [] [] [publicProp "m" (alg [] [] [publicProp "q" (alg [] [] [] [.num 7])] [.num 5])] [.num 0])] [.resolve "A"]))
#guard obs hp_34a == "err illegalInEval"
#guard cacheEntries hp_34a "A" == some 0
#guard cacheEntries hp_34a "C" == some 0
#guard cacheEntries hp_34a "R" == some 0
#guard cacheTotal hp_34a == some 0
#guard heldPlanEvents hp_34a == some []

-- HP-34c: SYN_W: R copied from A with a changed target; the invocation A()
def hp_34c : Expr :=
  (.algorithmExpr (alg [] [] [privateProp "A" (Algorithm.withDeclarationId (some (.shared 0)) (.alias none [] [] ((.dotCall (.resolve "R") "m" none)))), privateProp "R" (Algorithm.withDeclarationId (some (.shared 0)) (.alias none [] [] (.resolve "C"))), privateProp "C" (alg [] [] [publicProp "m" (alg [] [] [publicProp "q" (alg [] [] [] [.num 7])] [.num 5])] [.num 0])] [(.call (.resolve "A") [])]))
#guard obs hp_34c == "err illegalInEval"
#guard cacheEntries hp_34c "A" == some 0
#guard cacheEntries hp_34c "C" == some 0
#guard cacheEntries hp_34c "R" == some 0
#guard cacheTotal hp_34c == some 0
#guard heldPlanEvents hp_34c == some []

-- HP-34e: SYN_W: R copied from A with a changed target; the member read A.q
def hp_34e : Expr :=
  (.algorithmExpr (alg [] [] [privateProp "A" (Algorithm.withDeclarationId (some (.shared 0)) (.alias none [] [] ((.dotCall (.resolve "R") "m" none)))), privateProp "R" (Algorithm.withDeclarationId (some (.shared 0)) (.alias none [] [] (.resolve "C"))), privateProp "C" (alg [] [] [publicProp "m" (alg [] [] [publicProp "q" (alg [] [] [] [.num 7])] [.num 5])] [.num 0])] [(.dotCall (.resolve "A") "q" none)]))
#guard obs hp_34e == "err illegalInEval"
#guard cacheEntries hp_34e "A" == some 0
#guard cacheEntries hp_34e "C" == some 0
#guard cacheEntries hp_34e "R" == some 0
#guard cacheTotal hp_34e == some 0
#guard heldPlanEvents hp_34e == some []

-- HP-34g: SYN_W: R copied from A with a changed target; the arithmetic A + 1
def hp_34g : Expr :=
  (.algorithmExpr (alg [] [] [privateProp "A" (Algorithm.withDeclarationId (some (.shared 0)) (.alias none [] [] ((.dotCall (.resolve "R") "m" none)))), privateProp "R" (Algorithm.withDeclarationId (some (.shared 0)) (.alias none [] [] (.resolve "C"))), privateProp "C" (alg [] [] [publicProp "m" (alg [] [] [publicProp "q" (alg [] [] [] [.num 7])] [.num 5])] [.num 0])] [(.binary .add (.resolve "A") (.num 1))]))
#guard obs hp_34g == "err illegalInEval"
#guard cacheEntries hp_34g "A" == some 0
#guard cacheEntries hp_34g "C" == some 0
#guard cacheEntries hp_34g "R" == some 0
#guard cacheTotal hp_34g == some 0
#guard heldPlanEvents hp_34g == some []

-- HP-34i: SYN_W: R copied from A with a changed target; a structural carrier at the chase's end, read bare
def hp_34i : Expr :=
  (.algorithmExpr (alg [] [] [privateProp "A" (Algorithm.withDeclarationId (some (.shared 0)) (.alias none [] [] ((.dotCall (.resolve "R") "m" none)))), privateProp "R" (Algorithm.withDeclarationId (some (.shared 0)) (.alias none [] [] (.resolve "C"))), privateProp "C" (alg [] [] [publicProp "m" (.alias none [] [] (.resolve "G") none false), publicProp "G" (alg [] [] [privateProp "X" (alg [] [] [] [.num 1])] [])] [.num 0])] [.resolve "A"]))
#guard obs hp_34i == "err illegalInEval"
#guard cacheEntries hp_34i "A" == some 0
#guard cacheEntries hp_34i "C" == some 0
#guard cacheEntries hp_34i "R" == some 0
#guard cacheTotal hp_34i == some 0
#guard heldPlanEvents hp_34i == some []

-- HP-34k: SYN_W: R copied from A with a changed target; a structural carrier at the chase's end, spread [A*]
def hp_34k : Expr :=
  (.algorithmExpr (alg [] [] [privateProp "A" (Algorithm.withDeclarationId (some (.shared 0)) (.alias none [] [] ((.dotCall (.resolve "R") "m" none)))), privateProp "R" (Algorithm.withDeclarationId (some (.shared 0)) (.alias none [] [] (.resolve "C"))), privateProp "C" (alg [] [] [publicProp "m" (.alias none [] [] (.resolve "G") none false), publicProp "G" (alg [] [] [privateProp "X" (alg [] [] [] [.num 1])] [])] [.num 0])] [(.listLiteral [(.sequenceSpread (.resolve "A"))])]))
#guard obs hp_34k == "err illegalInEval"
#guard cacheEntries hp_34k "A" == some 0
#guard cacheEntries hp_34k "C" == some 0
#guard cacheEntries hp_34k "R" == some 0
#guard cacheTotal hp_34k == some 0
#guard heldPlanEvents hp_34k == some []

-- HP-34m: SYN_W: R copied from A with a changed target; publication-sensitive rows A(), C.m over a ticking member
def hp_34m : Expr :=
  (.algorithmExpr (alg [] [] [privateProp "A" (Algorithm.withDeclarationId (some (.shared 0)) (.alias none [] [] ((.dotCall (.resolve "R") "m" none)))), privateProp "R" (Algorithm.withDeclarationId (some (.shared 0)) (.alias none [] [] (.resolve "C"))), privateProp "C" (alg [] [] [publicProp "m" (alg [] [] [] [(.call (.resolve "tick") [])])] [.num 0])] [(.call (.resolve "A") []), (.dotCall (.resolve "C") "m" none)]))
#guard obs hp_34m == "err illegalInEval"
#guard ((runCountedM hp_34m).runState EvalState.empty).2.tickCounter == 0
#guard cacheEntries hp_34m "A" == some 0
#guard cacheEntries hp_34m "C" == some 0
#guard cacheEntries hp_34m "R" == some 0
#guard cacheEntries hp_34m "m" == some 0
#guard cacheTotal hp_34m == some 0
#guard heldPlanEvents hp_34m == some []

-- HP-34o: SYN_W: R copied from A with a changed target; inside the activation F(1), attached: a row reads A
def hp_34o : Expr :=
  (.algorithmExpr (alg [] [] [privateProp "F" (alg ["y"] [] [privateProp "A" (Algorithm.withDeclarationId (some (.shared 0)) (.alias none [] [] ((.dotCall (.resolve "R") "m" none)))), privateProp "R" (Algorithm.withDeclarationId (some (.shared 0)) (.alias none [] [] (.resolve "C"))), privateProp "C" (alg [] [] [publicProp "m" (alg [] [] [publicProp "q" (alg [] [] [] [.num 7])] [.num 5])] [.num 0]), privateProp "P" (alg [] [] [] [.resolve "A"])] [.resolve "A"])] [(.call (.resolve "F") [.num 1])]))
#guard obs hp_34o == "err illegalInEval"
#guard cacheEntries hp_34o "A" == some 0
#guard cacheEntries hp_34o "P" == some 0
#guard cacheTotal hp_34o == some 0
#guard heldPlanEvents hp_34o == some []

-- HP-34q: SYN_W: R copied from A with a changed target; inside the activation F(1), detached: the property P = A
def hp_34q : Expr :=
  (.algorithmExpr (alg [] [] [privateProp "F" (alg ["y"] [] [privateProp "A" (Algorithm.withDeclarationId (some (.shared 0)) (.alias none [] [] ((.dotCall (.resolve "R") "m" none)))), privateProp "R" (Algorithm.withDeclarationId (some (.shared 0)) (.alias none [] [] (.resolve "C"))), privateProp "C" (alg [] [] [publicProp "m" (alg [] [] [publicProp "q" (alg [] [] [] [.num 7])] [.num 5])] [.num 0]), privateProp "P" (alg [] [] [] [.resolve "A"])] [.resolve "P"])] [(.call (.resolve "F") [.num 1])]))
#guard obs hp_34q == "err illegalInEval"
#guard cacheEntries hp_34q "A" == some 0
#guard cacheEntries hp_34q "P" == some 0
#guard cacheTotal hp_34q == some 0
#guard heldPlanEvents hp_34q == some []

-- HP-34b: SYN_C1: a fresh R; the bare read A
def hp_34b : Expr :=
  (.algorithmExpr (alg [] [] [privateProp "A" (.alias none [] [] ((.dotCall (.resolve "R") "m" none))), privateProp "R" (.alias none [] [] (.resolve "C")), privateProp "C" (alg [] [] [publicProp "m" (alg [] [] [publicProp "q" (alg [] [] [] [.num 7])] [.num 5])] [.num 0])] [.resolve "A"]))
#guard obs hp_34b == "ok raw=5 n=1"
#guard structural hp_34b == some "kl-struct-v1:1:n3:5e0"
#guard cacheEntries hp_34b "A" == some 0
#guard cacheEntries hp_34b "C" == some 0
#guard cacheEntries hp_34b "R" == some 0
#guard cacheEntries hp_34b "m" == some 1
#guard cacheTotal hp_34b == some 1
#guard heldPlanEvents hp_34b == some []

-- HP-34d: SYN_C1: a fresh R; the invocation A()
def hp_34d : Expr :=
  (.algorithmExpr (alg [] [] [privateProp "A" (.alias none [] [] ((.dotCall (.resolve "R") "m" none))), privateProp "R" (.alias none [] [] (.resolve "C")), privateProp "C" (alg [] [] [publicProp "m" (alg [] [] [publicProp "q" (alg [] [] [] [.num 7])] [.num 5])] [.num 0])] [(.call (.resolve "A") [])]))
#guard obs hp_34d == "ok raw=5 n=1"
#guard structural hp_34d == some "kl-struct-v1:1:n3:5e0"
#guard cacheEntries hp_34d "A" == some 0
#guard cacheEntries hp_34d "C" == some 0
#guard cacheEntries hp_34d "R" == some 0
#guard cacheEntries hp_34d "m" == some 1
#guard cacheTotal hp_34d == some 1
#guard heldPlanEvents hp_34d == some []

-- HP-34f: SYN_C1: a fresh R; the member read A.q
def hp_34f : Expr :=
  (.algorithmExpr (alg [] [] [privateProp "A" (.alias none [] [] ((.dotCall (.resolve "R") "m" none))), privateProp "R" (.alias none [] [] (.resolve "C")), privateProp "C" (alg [] [] [publicProp "m" (alg [] [] [publicProp "q" (alg [] [] [] [.num 7])] [.num 5])] [.num 0])] [(.dotCall (.resolve "A") "q" none)]))
#guard obs hp_34f == "ok raw=7 n=1"
#guard structural hp_34f == some "kl-struct-v1:1:n3:7e0"
#guard cacheEntries hp_34f "A" == some 0
#guard cacheEntries hp_34f "C" == some 0
#guard cacheEntries hp_34f "R" == some 0
#guard cacheEntries hp_34f "q" == some 1
#guard cacheTotal hp_34f == some 1
#guard heldPlanEvents hp_34f == some []

-- HP-34h: SYN_C1: a fresh R; the arithmetic A + 1
def hp_34h : Expr :=
  (.algorithmExpr (alg [] [] [privateProp "A" (.alias none [] [] ((.dotCall (.resolve "R") "m" none))), privateProp "R" (.alias none [] [] (.resolve "C")), privateProp "C" (alg [] [] [publicProp "m" (alg [] [] [publicProp "q" (alg [] [] [] [.num 7])] [.num 5])] [.num 0])] [(.binary .add (.resolve "A") (.num 1))]))
#guard obs hp_34h == "ok raw=6 n=1"
#guard structural hp_34h == some "kl-struct-v1:1:n3:6e0"
#guard cacheEntries hp_34h "A" == some 0
#guard cacheEntries hp_34h "C" == some 0
#guard cacheEntries hp_34h "R" == some 0
#guard cacheEntries hp_34h "m" == some 1
#guard cacheTotal hp_34h == some 1
#guard heldPlanEvents hp_34h == some []

-- HP-34j: SYN_C1: a fresh R; a structural carrier at the chase's end, read bare
def hp_34j : Expr :=
  (.algorithmExpr (alg [] [] [privateProp "A" (.alias none [] [] ((.dotCall (.resolve "R") "m" none))), privateProp "R" (.alias none [] [] (.resolve "C")), privateProp "C" (alg [] [] [publicProp "m" (.alias none [] [] (.resolve "G") none false), publicProp "G" (alg [] [] [privateProp "X" (alg [] [] [] [.num 1])] [])] [.num 0])] [.resolve "A"]))
#guard obs hp_34j == "err missingOutput"
#guard errorObs hp_34j == .matched (some { kind := "missingOutput", names := [], counts := [] })
#guard cacheEntries hp_34j "A" == some 0
#guard cacheEntries hp_34j "C" == some 0
#guard cacheEntries hp_34j "R" == some 0
#guard cacheTotal hp_34j == some 0
#guard heldPlanEvents hp_34j == some []

-- HP-34l: SYN_C1: a fresh R; a structural carrier at the chase's end, spread [A*]
def hp_34l : Expr :=
  (.algorithmExpr (alg [] [] [privateProp "A" (.alias none [] [] ((.dotCall (.resolve "R") "m" none))), privateProp "R" (.alias none [] [] (.resolve "C")), privateProp "C" (alg [] [] [publicProp "m" (.alias none [] [] (.resolve "G") none false), publicProp "G" (alg [] [] [privateProp "X" (alg [] [] [] [.num 1])] [])] [.num 0])] [(.listLiteral [(.sequenceSpread (.resolve "A"))])]))
#guard obs hp_34l == "err missingOutput"
#guard errorObs hp_34l == .matched (some { kind := "missingOutput", names := [], counts := [] })
#guard cacheEntries hp_34l "A" == some 0
#guard cacheEntries hp_34l "C" == some 0
#guard cacheEntries hp_34l "R" == some 0
#guard cacheTotal hp_34l == some 0
#guard heldPlanEvents hp_34l == some []

-- HP-34n: SYN_C1: a fresh R; publication-sensitive rows A(), C.m over a ticking member
def hp_34n : Expr :=
  (.algorithmExpr (alg [] [] [privateProp "A" (.alias none [] [] ((.dotCall (.resolve "R") "m" none))), privateProp "R" (.alias none [] [] (.resolve "C")), privateProp "C" (alg [] [] [publicProp "m" (alg [] [] [] [(.call (.resolve "tick") [])])] [.num 0])] [(.call (.resolve "A") []), (.dotCall (.resolve "C") "m" none)]))
#guard obs hp_34n == "ok raw=S[1, 1] n=2"
#guard structural hp_34n == some "kl-struct-v1:2:n3:1e0s2:0,0,;"
#guard ((runCountedM hp_34n).runState EvalState.empty).2.tickCounter == 1
#guard cacheEntries hp_34n "A" == some 0
#guard cacheEntries hp_34n "C" == some 0
#guard cacheEntries hp_34n "R" == some 0
#guard cacheEntries hp_34n "m" == some 1
#guard cacheTotal hp_34n == some 1
#guard heldPlanEvents hp_34n == some []

-- HP-34p: SYN_C1: a fresh R; inside the activation F(1), attached: a row reads A
def hp_34p : Expr :=
  (.algorithmExpr (alg [] [] [privateProp "F" (alg ["y"] [] [privateProp "A" (.alias none [] [] ((.dotCall (.resolve "R") "m" none))), privateProp "R" (.alias none [] [] (.resolve "C")), privateProp "C" (alg [] [] [publicProp "m" (alg [] [] [publicProp "q" (alg [] [] [] [.num 7])] [.num 5])] [.num 0]), privateProp "P" (alg [] [] [] [.resolve "A"])] [.resolve "A"])] [(.call (.resolve "F") [.num 1])]))
#guard obs hp_34p == "ok raw=5 n=1"
#guard structural hp_34p == some "kl-struct-v1:1:n3:5e0"
#guard cacheEntries hp_34p "A" == some 0
#guard cacheEntries hp_34p "P" == some 0
#guard cacheEntries hp_34p "m" == some 1
#guard cacheTotal hp_34p == some 1
#guard heldPlanEvents hp_34p == some []

-- HP-34r: SYN_C1: a fresh R; inside the activation F(1), detached: the property P = A
def hp_34r : Expr :=
  (.algorithmExpr (alg [] [] [privateProp "F" (alg ["y"] [] [privateProp "A" (.alias none [] [] ((.dotCall (.resolve "R") "m" none))), privateProp "R" (.alias none [] [] (.resolve "C")), privateProp "C" (alg [] [] [publicProp "m" (alg [] [] [publicProp "q" (alg [] [] [] [.num 7])] [.num 5])] [.num 0]), privateProp "P" (alg [] [] [] [.resolve "A"])] [.resolve "P"])] [(.call (.resolve "F") [.num 1])]))
#guard obs hp_34r == "ok raw=5 n=1"
#guard structural hp_34r == some "kl-struct-v1:1:n3:5e0"
#guard cacheEntries hp_34r "A" == some 0
#guard cacheEntries hp_34r "P" == some 1
#guard cacheEntries hp_34r "m" == some 1
#guard cacheTotal hp_34r == some 2
#guard heldPlanEvents hp_34r == some []

-- HP-34s: control: one alias object held twice in one level is consistent reuse
def hp_34s : Expr :=
  (.algorithmExpr (alg [] [] [privateProp "A" (Algorithm.withDeclarationId (some (.shared 0)) (.alias none [] [] (.resolve "C"))), privateProp "B" (Algorithm.withDeclarationId (some (.shared 0)) (.alias none [] [] (.resolve "C"))), privateProp "C" (alg [] [] [publicProp "q" (alg [] [] [] [.num 7])] [.num 5])] [(.binary .add (.resolve "A") (.resolve "B"))]))
#guard obs hp_34s == "ok raw=10 n=1"
#guard structural hp_34s == some "kl-struct-v1:1:n3:1e1"
#guard cacheEntries hp_34s "A" == some 0
#guard cacheEntries hp_34s "B" == some 0
#guard cacheEntries hp_34s "C" == some 1
#guard cacheTotal hp_34s == some 1
#guard heldPlanEvents hp_34s == some []

-- HP-34t: control: a copy whose new target is written alike is consistent reuse
def hp_34t : Expr :=
  (.algorithmExpr (alg [] [] [privateProp "A" (Algorithm.withDeclarationId (some (.shared 0)) (.alias none [] [] (.resolve "C"))), privateProp "B" (Algorithm.withDeclarationId (some (.shared 0)) (.alias none [] [] (.resolve "C"))), privateProp "C" (alg [] [] [publicProp "q" (alg [] [] [] [.num 7])] [.num 5])] [(.binary .add (.resolve "A") (.resolve "B"))]))
#guard obs hp_34t == "ok raw=10 n=1"
#guard structural hp_34t == some "kl-struct-v1:1:n3:1e1"
#guard cacheEntries hp_34t "A" == some 0
#guard cacheEntries hp_34t "B" == some 0
#guard cacheEntries hp_34t "C" == some 1
#guard cacheTotal hp_34t == some 1
#guard heldPlanEvents hp_34t == some []

-- HP-34u: one declaration with a different target in a nested level is refused wherever it is declared
def hp_34u : Expr :=
  (.algorithmExpr (alg [] [] [privateProp "A" (Algorithm.withDeclarationId (some (.shared 0)) (.alias none [] [] (.resolve "C"))), privateProp "C" (alg [] [] [publicProp "q" (alg [] [] [] [.num 7])] [.num 5]), privateProp "D" (alg [] [] [] [.num 9]), privateProp "L" (alg [] [] [privateProp "A" (Algorithm.withDeclarationId (some (.shared 0)) (.alias none [] [] (.resolve "D")))] [.resolve "A"])] [(.binary .add (.resolve "A") (.resolve "L"))]))
#guard obs hp_34u == "err illegalInEval"
#guard cacheEntries hp_34u "A" == some 0
#guard cacheEntries hp_34u "C" == some 0
#guard cacheEntries hp_34u "D" == some 0
#guard cacheEntries hp_34u "L" == some 0
#guard cacheTotal hp_34u == some 0
#guard heldPlanEvents hp_34u == some []

-- HP-34v: control: one level in two activations, each its own binding (1 + 1, then 2 + 2)
def hp_34v : Expr :=
  (.algorithmExpr (alg [] [] [privateProp "F" (alg ["y"] [] [privateProp "A" (.alias none [] [] (.resolve "C")), privateProp "C" (alg [] [] [] [(.call (.resolve "tick") [])])] [(.binary .add (.resolve "A") (.resolve "A"))])] [(.binary .add (.call (.resolve "F") [.num 1]) (.call (.resolve "F") [.num 2]))]))
#guard obs hp_34v == "ok raw=6 n=1"
#guard structural hp_34v == some "kl-struct-v1:1:n3:6e0"
#guard ((runCountedM hp_34v).runState EvalState.empty).2.tickCounter == 2
#guard cacheEntries hp_34v "A" == some 0
#guard cacheEntries hp_34v "C" == some 2
#guard cacheTotal hp_34v == some 2
#guard heldPlanEvents hp_34v == some []

-- HP-34w: control: two declarations with one target position, and a copy whose target moved only in position
def hp_34w : Expr :=
  (.algorithmExpr (alg [] [] [privateProp "A" (Algorithm.withDeclarationId (some (.shared 0)) (.alias none [] [] (.resolve "C"))), privateProp "B" (.alias none [] [] (.resolve "D")), privateProp "E" (Algorithm.withDeclarationId (some (.shared 0)) (.alias none [] [] (.resolve "C"))), privateProp "C" (alg [] [] [publicProp "q" (alg [] [] [] [.num 7])] [.num 5]), privateProp "D" (alg [] [] [] [.num 9])] [(.binary .add (.binary .add (.resolve "A") (.resolve "B")) (.resolve "E"))]))
#guard obs hp_34w == "ok raw=19 n=1"
#guard structural hp_34w == some "kl-struct-v1:1:n4:19e0"
#guard cacheEntries hp_34w "A" == some 0
#guard cacheEntries hp_34w "B" == some 0
#guard cacheEntries hp_34w "C" == some 1
#guard cacheEntries hp_34w "D" == some 1
#guard cacheEntries hp_34w "E" == some 0
#guard cacheTotal hp_34w == some 2
#guard heldPlanEvents hp_34w == some []

-- HP-34x: inline alias blocks of one level's rows: one declaration, targets C and D, is refused
def hp_34x : Expr :=
  (.algorithmExpr (Algorithm.withDeclarationId (some (.sharedView 4 2)) (alg [] [] [privateProp "C" (Algorithm.withDeclarationId (some (.sharedView 1 1)) (alg [] [] [publicProp "q" (Algorithm.withDeclarationId (some (.sharedView 0 0)) (alg [] [] [] [.num 7]))] [.num 5])), privateProp "D" (Algorithm.withDeclarationId (some (.sharedView 2 0)) (alg [] [] [] [.num 9]))] [(.algorithmExpr (Algorithm.withDeclarationId (some (.sharedView 3 0)) (.alias none [] [] (.resolve "C")))), (.algorithmExpr (Algorithm.withDeclarationId (some (.sharedView 3 0)) (.alias none [] [] (.resolve "D"))))])))
#guard obs hp_34x == "err illegalInEval"
#guard cacheEntries hp_34x "C" == some 0
#guard cacheEntries hp_34x "D" == some 0
#guard cacheTotal hp_34x == some 0
#guard heldPlanEvents hp_34x == some []

-- HP-34y: a clause family's branch bodies: one declaration, targets C and D, is refused
def hp_34y : Expr :=
  (.algorithmExpr (alg [] [] [privateProp "C" (alg [] [] [publicProp "q" (alg [] [] [] [.num 7])] [.num 5]), privateProp "D" (alg [] [] [] [.num 9]), privateProp "K" (.conditional none [] [⟨.litInt 0, (Algorithm.withDeclarationId (some (.shared 0)) (.alias none [] [] (.resolve "C")))⟩, ⟨.litInt 1, (Algorithm.withDeclarationId (some (.shared 0)) (.alias none [] [] (.resolve "D")))⟩])] [(.call (.resolve "K") [.num 0])]))
#guard obs hp_34y == "err illegalInEval"
#guard cacheEntries hp_34y "C" == some 0
#guard cacheEntries hp_34y "D" == some 0
#guard cacheTotal hp_34y == some 0
#guard heldPlanEvents hp_34y == some []

-- HP-34z: a host-built parent scope's members: one declaration, targets C and D, is refused
def hp_34z : Expr :=
  (.algorithmExpr (alg [] [(.algorithmExpr (Algorithm.withParent (some (ScopeCtx.mk none [] [] [privateProp "A" (Algorithm.withDeclarationId (some (.shared 0)) (.alias none [] [] (.resolve "C"))), privateProp "B" (Algorithm.withDeclarationId (some (.shared 0)) (.alias none [] [] (.resolve "D"))), privateProp "C" (alg [] [] [publicProp "q" (alg [] [] [] [.num 7])] [.num 5]), privateProp "D" (alg [] [] [] [.num 9])] [] [] none (some (.host 0)))) (alg [] [] [publicProp "Run" (alg [] [] [] [.resolve "A"])] [])))] [] [.resolve "Run"]))
#guard obs hp_34z == "err illegalInEval"
#guard cacheEntries hp_34z "A" == some 0
#guard cacheEntries hp_34z "B" == some 0
#guard cacheTotal hp_34z == some 0
#guard heldPlanEvents hp_34z == some []

-- HP-35a: host-built A = Box.Algorithm over a declared Algorithm(k): the route selects the member, so A(5) is 6
def hp_35a : Expr :=
  (.algorithmExpr (alg [] [] [privateProp "Box" (alg [] [] [publicProp "Algorithm" (alg ["k"] [] [] [(.binary .add (.param "k") (.num 1))])] [.num 0]), privateProp "A" (.alias none [] [] ((.dotCall (.resolve "Box") "Algorithm" none)))] [(.call (.resolve "A") [.num 5])]))
#guard obs hp_35a == "ok raw=6 n=1"
#guard structural hp_35a == some "kl-struct-v1:1:n3:6e0"
#guard cacheEntries hp_35a "A" == some 0
#guard cacheEntries hp_35a "Algorithm" == some 0
#guard cacheTotal hp_35a == some 0
#guard heldPlanEvents hp_35a == some []

-- HP-35b: host-built A = Box.Algorithm over a declared Algorithm = 7: the VALUE chase's static step reads the member (7)
def hp_35b : Expr :=
  (.algorithmExpr (alg [] [] [privateProp "Box" (alg [] [] [publicProp "Algorithm" (alg [] [] [] [.num 7])] [.num 0]), privateProp "A" (.alias none [] [] ((.dotCall (.resolve "Box") "Algorithm" none)))] [.resolve "A"]))
#guard obs hp_35b == "ok raw=7 n=1"
#guard structural hp_35b == some "kl-struct-v1:1:n3:7e0"
#guard cacheEntries hp_35b "A" == some 0
#guard cacheEntries hp_35b "Algorithm" == some 1
#guard cacheTotal hp_35b == some 1
#guard heldPlanEvents hp_35b == some []

-- HP-35c: host-built A = Box.Algorithm over a ticking Algorithm: A() publishes under Box's Algorithm, not under A
def hp_35c : Expr :=
  (.algorithmExpr (alg [] [] [privateProp "Box" (alg [] [] [publicProp "Algorithm" (alg [] [] [] [(.call (.algorithmExpr (Algorithm.builtin .tickBuiltin)) [])])] [.num 0]), privateProp "A" (.alias none [] [] ((.dotCall (.resolve "Box") "Algorithm" none)))] [(.call (.resolve "A") [])]))
#guard obs hp_35c == "ok raw=1 n=1"
#guard structural hp_35c == some "kl-struct-v1:1:n3:1e0"
#guard ((runCountedM hp_35c).runState EvalState.empty).2.tickCounter == 1
#guard cacheEntries hp_35c "A" == some 0
#guard cacheEntries hp_35c "Algorithm" == some 1
#guard cacheTotal hp_35c == some 1
#guard heldPlanEvents hp_35c == some []

-- HP-35d: host-built A = Box.Algorithm: Box.Algorithm and the bare A reuse the entry A() established (1, 1, 1)
def hp_35d : Expr :=
  (.algorithmExpr (alg [] [] [privateProp "Box" (alg [] [] [publicProp "Algorithm" (alg [] [] [] [(.call (.algorithmExpr (Algorithm.builtin .tickBuiltin)) [])])] [.num 0]), privateProp "A" (.alias none [] [] ((.dotCall (.resolve "Box") "Algorithm" none)))] [(.call (.resolve "A") []), (.dotCall (.resolve "Box") "Algorithm" none), .resolve "A"]))
#guard obs hp_35d == "ok raw=S[1, 1, 1] n=3"
#guard structural hp_35d == some "kl-struct-v1:2:n3:1e0s3:0,0,0,;"
#guard ((runCountedM hp_35d).runState EvalState.empty).2.tickCounter == 1
#guard cacheEntries hp_35d "A" == some 0
#guard cacheEntries hp_35d "Algorithm" == some 1
#guard cacheTotal hp_35d == some 1
#guard heldPlanEvents hp_35d == some []

-- HP-35e: host-built A = Outer.Box.Algorithm: the receiver path is navigated by declared members, so A(5) is 7
def hp_35e : Expr :=
  (.algorithmExpr (alg [] [] [privateProp "Outer" (alg [] [] [publicProp "Box" (alg [] [] [publicProp "Algorithm" (alg ["k"] [] [] [(.binary .add (.param "k") (.num 2))])] [.num 0])] [.num 0]), privateProp "A" (.alias none [] [] ((.dotCall (.dotCall (.resolve "Outer") "Box" none) "Algorithm" none)))] [(.call (.resolve "A") [.num 5])]))
#guard obs hp_35e == "ok raw=7 n=1"
#guard structural hp_35e == some "kl-struct-v1:1:n3:7e0"
#guard cacheEntries hp_35e "A" == some 0
#guard cacheEntries hp_35e "Algorithm" == some 0
#guard cacheTotal hp_35e == some 0
#guard heldPlanEvents hp_35e == some []

-- HP-35f: host-built A = B.Algorithm with B = Box: the alias receiver head is read through its structure, so A(5) is 6
def hp_35f : Expr :=
  (.algorithmExpr (alg [] [] [privateProp "Box" (alg [] [] [publicProp "Algorithm" (alg ["k"] [] [] [(.binary .add (.param "k") (.num 1))])] [.num 0]), privateProp "B" (.alias none [] [] (.resolve "Box")), privateProp "A" (.alias none [] [] ((.dotCall (.resolve "B") "Algorithm" none)))] [(.call (.resolve "A") [.num 5])]))
#guard obs hp_35f == "ok raw=6 n=1"
#guard structural hp_35f == some "kl-struct-v1:1:n3:6e0"
#guard cacheEntries hp_35f "A" == some 0
#guard cacheEntries hp_35f "Algorithm" == some 0
#guard cacheEntries hp_35f "B" == some 0
#guard cacheTotal hp_35f == some 0
#guard heldPlanEvents hp_35f == some []

-- HP-35g: inside F(1), A = Box.Algorithm over a local-only Algorithm = y + 0, attached: the selected member is accessible (1)
def hp_35g : Expr :=
  (.algorithmExpr (alg [] [] [privateProp "F" (alg ["y"] [] [privateProp "Box" (alg [] [] [privateLocalProp "Algorithm" (.localCapturedAncestorParams ["y"]) (alg [] [] [] [(.binary .add (.param "y") (.num 0))])] [.num 0]), privateProp "A" (.alias none [] [] ((.dotCall (.resolve "Box") "Algorithm" none))), privateProp "P" (alg [] [] [] [.resolve "A"])] [.resolve "A"])] [(.call (.resolve "F") [.num 1])]))
#guard obs hp_35g == "ok raw=1 n=1"
#guard structural hp_35g == some "kl-struct-v1:1:n3:1e0"
#guard cacheEntries hp_35g "A" == some 0
#guard cacheEntries hp_35g "Algorithm" == some 1
#guard cacheEntries hp_35g "P" == some 0
#guard cacheTotal hp_35g == some 1
#guard heldPlanEvents hp_35g == some []

-- HP-35h: inside F(1), the exported P = A detaches F(1): the route still selects the member, whose access is refused
def hp_35h : Expr :=
  (.algorithmExpr (alg [] [] [privateProp "F" (alg ["y"] [] [privateProp "Box" (alg [] [] [privateLocalProp "Algorithm" (.localCapturedAncestorParams ["y"]) (alg [] [] [] [(.binary .add (.param "y") (.num 0))])] [.num 0]), privateProp "A" (.alias none [] [] ((.dotCall (.resolve "Box") "Algorithm" none))), privateProp "P" (alg [] [] [] [.resolve "A"])] [.resolve "P"])] [(.call (.resolve "F") [.num 1])]))
#guard obs hp_35h == "err localOnlyProperty"
#guard errorObs hp_35h == .matched (some { kind := "localOnlyProperty", names := ["Algorithm", "captured"], counts := [] })
#guard cacheEntries hp_35h "A" == some 0
#guard cacheEntries hp_35h "Algorithm" == some 0
#guard cacheEntries hp_35h "P" == some 0
#guard cacheTotal hp_35h == some 0
#guard heldPlanEvents hp_35h == some []

-- HP-35i: host-built A = Box.Algorithm over a clause family declaring Algorithm only in a branch: refused, never the intrinsic
def hp_35i : Expr :=
  (.algorithmExpr (alg [] [] [privateProp "Box" (.conditional none [] [⟨.bind "x", (alg [] [] [privateProp "Algorithm" (alg [] [] [] [.num 7])] [.num 0])⟩]), privateProp "A" (.alias none [] [] ((.dotCall (.resolve "Box") "Algorithm" none)))] [.resolve "A"]))
#guard obs hp_35i == "err localOnlyProperty"
#guard errorObs hp_35i == .matched (some { kind := "localOnlyProperty", names := ["Algorithm", "conditional"], counts := [] })
#guard cacheEntries hp_35i "A" == some 0
#guard cacheEntries hp_35i "Algorithm" == some 0
#guard cacheTotal hp_35i == some 0
#guard heldPlanEvents hp_35i == some []

-- HP-35j: control: Box declares no Algorithm, so A = Box.Algorithm takes the intrinsic route over Box's value 5 (type)
def hp_35j : Expr :=
  (.algorithmExpr (alg [] [] [privateProp "Box" (alg [] [] [publicProp "V" (alg [] [] [] [.num 7])] [.num 5]), privateProp "A" (.alias none [] [] ((.dotCall (.resolve "Box") "Algorithm" none)))] [.resolve "A"]))
#guard obs hp_35j == "err type"
#guard cacheEntries hp_35j "A" == some 0
#guard cacheEntries hp_35j "Box" == some 1
#guard cacheTotal hp_35j == some 1
#guard heldPlanEvents hp_35j == some []

-- HP-35k: ordinary-source control of HP-35a: the front end makes A = Box.Algorithm a static path (6)
def hp_35k : Expr :=
  (.algorithmExpr (alg [] [] [privateProp "Box" (alg [] [] [publicProp "Algorithm" (alg ["k"] [] [] [(.binary .add (.param "k") (.num 1))])] []), privateProp "A" (.alias none [] [] ((.dotCall (.resolve "Box") "Algorithm" none)))] [(.call (.resolve "A") [.num 5])]))
#guard obs hp_35k == "ok raw=6 n=1"
#guard structural hp_35k == some "kl-struct-v1:1:n3:6e0"
#guard exposureAgrees hp_35k
#guard cacheEntries hp_35k "A" == some 0
#guard cacheEntries hp_35k "Algorithm" == some 0
#guard cacheTotal hp_35k == some 0
#guard heldPlanEvents hp_35k == some []

-- HP-35l: ordinary-source control of HP-35d: A(), Box.Algorithm, A over the static path (1, 1, 1)
def hp_35l : Expr :=
  (.algorithmExpr (alg [] [] [privateProp "Box" (alg [] [] [publicProp "Algorithm" (alg [] [] [] [(.call (.resolve "tick") [])])] []), privateProp "A" (.alias none [] [] ((.dotCall (.resolve "Box") "Algorithm" none)))] [(.call (.resolve "A") []), (.dotCall (.resolve "Box") "Algorithm" none), .resolve "A"]))
#guard obs hp_35l == "ok raw=S[1, 1, 1] n=3"
#guard structural hp_35l == some "kl-struct-v1:2:n3:1e0s3:0,0,0,;"
#guard ((runCountedM hp_35l).runState EvalState.empty).2.tickCounter == 1
#guard exposureAgrees hp_35l
#guard cacheEntries hp_35l "A" == some 0
#guard cacheEntries hp_35l "Algorithm" == some 1
#guard cacheTotal hp_35l == some 1
#guard heldPlanEvents hp_35l == some []

-- HP-35m: host-built A = Box.Algorithm read bare first: the bare A publishes under Box's Algorithm, A() is fresh (1, 2, 1)
def hp_35m : Expr :=
  (.algorithmExpr (alg [] [] [privateProp "Box" (alg [] [] [publicProp "Algorithm" (alg [] [] [] [(.call (.algorithmExpr (Algorithm.builtin .tickBuiltin)) [])])] [.num 0]), privateProp "A" (.alias none [] [] ((.dotCall (.resolve "Box") "Algorithm" none)))] [.resolve "A", (.call (.resolve "A") []), (.dotCall (.resolve "Box") "Algorithm" none)]))
#guard obs hp_35m == "ok raw=S[1, 2, 1] n=3"
#guard structural hp_35m == some "kl-struct-v1:3:n3:1e0n3:2e0s3:0,1,0,;"
#guard ((runCountedM hp_35m).runState EvalState.empty).2.tickCounter == 2
#guard cacheEntries hp_35m "A" == some 0
#guard cacheEntries hp_35m "Algorithm" == some 1
#guard cacheTotal hp_35m == some 1
#guard heldPlanEvents hp_35m == some []

-- HP-35n: ordinary-source control of HP-35m: A, A(), Box.Algorithm over the static path (1, 2, 1)
def hp_35n : Expr :=
  (.algorithmExpr (alg [] [] [privateProp "Box" (alg [] [] [publicProp "Algorithm" (alg [] [] [] [(.call (.resolve "tick") [])])] []), privateProp "A" (.alias none [] [] ((.dotCall (.resolve "Box") "Algorithm" none)))] [.resolve "A", (.call (.resolve "A") []), (.dotCall (.resolve "Box") "Algorithm" none)]))
#guard obs hp_35n == "ok raw=S[1, 2, 1] n=3"
#guard structural hp_35n == some "kl-struct-v1:3:n3:1e0n3:2e0s3:0,1,0,;"
#guard ((runCountedM hp_35n).runState EvalState.empty).2.tickCounter == 2
#guard exposureAgrees hp_35n
#guard cacheEntries hp_35n "A" == some 0
#guard cacheEntries hp_35n "Algorithm" == some 1
#guard cacheTotal hp_35n == some 1
#guard heldPlanEvents hp_35n == some []

-- HP-36a: dot edge member name: A = R.m, its copy B = R.n is another target (refused)
def hp_36a : Expr :=
  (.algorithmExpr (alg [] [] [privateProp "E" (alg ["x"] [] [] []), privateProp "A" (Algorithm.withDeclarationId (some (.shared 0)) (.alias none [] [] ((.dotCall (.resolve "R") "m" none)))), privateProp "B" (Algorithm.withDeclarationId (some (.shared 0)) (.alias none [] [] ((.dotCall (.resolve "R") "n" none)))), privateProp "R" (alg [] [] [publicProp "m" (alg [] [] [publicProp "q" (alg [] [] [] [.num 7])] [.num 5])] [.num 0]), privateProp "S" (alg [] [] [publicProp "m" (alg [] [] [publicProp "q" (alg [] [] [] [.num 7])] [.num 5])] [.num 0]), privateProp "X" (alg [] [] [] [.num 3]), privateProp "Y" (alg [] [] [] [.num 4])] [.num 0]))
#guard obs hp_36a == "err illegalInEval"
#guard cacheEntries hp_36a "A" == some 0
#guard cacheEntries hp_36a "B" == some 0
#guard cacheTotal hp_36a == some 0
#guard heldPlanEvents hp_36a == some []

-- HP-36b: dot edge target: A = R.m, its copy B = S.m is another target (refused)
def hp_36b : Expr :=
  (.algorithmExpr (alg [] [] [privateProp "E" (alg ["x"] [] [] []), privateProp "A" (Algorithm.withDeclarationId (some (.shared 0)) (.alias none [] [] ((.dotCall (.resolve "R") "m" none)))), privateProp "B" (Algorithm.withDeclarationId (some (.shared 0)) (.alias none [] [] ((.dotCall (.resolve "S") "m" none)))), privateProp "R" (alg [] [] [publicProp "m" (alg [] [] [publicProp "q" (alg [] [] [] [.num 7])] [.num 5])] [.num 0]), privateProp "S" (alg [] [] [publicProp "m" (alg [] [] [publicProp "q" (alg [] [] [] [.num 7])] [.num 5])] [.num 0]), privateProp "X" (alg [] [] [] [.num 3]), privateProp "Y" (alg [] [] [] [.num 4])] [.num 0]))
#guard obs hp_36b == "err illegalInEval"
#guard cacheEntries hp_36b "A" == some 0
#guard cacheEntries hp_36b "B" == some 0
#guard cacheTotal hp_36b == some 0
#guard heldPlanEvents hp_36b == some []

-- HP-36c: dot edge fallback: A = R.m, its copy B = R.m with the parameter fallback m is another target (refused)
def hp_36c : Expr :=
  (.algorithmExpr (alg [] [] [privateProp "E" (alg ["x"] [] [] []), privateProp "A" (Algorithm.withDeclarationId (some (.shared 0)) (.alias none [] [] ((.dotCall (.resolve "R") "m" none)))), privateProp "B" (Algorithm.withDeclarationId (some (.shared 0)) (.alias none [] [] ((.dotMember (.resolve "R") "m" (.param "m") none)))), privateProp "R" (alg [] [] [publicProp "m" (alg [] [] [publicProp "q" (alg [] [] [] [.num 7])] [.num 5])] [.num 0]), privateProp "S" (alg [] [] [publicProp "m" (alg [] [] [publicProp "q" (alg [] [] [] [.num 7])] [.num 5])] [.num 0]), privateProp "X" (alg [] [] [] [.num 3]), privateProp "Y" (alg [] [] [] [.num 4])] [.num 0]))
#guard obs hp_36c == "err illegalInEval"
#guard cacheEntries hp_36c "A" == some 0
#guard cacheEntries hp_36c "B" == some 0
#guard cacheTotal hp_36c == some 0
#guard heldPlanEvents hp_36c == some []

-- HP-36d: dot edge argument bundle: A = R.m, its copy B = R.m() is another target (refused)
def hp_36d : Expr :=
  (.algorithmExpr (alg [] [] [privateProp "E" (alg ["x"] [] [] []), privateProp "A" (Algorithm.withDeclarationId (some (.shared 0)) (.alias none [] [] ((.dotCall (.resolve "R") "m" none)))), privateProp "B" (Algorithm.withDeclarationId (some (.shared 0)) (.alias none [] [] ((.dotCall (.resolve "R") "m" (some []))))), privateProp "R" (alg [] [] [publicProp "m" (alg [] [] [publicProp "q" (alg [] [] [] [.num 7])] [.num 5])] [.num 0]), privateProp "S" (alg [] [] [publicProp "m" (alg [] [] [publicProp "q" (alg [] [] [] [.num 7])] [.num 5])] [.num 0]), privateProp "X" (alg [] [] [] [.num 3]), privateProp "Y" (alg [] [] [] [.num 4])] [.num 0]))
#guard obs hp_36d == "err illegalInEval"
#guard cacheEntries hp_36d "A" == some 0
#guard cacheEntries hp_36d "B" == some 0
#guard cacheTotal hp_36d == some 0
#guard heldPlanEvents hp_36d == some []

-- HP-36e: control: the copy's R.m differs only in spans, member span and an explicit default fallback (5 + 5)
def hp_36e : Expr :=
  (.algorithmExpr (alg [] [] [privateProp "A" (Algorithm.withDeclarationId (some (.shared 0)) (.alias none [] [] ((.dotCall (.resolve "R") "m" none)))), privateProp "B" (Algorithm.withDeclarationId (some (.shared 0)) (.alias none [] [] ((.dotCall (.resolve "R") "m" none)))), privateProp "R" (alg [] [] [publicProp "m" (alg [] [] [publicProp "q" (alg [] [] [] [.num 7])] [.num 5])] [.num 0]), privateProp "S" (alg [] [] [publicProp "m" (alg [] [] [publicProp "q" (alg [] [] [] [.num 7])] [.num 5])] [.num 0]), privateProp "X" (alg [] [] [] [.num 3]), privateProp "Y" (alg [] [] [] [.num 4])] [(.binary .add (.resolve "A") (.resolve "B"))]))
#guard obs hp_36e == "ok raw=10 n=1"
#guard structural hp_36e == some "kl-struct-v1:1:n3:1e1"
#guard cacheEntries hp_36e "A" == some 0
#guard cacheEntries hp_36e "B" == some 0
#guard cacheEntries hp_36e "R" == some 0
#guard cacheEntries hp_36e "m" == some 1
#guard cacheTotal hp_36e == some 1
#guard heldPlanEvents hp_36e == some []

-- HP-36f: control: both targets read m of ONE block object (5 + 5)
def hp_36f : Expr :=
  (.algorithmExpr (alg [] [] [privateProp "A" (Algorithm.withDeclarationId (some (.shared 3)) (.alias none [] [] ((.dotCall (.algorithmExpr (Algorithm.withDeclarationId (some (.shared 2)) (alg [] [] [{ (publicProp "m" (Algorithm.withDeclarationId (some (.shared 1)) (alg [] [] [{ (publicProp "q" (Algorithm.withDeclarationId (some (.shared 0)) (alg [] [] [] [.num 7]))) with identity := some (.shared 1) }] [.num 5]))) with identity := some (.shared 0) }] [.num 0]))) "m" none)))), privateProp "B" (Algorithm.withDeclarationId (some (.shared 3)) (.alias none [] [] ((.dotCall (.algorithmExpr (Algorithm.withDeclarationId (some (.shared 2)) (alg [] [] [{ (publicProp "m" (Algorithm.withDeclarationId (some (.shared 1)) (alg [] [] [{ (publicProp "q" (Algorithm.withDeclarationId (some (.shared 0)) (alg [] [] [] [.num 7]))) with identity := some (.shared 1) }] [.num 5]))) with identity := some (.shared 0) }] [.num 0]))) "m" none)))), privateProp "R" (alg [] [] [publicProp "m" (alg [] [] [publicProp "q" (alg [] [] [] [.num 7])] [.num 5])] [.num 0]), privateProp "S" (alg [] [] [publicProp "m" (alg [] [] [publicProp "q" (alg [] [] [] [.num 7])] [.num 5])] [.num 0]), privateProp "X" (alg [] [] [] [.num 3]), privateProp "Y" (alg [] [] [] [.num 4])] [(.binary .add (.resolve "A") (.resolve "B"))]))
#guard obs hp_36f == "ok raw=10 n=1"
#guard structural hp_36f == some "kl-struct-v1:1:n3:1e1"
#guard cacheEntries hp_36f "A" == some 0
#guard cacheEntries hp_36f "B" == some 0
#guard cacheEntries hp_36f "m" == some 1
#guard cacheTotal hp_36f == some 1
#guard heldPlanEvents hp_36f == some []

-- HP-36g: control: the copy's target reads m of a `with` copy of the block, one declaration (5 + 5)
def hp_36g : Expr :=
  (.algorithmExpr (alg [] [] [privateProp "A" (Algorithm.withDeclarationId (some (.shared 3)) (.alias none [] [] ((.dotCall (.algorithmExpr (Algorithm.withDeclarationId (some (.shared 2)) (alg [] [] [{ (publicProp "m" (Algorithm.withDeclarationId (some (.shared 1)) (alg [] [] [{ (publicProp "q" (Algorithm.withDeclarationId (some (.shared 0)) (alg [] [] [] [.num 7]))) with identity := some (.shared 1) }] [.num 5]))) with identity := some (.shared 0) }] [.num 0]))) "m" none)))), privateProp "B" (Algorithm.withDeclarationId (some (.shared 3)) (.alias none [] [] ((.dotCall (.algorithmExpr (Algorithm.withDeclarationId (some (.shared 2)) (alg [] [] [{ (publicProp "m" (Algorithm.withDeclarationId (some (.shared 1)) (alg [] [] [{ (publicProp "q" (Algorithm.withDeclarationId (some (.shared 0)) (alg [] [] [] [.num 7]))) with identity := some (.shared 1) }] [.num 5]))) with identity := some (.shared 0) }] [.num 0]))) "m" none)))), privateProp "R" (alg [] [] [publicProp "m" (alg [] [] [publicProp "q" (alg [] [] [] [.num 7])] [.num 5])] [.num 0]), privateProp "S" (alg [] [] [publicProp "m" (alg [] [] [publicProp "q" (alg [] [] [] [.num 7])] [.num 5])] [.num 0]), privateProp "X" (alg [] [] [] [.num 3]), privateProp "Y" (alg [] [] [] [.num 4])] [(.binary .add (.resolve "A") (.resolve "B"))]))
#guard obs hp_36g == "ok raw=10 n=1"
#guard structural hp_36g == some "kl-struct-v1:1:n3:1e1"
#guard cacheEntries hp_36g "A" == some 0
#guard cacheEntries hp_36g "B" == some 0
#guard cacheEntries hp_36g "m" == some 1
#guard cacheTotal hp_36g == some 1
#guard heldPlanEvents hp_36g == some []

-- HP-36h: a block is its declaration: the copy's target reads m of an equal block built anew (refused)
def hp_36h : Expr :=
  (.algorithmExpr (alg [] [] [privateProp "E" (alg ["x"] [] [] []), privateProp "A" (Algorithm.withDeclarationId (some (.shared 0)) (.alias none [] [] ((.dotCall (.algorithmExpr (alg [] [] [publicProp "m" (alg [] [] [publicProp "q" (alg [] [] [] [.num 7])] [.num 5])] [.num 0])) "m" none)))), privateProp "B" (Algorithm.withDeclarationId (some (.shared 0)) (.alias none [] [] ((.dotCall (.algorithmExpr (alg [] [] [publicProp "m" (alg [] [] [publicProp "q" (alg [] [] [] [.num 7])] [.num 5])] [.num 0])) "m" none)))), privateProp "R" (alg [] [] [publicProp "m" (alg [] [] [publicProp "q" (alg [] [] [] [.num 7])] [.num 5])] [.num 0]), privateProp "S" (alg [] [] [publicProp "m" (alg [] [] [publicProp "q" (alg [] [] [] [.num 7])] [.num 5])] [.num 0]), privateProp "X" (alg [] [] [] [.num 3]), privateProp "Y" (alg [] [] [] [.num 4])] [.num 0]))
#guard obs hp_36h == "err illegalInEval"
#guard cacheEntries hp_36h "A" == some 0
#guard cacheEntries hp_36h "B" == some 0
#guard cacheTotal hp_36h == some 0
#guard heldPlanEvents hp_36h == some []

-- HP-36i: call arguments: F(1) and F(2) (refused)
def hp_36i : Expr :=
  (.algorithmExpr (alg [] [] [privateProp "E" (alg ["x"] [] [] []), privateProp "A" (Algorithm.withDeclarationId (some (.shared 0)) (.alias none [] [] ((.call (.resolve "F") [.num 1])))), privateProp "B" (Algorithm.withDeclarationId (some (.shared 0)) (.alias none [] [] ((.call (.resolve "F") [.num 2])))), privateProp "R" (alg [] [] [publicProp "m" (alg [] [] [publicProp "q" (alg [] [] [] [.num 7])] [.num 5])] [.num 0]), privateProp "S" (alg [] [] [publicProp "m" (alg [] [] [publicProp "q" (alg [] [] [] [.num 7])] [.num 5])] [.num 0]), privateProp "X" (alg [] [] [] [.num 3]), privateProp "Y" (alg [] [] [] [.num 4])] [.num 0]))
#guard obs hp_36i == "err illegalInEval"
#guard cacheEntries hp_36i "A" == some 0
#guard cacheEntries hp_36i "B" == some 0
#guard cacheTotal hp_36i == some 0
#guard heldPlanEvents hp_36i == some []

-- HP-36j: index selectors: X[0] and X[1] (refused)
def hp_36j : Expr :=
  (.algorithmExpr (alg [] [] [privateProp "E" (alg ["x"] [] [] []), privateProp "A" (Algorithm.withDeclarationId (some (.shared 0)) (.alias none [] [] ((.index (.resolve "X") [.num 0])))), privateProp "B" (Algorithm.withDeclarationId (some (.shared 0)) (.alias none [] [] ((.index (.resolve "X") [.num 1])))), privateProp "R" (alg [] [] [publicProp "m" (alg [] [] [publicProp "q" (alg [] [] [] [.num 7])] [.num 5])] [.num 0]), privateProp "S" (alg [] [] [publicProp "m" (alg [] [] [publicProp "q" (alg [] [] [] [.num 7])] [.num 5])] [.num 0]), privateProp "X" (alg [] [] [] [.num 3]), privateProp "Y" (alg [] [] [] [.num 4])] [.num 0]))
#guard obs hp_36j == "err illegalInEval"
#guard cacheEntries hp_36j "A" == some 0
#guard cacheEntries hp_36j "B" == some 0
#guard cacheTotal hp_36j == some 0
#guard heldPlanEvents hp_36j == some []

-- HP-36k: list kinds: [1, 2] and the capture (1, 2) (refused)
def hp_36k : Expr :=
  (.algorithmExpr (alg [] [] [privateProp "E" (alg ["x"] [] [] []), privateProp "A" (Algorithm.withDeclarationId (some (.shared 0)) (.alias none [] [] ((.listLiteral [.num 1, .num 2])))), privateProp "B" (Algorithm.withDeclarationId (some (.shared 0)) (.alias none [] [] ((.capture [.num 1, .num 2])))), privateProp "R" (alg [] [] [publicProp "m" (alg [] [] [publicProp "q" (alg [] [] [] [.num 7])] [.num 5])] [.num 0]), privateProp "S" (alg [] [] [publicProp "m" (alg [] [] [publicProp "q" (alg [] [] [] [.num 7])] [.num 5])] [.num 0]), privateProp "X" (alg [] [] [] [.num 3]), privateProp "Y" (alg [] [] [] [.num 4])] [.num 0]))
#guard obs hp_36k == "err illegalInEval"
#guard cacheEntries hp_36k "A" == some 0
#guard cacheEntries hp_36k "B" == some 0
#guard cacheTotal hp_36k == some 0
#guard heldPlanEvents hp_36k == some []

-- HP-36l: unary operand: -X and -Y (refused)
def hp_36l : Expr :=
  (.algorithmExpr (alg [] [] [privateProp "E" (alg ["x"] [] [] []), privateProp "A" (Algorithm.withDeclarationId (some (.shared 0)) (.alias none [] [] ((.unary .minus (.resolve "X"))))), privateProp "B" (Algorithm.withDeclarationId (some (.shared 0)) (.alias none [] [] ((.unary .minus (.resolve "Y"))))), privateProp "R" (alg [] [] [publicProp "m" (alg [] [] [publicProp "q" (alg [] [] [] [.num 7])] [.num 5])] [.num 0]), privateProp "S" (alg [] [] [publicProp "m" (alg [] [] [publicProp "q" (alg [] [] [] [.num 7])] [.num 5])] [.num 0]), privateProp "X" (alg [] [] [] [.num 3]), privateProp "Y" (alg [] [] [] [.num 4])] [.num 0]))
#guard obs hp_36l == "err illegalInEval"
#guard cacheEntries hp_36l "A" == some 0
#guard cacheEntries hp_36l "B" == some 0
#guard cacheTotal hp_36l == some 0
#guard heldPlanEvents hp_36l == some []

-- HP-36m: binary operator: X + Y and X - Y (refused)
def hp_36m : Expr :=
  (.algorithmExpr (alg [] [] [privateProp "E" (alg ["x"] [] [] []), privateProp "A" (Algorithm.withDeclarationId (some (.shared 0)) (.alias none [] [] ((.binary .add (.resolve "X") (.resolve "Y"))))), privateProp "B" (Algorithm.withDeclarationId (some (.shared 0)) (.alias none [] [] ((.binary .sub (.resolve "X") (.resolve "Y"))))), privateProp "R" (alg [] [] [publicProp "m" (alg [] [] [publicProp "q" (alg [] [] [] [.num 7])] [.num 5])] [.num 0]), privateProp "S" (alg [] [] [publicProp "m" (alg [] [] [publicProp "q" (alg [] [] [] [.num 7])] [.num 5])] [.num 0]), privateProp "X" (alg [] [] [] [.num 3]), privateProp "Y" (alg [] [] [] [.num 4])] [.num 0]))
#guard obs hp_36m == "err illegalInEval"
#guard cacheEntries hp_36m "A" == some 0
#guard cacheEntries hp_36m "B" == some 0
#guard cacheTotal hp_36m == some 0
#guard heldPlanEvents hp_36m == some []

-- HP-36n: comparison operator: X < Y and X <= Y (refused)
def hp_36n : Expr :=
  (.algorithmExpr (alg [] [] [privateProp "E" (alg ["x"] [] [] []), privateProp "A" (Algorithm.withDeclarationId (some (.shared 0)) (.alias none [] [] ((.comparison (.resolve "X") [{ op := .lt, operand := (.resolve "Y") }])))), privateProp "B" (Algorithm.withDeclarationId (some (.shared 0)) (.alias none [] [] ((.comparison (.resolve "X") [{ op := .le, operand := (.resolve "Y") }])))), privateProp "R" (alg [] [] [publicProp "m" (alg [] [] [publicProp "q" (alg [] [] [] [.num 7])] [.num 5])] [.num 0]), privateProp "S" (alg [] [] [publicProp "m" (alg [] [] [publicProp "q" (alg [] [] [] [.num 7])] [.num 5])] [.num 0]), privateProp "X" (alg [] [] [] [.num 3]), privateProp "Y" (alg [] [] [] [.num 4])] [.num 0]))
#guard obs hp_36n == "err illegalInEval"
#guard cacheEntries hp_36n "A" == some 0
#guard cacheEntries hp_36n "B" == some 0
#guard cacheTotal hp_36n == some 0
#guard heldPlanEvents hp_36n == some []

-- HP-36o: name kinds: the name X and the parameter reference X (refused)
def hp_36o : Expr :=
  (.algorithmExpr (alg [] [] [privateProp "E" (alg ["x"] [] [] []), privateProp "A" (Algorithm.withDeclarationId (some (.shared 0)) (.alias none [] [] (.resolve "X"))), privateProp "B" (Algorithm.withDeclarationId (some (.shared 0)) (.alias none [] [] (.param "X"))), privateProp "R" (alg [] [] [publicProp "m" (alg [] [] [publicProp "q" (alg [] [] [] [.num 7])] [.num 5])] [.num 0]), privateProp "S" (alg [] [] [publicProp "m" (alg [] [] [publicProp "q" (alg [] [] [] [.num 7])] [.num 5])] [.num 0]), privateProp "X" (alg [] [] [] [.num 3]), privateProp "Y" (alg [] [] [] [.num 4])] [.num 0]))
#guard obs hp_36o == "err illegalInEval"
#guard cacheEntries hp_36o "A" == some 0
#guard cacheEntries hp_36o "B" == some 0
#guard cacheTotal hp_36o == some 0
#guard heldPlanEvents hp_36o == some []

-- HP-36p: literal kinds: 1 and true (refused)
def hp_36p : Expr :=
  (.algorithmExpr (alg [] [] [privateProp "E" (alg ["x"] [] [] []), privateProp "A" (Algorithm.withDeclarationId (some (.shared 0)) (.alias none [] [] (.num 1))), privateProp "B" (Algorithm.withDeclarationId (some (.shared 0)) (.alias none [] [] (.boolLiteral true))), privateProp "R" (alg [] [] [publicProp "m" (alg [] [] [publicProp "q" (alg [] [] [] [.num 7])] [.num 5])] [.num 0]), privateProp "S" (alg [] [] [publicProp "m" (alg [] [] [publicProp "q" (alg [] [] [] [.num 7])] [.num 5])] [.num 0]), privateProp "X" (alg [] [] [] [.num 3]), privateProp "Y" (alg [] [] [] [.num 4])] [.num 0]))
#guard obs hp_36p == "err illegalInEval"
#guard cacheEntries hp_36p "A" == some 0
#guard cacheEntries hp_36p "B" == some 0
#guard cacheTotal hp_36p == some 0
#guard heldPlanEvents hp_36p == some []

-- HP-36q: string values: "a" and "b" (refused)
def hp_36q : Expr :=
  (.algorithmExpr (alg [] [] [privateProp "E" (alg ["x"] [] [] []), privateProp "A" (Algorithm.withDeclarationId (some (.shared 0)) (.alias none [] [] (.stringLiteral "a"))), privateProp "B" (Algorithm.withDeclarationId (some (.shared 0)) (.alias none [] [] (.stringLiteral "b"))), privateProp "R" (alg [] [] [publicProp "m" (alg [] [] [publicProp "q" (alg [] [] [] [.num 7])] [.num 5])] [.num 0]), privateProp "S" (alg [] [] [publicProp "m" (alg [] [] [publicProp "q" (alg [] [] [] [.num 7])] [.num 5])] [.num 0]), privateProp "X" (alg [] [] [] [.num 3]), privateProp "Y" (alg [] [] [] [.num 4])] [.num 0]))
#guard obs hp_36q == "err illegalInEval"
#guard cacheEntries hp_36q "A" == some 0
#guard cacheEntries hp_36q "B" == some 0
#guard cacheTotal hp_36q == some 0
#guard heldPlanEvents hp_36q == some []

-- HP-36r: empty sequence depth: () and (()) (refused)
def hp_36r : Expr :=
  (.algorithmExpr (alg [] [] [privateProp "E" (alg ["x"] [] [] []), privateProp "A" (Algorithm.withDeclarationId (some (.shared 0)) (.alias none [] [] ((.emptySequence 0)))), privateProp "B" (Algorithm.withDeclarationId (some (.shared 0)) (.alias none [] [] ((.emptySequence 1)))), privateProp "R" (alg [] [] [publicProp "m" (alg [] [] [publicProp "q" (alg [] [] [] [.num 7])] [.num 5])] [.num 0]), privateProp "S" (alg [] [] [publicProp "m" (alg [] [] [publicProp "q" (alg [] [] [] [.num 7])] [.num 5])] [.num 0]), privateProp "X" (alg [] [] [] [.num 3]), privateProp "Y" (alg [] [] [] [.num 4])] [.num 0]))
#guard obs hp_36r == "err illegalInEval"
#guard cacheEntries hp_36r "A" == some 0
#guard cacheEntries hp_36r "B" == some 0
#guard cacheTotal hp_36r == some 0
#guard heldPlanEvents hp_36r == some []

-- HP-36s: spread: X* and X (refused)
def hp_36s : Expr :=
  (.algorithmExpr (alg [] [] [privateProp "E" (alg ["x"] [] [] []), privateProp "A" (Algorithm.withDeclarationId (some (.shared 0)) (.alias none [] [] ((.sequenceSpread (.resolve "X"))))), privateProp "B" (Algorithm.withDeclarationId (some (.shared 0)) (.alias none [] [] (.resolve "X"))), privateProp "R" (alg [] [] [publicProp "m" (alg [] [] [publicProp "q" (alg [] [] [] [.num 7])] [.num 5])] [.num 0]), privateProp "S" (alg [] [] [publicProp "m" (alg [] [] [publicProp "q" (alg [] [] [] [.num 7])] [.num 5])] [.num 0]), privateProp "X" (alg [] [] [] [.num 3]), privateProp "Y" (alg [] [] [] [.num 4])] [.num 0]))
#guard obs hp_36s == "err illegalInEval"
#guard cacheEntries hp_36s "A" == some 0
#guard cacheEntries hp_36s "B" == some 0
#guard cacheTotal hp_36s == some 0
#guard heldPlanEvents hp_36s == some []

-- HP-36t: control: a compound target of every other constructor rebuilt with other spans is one written target (E is reported)
def hp_36t : Expr :=
  (.algorithmExpr (alg [] [] [privateProp "E" (alg ["x"] [] [] []), privateProp "A" (Algorithm.withDeclarationId (some (.shared 0)) (.alias none [] [] ((.listLiteral [(.call (.resolve "F") [.num 1]), (.index (.resolve "X") [.num 0]), (.unary .minus (.resolve "Y")), (.capture [.num 1, .stringLiteral "two"]), (.comparison (.resolve "X") [{ op := .le, operand := (.resolve "Y") }]), (.emptySequence 1), .boolLiteral true, (.binary .add (.param "x") (.num 1)), (.sequenceConstruct (.resolve "X") (.resolve "Y")), (.algorithmExpr (Algorithm.builtin .tickBuiltin)), (.sequenceSpread (.resolve "X"))])))), privateProp "B" (Algorithm.withDeclarationId (some (.shared 0)) (.alias none [] [] ((.listLiteral [(.call (.resolve "F") [.num 1]), (.index (.resolve "X") [.num 0]), (.unary .minus (.resolve "Y")), (.capture [.num 1, .stringLiteral "two"]), (.comparison (.resolve "X") [{ op := .le, operand := (.resolve "Y") }]), (.emptySequence 1), .boolLiteral true, (.binary .add (.param "x") (.num 1)), (.sequenceConstruct (.resolve "X") (.resolve "Y")), (.algorithmExpr (Algorithm.builtin .tickBuiltin)), (.sequenceSpread (.resolve "X"))])))), privateProp "R" (alg [] [] [publicProp "m" (alg [] [] [publicProp "q" (alg [] [] [] [.num 7])] [.num 5])] [.num 0]), privateProp "S" (alg [] [] [publicProp "m" (alg [] [] [publicProp "q" (alg [] [] [] [.num 7])] [.num 5])] [.num 0]), privateProp "X" (alg [] [] [] [.num 3]), privateProp "Y" (alg [] [] [] [.num 4])] [.num 0]))
#guard obs hp_36t == "err explicitParamsRequireOutput"
#guard errorObs hp_36t == .matched (some { kind := "explicitParamsRequireOutput", names := [], counts := [] })
#guard ((runCountedM hp_36t).runState EvalState.empty).2.tickCounter == 0
#guard cacheEntries hp_36t "A" == some 0
#guard cacheEntries hp_36t "B" == some 0
#guard cacheTotal hp_36t == some 0
#guard heldPlanEvents hp_36t == some []

-- HP-36u: control: a number in a static target, A = R.m with the literal fallback 1, its copy's fallback a rebuilt 1 (5 + 5)
def hp_36u : Expr :=
  (.algorithmExpr (alg [] [] [privateProp "A" (Algorithm.withDeclarationId (some (.shared 0)) (.alias none [] [] ((.dotMember (.resolve "R") "m" (.num 1) none)))), privateProp "B" (Algorithm.withDeclarationId (some (.shared 0)) (.alias none [] [] ((.dotMember (.resolve "R") "m" (.num 1) none)))), privateProp "R" (alg [] [] [publicProp "m" (alg [] [] [publicProp "q" (alg [] [] [] [.num 7])] [.num 5])] [.num 0]), privateProp "S" (alg [] [] [publicProp "m" (alg [] [] [publicProp "q" (alg [] [] [] [.num 7])] [.num 5])] [.num 0]), privateProp "X" (alg [] [] [] [.num 3]), privateProp "Y" (alg [] [] [] [.num 4])] [(.binary .add (.resolve "A") (.resolve "B"))]))
#guard obs hp_36u == "ok raw=10 n=1"
#guard structural hp_36u == some "kl-struct-v1:1:n3:1e1"
#guard cacheEntries hp_36u "A" == some 0
#guard cacheEntries hp_36u "B" == some 0
#guard cacheEntries hp_36u "m" == some 1
#guard cacheTotal hp_36u == some 1
#guard heldPlanEvents hp_36u == some []

-- HP-36v: a number in a static target: the literal fallbacks 1 and 2 are two targets (refused)
def hp_36v : Expr :=
  (.algorithmExpr (alg [] [] [privateProp "E" (alg ["x"] [] [] []), privateProp "A" (Algorithm.withDeclarationId (some (.shared 0)) (.alias none [] [] ((.dotMember (.resolve "R") "m" (.num 1) none)))), privateProp "B" (Algorithm.withDeclarationId (some (.shared 0)) (.alias none [] [] ((.dotMember (.resolve "R") "m" (.num 2) none)))), privateProp "R" (alg [] [] [publicProp "m" (alg [] [] [publicProp "q" (alg [] [] [] [.num 7])] [.num 5])] [.num 0]), privateProp "S" (alg [] [] [publicProp "m" (alg [] [] [publicProp "q" (alg [] [] [] [.num 7])] [.num 5])] [.num 0]), privateProp "X" (alg [] [] [] [.num 3]), privateProp "Y" (alg [] [] [] [.num 4])] [.num 0]))
#guard obs hp_36v == "err illegalInEval"
#guard cacheEntries hp_36v "A" == some 0
#guard cacheEntries hp_36v "B" == some 0
#guard cacheTotal hp_36v == some 0
#guard heldPlanEvents hp_36v == some []

-- HP-37a: kind: A = G, its copy B switched into a structural carrier: B.X would read B's own X (refused)
def hp_37a : Expr :=
  (.algorithmExpr (alg [] [] [privateProp "G" (alg [] [] [publicProp "X" (alg [] [] [] [.num 1])] [.num 0]), privateProp "A" (Algorithm.withDeclarationId (some (.shared 0)) (.alias none [] [] (.resolve "G"))), privateProp "B" (Algorithm.withDeclarationId (some (.shared 0)) (.alias none [] [] (.resolve "G") none false))] [(.dotCall (.resolve "A") "X" none), (.dotCall (.resolve "B") "X" none)]))
#guard obs hp_37a == "err illegalInEval"
#guard cacheEntries hp_37a "A" == some 0
#guard cacheEntries hp_37a "B" == some 0
#guard cacheTotal hp_37a == some 0
#guard heldPlanEvents hp_37a == some []

-- HP-37b: kind: a carrier A = { G }, its copy B switched into a transparent reference (refused)
def hp_37b : Expr :=
  (.algorithmExpr (alg [] [] [privateProp "G" (alg [] [] [publicProp "X" (alg [] [] [] [.num 1])] [.num 0]), privateProp "A" (Algorithm.withDeclarationId (some (.shared 0)) (.alias none [] [] (.resolve "G") none false)), privateProp "B" (Algorithm.withDeclarationId (some (.shared 0)) (.alias none [] [] (.resolve "G")))] [(.dotCall (.resolve "A") "X" none), (.dotCall (.resolve "B") "X" none)]))
#guard obs hp_37b == "err illegalInEval"
#guard cacheEntries hp_37b "A" == some 0
#guard cacheEntries hp_37b "B" == some 0
#guard cacheTotal hp_37b == some 0
#guard heldPlanEvents hp_37b == some []

-- HP-37c: control: a fresh carrier B = { G } reads X among its own declarations, and it has none
def hp_37c : Expr :=
  (.algorithmExpr (alg [] [] [privateProp "G" (alg [] [] [publicProp "X" (alg [] [] [] [.num 1])] [.num 0]), privateProp "A" (.alias none [] [] (.resolve "G")), privateProp "B" (.alias none [] [] (.resolve "G") none false)] [(.dotCall (.resolve "A") "X" none), (.dotCall (.resolve "B") "X" none)]))
#guard obs hp_37c == "err unknownName"
#guard errorObs hp_37c == .matched (some { kind := "unknownName", names := ["X"], counts := [] })
#guard cacheEntries hp_37c "A" == some 0
#guard cacheEntries hp_37c "B" == some 0
#guard cacheEntries hp_37c "X" == some 1
#guard cacheTotal hp_37c == some 1
#guard heldPlanEvents hp_37c == some []

-- HP-37d: control: a fresh carrier B = { public X = 2; G } reads its own X (1, 2)
def hp_37d : Expr :=
  (.algorithmExpr (alg [] [] [privateProp "G" (alg [] [] [publicProp "X" (alg [] [] [] [.num 1])] [.num 0]), privateProp "A" (.alias none [] [] (.resolve "G")), privateProp "B" (.alias none [] [publicProp "X" (alg [] [] [] [.num 2])] (.resolve "G") none false)] [(.dotCall (.resolve "A") "X" none), (.dotCall (.resolve "B") "X" none)]))
#guard obs hp_37d == "ok raw=S[1, 2] n=2"
#guard structural hp_37d == some "kl-struct-v1:3:n3:1e0n3:2e0s2:0,1,;"
#guard cacheEntries hp_37d "A" == some 0
#guard cacheEntries hp_37d "B" == some 0
#guard cacheEntries hp_37d "X" == some 2
#guard cacheTotal hp_37d == some 2
#guard heldPlanEvents hp_37d == some []

-- HP-37e: control: an unchanged copy of A = G (1, 1)
def hp_37e : Expr :=
  (.algorithmExpr (alg [] [] [privateProp "G" (alg [] [] [publicProp "X" (alg [] [] [] [.num 1])] [.num 0]), privateProp "A" (Algorithm.withDeclarationId (some (.shared 0)) (.alias none [] [] (.resolve "G"))), privateProp "B" (Algorithm.withDeclarationId (some (.shared 0)) (.alias none [] [] (.resolve "G")))] [(.dotCall (.resolve "A") "X" none), (.dotCall (.resolve "B") "X" none)]))
#guard obs hp_37e == "ok raw=S[1, 1] n=2"
#guard structural hp_37e == some "kl-struct-v1:2:n3:1e0s2:0,0,;"
#guard cacheEntries hp_37e "A" == some 0
#guard cacheEntries hp_37e "B" == some 0
#guard cacheEntries hp_37e "X" == some 1
#guard cacheTotal hp_37e == some 1
#guard heldPlanEvents hp_37e == some []

-- HP-37f: opens: A = G opening L1, its copy B opening L2 instead (refused)
def hp_37f : Expr :=
  (.algorithmExpr (Algorithm.withDeclarationId (some (.sharedView 7 7)) (alg [] [] [privateProp "L1" (Algorithm.withDeclarationId (some (.sharedView 2 2)) (alg [] [] [publicProp "G" (Algorithm.withDeclarationId (some (.sharedView 1 1)) (alg [] [] [publicProp "X" (Algorithm.withDeclarationId (some (.sharedView 0 0)) (alg [] [] [] [.num 1]))] [.num 0]))] [.num 0])), privateProp "L2" (Algorithm.withDeclarationId (some (.sharedView 5 4)) (alg [] [] [publicProp "G" (Algorithm.withDeclarationId (some (.sharedView 4 3)) (alg [] [] [publicProp "X" (Algorithm.withDeclarationId (some (.sharedView 3 0)) (alg [] [] [] [.num 2]))] [.num 0]))] [.num 0])), privateProp "A" (Algorithm.withDeclarationId (some (.sharedView 6 5)) (.alias none [.resolve "L1"] [] (.resolve "G"))), privateProp "B" (Algorithm.withDeclarationId (some (.sharedView 6 6)) (.alias none [.resolve "L2"] [] (.resolve "G")))] [(.dotCall (.resolve "A") "X" none), (.dotCall (.resolve "B") "X" none)])))
#guard obs hp_37f == "err illegalInEval"
#guard cacheEntries hp_37f "A" == some 0
#guard cacheEntries hp_37f "B" == some 0
#guard cacheTotal hp_37f == some 0
#guard heldPlanEvents hp_37f == some []

-- HP-37g: control: a fresh B = G opening L2 names L2's G (1, 2)
def hp_37g : Expr :=
  (.algorithmExpr (alg [] [] [privateProp "L1" (alg [] [] [publicProp "G" (alg [] [] [publicProp "X" (alg [] [] [] [.num 1])] [.num 0])] [.num 0]), privateProp "L2" (alg [] [] [publicProp "G" (alg [] [] [publicProp "X" (alg [] [] [] [.num 2])] [.num 0])] [.num 0]), privateProp "A" (.alias none [.resolve "L1"] [] (.resolve "G")), privateProp "B" (.alias none [.resolve "L2"] [] (.resolve "G"))] [(.dotCall (.resolve "A") "X" none), (.dotCall (.resolve "B") "X" none)]))
#guard obs hp_37g == "ok raw=S[1, 2] n=2"
#guard structural hp_37g == some "kl-struct-v1:3:n3:1e0n3:2e0s2:0,1,;"
#guard cacheEntries hp_37g "A" == some 0
#guard cacheEntries hp_37g "B" == some 0
#guard cacheEntries hp_37g "X" == some 2
#guard cacheTotal hp_37g == some 2
#guard heldPlanEvents hp_37g == some []

-- HP-37h: control: the copy's open list rebuilt alike (1, 1)
def hp_37h : Expr :=
  (.algorithmExpr (alg [] [] [privateProp "L1" (alg [] [] [publicProp "G" (alg [] [] [publicProp "X" (alg [] [] [] [.num 1])] [.num 0])] [.num 0]), privateProp "L2" (alg [] [] [publicProp "G" (alg [] [] [publicProp "X" (alg [] [] [] [.num 2])] [.num 0])] [.num 0]), privateProp "A" (Algorithm.withDeclarationId (some (.shared 0)) (.alias none [.resolve "L1"] [] (.resolve "G"))), privateProp "B" (Algorithm.withDeclarationId (some (.shared 0)) (.alias none [.resolve "L1"] [] (.resolve "G")))] [(.dotCall (.resolve "A") "X" none), (.dotCall (.resolve "B") "X" none)]))
#guard obs hp_37h == "ok raw=S[1, 1] n=2"
#guard structural hp_37h == some "kl-struct-v1:2:n3:1e0s2:0,0,;"
#guard cacheEntries hp_37h "A" == some 0
#guard cacheEntries hp_37h "B" == some 0
#guard cacheEntries hp_37h "X" == some 1
#guard cacheTotal hp_37h == some 1
#guard heldPlanEvents hp_37h == some []

-- HP-37i: declarations: a carrier exposing X = 1, its copy exposing a new X = 2 (refused)
def hp_37i : Expr :=
  (.algorithmExpr (Algorithm.withDeclarationId (some (.sharedView 5 4)) (alg [] [] [privateProp "G" (Algorithm.withDeclarationId (some (.sharedView 1 1)) (alg [] [] [publicProp "X" (Algorithm.withDeclarationId (some (.sharedView 0 0)) (alg [] [] [] [.num 1]))] [.num 0])), privateProp "A" (Algorithm.withDeclarationId (some (.sharedView 3 2)) (.alias none [] [publicProp "X" (Algorithm.withDeclarationId (some (.sharedView 2 0)) (alg [] [] [] [.num 1]))] (.resolve "G") none false)), privateProp "B" (Algorithm.withDeclarationId (some (.sharedView 3 3)) (.alias none [] [publicProp "X" (Algorithm.withDeclarationId (some (.sharedView 4 0)) (alg [] [] [] [.num 2]))] (.resolve "G") none false))] [(.dotCall (.resolve "A") "X" none), (.dotCall (.resolve "B") "X" none)])))
#guard obs hp_37i == "err illegalInEval"
#guard cacheEntries hp_37i "A" == some 0
#guard cacheEntries hp_37i "B" == some 0
#guard cacheTotal hp_37i == some 0
#guard heldPlanEvents hp_37i == some []

-- HP-37j: declarations: the copy keeps the member's algorithm but makes it private (refused)
def hp_37j : Expr :=
  (.algorithmExpr (Algorithm.withDeclarationId (some (.sharedView 4 4)) (alg [] [] [privateProp "G" (Algorithm.withDeclarationId (some (.sharedView 1 1)) (alg [] [] [publicProp "X" (Algorithm.withDeclarationId (some (.sharedView 0 0)) (alg [] [] [] [.num 1]))] [.num 0])), privateProp "A" (Algorithm.withDeclarationId (some (.sharedView 3 2)) (.alias none [] [publicProp "X" (Algorithm.withDeclarationId (some (.sharedView 2 0)) (alg [] [] [] [.num 1]))] (.resolve "G") none false)), privateProp "B" (Algorithm.withDeclarationId (some (.sharedView 3 3)) (.alias none [] [privateProp "X" (Algorithm.withDeclarationId (some (.sharedView 2 0)) (alg [] [] [] [.num 1]))] (.resolve "G") none false))] [(.dotCall (.resolve "A") "X" none), (.dotCall (.resolve "B") "X" none)])))
#guard obs hp_37j == "err illegalInEval"
#guard cacheEntries hp_37j "A" == some 0
#guard cacheEntries hp_37j "B" == some 0
#guard cacheTotal hp_37j == some 0
#guard heldPlanEvents hp_37j == some []

-- HP-37k: control: a fresh carrier exposing X = 2 (1, 2)
def hp_37k : Expr :=
  (.algorithmExpr (alg [] [] [privateProp "G" (alg [] [] [publicProp "X" (alg [] [] [] [.num 1])] [.num 0]), privateProp "A" (.alias none [] [publicProp "X" (alg [] [] [] [.num 1])] (.resolve "G") none false), privateProp "B" (.alias none [] [publicProp "X" (alg [] [] [] [.num 2])] (.resolve "G") none false)] [(.dotCall (.resolve "A") "X" none), (.dotCall (.resolve "B") "X" none)]))
#guard obs hp_37k == "ok raw=S[1, 2] n=2"
#guard structural hp_37k == some "kl-struct-v1:3:n3:1e0n3:2e0s2:0,1,;"
#guard cacheEntries hp_37k "A" == some 0
#guard cacheEntries hp_37k "B" == some 0
#guard cacheEntries hp_37k "X" == some 2
#guard cacheTotal hp_37k == some 2
#guard heldPlanEvents hp_37k == some []

-- HP-37l: control: the copy's member is a record copy over a `with` copy of its algorithm, one declaration (1, 1)
def hp_37l : Expr :=
  (.algorithmExpr (alg [] [] [privateProp "G" (alg [] [] [publicProp "X" (alg [] [] [] [.num 1])] [.num 0]), privateProp "A" (Algorithm.withDeclarationId (some (.shared 1)) (.alias none [] [{ (publicProp "X" (Algorithm.withDeclarationId (some (.shared 0)) (alg [] [] [] [.num 1]))) with identity := some (.shared 0) }] (.resolve "G") none false)), privateProp "B" (Algorithm.withDeclarationId (some (.shared 1)) (.alias none [] [{ (publicProp "X" (Algorithm.withDeclarationId (some (.shared 0)) (alg [] [] [] [.num 1]))) with identity := some (.shared 0) }] (.resolve "G") none false))] [(.dotCall (.resolve "A") "X" none), (.dotCall (.resolve "B") "X" none)]))
#guard obs hp_37l == "ok raw=S[1, 1] n=2"
#guard structural hp_37l == some "kl-struct-v1:2:n3:1e0s2:0,0,;"
#guard cacheEntries hp_37l "A" == some 0
#guard cacheEntries hp_37l "B" == some 0
#guard cacheEntries hp_37l "X" == some 1
#guard cacheTotal hp_37l == some 1
#guard heldPlanEvents hp_37l == some []

-- HP-37m: control: the copy differs only in the positions of its target, open and member (1, 1)
def hp_37m : Expr :=
  (.algorithmExpr (alg [] [] [privateProp "G" (alg [] [] [publicProp "X" (alg [] [] [] [.num 1])] [.num 0]), privateProp "L1" (alg [] [] [publicProp "G" (alg [] [] [publicProp "X" (alg [] [] [] [.num 1])] [.num 0])] [.num 0]), privateProp "A" (Algorithm.withDeclarationId (some (.shared 1)) (.alias none [.resolve "L1"] [{ (publicProp "X" (Algorithm.withDeclarationId (some (.shared 0)) (alg [] [] [] [.num 1]))) with identity := some (.shared 0) }] (.resolve "G") none false)), privateProp "B" (Algorithm.withDeclarationId (some (.shared 1)) (.alias none [.resolve "L1"] [{ (publicProp "X" (Algorithm.withDeclarationId (some (.shared 0)) (alg [] [] [] [.num 1]))) with identity := some (.shared 0) }] (.resolve "G") none false))] [(.dotCall (.resolve "A") "X" none), (.dotCall (.resolve "B") "X" none)]))
#guard obs hp_37m == "ok raw=S[1, 1] n=2"
#guard structural hp_37m == some "kl-struct-v1:2:n3:1e0s2:0,0,;"
#guard cacheEntries hp_37m "A" == some 0
#guard cacheEntries hp_37m "B" == some 0
#guard cacheEntries hp_37m "X" == some 1
#guard cacheTotal hp_37m == some 1
#guard heldPlanEvents hp_37m == some []

-- HP-37n: kind: the carrier copy in a nested level is refused wherever it is declared
def hp_37n : Expr :=
  (.algorithmExpr (Algorithm.withDeclarationId (some (.sharedView 7 5)) (alg [] [] [privateProp "G" (Algorithm.withDeclarationId (some (.sharedView 1 1)) (alg [] [] [publicProp "X" (Algorithm.withDeclarationId (some (.sharedView 0 0)) (alg [] [] [] [.num 1]))] [.num 0])), privateProp "A" (Algorithm.withDeclarationId (some (.sharedView 2 0)) (.alias none [] [] (.resolve "G"))), privateProp "L" (Algorithm.withDeclarationId (some (.sharedView 6 4)) (alg [] [] [privateProp "G" (Algorithm.withDeclarationId (some (.sharedView 4 2)) (alg [] [] [publicProp "X" (Algorithm.withDeclarationId (some (.sharedView 3 0)) (alg [] [] [] [.num 1]))] [.num 0])), privateProp "B" (Algorithm.withDeclarationId (some (.sharedView 2 3)) (.alias none [] [publicProp "X" (Algorithm.withDeclarationId (some (.sharedView 5 0)) (alg [] [] [] [.num 2]))] (.resolve "G") none false))] [(.dotCall (.resolve "B") "X" none)]))] [(.dotCall (.resolve "A") "X" none), .resolve "L"])))
#guard obs hp_37n == "err illegalInEval"
#guard cacheEntries hp_37n "A" == some 0
#guard cacheEntries hp_37n "L" == some 0
#guard cacheTotal hp_37n == some 0
#guard heldPlanEvents hp_37n == some []

-- HP-37o: an earlier E(x) with no output: the field conflict is reported before the walk (refused)
def hp_37o : Expr :=
  (.algorithmExpr (alg [] [] [privateProp "E" (alg ["x"] [] [] []), privateProp "G" (alg [] [] [publicProp "X" (alg [] [] [] [.num 1])] [.num 0]), privateProp "A" (Algorithm.withDeclarationId (some (.shared 0)) (.alias none [] [] (.resolve "G"))), privateProp "B" (Algorithm.withDeclarationId (some (.shared 0)) (.alias none [] [] (.resolve "G") none false))] [(.dotCall (.resolve "A") "X" none), (.dotCall (.resolve "B") "X" none)]))
#guard obs hp_37o == "err illegalInEval"
#guard cacheEntries hp_37o "A" == some 0
#guard cacheEntries hp_37o "B" == some 0
#guard cacheTotal hp_37o == some 0
#guard heldPlanEvents hp_37o == some []

-- HP-37p: a copy that changes its target to H and its kind reports the target first (refused)
def hp_37p : Expr :=
  (.algorithmExpr (alg [] [] [privateProp "G" (alg [] [] [publicProp "X" (alg [] [] [] [.num 1])] [.num 0]), privateProp "H" (alg [] [] [publicProp "X" (alg [] [] [] [.num 2])] [.num 0]), privateProp "A" (Algorithm.withDeclarationId (some (.shared 0)) (.alias none [] [] (.resolve "G"))), privateProp "B" (Algorithm.withDeclarationId (some (.shared 0)) (.alias none [] [] (.resolve "H") none false))] [(.dotCall (.resolve "A") "X" none), (.dotCall (.resolve "B") "X" none)]))
#guard obs hp_37p == "err illegalInEval"
#guard cacheEntries hp_37p "A" == some 0
#guard cacheEntries hp_37p "B" == some 0
#guard cacheTotal hp_37p == some 0
#guard heldPlanEvents hp_37p == some []

-- HP-37q: a tick before the kind copy's reads: refused before anything runs or is published
def hp_37q : Expr :=
  (.algorithmExpr (alg [] [] [privateProp "G" (alg [] [] [publicProp "X" (alg [] [] [] [.num 1])] [.num 0]), privateProp "A" (Algorithm.withDeclarationId (some (.shared 0)) (.alias none [] [] (.resolve "G"))), privateProp "B" (Algorithm.withDeclarationId (some (.shared 0)) (.alias none [] [] (.resolve "G") none false))] [(.call (.algorithmExpr (Algorithm.builtin .tickBuiltin)) []), (.dotCall (.resolve "A") "X" none), (.dotCall (.resolve "B") "X" none)]))
#guard obs hp_37q == "err illegalInEval"
#guard ((runCountedM hp_37q).runState EvalState.empty).2.tickCounter == 0
#guard cacheEntries hp_37q "A" == some 0
#guard cacheEntries hp_37q "B" == some 0
#guard cacheTotal hp_37q == some 0
#guard heldPlanEvents hp_37q == some []

-- HP-38a: A = { U }.N and its copy B = { U' }.N, U' a copy of U declaring another N: refused before evaluation
def hp_38a : Expr :=
  (.algorithmExpr (Algorithm.withDeclarationId (some (.sharedView 6 5)) (alg [] [.resolve "A", .resolve "B"] [privateProp "A" (Algorithm.withDeclarationId (some (.sharedView 3 0)) (.alias none [] [] ((.dotCall (.algorithmExpr (Algorithm.withDeclarationId (some (.sharedView 2 2)) (alg [] [] [publicProp "N" (Algorithm.withDeclarationId (some (.sharedView 1 1)) (alg [] [] [publicProp "X" (Algorithm.withDeclarationId (some (.sharedView 0 0)) (alg [] [] [] [.num 1]))] []))] []))) "N" none)))), privateProp "B" (Algorithm.withDeclarationId (some (.sharedView 3 0)) (.alias none [] [] ((.dotCall (.algorithmExpr (Algorithm.withDeclarationId (some (.sharedView 2 4)) (alg [] [] [publicProp "N" (Algorithm.withDeclarationId (some (.sharedView 5 3)) (alg [] [] [publicProp "X" (Algorithm.withDeclarationId (some (.sharedView 4 0)) (alg [] [] [] [.num 2]))] []))] []))) "N" none))))] [.resolve "X"])))
#guard obs hp_38a == "err illegalInEval"
#guard cacheEntries hp_38a "A" == some 0
#guard cacheEntries hp_38a "B" == some 0
#guard cacheTotal hp_38a == some 0
#guard heldPlanEvents hp_38a == some []

-- HP-38b: A = H.N with its own H = U and its copy B with its own H = U', a copy of U declaring another N: refused before evaluation
def hp_38b : Expr :=
  (.algorithmExpr (Algorithm.withDeclarationId (some (.sharedView 6 6)) (alg [] [.resolve "A", .resolve "B"] [privateProp "A" (Algorithm.withDeclarationId (some (.sharedView 3 3)) (.alias none [] [{ (privateProp "H" (Algorithm.withDeclarationId (some (.sharedView 2 2)) (alg [] [] [publicProp "N" (Algorithm.withDeclarationId (some (.sharedView 1 1)) (alg [] [] [publicProp "X" (Algorithm.withDeclarationId (some (.sharedView 0 0)) (alg [] [] [] [.num 1]))] []))] []))) with identity := some (.shared 0) }] ((.dotCall (.resolve "H") "N" none)))), privateProp "B" (Algorithm.withDeclarationId (some (.sharedView 3 3)) (.alias none [] [{ (privateProp "H" (Algorithm.withDeclarationId (some (.sharedView 2 5)) (alg [] [] [publicProp "N" (Algorithm.withDeclarationId (some (.sharedView 5 4)) (alg [] [] [publicProp "X" (Algorithm.withDeclarationId (some (.sharedView 4 0)) (alg [] [] [] [.num 2]))] []))] []))) with identity := some (.shared 0) }] ((.dotCall (.resolve "H") "N" none))))] [.resolve "X"])))
#guard obs hp_38b == "err illegalInEval"
#guard cacheEntries hp_38b "A" == some 0
#guard cacheEntries hp_38b "B" == some 0
#guard cacheTotal hp_38b == some 0
#guard heldPlanEvents hp_38b == some []

-- HP-38c: A = H.N with its own H = U and its copy B with a rebuilt list holding the same U: open A, B is one provider (1)
def hp_38c : Expr :=
  (.algorithmExpr (alg [] [.resolve "A", .resolve "B"] [privateProp "A" (Algorithm.withDeclarationId (some (.shared 3)) (.alias none [] [{ (privateProp "H" (Algorithm.withDeclarationId (some (.shared 2)) (alg [] [] [{ (publicProp "N" (Algorithm.withDeclarationId (some (.shared 1)) (alg [] [] [{ (publicProp "X" (Algorithm.withDeclarationId (some (.shared 0)) (alg [] [] [] [.num 1]))) with identity := some (.shared 2) }] []))) with identity := some (.shared 1) }] []))) with identity := some (.shared 0) }] ((.dotCall (.resolve "H") "N" none)))), privateProp "B" (Algorithm.withDeclarationId (some (.shared 3)) (.alias none [] [{ (privateProp "H" (Algorithm.withDeclarationId (some (.shared 2)) (alg [] [] [{ (publicProp "N" (Algorithm.withDeclarationId (some (.shared 1)) (alg [] [] [{ (publicProp "X" (Algorithm.withDeclarationId (some (.shared 0)) (alg [] [] [] [.num 1]))) with identity := some (.shared 2) }] []))) with identity := some (.shared 1) }] []))) with identity := some (.shared 0) }] ((.dotCall (.resolve "H") "N" none))))] [.resolve "X"]))
#guard obs hp_38c == "ok raw=1 n=1"
#guard structural hp_38c == some "kl-struct-v1:1:n3:1e0"
#guard cacheEntries hp_38c "A" == some 0
#guard cacheEntries hp_38c "B" == some 0
#guard cacheEntries hp_38c "X" == some 1
#guard cacheTotal hp_38c == some 1
#guard heldPlanEvents hp_38c == some []

-- HP-38d: A = H.N with its own H = U and its own open Lib, its copy B with the opens list rebuilt alike: open A, B is one provider (1)
def hp_38d : Expr :=
  (.algorithmExpr (alg [] [.resolve "A", .resolve "B"] [privateProp "A" (Algorithm.withDeclarationId (some (.shared 3)) (.alias none [.resolve "Lib"] [{ (privateProp "H" (Algorithm.withDeclarationId (some (.shared 2)) (alg [] [] [{ (publicProp "N" (Algorithm.withDeclarationId (some (.shared 1)) (alg [] [] [{ (publicProp "X" (Algorithm.withDeclarationId (some (.shared 0)) (alg [] [] [] [.num 1]))) with identity := some (.shared 2) }] []))) with identity := some (.shared 1) }] []))) with identity := some (.shared 0) }] ((.dotCall (.resolve "H") "N" none)))), privateProp "B" (Algorithm.withDeclarationId (some (.shared 3)) (.alias none [.resolve "Lib"] [{ (privateProp "H" (Algorithm.withDeclarationId (some (.shared 2)) (alg [] [] [{ (publicProp "N" (Algorithm.withDeclarationId (some (.shared 1)) (alg [] [] [{ (publicProp "X" (Algorithm.withDeclarationId (some (.shared 0)) (alg [] [] [] [.num 1]))) with identity := some (.shared 2) }] []))) with identity := some (.shared 1) }] []))) with identity := some (.shared 0) }] ((.dotCall (.resolve "H") "N" none)))), privateProp "Lib" (alg [] [] [publicProp "X" (alg [] [] [] [.num 9])] [])] [.resolve "X"]))
#guard obs hp_38d == "ok raw=1 n=1"
#guard structural hp_38d == some "kl-struct-v1:1:n3:1e0"
#guard cacheEntries hp_38d "A" == some 0
#guard cacheEntries hp_38d "B" == some 0
#guard cacheEntries hp_38d "X" == some 1
#guard cacheTotal hp_38d == some 1
#guard heldPlanEvents hp_38d == some []

-- HP-38e: HP-38a with each alias opened alone by its own reader: refused before evaluation
def hp_38e : Expr :=
  (.algorithmExpr (Algorithm.withDeclarationId (some (.sharedView 8 7)) (alg [] [] [privateProp "A" (Algorithm.withDeclarationId (some (.sharedView 3 0)) (.alias none [] [] ((.dotCall (.algorithmExpr (Algorithm.withDeclarationId (some (.sharedView 2 2)) (alg [] [] [publicProp "N" (Algorithm.withDeclarationId (some (.sharedView 1 1)) (alg [] [] [publicProp "X" (Algorithm.withDeclarationId (some (.sharedView 0 0)) (alg [] [] [] [.num 1]))] []))] []))) "N" none)))), privateProp "B" (Algorithm.withDeclarationId (some (.sharedView 3 0)) (.alias none [] [] ((.dotCall (.algorithmExpr (Algorithm.withDeclarationId (some (.sharedView 2 4)) (alg [] [] [publicProp "N" (Algorithm.withDeclarationId (some (.sharedView 5 3)) (alg [] [] [publicProp "X" (Algorithm.withDeclarationId (some (.sharedView 4 0)) (alg [] [] [] [.num 2]))] []))] []))) "N" none)))), privateProp "Ra" (Algorithm.withDeclarationId (some (.sharedView 6 5)) (alg [] [.resolve "A"] [] [.resolve "X"])), privateProp "Rb" (Algorithm.withDeclarationId (some (.sharedView 7 6)) (alg [] [.resolve "B"] [] [.resolve "X"]))] [.resolve "Ra", .resolve "Rb"])))
#guard obs hp_38e == "err illegalInEval"
#guard cacheEntries hp_38e "Ra" == some 0
#guard cacheEntries hp_38e "Rb" == some 0
#guard cacheTotal hp_38e == some 0
#guard heldPlanEvents hp_38e == some []

-- HP-38f: control: one object A = H.N held as both A and B is one provider (1)
def hp_38f : Expr :=
  (.algorithmExpr (alg [] [.resolve "A", .resolve "B"] [privateProp "A" (Algorithm.withDeclarationId (some (.shared 3)) (.alias none [.resolve "Lib"] [{ (privateProp "H" (Algorithm.withDeclarationId (some (.shared 2)) (alg [] [] [{ (publicProp "N" (Algorithm.withDeclarationId (some (.shared 1)) (alg [] [] [{ (publicProp "X" (Algorithm.withDeclarationId (some (.shared 0)) (alg [] [] [] [.num 1]))) with identity := some (.shared 2) }] []))) with identity := some (.shared 1) }] []))) with identity := some (.shared 0) }] ((.dotCall (.resolve "H") "N" none)))), privateProp "B" (Algorithm.withDeclarationId (some (.shared 3)) (.alias none [.resolve "Lib"] [{ (privateProp "H" (Algorithm.withDeclarationId (some (.shared 2)) (alg [] [] [{ (publicProp "N" (Algorithm.withDeclarationId (some (.shared 1)) (alg [] [] [{ (publicProp "X" (Algorithm.withDeclarationId (some (.shared 0)) (alg [] [] [] [.num 1]))) with identity := some (.shared 2) }] []))) with identity := some (.shared 1) }] []))) with identity := some (.shared 0) }] ((.dotCall (.resolve "H") "N" none)))), privateProp "Lib" (alg [] [] [publicProp "X" (alg [] [] [] [.num 9])] [])] [.resolve "X"]))
#guard obs hp_38f == "ok raw=1 n=1"
#guard structural hp_38f == some "kl-struct-v1:1:n3:1e0"
#guard cacheEntries hp_38f "A" == some 0
#guard cacheEntries hp_38f "B" == some 0
#guard cacheEntries hp_38f "X" == some 1
#guard cacheTotal hp_38f == some 1
#guard heldPlanEvents hp_38f == some []

-- HP-38g: control: A = Lib and its copy B with a rebuilt target Lib are one provider (7)
def hp_38g : Expr :=
  (.algorithmExpr (alg [] [.resolve "A", .resolve "B"] [privateProp "A" (Algorithm.withDeclarationId (some (.shared 0)) (.alias none [] [] (.resolve "Lib"))), privateProp "B" (Algorithm.withDeclarationId (some (.shared 0)) (.alias none [] [] (.resolve "Lib"))), privateProp "Lib" (alg [] [] [publicProp "X" (alg [] [] [] [.num 7])] [])] [.resolve "X"]))
#guard obs hp_38g == "ok raw=7 n=1"
#guard structural hp_38g == some "kl-struct-v1:1:n3:7e0"
#guard cacheEntries hp_38g "A" == some 0
#guard cacheEntries hp_38g "B" == some 0
#guard cacheEntries hp_38g "X" == some 1
#guard cacheTotal hp_38g == some 1
#guard heldPlanEvents hp_38g == some []

-- HP-38h: control: A = Lib opening Lib, no own declarations, and its copy B with the opens list rebuilt alike are one provider (7)
def hp_38h : Expr :=
  (.algorithmExpr (alg [] [.resolve "A", .resolve "B"] [privateProp "A" (Algorithm.withDeclarationId (some (.shared 0)) (.alias none [.resolve "Lib"] [] (.resolve "Lib"))), privateProp "B" (Algorithm.withDeclarationId (some (.shared 0)) (.alias none [.resolve "Lib"] [] (.resolve "Lib"))), privateProp "Lib" (alg [] [] [publicProp "X" (alg [] [] [] [.num 7])] [])] [.resolve "X"]))
#guard obs hp_38h == "ok raw=7 n=1"
#guard structural hp_38h == some "kl-struct-v1:1:n3:7e0"
#guard cacheEntries hp_38h "A" == some 0
#guard cacheEntries hp_38h "B" == some 0
#guard cacheEntries hp_38h "X" == some 1
#guard cacheTotal hp_38h == some 1
#guard heldPlanEvents hp_38h == some []

-- HP-38i: control: each alias of HP-38c opened alone reads X = 1, one declaration cached once (1, 1)
def hp_38i : Expr :=
  (.algorithmExpr (alg [] [] [privateProp "A" (Algorithm.withDeclarationId (some (.shared 3)) (.alias none [] [{ (privateProp "H" (Algorithm.withDeclarationId (some (.shared 2)) (alg [] [] [{ (publicProp "N" (Algorithm.withDeclarationId (some (.shared 1)) (alg [] [] [{ (publicProp "X" (Algorithm.withDeclarationId (some (.shared 0)) (alg [] [] [] [.num 1]))) with identity := some (.shared 2) }] []))) with identity := some (.shared 1) }] []))) with identity := some (.shared 0) }] ((.dotCall (.resolve "H") "N" none)))), privateProp "B" (Algorithm.withDeclarationId (some (.shared 3)) (.alias none [] [{ (privateProp "H" (Algorithm.withDeclarationId (some (.shared 2)) (alg [] [] [{ (publicProp "N" (Algorithm.withDeclarationId (some (.shared 1)) (alg [] [] [{ (publicProp "X" (Algorithm.withDeclarationId (some (.shared 0)) (alg [] [] [] [.num 1]))) with identity := some (.shared 2) }] []))) with identity := some (.shared 1) }] []))) with identity := some (.shared 0) }] ((.dotCall (.resolve "H") "N" none)))), privateProp "Ra" (alg [] [.resolve "A"] [] [.resolve "X"]), privateProp "Rb" (alg [] [.resolve "B"] [] [.resolve "X"])] [.resolve "Ra", .resolve "Rb"]))
#guard obs hp_38i == "ok raw=S[1, 1] n=2"
#guard structural hp_38i == some "kl-struct-v1:2:n3:1e0s2:0,0,;"
#guard cacheEntries hp_38i "Ra" == some 1
#guard cacheEntries hp_38i "Rb" == some 1
#guard cacheEntries hp_38i "X" == some 1
#guard cacheTotal hp_38i == some 3
#guard heldPlanEvents hp_38i == some []

-- HP-38j: control: each alias of HP-38d opened alone reads X = 1, one declaration cached once (1, 1)
def hp_38j : Expr :=
  (.algorithmExpr (alg [] [] [privateProp "A" (Algorithm.withDeclarationId (some (.shared 3)) (.alias none [.resolve "Lib"] [{ (privateProp "H" (Algorithm.withDeclarationId (some (.shared 2)) (alg [] [] [{ (publicProp "N" (Algorithm.withDeclarationId (some (.shared 1)) (alg [] [] [{ (publicProp "X" (Algorithm.withDeclarationId (some (.shared 0)) (alg [] [] [] [.num 1]))) with identity := some (.shared 2) }] []))) with identity := some (.shared 1) }] []))) with identity := some (.shared 0) }] ((.dotCall (.resolve "H") "N" none)))), privateProp "B" (Algorithm.withDeclarationId (some (.shared 3)) (.alias none [.resolve "Lib"] [{ (privateProp "H" (Algorithm.withDeclarationId (some (.shared 2)) (alg [] [] [{ (publicProp "N" (Algorithm.withDeclarationId (some (.shared 1)) (alg [] [] [{ (publicProp "X" (Algorithm.withDeclarationId (some (.shared 0)) (alg [] [] [] [.num 1]))) with identity := some (.shared 2) }] []))) with identity := some (.shared 1) }] []))) with identity := some (.shared 0) }] ((.dotCall (.resolve "H") "N" none)))), privateProp "Lib" (alg [] [] [publicProp "X" (alg [] [] [] [.num 9])] []), privateProp "Ra" (alg [] [.resolve "A"] [] [.resolve "X"]), privateProp "Rb" (alg [] [.resolve "B"] [] [.resolve "X"])] [.resolve "Ra", .resolve "Rb"]))
#guard obs hp_38j == "ok raw=S[1, 1] n=2"
#guard structural hp_38j == some "kl-struct-v1:2:n3:1e0s2:0,0,;"
#guard cacheEntries hp_38j "Ra" == some 1
#guard cacheEntries hp_38j "Rb" == some 1
#guard cacheEntries hp_38j "X" == some 1
#guard cacheTotal hp_38j == some 3
#guard heldPlanEvents hp_38j == some []

-- HP-38k: HP-38e with U' also writing the row 0 under U's declaration is refused for its own declarations, compared before its rows
def hp_38k : Expr :=
  (.algorithmExpr (Algorithm.withDeclarationId (some (.sharedView 8 7)) (alg [] [] [privateProp "A" (Algorithm.withDeclarationId (some (.sharedView 3 0)) (.alias none [] [] ((.dotCall (.algorithmExpr (Algorithm.withDeclarationId (some (.sharedView 2 2)) (alg [] [] [publicProp "N" (Algorithm.withDeclarationId (some (.sharedView 1 1)) (alg [] [] [publicProp "X" (Algorithm.withDeclarationId (some (.sharedView 0 0)) (alg [] [] [] [.num 1]))] []))] []))) "N" none)))), privateProp "B" (Algorithm.withDeclarationId (some (.sharedView 3 0)) (.alias none [] [] ((.dotCall (.algorithmExpr (Algorithm.withDeclarationId (some (.sharedView 2 4)) (alg [] [] [publicProp "N" (Algorithm.withDeclarationId (some (.sharedView 5 3)) (alg [] [] [publicProp "X" (Algorithm.withDeclarationId (some (.sharedView 4 0)) (alg [] [] [] [.num 2]))] []))] [.num 0]))) "N" none)))), privateProp "Ra" (Algorithm.withDeclarationId (some (.sharedView 6 5)) (alg [] [.resolve "A"] [] [.resolve "X"])), privateProp "Rb" (Algorithm.withDeclarationId (some (.sharedView 7 6)) (alg [] [.resolve "B"] [] [.resolve "X"]))] [.resolve "Ra", .resolve "Rb"])))
#guard obs hp_38k == "err illegalInEval"
#guard cacheEntries hp_38k "Ra" == some 0
#guard cacheEntries hp_38k "Rb" == some 0
#guard cacheTotal hp_38k == some 0
#guard heldPlanEvents hp_38k == some []

-- HP-38l: control: HP-38k's block and alias constructed anew are fresh declarations with distinct bodies (1, 2)
def hp_38l : Expr :=
  (.algorithmExpr (alg [] [] [privateProp "A" (.alias none [] [] ((.dotCall (.algorithmExpr (alg [] [] [publicProp "N" (alg [] [] [publicProp "X" (alg [] [] [] [.num 1])] [])] [])) "N" none))), privateProp "B" (.alias none [] [] ((.dotCall (.algorithmExpr (alg [] [] [publicProp "N" (alg [] [] [publicProp "X" (alg [] [] [] [.num 2])] [])] [.num 0])) "N" none))), privateProp "Ra" (alg [] [.resolve "A"] [] [.resolve "X"]), privateProp "Rb" (alg [] [.resolve "B"] [] [.resolve "X"])] [.resolve "Ra", .resolve "Rb"]))
#guard obs hp_38l == "ok raw=S[1, 2] n=2"
#guard structural hp_38l == some "kl-struct-v1:3:n3:1e0n3:2e0s2:0,1,;"
#guard cacheEntries hp_38l "Ra" == some 1
#guard cacheEntries hp_38l "Rb" == some 1
#guard cacheEntries hp_38l "X" == some 2
#guard cacheTotal hp_38l == some 4
#guard heldPlanEvents hp_38l == some []

-- HP-38m: HP-38c's copy with its list rebuilt around H = a holder constructed anew is refused for its own declarations
def hp_38m : Expr :=
  (.algorithmExpr (Algorithm.withDeclarationId (some (.sharedView 7 7)) (alg [] [.resolve "A", .resolve "B"] [privateProp "A" (Algorithm.withDeclarationId (some (.sharedView 3 3)) (.alias none [] [privateProp "H" (Algorithm.withDeclarationId (some (.sharedView 2 2)) (alg [] [] [publicProp "N" (Algorithm.withDeclarationId (some (.sharedView 1 1)) (alg [] [] [publicProp "X" (Algorithm.withDeclarationId (some (.sharedView 0 0)) (alg [] [] [] [.num 1]))] []))] []))] ((.dotCall (.resolve "H") "N" none)))), privateProp "B" (Algorithm.withDeclarationId (some (.sharedView 3 6)) (.alias none [] [privateProp "H" (Algorithm.withDeclarationId (some (.sharedView 6 5)) (alg [] [] [publicProp "N" (Algorithm.withDeclarationId (some (.sharedView 5 4)) (alg [] [] [publicProp "X" (Algorithm.withDeclarationId (some (.sharedView 4 0)) (alg [] [] [] [.num 1]))] []))] []))] ((.dotCall (.resolve "H") "N" none))))] [.resolve "X"])))
#guard obs hp_38m == "err illegalInEval"
#guard cacheEntries hp_38m "A" == some 0
#guard cacheEntries hp_38m "B" == some 0
#guard cacheTotal hp_38m == some 0
#guard heldPlanEvents hp_38m == some []

-- HP-39a: Option K worksheet B(1): P detaches F(1), and its B(0) reads y in F(1), refused with unknownName before P publishes
def hp_39a : Expr :=
  (.algorithmExpr (alg [] [] [privateProp "B" (.alias none [] [] ((.dotCall (.call (.resolve "F") [.num 1]) "Algorithm" none))), privateProp "Cap" (algWithParameters [{ name := "r", kind := .metaRef }] [] [] [.param "r"]), privateProp "F" (alg ["y"] [] [privateProp "P" (alg [] [] [] [(.binary .add (.call (.resolve "B") [.num 0]) (.num 0))]), { (privateLocalProp "G" (.localCapturedAncestorParams ["y"]) (alg ["k"] [] [] [(.call (.resolve "if") [(.comparison (.param "k") [{ op := .eq, operand := (.num 0) }]), .param "y", .resolve "P"])])) with requiredOwnerDepths := some [("y", some 0)] }] [(.call (.resolve "Cap") [(.call (.resolve "G") [.num 0])])])] [(.call (.resolve "B") [.num 1])]))
#guard obs hp_39a == "err unknownName"
#guard errorObs hp_39a == .matched (some { kind := "unknownName", names := ["y"], counts := [] })
#guard exposureAgrees hp_39a
#guard !exposureAgrees (eraseExposure hp_39a)
#guard cacheEntries hp_39a "P" == some 0
#guard cacheTotal hp_39a == some 0
#guard heldPlanEvents hp_39a == some []

-- HP-39b: Option K control: the row F.P reads P outside every call, so B(0) reads the captured y = 1 (1)
def hp_39b : Expr :=
  (.algorithmExpr (alg [] [] [privateProp "B" (.alias none [] [] ((.dotCall (.call (.resolve "F") [.num 1]) "Algorithm" none))), privateProp "Cap" (algWithParameters [{ name := "r", kind := .metaRef }] [] [] [.param "r"]), privateProp "F" (alg ["y"] [] [privateProp "P" (alg [] [] [] [(.binary .add (.call (.resolve "B") [.num 0]) (.num 0))]), { (privateLocalProp "G" (.localCapturedAncestorParams ["y"]) (alg ["k"] [] [] [(.call (.resolve "if") [(.comparison (.param "k") [{ op := .eq, operand := (.num 0) }]), .param "y", .resolve "P"])])) with requiredOwnerDepths := some [("y", some 0)] }] [(.call (.resolve "Cap") [(.call (.resolve "G") [.num 0])])])] [(.dotCall (.resolve "F") "P" none)]))
#guard obs hp_39b == "ok raw=1 n=1"
#guard structural hp_39b == some "kl-struct-v1:1:n3:1e0"
#guard exposureAgrees hp_39b
#guard !exposureAgrees (eraseExposure hp_39b)
#guard cacheEntries hp_39b "P" == some 1
#guard cacheTotal hp_39b == some 1
#guard heldPlanEvents hp_39b == some []

-- HP-39c: Option K control: C = F(2).Algorithm and the row C(1) demand P inside F(2), which detaches no activation of F(1) (1)
def hp_39c : Expr :=
  (.algorithmExpr (alg [] [] [privateProp "B" (.alias none [] [] ((.dotCall (.call (.resolve "F") [.num 1]) "Algorithm" none))), privateProp "C" (.alias none [] [] ((.dotCall (.call (.resolve "F") [.num 2]) "Algorithm" none))), privateProp "Cap" (algWithParameters [{ name := "r", kind := .metaRef }] [] [] [.param "r"]), privateProp "F" (alg ["y"] [] [privateProp "P" (alg [] [] [] [(.binary .add (.call (.resolve "B") [.num 0]) (.num 0))]), { (privateLocalProp "G" (.localCapturedAncestorParams ["y"]) (alg ["k"] [] [] [(.call (.resolve "if") [(.comparison (.param "k") [{ op := .eq, operand := (.num 0) }]), .param "y", .resolve "P"])])) with requiredOwnerDepths := some [("y", some 0)] }] [(.call (.resolve "Cap") [(.call (.resolve "G") [.num 0])])])] [(.call (.resolve "C") [.num 1])]))
#guard obs hp_39c == "ok raw=1 n=1"
#guard structural hp_39c == some "kl-struct-v1:1:n3:1e0"
#guard exposureAgrees hp_39c
#guard !exposureAgrees (eraseExposure hp_39c)
#guard cacheEntries hp_39c "P" == some 1
#guard cacheTotal hp_39c == some 1
#guard heldPlanEvents hp_39c == some []

-- HP-40a: duplicate member name, VALUE read: Mid = { D = 1 / D = 2 / 0 } / Mid.D refuses D (a first selection 1, a last 2)
def hp_40a : Expr :=
  (.algorithmExpr (alg [] [] [privateProp "Mid" (alg [] [] [privateProp "D" (alg [] [] [] [.num 1]), privateProp "D" (alg [] [] [] [.num 2])] [.num 0])] [(.dotCall (.resolve "Mid") "D" none)]))
#guard obs hp_40a == "err duplicateProperty"
#guard errorObs hp_40a == .matched (some { kind := "duplicateProperty", names := ["D"], counts := [] })
#guard cacheEntries hp_40a "D" == some 0
#guard cacheTotal hp_40a == some 0
#guard heldPlanEvents hp_40a == some []

-- HP-40b: duplicate member name in the other order: Mid = { D = 2 / D = 1 / 0 } / Mid.D refuses D
def hp_40b : Expr :=
  (.algorithmExpr (alg [] [] [privateProp "Mid" (alg [] [] [privateProp "D" (alg [] [] [] [.num 2]), privateProp "D" (alg [] [] [] [.num 1])] [.num 0])] [(.dotCall (.resolve "Mid") "D" none)]))
#guard obs hp_40b == "err duplicateProperty"
#guard errorObs hp_40b == .matched (some { kind := "duplicateProperty", names := ["D"], counts := [] })
#guard cacheEntries hp_40b "D" == some 0
#guard cacheTotal hp_40b == some 0
#guard heldPlanEvents hp_40b == some []

-- HP-40c: duplicate member name, member call: Mid = { D(x) = x + 10 / D(x) = x + 20 / 0 } / Mid.D(3) refuses D (13 or 23)
def hp_40c : Expr :=
  (.algorithmExpr (alg [] [] [privateProp "Mid" (alg [] [] [privateProp "D" (alg ["x"] [] [] [(.binary .add (.param "x") (.num 10))]), privateProp "D" (alg ["x"] [] [] [(.binary .add (.param "x") (.num 20))])] [.num 0])] [(.dotCall (.resolve "Mid") "D" (some [.num 3]))]))
#guard obs hp_40c == "err duplicateProperty"
#guard errorObs hp_40c == .matched (some { kind := "duplicateProperty", names := ["D"], counts := [] })
#guard cacheEntries hp_40c "D" == some 0
#guard cacheTotal hp_40c == some 0
#guard heldPlanEvents hp_40c == some []

-- HP-40d: duplicate member name, callee: (Mid.D)(3) over two D(x) refuses D (13 or 23)
def hp_40d : Expr :=
  (.algorithmExpr (alg [] [] [privateProp "Mid" (alg [] [] [privateProp "D" (alg ["x"] [] [] [(.binary .add (.param "x") (.num 10))]), privateProp "D" (alg ["x"] [] [] [(.binary .add (.param "x") (.num 20))])] [.num 0])] [(.call (.dotCall (.resolve "Mid") "D" none) [.num 3])]))
#guard obs hp_40d == "err duplicateProperty"
#guard errorObs hp_40d == .matched (some { kind := "duplicateProperty", names := ["D"], counts := [] })
#guard cacheEntries hp_40d "D" == some 0
#guard cacheTotal hp_40d == some 0
#guard heldPlanEvents hp_40d == some []

-- HP-40e: duplicate member name, a receiver navigated on: Mid = { D = { X = 1 } / D = { X = 2 } / 0 } / Mid.D.X refuses D
def hp_40e : Expr :=
  (.algorithmExpr (alg [] [] [privateProp "Mid" (alg [] [] [privateProp "D" (alg [] [] [privateProp "X" (alg [] [] [] [.num 1])] [.num 0]), privateProp "D" (alg [] [] [privateProp "X" (alg [] [] [] [.num 2])] [.num 0])] [.num 0])] [(.dotCall (.dotCall (.resolve "Mid") "D" none) "X" none)]))
#guard obs hp_40e == "err duplicateProperty"
#guard errorObs hp_40e == .matched (some { kind := "duplicateProperty", names := ["D"], counts := [] })
#guard cacheEntries hp_40e "D" == some 0
#guard cacheEntries hp_40e "X" == some 0
#guard cacheTotal hp_40e == some 0
#guard heldPlanEvents hp_40e == some []

-- HP-40f: duplicate member name under an alias receiver: A = Mid / A.D refuses D
def hp_40f : Expr :=
  (.algorithmExpr (alg [] [] [privateProp "Mid" (alg [] [] [privateProp "D" (alg [] [] [] [.num 1]), privateProp "D" (alg [] [] [] [.num 2])] [.num 0]), privateProp "A" (.alias none [] [] (.resolve "Mid"))] [(.dotCall (.resolve "A") "D" none)]))
#guard obs hp_40f == "err duplicateProperty"
#guard errorObs hp_40f == .matched (some { kind := "duplicateProperty", names := ["D"], counts := [] })
#guard cacheEntries hp_40f "A" == some 0
#guard cacheEntries hp_40f "D" == some 0
#guard cacheTotal hp_40f == some 0
#guard heldPlanEvents hp_40f == some []

-- HP-40g: duplicate member name, an alias's target: A = Mid.D / A refuses D
def hp_40g : Expr :=
  (.algorithmExpr (alg [] [] [privateProp "Mid" (alg [] [] [privateProp "D" (alg [] [] [] [.num 1]), privateProp "D" (alg [] [] [] [.num 2])] [.num 0]), privateProp "A" (.alias none [] [] ((.dotCall (.resolve "Mid") "D" none)))] [.resolve "A"]))
#guard obs hp_40g == "err duplicateProperty"
#guard errorObs hp_40g == .matched (some { kind := "duplicateProperty", names := ["D"], counts := [] })
#guard cacheEntries hp_40g "A" == some 0
#guard cacheEntries hp_40g "D" == some 0
#guard cacheTotal hp_40g == some 0
#guard heldPlanEvents hp_40g == some []

-- HP-40h: duplicate member name under a parameter receiver: G(m) = m.D / G(Mid) refuses D
def hp_40h : Expr :=
  (.algorithmExpr (alg [] [] [privateProp "Mid" (alg [] [] [privateProp "D" (alg [] [] [] [.num 1]), privateProp "D" (alg [] [] [] [.num 2])] [.num 0]), privateProp "G" (alg ["m"] [] [] [(.dotCall (.param "m") "D" none)])] [(.call (.resolve "G") [.resolve "Mid"])]))
#guard obs hp_40h == "err duplicateProperty"
#guard errorObs hp_40h == .matched (some { kind := "duplicateProperty", names := ["D"], counts := [] })
#guard cacheEntries hp_40h "D" == some 0
#guard cacheTotal hp_40h == some 0
#guard heldPlanEvents hp_40h == some []

-- HP-40i: duplicate member name spelled string: Mid = { string = 1 / string = 2 / 0 } / Mid.string refuses string
def hp_40i : Expr :=
  (.algorithmExpr (alg [] [] [privateProp "Mid" (alg [] [] [privateProp "string" (alg [] [] [] [.num 1]), privateProp "string" (alg [] [] [] [.num 2])] [.num 0])] [(.dotCall (.resolve "Mid") "string" none)]))
#guard obs hp_40i == "err duplicateProperty"
#guard errorObs hp_40i == .matched (some { kind := "duplicateProperty", names := ["string"], counts := [] })
#guard cacheEntries hp_40i "string" == some 0
#guard cacheTotal hp_40i == some 0
#guard heldPlanEvents hp_40i == some []

-- HP-40j: duplicate member name spelled Algorithm: Mid = { Algorithm = 1 / Algorithm = 2 / 0 } / Mid.Algorithm refuses Algorithm
def hp_40j : Expr :=
  (.algorithmExpr (alg [] [] [privateProp "Mid" (alg [] [] [privateProp "Algorithm" (alg [] [] [] [.num 1]), privateProp "Algorithm" (alg [] [] [] [.num 2])] [.num 0])] [(.dotCall (.resolve "Mid") "Algorithm" none)]))
#guard obs hp_40j == "err duplicateProperty"
#guard errorObs hp_40j == .matched (some { kind := "duplicateProperty", names := ["Algorithm"], counts := [] })
#guard cacheEntries hp_40j "Algorithm" == some 0
#guard cacheTotal hp_40j == some 0
#guard heldPlanEvents hp_40j == some []

-- HP-40k: duplicate member name, neither declaration runs: Mid = { D = 1 / 0 / D = Nope / 0 } / Mid.D refuses D (div0 or unknownName)
def hp_40k : Expr :=
  (.algorithmExpr (alg [] [] [privateProp "Mid" (alg [] [] [privateProp "D" (alg [] [] [] [(.binary .div (.num 1) (.num 0))]), privateProp "D" (alg [] [] [] [.resolve "Nope"])] [.num 0])] [(.dotCall (.resolve "Mid") "D" none)]))
#guard obs hp_40k == "err duplicateProperty"
#guard errorObs hp_40k == .matched (some { kind := "duplicateProperty", names := ["D"], counts := [] })
#guard cacheEntries hp_40k "D" == some 0
#guard cacheTotal hp_40k == some 0
#guard heldPlanEvents hp_40k == some []

-- HP-40l: duplicate member name beside an extension: D(r) = 999 beside Mid = { D = 1 / D = 2 / 0 } / Mid.D refuses D
def hp_40l : Expr :=
  (.algorithmExpr (alg [] [] [privateProp "Mid" (alg [] [] [privateProp "D" (alg [] [] [] [.num 1]), privateProp "D" (alg [] [] [] [.num 2])] [.num 0]), privateProp "D" (alg ["r"] [] [] [.num 999])] [(.dotCall (.resolve "Mid") "D" none)]))
#guard obs hp_40l == "err duplicateProperty"
#guard errorObs hp_40l == .matched (some { kind := "duplicateProperty", names := ["D"], counts := [] })
#guard cacheEntries hp_40l "D" == some 0
#guard cacheTotal hp_40l == some 0
#guard heldPlanEvents hp_40l == some []

-- HP-40m: duplicate member name control: one declaration, Mid = { D = 1 / 0 } / Mid.D selects it (1)
def hp_40m : Expr :=
  (.algorithmExpr (alg [] [] [privateProp "Mid" (alg [] [] [privateProp "D" (alg [] [] [] [.num 1])] [.num 0])] [(.dotCall (.resolve "Mid") "D" none)]))
#guard obs hp_40m == "ok raw=1 n=1"
#guard structural hp_40m == some "kl-struct-v1:1:n3:1e0"
#guard cacheEntries hp_40m "D" == some 1
#guard cacheTotal hp_40m == some 1
#guard heldPlanEvents hp_40m == some []

-- HP-40n: duplicate member name beside the member read: a unique E beside two Ds, Mid = { D = 1 / D = 2 / E = 5 / 0 } / Mid.E refuses D (formerly 5)
def hp_40n : Expr :=
  (.algorithmExpr (alg [] [] [privateProp "Mid" (alg [] [] [privateProp "D" (alg [] [] [] [.num 1]), privateProp "D" (alg [] [] [] [.num 2]), privateProp "E" (alg [] [] [] [.num 5])] [.num 0])] [(.dotCall (.resolve "Mid") "E" none)]))
#guard obs hp_40n == "err duplicateProperty"
#guard errorObs hp_40n == .matched (some { kind := "duplicateProperty", names := ["D"], counts := [] })
#guard cacheEntries hp_40n "D" == some 0
#guard cacheEntries hp_40n "E" == some 0
#guard cacheTotal hp_40n == some 0
#guard heldPlanEvents hp_40n == some []

-- HP-40o: duplicate member name beside the member read: a unique D beside two Es, Mid = { E = 1 / E = 2 / D = 5 / 0 } / Mid.D refuses E (formerly 5); Mid's body is never entered
def hp_40o : Expr :=
  (.algorithmExpr (alg [] [] [privateProp "Mid" (alg [] [] [privateProp "E" (alg [] [] [] [.num 1]), privateProp "E" (alg [] [] [] [.num 2]), privateProp "D" (alg [] [] [] [.num 5])] [.num 0])] [(.dotCall (.resolve "Mid") "D" none)]))
#guard obs hp_40o == "err duplicateProperty"
#guard errorObs hp_40o == .matched (some { kind := "duplicateProperty", names := ["E"], counts := [] })
#guard cacheEntries hp_40o "D" == some 0
#guard cacheEntries hp_40o "E" == some 0
#guard cacheTotal hp_40o == some 0
#guard heldPlanEvents hp_40o == some []

-- HP-40p: duplicate member name beside a miss: Mid.D over two Es, with the extension D(r) = 999, refuses E (formerly 999)
def hp_40p : Expr :=
  (.algorithmExpr (alg [] [] [privateProp "Mid" (alg [] [] [privateProp "E" (alg [] [] [] [.num 1]), privateProp "E" (alg [] [] [] [.num 2])] [.num 0]), privateProp "D" (alg ["r"] [] [] [.num 999])] [(.dotCall (.resolve "Mid") "D" none)]))
#guard obs hp_40p == "err duplicateProperty"
#guard errorObs hp_40p == .matched (some { kind := "duplicateProperty", names := ["E"], counts := [] })
#guard cacheEntries hp_40p "E" == some 0
#guard cacheTotal hp_40p == some 0
#guard heldPlanEvents hp_40p == some []

-- HP-40q: duplicate member name, never demanded: F(a, b) = b / F(Mid.D, 5) over two Ds refuses D (formerly 5)
def hp_40q : Expr :=
  (.algorithmExpr (alg [] [] [privateProp "Mid" (alg [] [] [privateProp "D" (alg [] [] [] [.num 1]), privateProp "D" (alg [] [] [] [.num 2])] [.num 0]), privateProp "F" (alg ["a", "b"] [] [] [.param "b"])] [(.call (.resolve "F") [(.dotCall (.resolve "Mid") "D" none), .num 5])]))
#guard obs hp_40q == "err duplicateProperty"
#guard errorObs hp_40q == .matched (some { kind := "duplicateProperty", names := ["D"], counts := [] })
#guard cacheEntries hp_40q "D" == some 0
#guard cacheTotal hp_40q == some 0
#guard heldPlanEvents hp_40q == some []

-- HP-41a: duplicate name before a missing output, property read: Mid = { D = 1 / D = 2 } with no output / Mid refuses D
def hp_41a : Expr :=
  (.algorithmExpr (alg [] [] [privateProp "Mid" (alg [] [] [privateProp "D" (alg [] [] [] [.num 1]), privateProp "D" (alg [] [] [] [.num 2])] [])] [.resolve "Mid"]))
#guard obs hp_41a == "err duplicateProperty"
#guard errorObs hp_41a == .matched (some { kind := "duplicateProperty", names := ["D"], counts := [] })
#guard cacheEntries hp_41a "D" == some 0
#guard cacheEntries hp_41a "Mid" == some 0
#guard cacheTotal hp_41a == some 0
#guard heldPlanEvents hp_41a == some []

-- HP-41b: duplicate name before a missing output, anonymous row: the same body { D = 1 / D = 2 } with no output as the program's row refuses D
def hp_41b : Expr :=
  (.algorithmExpr (alg [] [] [] [(.algorithmExpr (alg [] [] [privateProp "D" (alg [] [] [] [.num 1]), privateProp "D" (alg [] [] [] [.num 2])] []))]))
#guard obs hp_41b == "err duplicateProperty"
#guard errorObs hp_41b == .matched (some { kind := "duplicateProperty", names := ["D"], counts := [] })
#guard cacheEntries hp_41b "D" == some 0
#guard cacheTotal hp_41b == some 0
#guard heldPlanEvents hp_41b == some []

-- HP-41c: duplicate name before a missing output, explicit call: Mid() over the same body refuses D (formerly missingOutput)
def hp_41c : Expr :=
  (.algorithmExpr (alg [] [] [privateProp "Mid" (alg [] [] [privateProp "D" (alg [] [] [] [.num 1]), privateProp "D" (alg [] [] [] [.num 2])] [])] [(.call (.resolve "Mid") [])]))
#guard obs hp_41c == "err duplicateProperty"
#guard errorObs hp_41c == .matched (some { kind := "duplicateProperty", names := ["D"], counts := [] })
#guard cacheEntries hp_41c "D" == some 0
#guard cacheEntries hp_41c "Mid" == some 0
#guard cacheTotal hp_41c == some 0
#guard heldPlanEvents hp_41c == some []

-- HP-42a: own opens: G opens L and its copy H opens R keeping G's declaration are refused before evaluation
def hp_42a : Expr :=
  (.algorithmExpr (Algorithm.withDeclarationId (some (.sharedView 5 5)) (alg [] [] [privateProp "L" (Algorithm.withDeclarationId (some (.sharedView 1 1)) (alg [] [] [publicProp "X" (Algorithm.withDeclarationId (some (.sharedView 0 0)) (alg [] [] [] [.num 10]))] [])), privateProp "R" (Algorithm.withDeclarationId (some (.sharedView 3 2)) (alg [] [] [publicProp "X" (Algorithm.withDeclarationId (some (.sharedView 2 0)) (alg [] [] [] [.num 20]))] [])), privateProp "G" (Algorithm.withDeclarationId (some (.sharedView 4 3)) (alg [] [.resolve "L"] [] [.resolve "X"])), privateProp "H" (Algorithm.withDeclarationId (some (.sharedView 4 4)) (alg [] [.resolve "R"] [] [.resolve "X"]))] [.resolve "G", .resolve "H"])))
#guard obs hp_42a == "err illegalInEval"
#guard cacheEntries hp_42a "G" == some 0
#guard cacheEntries hp_42a "H" == some 0
#guard cacheEntries hp_42a "X" == some 0
#guard cacheTotal hp_42a == some 0
#guard heldPlanEvents hp_42a == some []

-- HP-42b: output rows: A = 10 and its copy B = 20 keeping A's declaration are refused before evaluation
def hp_42b : Expr :=
  (.algorithmExpr (alg [] [] [privateProp "A" (Algorithm.withDeclarationId (some (.shared 0)) (alg [] [] [] [.num 10])), privateProp "B" (Algorithm.withDeclarationId (some (.shared 0)) (alg [] [] [] [.num 20]))] [.resolve "A", .resolve "B"]))
#guard obs hp_42b == "err illegalInEval"
#guard cacheEntries hp_42b "A" == some 0
#guard cacheEntries hp_42b "B" == some 0
#guard cacheTotal hp_42b == some 0
#guard heldPlanEvents hp_42b == some []

-- HP-42c: parameters: F(x) = x and its copy G(y) = x keeping F's declaration are refused before evaluation
def hp_42c : Expr :=
  (.algorithmExpr (alg [] [] [privateProp "F" (Algorithm.withDeclarationId (some (.shared 0)) (alg ["x"] [] [] [.param "x"])), privateProp "G" (Algorithm.withDeclarationId (some (.shared 0)) (alg ["y"] [] [] [.param "x"]))] [(.call (.resolve "F") [.num 1]), (.call (.resolve "G") [.num 1])]))
#guard obs hp_42c == "err illegalInEval"
#guard cacheEntries hp_42c "F" == some 0
#guard cacheEntries hp_42c "G" == some 0
#guard cacheTotal hp_42c == some 0
#guard heldPlanEvents hp_42c == some []

-- HP-42d: branches: a clause family and its copy with another branch list keeping its declaration are refused before evaluation
def hp_42d : Expr :=
  (.algorithmExpr (alg [] [] [privateProp "F" (Algorithm.withDeclarationId (some (.shared 0)) (.conditional none [] [⟨.litInt 0, (alg [] [] [] [.num 10])⟩, ⟨.bind "x", (alg [] [] [] [.num 20])⟩])), privateProp "G" (Algorithm.withDeclarationId (some (.shared 0)) (.conditional none [] [⟨.bind "x", (alg [] [] [] [.num 30])⟩]))] [(.call (.resolve "F") [.num 0]), (.call (.resolve "G") [.num 0])]))
#guard obs hp_42d == "err illegalInEval"
#guard cacheEntries hp_42d "F" == some 0
#guard cacheEntries hp_42d "G" == some 0
#guard cacheTotal hp_42d == some 0
#guard heldPlanEvents hp_42d == some []

-- HP-42e: control: A = 10 and B = 20 constructed anew are two declarations: A, B is (10, 20)
def hp_42e : Expr :=
  (.algorithmExpr (alg [] [] [privateProp "A" (alg [] [] [] [.num 10]), privateProp "B" (alg [] [] [] [.num 20])] [.resolve "A", .resolve "B"]))
#guard obs hp_42e == "ok raw=S[10, 20] n=2"
#guard structural hp_42e == some "kl-struct-v1:3:n3:1e1n3:2e1s2:0,1,;"
#guard cacheEntries hp_42e "A" == some 1
#guard cacheEntries hp_42e "B" == some 1
#guard cacheTotal hp_42e == some 2
#guard heldPlanEvents hp_42e == some []

-- HP-42f: control: A = 10 held as A and B, and an unchanged copy C, are one declaration: (10, 10, 10)
def hp_42f : Expr :=
  (.algorithmExpr (alg [] [] [privateProp "A" (Algorithm.withDeclarationId (some (.shared 0)) (alg [] [] [] [.num 10])), privateProp "B" (Algorithm.withDeclarationId (some (.shared 0)) (alg [] [] [] [.num 10])), privateProp "C" (Algorithm.withDeclarationId (some (.shared 0)) (alg [] [] [] [.num 10]))] [.resolve "A", .resolve "B", .resolve "C"]))
#guard obs hp_42f == "ok raw=S[10, 10, 10] n=3"
#guard structural hp_42f == some "kl-struct-v1:2:n3:1e1s3:0,0,0,;"
#guard cacheEntries hp_42f "A" == some 1
#guard cacheEntries hp_42f "B" == some 1
#guard cacheEntries hp_42f "C" == some 1
#guard cacheTotal hp_42f == some 3
#guard heldPlanEvents hp_42f == some []

-- HP-42g: control: an opened block under a pre-wired host parent with V = 10 and its copy under one with V = 20 are one declaration under two parents: Ra, Rb is (10, 20)
def hp_42g : Expr :=
  (.algorithmExpr (alg [] [] [privateProp "Ra" (alg [] [(.algorithmExpr (Algorithm.withDeclarationId (some (.shared 1)) (Algorithm.withParent (some (ScopeCtx.mk none [] [] [privateProp "V" (alg [] [] [] [.num 10])] [] [] none (some (.host 0)))) (alg [] [] [{ (publicProp "Run" (Algorithm.withDeclarationId (some (.shared 0)) (alg [] [] [] [.resolve "V"]))) with identity := some (.shared 0) }] []))))] [] [.resolve "Run"]), privateProp "Rb" (alg [] [(.algorithmExpr (Algorithm.withDeclarationId (some (.shared 1)) (Algorithm.withParent (some (ScopeCtx.mk none [] [] [privateProp "V" (alg [] [] [] [.num 20])] [] [] none (some (.host 1)))) (alg [] [] [{ (publicProp "Run" (Algorithm.withDeclarationId (some (.shared 0)) (alg [] [] [] [.resolve "V"]))) with identity := some (.shared 1) }] []))))] [] [.resolve "Run"])] [.resolve "Ra", .resolve "Rb"]))
#guard obs hp_42g == "ok raw=S[10, 20] n=2"
#guard structural hp_42g == some "kl-struct-v1:3:n3:1e1n3:2e1s2:0,1,;"
#guard cacheEntries hp_42g "Ra" == some 1
#guard cacheEntries hp_42g "Rb" == some 1
#guard cacheEntries hp_42g "Run" == some 2
#guard cacheEntries hp_42g "V" == some 2
#guard cacheTotal hp_42g == some 6
#guard heldPlanEvents hp_42g == some []

-- HP-42h: own declarations: A = P with its own P = 1 and its copy with its own P = 2 keeping A's declaration are refused before evaluation
def hp_42h : Expr :=
  (.algorithmExpr (Algorithm.withDeclarationId (some (.sharedView 3 3)) (alg [] [] [privateProp "A" (Algorithm.withDeclarationId (some (.sharedView 1 1)) (alg [] [] [privateProp "P" (Algorithm.withDeclarationId (some (.sharedView 0 0)) (alg [] [] [] [.num 1]))] [.resolve "P"])), privateProp "B" (Algorithm.withDeclarationId (some (.sharedView 1 2)) (alg [] [] [privateProp "P" (Algorithm.withDeclarationId (some (.sharedView 2 0)) (alg [] [] [] [.num 2]))] [.resolve "P"]))] [.resolve "A", .resolve "B"])))
#guard obs hp_42h == "err illegalInEval"
#guard cacheEntries hp_42h "A" == some 0
#guard cacheEntries hp_42h "B" == some 0
#guard cacheEntries hp_42h "P" == some 0
#guard cacheTotal hp_42h == some 0
#guard heldPlanEvents hp_42h == some []

-- HP-42i: control: one body object S = V declared under two owners with V = 10 and V = 20 is one declaration under two parents: (10, 20)
def hp_42i : Expr :=
  (.algorithmExpr (alg [] [] [privateProp "A" (alg [] [] [privateProp "V" (alg [] [] [] [.num 10]), privateProp "S" (Algorithm.withDeclarationId (some (.shared 0)) (alg [] [] [] [.resolve "V"]))] [.resolve "S"]), privateProp "B" (alg [] [] [privateProp "V" (alg [] [] [] [.num 20]), privateProp "S" (Algorithm.withDeclarationId (some (.shared 0)) (alg [] [] [] [.resolve "V"]))] [.resolve "S"])] [.resolve "A", .resolve "B"]))
#guard obs hp_42i == "ok raw=S[10, 20] n=2"
#guard structural hp_42i == some "kl-struct-v1:3:n3:1e1n3:2e1s2:0,1,;"
#guard cacheEntries hp_42i "A" == some 1
#guard cacheEntries hp_42i "B" == some 1
#guard cacheEntries hp_42i "S" == some 2
#guard cacheEntries hp_42i "V" == some 2
#guard cacheTotal hp_42i == some 6
#guard heldPlanEvents hp_42i == some []

-- HP-42j: pre-wired open target: A opens a block under a host parent with V = 10 and its copy B opens the block's copy under one with V = 20, keeping A's declaration: refused before evaluation
def hp_42j : Expr :=
  (.algorithmExpr (Algorithm.withDeclarationId (some (.sharedView 6 4)) (alg [] [] [privateProp "A" (Algorithm.withDeclarationId (some (.sharedView 4 2)) (alg [] [(.algorithmExpr (Algorithm.withDeclarationId (some (.sharedView 2 1)) (Algorithm.withParent (some (ScopeCtx.mk none [] [] [privateProp "V" (Algorithm.withDeclarationId (some (.sharedView 1 0)) (alg [] [] [] [.num 10]))] [] [] none (some (.host 0)))) (alg [] [] [{ (publicProp "Run" (Algorithm.withDeclarationId (some (.sharedView 0 0)) (alg [] [] [] [.resolve "V"]))) with identity := some (.shared 0) }] []))))] [{ (privateProp "Y" (Algorithm.withDeclarationId (some (.sharedView 3 0)) (alg [] [] [] [.resolve "Run"]))) with identity := some (.shared 1) }] [.resolve "Y"])), privateProp "B" (Algorithm.withDeclarationId (some (.sharedView 4 3)) (alg [] [(.algorithmExpr (Algorithm.withDeclarationId (some (.sharedView 2 1)) (Algorithm.withParent (some (ScopeCtx.mk none [] [] [privateProp "V" (Algorithm.withDeclarationId (some (.sharedView 5 0)) (alg [] [] [] [.num 20]))] [] [] none (some (.host 1)))) (alg [] [] [{ (publicProp "Run" (Algorithm.withDeclarationId (some (.sharedView 0 0)) (alg [] [] [] [.resolve "V"]))) with identity := some (.shared 2) }] []))))] [{ (privateProp "Y" (Algorithm.withDeclarationId (some (.sharedView 3 0)) (alg [] [] [] [.resolve "Run"]))) with identity := some (.shared 1) }] [.resolve "Y"]))] [.resolve "A", .resolve "B"])))
#guard obs hp_42j == "err illegalInEval"
#guard cacheEntries hp_42j "A" == some 0
#guard cacheEntries hp_42j "B" == some 0
#guard cacheEntries hp_42j "Run" == some 0
#guard cacheEntries hp_42j "V" == some 0
#guard cacheEntries hp_42j "Y" == some 0
#guard cacheTotal hp_42j == some 0
#guard heldPlanEvents hp_42j == some []

-- HP-42k: pre-wired member: A holds Z = 5 under a host parent with V = 10 and its copy B holds Z's copy under one with V = 20, keeping A's declaration: refused before evaluation
def hp_42k : Expr :=
  (.algorithmExpr (Algorithm.withDeclarationId (some (.sharedView 4 3)) (alg [] [] [privateProp "A" (Algorithm.withDeclarationId (some (.sharedView 2 1)) (alg [] [] [privateProp "Z" (Algorithm.withDeclarationId (some (.sharedView 1 0)) (Algorithm.withParent (some (ScopeCtx.mk none [] [] [privateProp "V" (Algorithm.withDeclarationId (some (.sharedView 0 0)) (alg [] [] [] [.num 10]))] [] [] none (some (.host 0)))) (alg [] [] [] [.num 5])))] [.resolve "Z"])), privateProp "B" (Algorithm.withDeclarationId (some (.sharedView 2 2)) (alg [] [] [privateProp "Z" (Algorithm.withDeclarationId (some (.sharedView 1 0)) (Algorithm.withParent (some (ScopeCtx.mk none [] [] [privateProp "V" (Algorithm.withDeclarationId (some (.sharedView 3 0)) (alg [] [] [] [.num 20]))] [] [] none (some (.host 1)))) (alg [] [] [] [.num 5])))] [.resolve "Z"]))] [.resolve "A", .resolve "B"])))
#guard obs hp_42k == "err illegalInEval"
#guard cacheEntries hp_42k "A" == some 0
#guard cacheEntries hp_42k "B" == some 0
#guard cacheEntries hp_42k "Z" == some 0
#guard cacheTotal hp_42k == some 0
#guard heldPlanEvents hp_42k == some []

-- HP-42l: control: A opens a block under a host parent with V = 10 and its copy B opens a record copy of the block under the SAME host parent object: one written declaration, (10, 10)
def hp_42l : Expr :=
  (.algorithmExpr (alg [] [] [privateProp "A" (Algorithm.withDeclarationId (some (.shared 4)) (alg [] [(.algorithmExpr (Algorithm.withDeclarationId (some (.shared 2)) (Algorithm.withParent (some (ScopeCtx.mk none [] [] [{ (privateProp "V" (Algorithm.withDeclarationId (some (.shared 1)) (alg [] [] [] [.num 10]))) with identity := some (.shared 1) }] [] [] none (some (.host 0)))) (alg [] [] [{ (publicProp "Run" (Algorithm.withDeclarationId (some (.shared 0)) (alg [] [] [] [.resolve "V"]))) with identity := some (.shared 0) }] []))))] [{ (privateProp "Y" (Algorithm.withDeclarationId (some (.shared 3)) (alg [] [] [] [.resolve "Run"]))) with identity := some (.shared 2) }] [.resolve "Y"])), privateProp "B" (Algorithm.withDeclarationId (some (.shared 4)) (alg [] [(.algorithmExpr (Algorithm.withDeclarationId (some (.shared 2)) (Algorithm.withParent (some (ScopeCtx.mk none [] [] [{ (privateProp "V" (Algorithm.withDeclarationId (some (.shared 1)) (alg [] [] [] [.num 10]))) with identity := some (.shared 1) }] [] [] none (some (.host 0)))) (alg [] [] [{ (publicProp "Run" (Algorithm.withDeclarationId (some (.shared 0)) (alg [] [] [] [.resolve "V"]))) with identity := some (.shared 0) }] []))))] [{ (privateProp "Y" (Algorithm.withDeclarationId (some (.shared 3)) (alg [] [] [] [.resolve "Run"]))) with identity := some (.shared 2) }] [.resolve "Y"]))] [.resolve "A", .resolve "B"]))
#guard obs hp_42l == "ok raw=S[10, 10] n=2"
#guard structural hp_42l == some "kl-struct-v1:2:n3:1e1s2:0,0,;"
#guard cacheEntries hp_42l "A" == some 1
#guard cacheEntries hp_42l "B" == some 1
#guard cacheEntries hp_42l "Run" == some 1
#guard cacheEntries hp_42l "V" == some 1
#guard cacheEntries hp_42l "Y" == some 1
#guard cacheTotal hp_42l == some 5
#guard heldPlanEvents hp_42l == some []

-- HP-42m: control: copies of two declarations X (own P) and Y (own P) that hold one shared member record P each keep their declaration's slot: (1, 1, 2, 2)
def hp_42m : Expr :=
  (.algorithmExpr (alg [] [] [privateProp "A" (Algorithm.withDeclarationId (some (.shared 1)) (alg [] [] [{ (privateProp "P" (Algorithm.withDeclarationId (some (.shared 0)) (alg [] [] [] [.num 7]))) with identity := some (.shared 0) }] [.num 1])), privateProp "B" (Algorithm.withDeclarationId (some (.shared 1)) (alg [] [] [{ (privateProp "P" (Algorithm.withDeclarationId (some (.shared 0)) (alg [] [] [] [.num 7]))) with identity := some (.shared 0) }] [.num 1])), privateProp "C" (Algorithm.withDeclarationId (some (.shared 2)) (alg [] [] [{ (privateProp "P" (Algorithm.withDeclarationId (some (.shared 0)) (alg [] [] [] [.num 7]))) with identity := some (.shared 1) }] [.num 2])), privateProp "D" (Algorithm.withDeclarationId (some (.shared 2)) (alg [] [] [{ (privateProp "P" (Algorithm.withDeclarationId (some (.shared 0)) (alg [] [] [] [.num 7]))) with identity := some (.shared 1) }] [.num 2]))] [.resolve "A", .resolve "B", .resolve "C", .resolve "D"]))
#guard obs hp_42m == "ok raw=S[1, 1, 2, 2] n=4"
#guard structural hp_42m == some "kl-struct-v1:3:n3:1e0n3:2e0s4:0,0,1,1,;"
#guard cacheEntries hp_42m "A" == some 1
#guard cacheEntries hp_42m "B" == some 1
#guard cacheEntries hp_42m "C" == some 1
#guard cacheEntries hp_42m "D" == some 1
#guard cacheEntries hp_42m "P" == some 0
#guard cacheTotal hp_42m == some 4
#guard heldPlanEvents hp_42m == some []

-- HP-43a: duplicate name under an open target, written: open Mid.D over Mid = { public D = { public P = 1 } / public D = { public P = 2 } / 0 } / P refuses D (1 or 2)
def hp_43a : Expr :=
  (.algorithmExpr (alg [] [(.dotCall (.resolve "Mid") "D" none)] [privateProp "Mid" (alg [] [] [publicProp "D" (alg [] [] [publicProp "P" (alg [] [] [] [.num 1])] [.num 0]), publicProp "D" (alg [] [] [publicProp "P" (alg [] [] [] [.num 2])] [.num 0])] [.num 0])] [.resolve "P"]))
#guard obs hp_43a == "err duplicateProperty"
#guard errorObs hp_43a == .matched (some { kind := "duplicateProperty", names := ["D"], counts := [] })
#guard cacheEntries hp_43a "D" == some 0
#guard cacheEntries hp_43a "P" == some 0
#guard cacheTotal hp_43a == some 0
#guard heldPlanEvents hp_43a == some []

-- HP-43b: duplicate name under an open target, written, the other order: open Mid.D over D = { P = 2 } then D = { P = 1 } refuses D
def hp_43b : Expr :=
  (.algorithmExpr (alg [] [(.dotCall (.resolve "Mid") "D" none)] [privateProp "Mid" (alg [] [] [publicProp "D" (alg [] [] [publicProp "P" (alg [] [] [] [.num 2])] [.num 0]), publicProp "D" (alg [] [] [publicProp "P" (alg [] [] [] [.num 1])] [.num 0])] [.num 0])] [.resolve "P"]))
#guard obs hp_43b == "err duplicateProperty"
#guard errorObs hp_43b == .matched (some { kind := "duplicateProperty", names := ["D"], counts := [] })
#guard cacheEntries hp_43b "D" == some 0
#guard cacheEntries hp_43b "P" == some 0
#guard cacheTotal hp_43b == some 0
#guard heldPlanEvents hp_43b == some []

-- HP-43c: duplicate name under an open target, a written inner step: open Mid.D.Q over two D = { public Q = { public P } } refuses D
def hp_43c : Expr :=
  (.algorithmExpr (alg [] [(.dotCall (.dotCall (.resolve "Mid") "D" none) "Q" none)] [privateProp "Mid" (alg [] [] [publicProp "D" (alg [] [] [publicProp "Q" (alg [] [] [publicProp "P" (alg [] [] [] [.num 1])] [.num 0])] [.num 0]), publicProp "D" (alg [] [] [publicProp "Q" (alg [] [] [publicProp "P" (alg [] [] [] [.num 2])] [.num 0])] [.num 0])] [.num 0])] [.resolve "P"]))
#guard obs hp_43c == "err duplicateProperty"
#guard errorObs hp_43c == .matched (some { kind := "duplicateProperty", names := ["D"], counts := [] })
#guard cacheEntries hp_43c "D" == some 0
#guard cacheEntries hp_43c "P" == some 0
#guard cacheTotal hp_43c == some 0
#guard heldPlanEvents hp_43c == some []

-- HP-43d: duplicate name under an open target, a written step below a unique one: open Mid.U.D with U declaring D twice refuses D
def hp_43d : Expr :=
  (.algorithmExpr (alg [] [(.dotCall (.dotCall (.resolve "Mid") "U" none) "D" none)] [privateProp "Mid" (alg [] [] [publicProp "U" (alg [] [] [publicProp "D" (alg [] [] [publicProp "P" (alg [] [] [] [.num 1])] [.num 0]), publicProp "D" (alg [] [] [publicProp "P" (alg [] [] [] [.num 2])] [.num 0])] [.num 0])] [.num 0])] [.resolve "P"]))
#guard obs hp_43d == "err duplicateProperty"
#guard errorObs hp_43d == .matched (some { kind := "duplicateProperty", names := ["D"], counts := [] })
#guard cacheEntries hp_43d "D" == some 0
#guard cacheEntries hp_43d "P" == some 0
#guard cacheTotal hp_43d == some 0
#guard heldPlanEvents hp_43d == some []

-- HP-43e: duplicate name under an open target, a written member spelled Algorithm: open Mid.Algorithm over two Algorithm members refuses Algorithm
def hp_43e : Expr :=
  (.algorithmExpr (alg [] [(.dotCall (.resolve "Mid") "Algorithm" none)] [privateProp "Mid" (alg [] [] [publicProp "Algorithm" (alg [] [] [publicProp "P" (alg [] [] [] [.num 1])] [.num 0]), publicProp "Algorithm" (alg [] [] [publicProp "P" (alg [] [] [] [.num 2])] [.num 0])] [.num 0])] [.resolve "P"]))
#guard obs hp_43e == "err duplicateProperty"
#guard errorObs hp_43e == .matched (some { kind := "duplicateProperty", names := ["Algorithm"], counts := [] })
#guard cacheEntries hp_43e "Algorithm" == some 0
#guard cacheEntries hp_43e "P" == some 0
#guard cacheTotal hp_43e == some 0
#guard heldPlanEvents hp_43e == some []

-- HP-43f: duplicate name under an open target, visibility takes no part: a private first D (notPublicProperty alone) and a public second refuse D
def hp_43f : Expr :=
  (.algorithmExpr (alg [] [(.dotCall (.resolve "Mid") "D" none)] [privateProp "Mid" (alg [] [] [privateProp "D" (alg [] [] [publicProp "P" (alg [] [] [] [.num 1])] [.num 0]), publicProp "D" (alg [] [] [publicProp "P" (alg [] [] [] [.num 2])] [.num 0])] [.num 0])] [.resolve "P"]))
#guard obs hp_43f == "err duplicateProperty"
#guard errorObs hp_43f == .matched (some { kind := "duplicateProperty", names := ["D"], counts := [] })
#guard cacheEntries hp_43f "D" == some 0
#guard cacheEntries hp_43f "P" == some 0
#guard cacheTotal hp_43f == some 0
#guard heldPlanEvents hp_43f == some []

-- HP-43g: duplicate name under an open target, crossed reference: A = Mid.D / open A over two D refuses D (1 or 2)
def hp_43g : Expr :=
  (.algorithmExpr (alg [] [.resolve "A"] [privateProp "Mid" (alg [] [] [publicProp "D" (alg [] [] [publicProp "P" (alg [] [] [] [.num 1])] [.num 0]), publicProp "D" (alg [] [] [publicProp "P" (alg [] [] [] [.num 2])] [.num 0])] [.num 0]), privateProp "A" (.alias none [] [] ((.dotCall (.resolve "Mid") "D" none)))] [.resolve "P"]))
#guard obs hp_43g == "err duplicateProperty"
#guard errorObs hp_43g == .matched (some { kind := "duplicateProperty", names := ["D"], counts := [] })
#guard cacheEntries hp_43g "A" == some 0
#guard cacheEntries hp_43g "D" == some 0
#guard cacheEntries hp_43g "P" == some 0
#guard cacheTotal hp_43g == some 0
#guard heldPlanEvents hp_43g == some []

-- HP-43h: duplicate name under an open target, crossed reference, the other order: A = Mid.D / open A refuses D
def hp_43h : Expr :=
  (.algorithmExpr (alg [] [.resolve "A"] [privateProp "Mid" (alg [] [] [publicProp "D" (alg [] [] [publicProp "P" (alg [] [] [] [.num 2])] [.num 0]), publicProp "D" (alg [] [] [publicProp "P" (alg [] [] [] [.num 1])] [.num 0])] [.num 0]), privateProp "A" (.alias none [] [] ((.dotCall (.resolve "Mid") "D" none)))] [.resolve "P"]))
#guard obs hp_43h == "err duplicateProperty"
#guard errorObs hp_43h == .matched (some { kind := "duplicateProperty", names := ["D"], counts := [] })
#guard cacheEntries hp_43h "A" == some 0
#guard cacheEntries hp_43h "D" == some 0
#guard cacheEntries hp_43h "P" == some 0
#guard cacheTotal hp_43h == some 0
#guard heldPlanEvents hp_43h == some []

-- HP-43i: duplicate name under an open target, a crossed inner step: A = Mid.D.Q / open A over two holders refuses D
def hp_43i : Expr :=
  (.algorithmExpr (alg [] [.resolve "A"] [privateProp "Mid" (alg [] [] [publicProp "D" (alg [] [] [publicProp "Q" (alg [] [] [publicProp "P" (alg [] [] [] [.num 1])] [.num 0])] [.num 0]), publicProp "D" (alg [] [] [publicProp "Q" (alg [] [] [publicProp "P" (alg [] [] [] [.num 2])] [.num 0])] [.num 0])] [.num 0]), privateProp "A" (.alias none [] [] ((.dotCall (.dotCall (.resolve "Mid") "D" none) "Q" none)))] [.resolve "P"]))
#guard obs hp_43i == "err duplicateProperty"
#guard errorObs hp_43i == .matched (some { kind := "duplicateProperty", names := ["D"], counts := [] })
#guard cacheEntries hp_43i "A" == some 0
#guard cacheEntries hp_43i "D" == some 0
#guard cacheEntries hp_43i "P" == some 0
#guard cacheTotal hp_43i == some 0
#guard heldPlanEvents hp_43i == some []

-- HP-43j: duplicate name under an open target, after a name run: B = A / A = Mid.D / open B refuses D
def hp_43j : Expr :=
  (.algorithmExpr (alg [] [.resolve "B"] [privateProp "Mid" (alg [] [] [publicProp "D" (alg [] [] [publicProp "P" (alg [] [] [] [.num 1])] [.num 0]), publicProp "D" (alg [] [] [publicProp "P" (alg [] [] [] [.num 2])] [.num 0])] [.num 0]), privateProp "A" (.alias none [] [] ((.dotCall (.resolve "Mid") "D" none))), privateProp "B" (.alias none [] [] (.resolve "A"))] [.resolve "P"]))
#guard obs hp_43j == "err duplicateProperty"
#guard errorObs hp_43j == .matched (some { kind := "duplicateProperty", names := ["D"], counts := [] })
#guard cacheEntries hp_43j "A" == some 0
#guard cacheEntries hp_43j "B" == some 0
#guard cacheEntries hp_43j "D" == some 0
#guard cacheEntries hp_43j "P" == some 0
#guard cacheTotal hp_43j == some 0
#guard heldPlanEvents hp_43j == some []

-- HP-43k: duplicate name under an open target, a reference crossed by a written step's receiver: A = Mid.D / open A.Q refuses D
def hp_43k : Expr :=
  (.algorithmExpr (alg [] [(.dotCall (.resolve "A") "Q" none)] [privateProp "Mid" (alg [] [] [publicProp "D" (alg [] [] [publicProp "Q" (alg [] [] [publicProp "P" (alg [] [] [] [.num 1])] [.num 0])] [.num 0]), publicProp "D" (alg [] [] [publicProp "Q" (alg [] [] [publicProp "P" (alg [] [] [] [.num 2])] [.num 0])] [.num 0])] [.num 0]), privateProp "A" (.alias none [] [] ((.dotCall (.resolve "Mid") "D" none)))] [.resolve "P"]))
#guard obs hp_43k == "err duplicateProperty"
#guard errorObs hp_43k == .matched (some { kind := "duplicateProperty", names := ["D"], counts := [] })
#guard cacheEntries hp_43k "A" == some 0
#guard cacheEntries hp_43k "D" == some 0
#guard cacheEntries hp_43k "P" == some 0
#guard cacheTotal hp_43k == some 0
#guard heldPlanEvents hp_43k == some []

-- HP-43l: duplicate name under an open target, a crossed member spelled Algorithm: A = Mid.Algorithm over two Algorithm members refuses Algorithm, not the runtime link
def hp_43l : Expr :=
  (.algorithmExpr (alg [] [.resolve "A"] [privateProp "Mid" (alg [] [] [publicProp "Algorithm" (alg [] [] [publicProp "P" (alg [] [] [] [.num 1])] [.num 0]), publicProp "Algorithm" (alg [] [] [publicProp "P" (alg [] [] [] [.num 2])] [.num 0])] [.num 0]), privateProp "A" (.alias none [] [] ((.dotCall (.resolve "Mid") "Algorithm" none)))] [.resolve "P"]))
#guard obs hp_43l == "err duplicateProperty"
#guard errorObs hp_43l == .matched (some { kind := "duplicateProperty", names := ["Algorithm"], counts := [] })
#guard cacheEntries hp_43l "A" == some 0
#guard cacheEntries hp_43l "Algorithm" == some 0
#guard cacheEntries hp_43l "P" == some 0
#guard cacheTotal hp_43l == some 0
#guard heldPlanEvents hp_43l == some []

-- HP-43m: duplicate name under an open target, exposure takes no part: a local-only first D (localOnlyProperty alone) and a second D under A = Mid.D refuse D
def hp_43m : Expr :=
  (.algorithmExpr (alg [] [.resolve "A"] [privateProp "Mid" (alg [] [] [publicLocalProp "D" .localConditional (alg [] [] [publicProp "P" (alg [] [] [] [.num 1])] [.num 0]), publicProp "D" (alg [] [] [publicProp "P" (alg [] [] [] [.num 2])] [.num 0])] [.num 0]), privateProp "A" (.alias none [] [] ((.dotCall (.resolve "Mid") "D" none)))] [.resolve "P"]))
#guard obs hp_43m == "err duplicateProperty"
#guard errorObs hp_43m == .matched (some { kind := "duplicateProperty", names := ["D"], counts := [] })
#guard cacheEntries hp_43m "A" == some 0
#guard cacheEntries hp_43m "D" == some 0
#guard cacheEntries hp_43m "P" == some 0
#guard cacheTotal hp_43m == some 0
#guard heldPlanEvents hp_43m == some []

-- HP-43n: duplicate name under an open target, no sibling provider: open Other, Mid.D with Other = { public P = 999 }, a first D providing P = 1 and a second providing only Z refuses D (ambiguousOpen or 999)
def hp_43n : Expr :=
  (.algorithmExpr (alg [] [.resolve "Other", (.dotCall (.resolve "Mid") "D" none)] [privateProp "Mid" (alg [] [] [publicProp "D" (alg [] [] [publicProp "P" (alg [] [] [] [.num 1])] [.num 0]), publicProp "D" (alg [] [] [publicProp "Z" (alg [] [] [] [.num 2])] [.num 0])] [.num 0]), privateProp "Other" (alg [] [] [publicProp "P" (alg [] [] [] [.num 999])] [.num 0])] [.resolve "P"]))
#guard obs hp_43n == "err duplicateProperty"
#guard errorObs hp_43n == .matched (some { kind := "duplicateProperty", names := ["D"], counts := [] })
#guard cacheEntries hp_43n "D" == some 0
#guard cacheEntries hp_43n "P" == some 0
#guard cacheTotal hp_43n == some 0
#guard heldPlanEvents hp_43n == some []

-- HP-43o: duplicate name under an open target, no farther provider: Inner = { open A / P } with A = Mid.D under a root opening Other = { public P = 999 } refuses D
def hp_43o : Expr :=
  (.algorithmExpr (alg [] [.resolve "Other"] [privateProp "Mid" (alg [] [] [publicProp "D" (alg [] [] [publicProp "P" (alg [] [] [] [.num 1])] [.num 0]), publicProp "D" (alg [] [] [publicProp "P" (alg [] [] [] [.num 2])] [.num 0])] [.num 0]), privateProp "Other" (alg [] [] [publicProp "P" (alg [] [] [] [.num 999])] [.num 0]), privateProp "A" (.alias none [] [] ((.dotCall (.resolve "Mid") "D" none))), privateProp "Inner" (alg [] [.resolve "A"] [] [.resolve "P"])] [.resolve "Inner"]))
#guard obs hp_43o == "err duplicateProperty"
#guard errorObs hp_43o == .matched (some { kind := "duplicateProperty", names := ["D"], counts := [] })
#guard cacheEntries hp_43o "D" == some 0
#guard cacheEntries hp_43o "P" == some 0
#guard cacheTotal hp_43o == some 0
#guard heldPlanEvents hp_43o == some []

-- HP-43p: duplicate name under an open target, neither declaration's members run: D = { P = 1 / 0 } and D = { P = Nope } refuse D (div0 or unknownName)
def hp_43p : Expr :=
  (.algorithmExpr (alg [] [(.dotCall (.resolve "Mid") "D" none)] [privateProp "Mid" (alg [] [] [publicProp "D" (alg [] [] [publicProp "P" (alg [] [] [] [(.binary .div (.num 1) (.num 0))])] [.num 0]), publicProp "D" (alg [] [] [publicProp "P" (alg [] [] [] [.resolve "Nope"])] [.num 0])] [.num 0])] [.resolve "P"]))
#guard obs hp_43p == "err duplicateProperty"
#guard errorObs hp_43p == .matched (some { kind := "duplicateProperty", names := ["D"], counts := [] })
#guard cacheEntries hp_43p "D" == some 0
#guard cacheEntries hp_43p "P" == some 0
#guard cacheTotal hp_43p == some 0
#guard heldPlanEvents hp_43p == some []

-- HP-43q: duplicate name under an open target, the head's level first: open Mid.D under a pre-wired level declaring Mid twice, each with two Ds, refuses Mid
def hp_43q : Expr :=
  (.algorithmExpr (alg [] [(.algorithmExpr (Algorithm.withParent (some (ScopeCtx.mk none [] [] [privateProp "Mid" (alg [] [] [publicProp "D" (alg [] [] [publicProp "P" (alg [] [] [] [.num 1])] [.num 0]), publicProp "D" (alg [] [] [publicProp "P" (alg [] [] [] [.num 2])] [.num 0])] [.num 0]), privateProp "Mid" (alg [] [] [publicProp "D" (alg [] [] [publicProp "P" (alg [] [] [] [.num 1])] [.num 0]), publicProp "D" (alg [] [] [publicProp "P" (alg [] [] [] [.num 2])] [.num 0])] [.num 0])] [] [] none (some (.host 0)))) (alg [] [(.dotCall (.resolve "Mid") "D" none)] [publicProp "Run" (alg [] [] [] [.resolve "P"])] [])))] [] [.resolve "Run"]))
#guard obs hp_43q == "err duplicateProperty"
#guard errorObs hp_43q == .matched (some { kind := "duplicateProperty", names := ["Mid"], counts := [] })
#guard cacheEntries hp_43q "Mid" == some 0
#guard cacheEntries hp_43q "P" == some 0
#guard cacheTotal hp_43q == some 0
#guard heldPlanEvents hp_43q == some []

-- HP-43r: duplicate name under an open target, a reference's head's level first: R = Mid.D over a pre-wired level declaring Mid twice, each with two Ds; open R refuses Mid
def hp_43r : Expr :=
  (.algorithmExpr (alg [] [(.algorithmExpr (Algorithm.withParent (some (ScopeCtx.mk (some (ScopeCtx.mk none [] [] [privateProp "Mid" (alg [] [] [publicProp "D" (alg [] [] [publicProp "P" (alg [] [] [] [.num 1])] [.num 0]), publicProp "D" (alg [] [] [publicProp "P" (alg [] [] [] [.num 2])] [.num 0])] [.num 0]), privateProp "Mid" (alg [] [] [publicProp "D" (alg [] [] [publicProp "P" (alg [] [] [] [.num 1])] [.num 0]), publicProp "D" (alg [] [] [publicProp "P" (alg [] [] [] [.num 2])] [.num 0])] [.num 0])] [] [] none (some (.host 0)))) [] [] [privateProp "R" (.alias none [] [] ((.dotCall (.resolve "Mid") "D" none)))] [] [] none (some (.host 1)))) (alg [] [.resolve "R"] [publicProp "Run" (alg [] [] [] [.resolve "P"])] [])))] [] [.resolve "Run"]))
#guard obs hp_43r == "err duplicateProperty"
#guard errorObs hp_43r == .matched (some { kind := "duplicateProperty", names := ["Mid"], counts := [] })
#guard cacheEntries hp_43r "Mid" == some 0
#guard cacheEntries hp_43r "P" == some 0
#guard cacheTotal hp_43r == some 0
#guard heldPlanEvents hp_43r == some []

-- HP-43s: duplicate name under an open target, control: one declaration, open Mid.D / P (1)
def hp_43s : Expr :=
  (.algorithmExpr (alg [] [(.dotCall (.resolve "Mid") "D" none)] [privateProp "Mid" (alg [] [] [publicProp "D" (alg [] [] [publicProp "P" (alg [] [] [] [.num 1])] [.num 0])] [.num 0])] [.resolve "P"]))
#guard obs hp_43s == "ok raw=1 n=1"
#guard structural hp_43s == some "kl-struct-v1:1:n3:1e0"
#guard cacheEntries hp_43s "D" == some 0
#guard cacheEntries hp_43s "P" == some 1
#guard cacheTotal hp_43s == some 1
#guard heldPlanEvents hp_43s == some []

-- HP-43t: duplicate name under an open target, control: one declaration, A = Mid.D / open A / P (1)
def hp_43t : Expr :=
  (.algorithmExpr (alg [] [.resolve "A"] [privateProp "Mid" (alg [] [] [publicProp "D" (alg [] [] [publicProp "P" (alg [] [] [] [.num 1])] [.num 0])] [.num 0]), privateProp "A" (.alias none [] [] ((.dotCall (.resolve "Mid") "D" none)))] [.resolve "P"]))
#guard obs hp_43t == "ok raw=1 n=1"
#guard structural hp_43t == some "kl-struct-v1:1:n3:1e0"
#guard cacheEntries hp_43t "A" == some 0
#guard cacheEntries hp_43t "D" == some 0
#guard cacheEntries hp_43t "P" == some 1
#guard cacheTotal hp_43t == some 1
#guard heldPlanEvents hp_43t == some []

-- HP-43u: duplicate name beside the step: a unique E beside two Ds, open Mid.E / P refuses D (formerly 5)
def hp_43u : Expr :=
  (.algorithmExpr (alg [] [(.dotCall (.resolve "Mid") "E" none)] [privateProp "Mid" (alg [] [] [publicProp "D" (alg [] [] [publicProp "P" (alg [] [] [] [.num 1])] [.num 0]), publicProp "D" (alg [] [] [publicProp "P" (alg [] [] [] [.num 2])] [.num 0]), publicProp "E" (alg [] [] [publicProp "P" (alg [] [] [] [.num 5])] [.num 0])] [.num 0])] [.resolve "P"]))
#guard obs hp_43u == "err duplicateProperty"
#guard errorObs hp_43u == .matched (some { kind := "duplicateProperty", names := ["D"], counts := [] })
#guard cacheEntries hp_43u "D" == some 0
#guard cacheEntries hp_43u "E" == some 0
#guard cacheEntries hp_43u "P" == some 0
#guard cacheTotal hp_43u == some 0
#guard heldPlanEvents hp_43u == some []

-- HP-43v: duplicate name beside the step: a unique D beside two Es, A = Mid.D / open A / P refuses E (formerly 5); Mid's body is never entered
def hp_43v : Expr :=
  (.algorithmExpr (alg [] [.resolve "A"] [privateProp "Mid" (alg [] [] [publicProp "E" (alg [] [] [publicProp "P" (alg [] [] [] [.num 1])] [.num 0]), publicProp "E" (alg [] [] [publicProp "P" (alg [] [] [] [.num 2])] [.num 0]), publicProp "D" (alg [] [] [publicProp "P" (alg [] [] [] [.num 5])] [.num 0])] [.num 0]), privateProp "A" (.alias none [] [] ((.dotCall (.resolve "Mid") "D" none)))] [.resolve "P"]))
#guard obs hp_43v == "err duplicateProperty"
#guard errorObs hp_43v == .matched (some { kind := "duplicateProperty", names := ["E"], counts := [] })
#guard cacheEntries hp_43v "A" == some 0
#guard cacheEntries hp_43v "D" == some 0
#guard cacheEntries hp_43v "E" == some 0
#guard cacheEntries hp_43v "P" == some 0
#guard cacheTotal hp_43v == some 0
#guard heldPlanEvents hp_43v == some []

-- HP-43w: duplicate name beside a miss: a written miss beside two Es, open Mid.D, refuses E (formerly the unknown property D)
def hp_43w : Expr :=
  (.algorithmExpr (alg [] [(.dotCall (.resolve "Mid") "D" none)] [privateProp "Mid" (alg [] [] [publicProp "E" (alg [] [] [publicProp "P" (alg [] [] [] [.num 1])] [.num 0]), publicProp "E" (alg [] [] [publicProp "P" (alg [] [] [] [.num 2])] [.num 0])] [.num 0])] [.resolve "P"]))
#guard obs hp_43w == "err duplicateProperty"
#guard errorObs hp_43w == .matched (some { kind := "duplicateProperty", names := ["E"], counts := [] })
#guard cacheEntries hp_43w "D" == some 0
#guard cacheEntries hp_43w "E" == some 0
#guard cacheEntries hp_43w "P" == some 0
#guard cacheTotal hp_43w == some 0
#guard heldPlanEvents hp_43w == some []

-- HP-43x: duplicate name beside a miss: a crossed .Algorithm miss beside two Es refuses E (formerly the runtime link, which provides no P: unknownName)
def hp_43x : Expr :=
  (.algorithmExpr (alg [] [.resolve "A"] [privateProp "Mid" (alg [] [] [publicProp "E" (alg [] [] [publicProp "P" (alg [] [] [] [.num 1])] [.num 0]), publicProp "E" (alg [] [] [publicProp "P" (alg [] [] [] [.num 2])] [.num 0])] [.num 0]), privateProp "A" (.alias none [] [] ((.dotCall (.resolve "Mid") "Algorithm" none)))] [.resolve "P"]))
#guard obs hp_43x == "err duplicateProperty"
#guard errorObs hp_43x == .matched (some { kind := "duplicateProperty", names := ["E"], counts := [] })
#guard cacheEntries hp_43x "A" == some 0
#guard cacheEntries hp_43x "P" == some 0
#guard cacheTotal hp_43x == some 0
#guard heldPlanEvents hp_43x == some []

-- HP-43y: duplicate name under an open target no lookup consults: open Mid.D over two Ds refuses D (formerly 5)
def hp_43y : Expr :=
  (.algorithmExpr (alg [] [(.dotCall (.resolve "Mid") "D" none)] [privateProp "Mid" (alg [] [] [publicProp "D" (alg [] [] [publicProp "P" (alg [] [] [] [.num 1])] [.num 0]), publicProp "D" (alg [] [] [publicProp "P" (alg [] [] [] [.num 2])] [.num 0])] [.num 0])] [.num 5]))
#guard obs hp_43y == "err duplicateProperty"
#guard errorObs hp_43y == .matched (some { kind := "duplicateProperty", names := ["D"], counts := [] })
#guard cacheEntries hp_43y "D" == some 0
#guard cacheEntries hp_43y "P" == some 0
#guard cacheTotal hp_43y == some 0
#guard heldPlanEvents hp_43y == some []

-- HP-43z: duplicate name under an open target behind an own declaration: an own P = 7 is read before the opens, and the two Ds refuse D (formerly 7)
def hp_43z : Expr :=
  (.algorithmExpr (alg [] [(.dotCall (.resolve "Mid") "D" none)] [privateProp "Mid" (alg [] [] [publicProp "D" (alg [] [] [publicProp "P" (alg [] [] [] [.num 1])] [.num 0]), publicProp "D" (alg [] [] [publicProp "P" (alg [] [] [] [.num 2])] [.num 0])] [.num 0]), privateProp "P" (alg [] [] [] [.num 7])] [.resolve "P"]))
#guard obs hp_43z == "err duplicateProperty"
#guard errorObs hp_43z == .matched (some { kind := "duplicateProperty", names := ["D"], counts := [] })
#guard cacheEntries hp_43z "D" == some 0
#guard cacheEntries hp_43z "P" == some 0
#guard cacheTotal hp_43z == some 0
#guard heldPlanEvents hp_43z == some []

-- HP-43aa: duplicate name beside a miss: A = Mid.D / open A over two Es refuses E (formerly the crossed missing D, illegalInEval)
def hp_43aa : Expr :=
  (.algorithmExpr (alg [] [.resolve "A"] [privateProp "Mid" (alg [] [] [publicProp "E" (alg [] [] [publicProp "P" (alg [] [] [] [.num 1])] [.num 0]), publicProp "E" (alg [] [] [publicProp "P" (alg [] [] [] [.num 2])] [.num 0])] [.num 0]), privateProp "A" (.alias none [] [] ((.dotCall (.resolve "Mid") "D" none)))] [.resolve "P"]))
#guard obs hp_43aa == "err duplicateProperty"
#guard errorObs hp_43aa == .matched (some { kind := "duplicateProperty", names := ["E"], counts := [] })
#guard cacheEntries hp_43aa "A" == some 0
#guard cacheEntries hp_43aa "D" == some 0
#guard cacheEntries hp_43aa "E" == some 0
#guard cacheEntries hp_43aa "P" == some 0
#guard cacheTotal hp_43aa == some 0
#guard heldPlanEvents hp_43aa == some []

-- KL-07 acceptance (HP-17a / HP-17b): both values have the neutral text ok raw=L['a', 'b'] n=1,
-- pinned above, but different kl-struct-v1 identities: neither Lean value has the other's.
#guard structural hp_17a != some "kl-struct-v1:2:t6:a', 'bl1:0,;"
#guard structural hp_17b != some "kl-struct-v1:3:t1:at1:bl2:0,1,;"

-- R-1 admission evidence (HP-22t): its openConsumptions guard compares the C# trace step by step;
-- each list below differs from that trace by one mutation of distinct steps, and Lean's trace is none of them.
-- the second target's Bin step dropped
#guard openConsumptions hp_22t != some ["A|G|L|exported@|L:Box.Sub[captured(y)]@0;L:Box.Sub.Bin[captured(y)]@0;M:Box.Sub[captured(y)]@0;N:Box.Sub[captured(y)]@0;N:Box.Sub.Bin[captured(y)]@0"]
-- the first walk's two steps reordered
#guard openConsumptions hp_22t != some ["A|G|L|exported@|L:Box.Sub.Bin[captured(y)]@0;L:Box.Sub[captured(y)]@0;M:Box.Sub[captured(y)]@0;M:Box.Sub.Bin[captured(y)]@0;N:Box.Sub[captured(y)]@0;N:Box.Sub.Bin[captured(y)]@0"]
-- the first walk's Bin step and the second target's Sub step reordered
#guard openConsumptions hp_22t != some ["A|G|L|exported@|L:Box.Sub[captured(y)]@0;M:Box.Sub[captured(y)]@0;L:Box.Sub.Bin[captured(y)]@0;M:Box.Sub.Bin[captured(y)]@0;N:Box.Sub[captured(y)]@0;N:Box.Sub.Bin[captured(y)]@0"]
-- the replayed ranges collapsed to the walk they repeat
#guard openConsumptions hp_22t != some ["A|G|L|exported@|L:Box.Sub[captured(y)]@0;L:Box.Sub.Bin[captured(y)]@0"]

-- R-1 admission evidence (HP-22v): its openConsumptions guard compares the C# trace step by step;
-- each list below differs from that trace by one mutation of distinct steps, and Lean's trace is none of them.
-- the two consulted levels' steps reordered
#guard openConsumptions hp_22v != some ["A|G|Other|exported@|Box.Sub:Box.Sub[captured(y)]@0;Lib.Sub:Lib.Sub[captured(z)]@1"]
-- the outer consulted level's step dropped
#guard openConsumptions hp_22v != some ["A|G|Other|exported@|Lib.Sub:Lib.Sub[captured(z)]@1"]

-- Dropping one lookup or attaching its selection to the other occurrence must fail.
#guard openConsumptions hp_22y != some ["A|G|Box.Sub|exported@|Box.Sub:Box.Sub[captured(y)]@0", "B|K|Other|exported@|Box.Sub:Box.Sub[captured(y)]@1", "A|G|Box.Sub|exported@|Box.Sub:Box.Sub[captured(y)]@1"]
#guard openConsumptions hp_22y != some ["A|G|Box.Sub|exported@|Box.Sub:Box.Sub[captured(y)]@0", "B|K|Other|exported@|Box.Sub:Box.Sub[captured(y)]@0", "B|K|Other|exported@|Box.Sub:Box.Sub[captured(y)]@1", "A|G|Box.Sub|exported@|Box.Sub:Box.Sub[captured(y)]@1"]

-- R-1 admission evidence at the receiver site (HP-24d): its openReceiverConsumptions guard compares the C# trace
-- lookup by lookup; each list below differs from it by one mutation, and Lean's trace is none of them.
-- the two receivers' lookups in their links' written order
#guard openReceiverConsumptions hp_24d != some ["A|Mk|Box.Sub|exported@|Lib.Inner:Lib.Inner[captured(k)]@1;Box.Sub:Box.Sub[captured(y)]@0", "A|Mk2|Lib.Inner|exported@|Lib.Inner:Lib.Inner[captured(k)]@1"]
-- the first receiver's lookup dropped
#guard openReceiverConsumptions hp_24d != some ["A|Mk|Box.Sub|exported@|Lib.Inner:Lib.Inner[captured(k)]@1;Box.Sub:Box.Sub[captured(y)]@0"]
-- the second lookup's deciding-level step attributed to the first lookup
#guard openReceiverConsumptions hp_24d != some ["A|Mk2|Lib.Inner|exported@|Lib.Inner:Lib.Inner[captured(k)]@1;Box.Sub:Box.Sub[captured(y)]@0", "A|Mk|Box.Sub|exported@|Lib.Inner:Lib.Inner[captured(k)]@1"]
-- the second lookup's two steps reordered
#guard openReceiverConsumptions hp_24d != some ["A|Mk2|Lib.Inner|exported@|Lib.Inner:Lib.Inner[captured(k)]@1", "A|Mk|Box.Sub|exported@|Box.Sub:Box.Sub[captured(y)]@0;Lib.Inner:Lib.Inner[captured(k)]@1"]

-- R-1 admission evidence at the InvocationReceiver site (HP-24k): its guard compares the C# trace lookup by lookup;
-- each list below differs from it by one mutation, and Lean's trace is none of them.
-- the two receivers' lookups in their plans' written order
#guard openInvocationReceiverConsumptions hp_24k != some ["A|Mk|Box.Sub|exported@|Lib.Inner:Lib.Inner[captured(k)]@1;Box.Sub:Box.Sub[captured(y)]@0", "A|Mk2|Lib.Inner|exported@|Lib.Inner:Lib.Inner[captured(k)]@1"]
-- the first receiver's lookup dropped
#guard openInvocationReceiverConsumptions hp_24k != some ["A|Mk|Box.Sub|exported@|Lib.Inner:Lib.Inner[captured(k)]@1;Box.Sub:Box.Sub[captured(y)]@0"]
-- the second lookup's deciding-level step attributed to the first lookup
#guard openInvocationReceiverConsumptions hp_24k != some ["A|Mk2|Lib.Inner|exported@|Lib.Inner:Lib.Inner[captured(k)]@1;Box.Sub:Box.Sub[captured(y)]@0", "A|Mk|Box.Sub|exported@|Lib.Inner:Lib.Inner[captured(k)]@1"]
-- the second lookup's two steps reordered
#guard openInvocationReceiverConsumptions hp_24k != some ["A|Mk2|Lib.Inner|exported@|Lib.Inner:Lib.Inner[captured(k)]@1", "A|Mk|Box.Sub|exported@|Box.Sub:Box.Sub[captured(y)]@0;Lib.Inner:Lib.Inner[captured(k)]@1"]

-- R-1 admission evidence at the InvocationReceiver site (HP-24l): its guard compares the C# trace lookup by lookup;
-- each list below differs from it by one mutation, and Lean's trace is none of them.
-- one of the first activation's two equal lookups dropped (a collapsed repeat)
#guard openInvocationReceiverConsumptions hp_24l != some ["A|Mk|Box.Sub|exported@|Box.Sub:Box.Sub[captured(y)]@0", "A|Mk|Box.Sub|exported@|Box.Sub:Box.Sub[captured(y)]@1", "A|Mk|Box.Sub|exported@|Box.Sub:Box.Sub[captured(y)]@1"]
-- the two activations' lookups interleaved
#guard openInvocationReceiverConsumptions hp_24l != some ["A|Mk|Box.Sub|exported@|Box.Sub:Box.Sub[captured(y)]@0", "A|Mk|Box.Sub|exported@|Box.Sub:Box.Sub[captured(y)]@1", "A|Mk|Box.Sub|exported@|Box.Sub:Box.Sub[captured(y)]@0", "A|Mk|Box.Sub|exported@|Box.Sub:Box.Sub[captured(y)]@1"]

-- R-1 admission evidence at the ReceiverHead site (HP-24q): its guard compares the C# trace lookup by lookup;
-- each list below differs from it by one mutation, and Lean's trace is none of them.
-- the two receivers' head lookups in their links' written order
#guard openReceiverHeadConsumptions hp_24q != some ["A|Box|Lib.Sub|exported@|Pkg.Inner:Pkg.Inner[captured(k)]@1;Lib.Sub:Lib.Sub[captured(y)]@0", "A|Kit|Pkg.Inner|exported@|Pkg.Inner:Pkg.Inner[captured(k)]@1"]
-- the first receiver's head lookup dropped
#guard openReceiverHeadConsumptions hp_24q != some ["A|Box|Lib.Sub|exported@|Pkg.Inner:Pkg.Inner[captured(k)]@1;Lib.Sub:Lib.Sub[captured(y)]@0"]
-- the second lookup's deciding-level step attributed to the first lookup
#guard openReceiverHeadConsumptions hp_24q != some ["A|Kit|Pkg.Inner|exported@|Pkg.Inner:Pkg.Inner[captured(k)]@1;Lib.Sub:Lib.Sub[captured(y)]@0", "A|Box|Lib.Sub|exported@|Pkg.Inner:Pkg.Inner[captured(k)]@1"]
-- the second lookup's two steps reordered
#guard openReceiverHeadConsumptions hp_24q != some ["A|Kit|Pkg.Inner|exported@|Pkg.Inner:Pkg.Inner[captured(k)]@1", "A|Box|Lib.Sub|exported@|Lib.Sub:Lib.Sub[captured(y)]@0;Pkg.Inner:Pkg.Inner[captured(k)]@1"]

-- R-1 admission evidence at the ReceiverHead site (HP-24r): its guard compares the C# trace lookup by lookup;
-- each list below differs from it by one mutation, and Lean's trace is none of them.
-- one of the two equal head lookups dropped (a collapsed repeat)
#guard openReceiverHeadConsumptions hp_24r != some ["A|Box|Lib.Sub|exported@|Pkg.Inner:Pkg.Inner[captured(k)]@1;Lib.Sub:Lib.Sub[captured(y)]@0"]

-- R-1 admission evidence at the ReceiverHead site (HP-26c): its guard compares the C# trace lookup by lookup;
-- each list below differs from it by one mutation, and Lean's trace is none of them.
-- the two prefixed receivers' head lookups in their links' written order
#guard openReceiverHeadConsumptions hp_26c != some ["A|Lib|Pkg.Sub|exported@|Lib2.Inner:Lib2.Inner[captured(k)]@1;Pkg.Sub:Pkg.Sub[captured(y)]@0", "A|Kit|Lib2.Inner|exported@|Lib2.Inner:Lib2.Inner[captured(k)]@1"]
-- the second lookup's deciding-level step attributed to the first lookup
#guard openReceiverHeadConsumptions hp_26c != some ["A|Kit|Lib2.Inner|exported@|Lib2.Inner:Lib2.Inner[captured(k)]@1;Pkg.Sub:Pkg.Sub[captured(y)]@0", "A|Lib|Pkg.Sub|exported@|Lib2.Inner:Lib2.Inner[captured(k)]@1"]

-- R-1 admission evidence at the ReceiverHead site (HP-26d): its guard compares the C# trace lookup by lookup;
-- each list below differs from it by one mutation, and Lean's trace is none of them.
-- one of the two equal prefixed head lookups dropped (a collapsed repeat)
#guard openReceiverHeadConsumptions hp_26d != some ["A|Lib|Pkg.Sub|exported@|Lib2.Inner:Lib2.Inner[captured(k)]@1;Pkg.Sub:Pkg.Sub[captured(y)]@0"]

-- R-1 admission evidence at the InvocationReceiver site (HP-26g): its guard compares the C# trace lookup by lookup;
-- each list below differs from it by one mutation, and Lean's trace is none of them.
-- the two dotted-call receivers' lookups in their plans' written order
#guard openInvocationReceiverConsumptions hp_26g != some ["A|Box|Lib.Sub|exported@|Pkg.Inner:Pkg.Inner[captured(k)]@1;Lib.Sub:Lib.Sub[captured(y)]@0", "A|Kit|Pkg.Inner|exported@|Pkg.Inner:Pkg.Inner[captured(k)]@1"]
-- the second lookup's two steps reordered
#guard openInvocationReceiverConsumptions hp_26g != some ["A|Kit|Pkg.Inner|exported@|Pkg.Inner:Pkg.Inner[captured(k)]@1", "A|Box|Lib.Sub|exported@|Lib.Sub:Lib.Sub[captured(y)]@0;Pkg.Inner:Pkg.Inner[captured(k)]@1"]

-- R-1 admission evidence at the InvocationReceiver site (HP-26k): its guard compares the C# trace lookup by lookup;
-- each list below differs from it by one mutation, and Lean's trace is none of them.
-- the name receivers' four lookups in their plans' written order
#guard openInvocationReceiverConsumptions hp_26k != some ["A|R|Lib.Sub|exported@|Pkg.Inner:Pkg.Inner[captured(k)]@1;Lib.Sub:Lib.Sub[captured(y)]@0", "A|R|Lib.Sub|exported@|Pkg.Inner:Pkg.Inner[captured(k)]@1;Lib.Sub:Lib.Sub[captured(y)]@0", "A|R2|Pkg.Inner|exported@|Pkg.Inner:Pkg.Inner[captured(k)]@1", "A|R2|Pkg.Inner|exported@|Pkg.Inner:Pkg.Inner[captured(k)]@1"]
-- the first name receiver's value read dropped (one lookup per receiver)
#guard openInvocationReceiverConsumptions hp_26k != some ["A|R2|Pkg.Inner|exported@|Pkg.Inner:Pkg.Inner[captured(k)]@1", "A|R|Lib.Sub|exported@|Pkg.Inner:Pkg.Inner[captured(k)]@1;Lib.Sub:Lib.Sub[captured(y)]@0", "A|R|Lib.Sub|exported@|Pkg.Inner:Pkg.Inner[captured(k)]@1;Lib.Sub:Lib.Sub[captured(y)]@0"]

-- R-1 admission evidence at the PlainCallCallee site (HP-24f): its guard compares the C# trace lookup by lookup;
-- each list below differs from it by one mutation, and Lean's trace is none of them.
-- the two plain calls' lookups in their cells' allocation order
#guard openPlainCallConsumptions hp_24f != some ["A|G|Box.Sub|exported@|Box.Sub:Box.Sub[captured(y)]@0", "A|H|Box.Sub|exported@|Box.Sub:Box.Sub[captured(y)]@0"]

-- R-1 admission evidence at the PlainCallCallee site (HP-27a): its guard compares the C# trace lookup by lookup;
-- each list below differs from it by one mutation, and Lean's trace is none of them.
-- the three plain calls' lookups in their cells' allocation order G, G, H
#guard openPlainCallConsumptions hp_27a != some ["A|G|Box.Sub|exported@|Box.Sub:Box.Sub[captured(y)]@0", "A|G|Box.Sub|exported@|Box.Sub:Box.Sub[captured(y)]@0", "A|H|Box.Sub|exported@|Box.Sub:Box.Sub[captured(y)]@0"]
-- one of the two equal G lookups dropped (a collapsed repeat)
#guard openPlainCallConsumptions hp_27a != some ["A|G|Box.Sub|exported@|Box.Sub:Box.Sub[captured(y)]@0", "A|H|Box.Sub|exported@|Box.Sub:Box.Sub[captured(y)]@0"]

-- R-1 admission evidence at the PlainRouteHead site (HP-26k): its guard compares the C# trace lookup by lookup;
-- each list below differs from it by one mutation, and Lean's trace is none of them.
-- the two routes' head lookups in their plans' allocation order
#guard openPlainRouteConsumptions hp_26k != some ["A|R|Lib.Sub|exported@|Pkg.Inner:Pkg.Inner[captured(k)]@1;Lib.Sub:Lib.Sub[captured(y)]@0", "A|R2|Pkg.Inner|exported@|Pkg.Inner:Pkg.Inner[captured(k)]@1"]

-- R-1 admission evidence at the PlainRouteHead site (HP-27c): its guard compares the C# trace lookup by lookup;
-- each list below differs from it by one mutation, and Lean's trace is none of them.
-- the three routes' head lookups in their plans' allocation order R, R2, R
#guard openPlainRouteConsumptions hp_27c != some ["A|R|Lib.Sub|exported@|Pkg.Inner:Pkg.Inner[captured(k)]@1;Lib.Sub:Lib.Sub[captured(y)]@0", "A|R2|Pkg.Inner|exported@|Pkg.Inner:Pkg.Inner[captured(k)]@1", "A|R|Lib.Sub|exported@|Pkg.Inner:Pkg.Inner[captured(k)]@1;Lib.Sub:Lib.Sub[captured(y)]@0"]
-- one of the two equal R route lookups dropped (a collapsed repeat)
#guard openPlainRouteConsumptions hp_27c != some ["A|R2|Pkg.Inner|exported@|Pkg.Inner:Pkg.Inner[captured(k)]@1", "A|R|Lib.Sub|exported@|Pkg.Inner:Pkg.Inner[captured(k)]@1;Lib.Sub:Lib.Sub[captured(y)]@0"]

-- R-1 admission evidence at the PlainRouteHead site (HP-27d): its guard compares the C# trace lookup by lookup;
-- each list below differs from it by one mutation, and Lean's trace is none of them.
-- ordering classifications by the later receiver value demands, R2 then R
#guard openPlainRouteConsumptions hp_27d != some ["A|R2|Pkg.Inner|exported@|Pkg.Inner:Pkg.Inner[captured(k)]@1", "A|R|Lib.Sub|exported@|Pkg.Inner:Pkg.Inner[captured(k)]@1;Lib.Sub:Lib.Sub[captured(y)]@0"]

-- R-1 admission evidence at the InvokeCallee site (HP-28a): its guard compares the C# trace lookup by lookup;
-- each list below differs from it by one mutation, and Lean's trace is none of them.
-- the two executions collapsed into one read
#guard openInvokeCalleeConsumptions hp_28a != some ["A|G|Box.Sub|exported@|Box.Sub:Box.Sub[captured(y)]@0"]
-- an execution counted twice
#guard openInvokeCalleeConsumptions hp_28a != some ["A|G|Box.Sub|exported@|Box.Sub:Box.Sub[captured(y)]@0", "A|G|Box.Sub|exported@|Box.Sub:Box.Sub[captured(y)]@0", "A|G|Box.Sub|exported@|Box.Sub:Box.Sub[captured(y)]@0"]

-- R-1 admission evidence at the InvokeCallee site (HP-28c): its guard compares the C# trace lookup by lookup;
-- each list below differs from it by one mutation, and Lean's trace is none of them.
-- the executions grouped by plan, G, G, H
#guard openInvokeCalleeConsumptions hp_28c != some ["A|G|Box.Sub|exported@|Box.Sub:Box.Sub[captured(y)]@0", "A|G|Box.Sub|exported@|Box.Sub:Box.Sub[captured(y)]@0", "A|H|Box.Sub|exported@|Box.Sub:Box.Sub[captured(y)]@0"]
-- the last execution dropped (one read per plan)
#guard openInvokeCalleeConsumptions hp_28c != some ["A|G|Box.Sub|exported@|Box.Sub:Box.Sub[captured(y)]@0", "A|H|Box.Sub|exported@|Box.Sub:Box.Sub[captured(y)]@0"]
-- the first execution counted twice
#guard openInvokeCalleeConsumptions hp_28c != some ["A|G|Box.Sub|exported@|Box.Sub:Box.Sub[captured(y)]@0", "A|G|Box.Sub|exported@|Box.Sub:Box.Sub[captured(y)]@0", "A|H|Box.Sub|exported@|Box.Sub:Box.Sub[captured(y)]@0", "A|G|Box.Sub|exported@|Box.Sub:Box.Sub[captured(y)]@0"]

-- R-1 receiver heads (HP-24o): every receiver takes the member route, whose execution selects the member path again
-- and consumes each head's selection a second time (openReceiverHeadRepeats, compared above). A member route that
-- reused its classification's member would repeat nothing, which Lean's trace is not.
#guard openReceiverHeadRepeats hp_24o != some []

-- R-1 receiver heads (HP-24q): every receiver takes the member route, whose execution selects the member path again
-- and consumes each head's selection a second time (openReceiverHeadRepeats, compared above). A member route that
-- reused its classification's member would repeat nothing, which Lean's trace is not.
#guard openReceiverHeadRepeats hp_24q != some []

-- R-1 receiver heads (HP-24r): every receiver takes the member route, whose execution selects the member path again
-- and consumes each head's selection a second time (openReceiverHeadRepeats, compared above). A member route that
-- reused its classification's member would repeat nothing, which Lean's trace is not.
#guard openReceiverHeadRepeats hp_24r != some []

-- R-1 receiver heads (HP-26a): every receiver takes the member route, whose execution selects the member path again
-- and consumes each head's selection a second time (openReceiverHeadRepeats, compared above). A member route that
-- reused its classification's member would repeat nothing, which Lean's trace is not.
#guard openReceiverHeadRepeats hp_26a != some []

-- R-1 receiver heads (HP-26c): every receiver takes the member route, whose execution selects the member path again
-- and consumes each head's selection a second time (openReceiverHeadRepeats, compared above). A member route that
-- reused its classification's member would repeat nothing, which Lean's trace is not.
#guard openReceiverHeadRepeats hp_26c != some []

-- R-1 receiver heads (HP-26d): every receiver takes the member route, whose execution selects the member path again
-- and consumes each head's selection a second time (openReceiverHeadRepeats, compared above). A member route that
-- reused its classification's member would repeat nothing, which Lean's trace is not.
#guard openReceiverHeadRepeats hp_26d != some []

-- R-1 PlainCallCallee demand order (HP-24f), LEAN ONLY: the final heap holds the compared cells in allocation order G, H;
-- the compared trace follows the demand order H, G, which the breakpoint replays observe.
#guard openPlainCallOrder hp_24f == some ["G", "H"]
#guard openPlainCallOrder hp_24f != some ["H", "G"]

-- R-1 PlainCallCallee demand order (HP-27a), LEAN ONLY: the final heap holds the compared cells in allocation order G, G, H;
-- the compared trace follows the demand order G, H, G, which the breakpoint replays observe.
#guard openPlainCallOrder hp_27a == some ["G", "G", "H"]
#guard openPlainCallOrder hp_27a != some ["G", "H", "G"]

-- R-1 PlainRouteHead demand order (HP-26k), LEAN ONLY: the final heap holds the compared cells in allocation order R, R2;
-- the compared trace follows the demand order R2, R, which the breakpoint replays observe.
#guard openPlainRouteOrder hp_26k == some ["R", "R2"]
#guard openPlainRouteOrder hp_26k != some ["R2", "R"]

-- R-1 PlainRouteHead demand order (HP-27c), LEAN ONLY: the final heap holds the compared cells in allocation order R, R2, R;
-- the compared trace follows the demand order R2, R, R, which the breakpoint replays observe.
#guard openPlainRouteOrder hp_27c == some ["R", "R2", "R"]
#guard openPlainRouteOrder hp_27c != some ["R2", "R", "R"]

-- R-1 held plan events: each list below differs from a witness's heldPlanEvents trace, or from its
-- heldPlanConsumptions evidence, by one mutation, and Lean's list is none of them.
-- HP-25o: the late execution attached
#guard heldPlanEvents hp_25o != some ["Box.Mk#1 route attached ok [P=1]", "Box.Mk#1 exec attached refused Mk [P=1]"]
-- HP-25o: the late execution admitted (the route's admission reused)
#guard heldPlanEvents hp_25o != some ["Box.Mk#1 route attached ok [P=1]", "Box.Mk#1 exec served ok [P=1]"]
-- HP-25o: no execution selects the member again
#guard heldPlanEvents hp_25o != some ["Box.Mk#1 route attached ok [P=1]"]
-- HP-25o: P not yet published at the execution
#guard heldPlanEvents hp_25o != some ["Box.Mk#1 route attached ok [P=1]", "Box.Mk#1 exec served refused Mk []"]
-- HP-25p: the first selection attached
#guard heldPlanEvents hp_25p != some ["Box.Mk#1 route attached refused Mk [P=1]"]
-- HP-25c: the execution before the callee projection
#guard heldPlanEvents hp_25c != some ["Box.Mk#1 route attached ok [P=1]", "Box.Mk#1 exec served refused Sub [P=1]", "Box.Mk#1 callee attached ok [P=1]"]
-- HP-25t: one execution per plan, not per invocation
#guard heldPlanEvents hp_25t != some ["Box.Mk#1 route attached ok [P=1]", "Box.Mk#1 exec served refused Sub [P=1]"]
-- HP-25t: the second execution refused at the member, not at the open's step
#guard heldPlanEvents hp_25t != some ["Box.Mk#1 route attached ok [P=1]", "Box.Mk#1 exec attached ok [P=1]", "Box.Mk#1 exec served refused Mk [P=1]"]
-- HP-25v: the two plans merged into one (attributed by path text)
#guard heldPlanEvents hp_25v != some ["Box.Mk#1 route attached ok [P=1]", "Box.Mk#1 route attached ok [P=1]", "Box.Mk#1 exec attached ok [P=1]", "Box.Mk#1 exec served refused Mk [P=1]"]
-- HP-25v: the two executions attributed to each other's plans
#guard heldPlanEvents hp_25v != some ["Box.Mk#1 route attached ok [P=1]", "Box.Mk#2 route attached ok [P=1]", "Box.Mk#1 exec attached ok [P=1]", "Box.Mk#2 exec served refused Mk [P=1]"]
-- HP-25c: the callee projection's consumption left out
#guard heldPlanConsumptions hp_25c != some ["Box.Mk#1 route|A|Box|Lib.Sub|exported@|Lib.Sub:Lib.Sub[captured(y)]@0", "Box.Mk#1 exec|A|Box|Lib.Sub|exported@|Lib.Sub:Lib.Sub[captured(y)]@0"]
-- HP-25t: one consumption per plan, not per execution
#guard heldPlanConsumptions hp_25t != some ["Box.Mk#1 route|A|Box|Lib.Sub|exported@|Lib.Sub:Lib.Sub[captured(y)]@0", "Box.Mk#1 exec|A|Box|Lib.Sub|exported@|Lib.Sub:Lib.Sub[captured(y)]@0"]
-- HP-25w: the second plan's consumptions attributed to the first
#guard heldPlanConsumptions hp_25w != some ["Box.Mk#1 route|A|Box|Lib.Sub|exported@|Lib.Sub:Lib.Sub[captured(y)]@0", "Box.Mk#1 route|A|Box|Lib.Sub|exported@|Lib.Sub:Lib.Sub[captured(y)]@0", "Box.Mk#1 exec|A|Box|Lib.Sub|exported@|Lib.Sub:Lib.Sub[captured(y)]@0", "Box.Mk#1 exec|A|Box|Lib.Sub|exported@|Lib.Sub:Lib.Sub[captured(y)]@0"]
-- HP-25w: the executions' consumptions left out
#guard heldPlanConsumptions hp_25w != some ["Box.Mk#1 route|A|Box|Lib.Sub|exported@|Lib.Sub:Lib.Sub[captured(y)]@0", "Box.Mk#2 route|A|Box|Lib.Sub|exported@|Lib.Sub:Lib.Sub[captured(y)]@0"]

/--
Machine-checked comparable partition count: the id list is built by the loop that emits the guards
above, while the expected total is computed independently from the corpus partition.
-/
def comparableCaseIds : List String := [
  "HP-01a",
  "HP-01b",
  "HP-01c",
  "HP-01d",
  "HP-02a",
  "HP-02b",
  "HP-02c",
  "HP-02d",
  "HP-02e",
  "HP-02f",
  "HP-03a",
  "HP-03b",
  "HP-03c",
  "HP-03d",
  "HP-03e",
  "HP-04a",
  "HP-04b",
  "HP-04c",
  "HP-05a",
  "HP-05b",
  "HP-05c",
  "HP-05d",
  "HP-05e",
  "HP-05f",
  "HP-05g",
  "HP-05h",
  "HP-05i",
  "HP-05j",
  "HP-05k",
  "HP-06a",
  "HP-06b",
  "HP-06c",
  "HP-06d",
  "HP-07a",
  "HP-07b",
  "HP-08a",
  "HP-08b",
  "HP-08c",
  "HP-08d",
  "HP-08e",
  "HP-08f",
  "HP-08g",
  "HP-08h",
  "HP-08i",
  "HP-08j",
  "HP-08k",
  "HP-09a",
  "HP-09b",
  "HP-09c",
  "HP-09d",
  "HP-10a",
  "HP-10b",
  "HP-10c",
  "HP-10d",
  "HP-10e",
  "HP-10f",
  "HP-10g",
  "HP-10h",
  "HP-10i",
  "HP-11a",
  "HP-11b",
  "HP-11c",
  "HP-11d",
  "HP-11e",
  "HP-12a",
  "HP-12b",
  "HP-12c",
  "HP-12d",
  "HP-13a",
  "HP-13b",
  "HP-13c",
  "HP-13d",
  "HP-13e",
  "HP-13f",
  "HP-13g",
  "HP-13h",
  "HP-13i",
  "HP-13j",
  "HP-13k",
  "HP-13l",
  "HP-13m",
  "HP-14a",
  "HP-14b",
  "HP-14c",
  "HP-14d",
  "HP-14e",
  "HP-14f",
  "HP-14g",
  "HP-14h",
  "HP-14i",
  "HP-14j",
  "HP-14k",
  "HP-14l",
  "HP-14m",
  "HP-14n",
  "HP-14o",
  "HP-14p",
  "HP-14q",
  "HP-14r",
  "HP-14s",
  "HP-14t",
  "HP-14u",
  "HP-14v",
  "HP-15a",
  "HP-15b",
  "HP-15c",
  "HP-15d",
  "HP-15e",
  "HP-15f",
  "HP-15g",
  "HP-15h",
  "HP-15i",
  "HP-15j",
  "HP-16a",
  "HP-16b",
  "HP-16c",
  "HP-17a",
  "HP-17b",
  "HP-18a",
  "HP-18b",
  "HP-18c",
  "HP-18d",
  "HP-18e",
  "HP-18f",
  "HP-18g",
  "HP-18h",
  "HP-18i",
  "HP-18j",
  "HP-18k",
  "HP-18l",
  "HP-18m",
  "HP-18n",
  "HP-18o",
  "HP-18p",
  "HP-18q",
  "HP-18r",
  "HP-18s",
  "HP-18t",
  "HP-18u",
  "HP-19a",
  "HP-19b",
  "HP-19c",
  "HP-19d",
  "HP-19e",
  "HP-19f",
  "HP-19g",
  "HP-19h",
  "HP-19i",
  "HP-19j",
  "HP-19k",
  "HP-19l",
  "HP-19m",
  "HP-19n",
  "HP-19o",
  "HP-19p",
  "HP-19q",
  "HP-19r",
  "HP-19s",
  "HP-19t",
  "HP-19u",
  "HP-19v",
  "HP-19w",
  "HP-19x",
  "HP-19y",
  "HP-19z",
  "HP-20a",
  "HP-20b",
  "HP-20c",
  "HP-20d",
  "HP-20e",
  "HP-20f",
  "HP-20g",
  "HP-20h",
  "HP-20i",
  "HP-22a",
  "HP-22b",
  "HP-22c",
  "HP-22d",
  "HP-22e",
  "HP-22f",
  "HP-22g",
  "HP-22h",
  "HP-22i",
  "HP-22j",
  "HP-22k",
  "HP-22l",
  "HP-22m",
  "HP-22n",
  "HP-22o",
  "HP-22p",
  "HP-22q",
  "HP-22r",
  "HP-22s",
  "HP-22t",
  "HP-22u",
  "HP-22v",
  "HP-22w",
  "HP-22x",
  "HP-22y",
  "HP-22z",
  "HP-21a",
  "HP-23a",
  "HP-23b",
  "HP-23c",
  "HP-23d",
  "HP-23e",
  "HP-23f",
  "HP-23g",
  "HP-23h",
  "HP-23i",
  "HP-23j",
  "HP-23k",
  "HP-23l",
  "HP-23n",
  "HP-23m",
  "HP-24a",
  "HP-24b",
  "HP-24c",
  "HP-24d",
  "HP-24e",
  "HP-24f",
  "HP-24g",
  "HP-24h",
  "HP-24i",
  "HP-24j",
  "HP-24k",
  "HP-24l",
  "HP-24m",
  "HP-24n",
  "HP-24o",
  "HP-24p",
  "HP-24q",
  "HP-24r",
  "HP-25a",
  "HP-25b",
  "HP-25c",
  "HP-25d",
  "HP-25e",
  "HP-25f",
  "HP-25g",
  "HP-25h",
  "HP-25i",
  "HP-25j",
  "HP-25k",
  "HP-25l",
  "HP-25m",
  "HP-25n",
  "HP-25o",
  "HP-25p",
  "HP-25q",
  "HP-25r",
  "HP-25s",
  "HP-25t",
  "HP-25u",
  "HP-25v",
  "HP-25w",
  "HP-25x",
  "HP-26a",
  "HP-26b",
  "HP-26c",
  "HP-26d",
  "HP-26e",
  "HP-26f",
  "HP-26g",
  "HP-26h",
  "HP-26i",
  "HP-26j",
  "HP-26k",
  "HP-26l",
  "HP-27a",
  "HP-27b",
  "HP-27c",
  "HP-27d",
  "HP-28a",
  "HP-28b",
  "HP-28c",
  "HP-28d",
  "HP-28e",
  "HP-28f",
  "HP-28g",
  "HP-28h",
  "HP-29a",
  "HP-29b",
  "HP-29c",
  "HP-30a",
  "HP-30b",
  "HP-30c",
  "HP-31a",
  "HP-31b",
  "HP-31c",
  "HP-31d",
  "HP-32a",
  "HP-32b",
  "HP-32c",
  "HP-32d",
  "HP-32e",
  "HP-32f",
  "HP-32g",
  "HP-32h",
  "HP-32i",
  "HP-33a",
  "HP-33b",
  "HP-33c",
  "HP-33d",
  "HP-33e",
  "HP-33f",
  "HP-33g",
  "HP-33h",
  "HP-33i",
  "HP-33j",
  "HP-33k",
  "HP-33l",
  "HP-33m",
  "HP-33n",
  "HP-33o",
  "HP-34a",
  "HP-34c",
  "HP-34e",
  "HP-34g",
  "HP-34i",
  "HP-34k",
  "HP-34m",
  "HP-34o",
  "HP-34q",
  "HP-34b",
  "HP-34d",
  "HP-34f",
  "HP-34h",
  "HP-34j",
  "HP-34l",
  "HP-34n",
  "HP-34p",
  "HP-34r",
  "HP-34s",
  "HP-34t",
  "HP-34u",
  "HP-34v",
  "HP-34w",
  "HP-34x",
  "HP-34y",
  "HP-34z",
  "HP-35a",
  "HP-35b",
  "HP-35c",
  "HP-35d",
  "HP-35e",
  "HP-35f",
  "HP-35g",
  "HP-35h",
  "HP-35i",
  "HP-35j",
  "HP-35k",
  "HP-35l",
  "HP-35m",
  "HP-35n",
  "HP-36a",
  "HP-36b",
  "HP-36c",
  "HP-36d",
  "HP-36e",
  "HP-36f",
  "HP-36g",
  "HP-36h",
  "HP-36i",
  "HP-36j",
  "HP-36k",
  "HP-36l",
  "HP-36m",
  "HP-36n",
  "HP-36o",
  "HP-36p",
  "HP-36q",
  "HP-36r",
  "HP-36s",
  "HP-36t",
  "HP-36u",
  "HP-36v",
  "HP-37a",
  "HP-37b",
  "HP-37c",
  "HP-37d",
  "HP-37e",
  "HP-37f",
  "HP-37g",
  "HP-37h",
  "HP-37i",
  "HP-37j",
  "HP-37k",
  "HP-37l",
  "HP-37m",
  "HP-37n",
  "HP-37o",
  "HP-37p",
  "HP-37q",
  "HP-38a",
  "HP-38b",
  "HP-38c",
  "HP-38d",
  "HP-38e",
  "HP-38f",
  "HP-38g",
  "HP-38h",
  "HP-38i",
  "HP-38j",
  "HP-38k",
  "HP-38l",
  "HP-38m",
  "HP-39a",
  "HP-39b",
  "HP-39c",
  "HP-40a",
  "HP-40b",
  "HP-40c",
  "HP-40d",
  "HP-40e",
  "HP-40f",
  "HP-40g",
  "HP-40h",
  "HP-40i",
  "HP-40j",
  "HP-40k",
  "HP-40l",
  "HP-40m",
  "HP-40n",
  "HP-40o",
  "HP-40p",
  "HP-40q",
  "HP-41a",
  "HP-41b",
  "HP-41c",
  "HP-42a",
  "HP-42b",
  "HP-42c",
  "HP-42d",
  "HP-42e",
  "HP-42f",
  "HP-42g",
  "HP-42h",
  "HP-42i",
  "HP-42j",
  "HP-42k",
  "HP-42l",
  "HP-42m",
  "HP-43a",
  "HP-43b",
  "HP-43c",
  "HP-43d",
  "HP-43e",
  "HP-43f",
  "HP-43g",
  "HP-43h",
  "HP-43i",
  "HP-43j",
  "HP-43k",
  "HP-43l",
  "HP-43m",
  "HP-43n",
  "HP-43o",
  "HP-43p",
  "HP-43q",
  "HP-43r",
  "HP-43s",
  "HP-43t",
  "HP-43u",
  "HP-43v",
  "HP-43w",
  "HP-43x",
  "HP-43y",
  "HP-43z",
  "HP-43aa"
]
#guard comparableCaseIds.length == 470

/--
Machine-checked known-divergence partition count (each reviewed case pinned on both sides).
-/
def divergentCaseIds : List String := [

]
#guard divergentCaseIds.length == 0

-- 470 comparable cases, 0 known divergences.
end HostParentDifferential
