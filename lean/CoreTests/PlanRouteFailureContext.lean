import KatLang
import CoreTests.Common

--------------------------------------------------------------------------------
-- A failed plan-route classification records nothing (META-S3-4; owner decision
-- of 2026-12-04 aligning C# with this model)
--------------------------------------------------------------------------------
-- `NeedPlan.routeOf` records a route only when its classification succeeds
-- (`routeOf_fresh`, `KatLangArityLaws/InvocationPlan.lean`); a failure propagates
-- with the context of the attempt that met it, and a later route-dependent
-- operation classifies again while the route is unset. Source observes this in the CONTEXT of a
-- classification that re-enters the same plan: resolving the receiver `T` of the
-- captured `T.count()` projects the link `N.Algorithm`, whose receiver `N` counts
-- `R.Arguments` again while that projection is in flight. The inner attempt meets
-- the bare `demandCycle` (NEED-09), and the outer attempt reports its own failure:
-- the row `N` is `demandCycle` under TWO `.count of R.Arguments` frames. Until
-- 2026-12-05 C# published the inner failure, so its outer attempt returned it with
-- ONE frame; kind, payload and span already agreed.
--
-- The cross-engine table. Each program is the C# elaborated AST of the source in
-- its doc comment, encoded by `LeanAstEncoder`; the C# test class
-- `InvocationRoute/PlanRouteFailureContextTests` renders the C# error of the same
-- source in the same neutral spelling on every C# route (plain, counted generic,
-- optimized, asynchronous and suspending asynchronous), and checks that this file
-- holds the same programs and the same expectations. The neutral tree lists EVERY
-- frame, outermost first — a `call` frame with its callee, a `dotCall` frame with
-- its member and receiver, a `property` frame with its name, any other frame
-- verbatim — then the leaf with its payload. Unlike the shared-payload
-- observations of the differential corpora, it omits nothing.

namespace KatLangTests

section PlanRouteFailureContext
open KatLang

/-- One frame of the neutral tree; nothing is omitted. -/
def prfNeutralFrame (message : String) : String :=
  let callPrefix := "while evaluating call to "
  let dotCallPrefix := "while evaluating dotCall ."
  let propertyPrefix := "while evaluating property "
  if message.startsWith callPrefix then
    "call " ++ (message.drop callPrefix.length).toString
  else if message.startsWith dotCallPrefix then
    "dotCall ." ++ (message.drop dotCallPrefix.length).toString
  else if message.startsWith propertyPrefix then
    "property " ++ (message.drop propertyPrefix.length).toString
  else
    message

/-- The leaf of the neutral tree: the error kind and its payload. -/
def prfNeutralLeaf : Error -> String
  | .demandCycle => "demandCycle"
  | .arityMismatch expected actual => s!"arityMismatch {expected} {actual}"
  | .typeMismatch message => s!"typeMismatch {message}"
  | .notAnAlgorithm description => s!"notAnAlgorithm {description}"
  | other => s!"other {reprStr other}"

/-- The neutral error tree: every frame outermost first, then the leaf. -/
def prfNeutralError : Error -> String
  | .withContext message inner => prfNeutralFrame message ++ " > " ++ prfNeutralError inner
  | leaf => prfNeutralLeaf leaf

/-- The neutral spelling of a value (the language-spec corpus's spelling). -/
partial def prfNeutralResult : Result -> String
  | .atom n => toString n
  | .str s => "'" ++ s ++ "'"
  | .bool b => Result.boolText b
  | .sequenceValue items => "S[" ++ String.intercalate ", " (items.map prfNeutralResult) ++ "]"
  | .listValue items => "L[" ++ String.intercalate ", " (items.map prfNeutralResult) ++ "]"
  -- A run result never holds a call reference (the run boundary refuses it).
  | .callRef _ => "CallReference"
  | .argView _ => "CallReference"
  | .deferred _ => "Deferred"
  | .pendingList _ => "Deferred"

/-- The neutral observation of a program: `ok <value>`, or its neutral error tree. -/
def prfObserve (program : Expr) : String :=
  match runResult program with
  | .ok value => "ok " ++ prfNeutralResult value
  | .error err => prfNeutralError err
  | .incomplete => "incomplete"

/-- `Cap(meta op) = op` / `R = Cap(T.count())` / `N = R.Arguments.count` / `T = N.Algorithm` / `N` -/
def prfNestedCount : Expr :=
  .algorithmExpr (alg [] [] [privateProp "R" (alg [] [] [] [(.call (.resolve "Cap") [(.dotCall (.resolve "T") "count" (some []))])]), privateProp "N" (alg [] [] [] [(.dotCall (.dotCall (.resolve "R") "Arguments" none) "count" none)]), privateProp "T" (.alias none [] [] ((.dotCall (.resolve "N") "Algorithm" none))), privateProp "Cap" (algWithParameters [{ name := "op", kind := .metaRef }] [] [] [.param "op"])] [.resolve "N"])
#guard prfObserve prfNestedCount == "dotCall .count of R.Arguments > dotCall .count of R.Arguments > demandCycle"

/-- `Cap(meta op) = op` / `R = Cap(T.count())` / `N = R.Arguments.count` / `T = N.Algorithm` / `R.Invoke()` -/
def prfNestedCountInvoke : Expr :=
  .algorithmExpr (alg [] [] [privateProp "R" (alg [] [] [] [(.call (.resolve "Cap") [(.dotCall (.resolve "T") "count" (some []))])]), privateProp "N" (alg [] [] [] [(.dotCall (.dotCall (.resolve "R") "Arguments" none) "count" none)]), privateProp "T" (.alias none [] [] ((.dotCall (.resolve "N") "Algorithm" none))), privateProp "Cap" (algWithParameters [{ name := "op", kind := .metaRef }] [] [] [.param "op"])] [(.dotCall (.resolve "R") "Invoke" (some []))])
#guard prfObserve prfNestedCountInvoke == "dotCall .Invoke of R > dotCall .count of T > dotCall .count of R.Arguments > demandCycle"

/-- `Cap(meta op) = op` / `R = Cap(T.count())` / `N = R.Arguments.count` / `T = N.Algorithm` / `R.Arguments == R.Arguments` -/
def prfNestedCountInert : Expr :=
  .algorithmExpr (alg [] [] [privateProp "R" (alg [] [] [] [(.call (.resolve "Cap") [(.dotCall (.resolve "T") "count" (some []))])]), privateProp "N" (alg [] [] [] [(.dotCall (.dotCall (.resolve "R") "Arguments" none) "count" none)]), privateProp "T" (.alias none [] [] ((.dotCall (.resolve "N") "Algorithm" none))), privateProp "Cap" (algWithParameters [{ name := "op", kind := .metaRef }] [] [] [.param "op"])] [(.comparison (.dotCall (.resolve "R") "Arguments" none) [{ op := .eq, operand := (.dotCall (.resolve "R") "Arguments" none) }])])
#guard prfObserve prfNestedCountInert == "ok true"

/-- `Cap(meta op) = op` / `R = Cap(T.count())` / `N = R.Arguments.count` / `T = [1, 2]` / `N, R.Invoke()` -/
def prfNestedCountSuccess : Expr :=
  .algorithmExpr (alg [] [] [privateProp "R" (alg [] [] [] [(.call (.resolve "Cap") [(.dotCall (.resolve "T") "count" (some []))])]), privateProp "N" (alg [] [] [] [(.dotCall (.dotCall (.resolve "R") "Arguments" none) "count" none)]), privateProp "T" (alg [] [] [] [(.listLiteral [.num 1, .num 2])]), privateProp "Cap" (algWithParameters [{ name := "op", kind := .metaRef }] [] [] [.param "op"])] [.resolve "N", (.dotCall (.resolve "R") "Invoke" (some []))])
#guard prfObserve prfNestedCountSuccess == "ok S[1, 2]"

/-- `Cap(meta op) = op` / `G(t, x) = x` / `R = Cap(T.G(1))` / `N = R.Arguments.count` / `T = N.Algorithm` / `N` -/
def prfNestedExtension : Expr :=
  .algorithmExpr (alg [] [] [privateProp "R" (alg [] [] [] [(.call (.resolve "Cap") [(.dotCall (.resolve "T") "G" (some [.num 1]))])]), privateProp "N" (alg [] [] [] [(.dotCall (.dotCall (.resolve "R") "Arguments" none) "count" none)]), privateProp "T" (.alias none [] [] ((.dotCall (.resolve "N") "Algorithm" none))), privateProp "Cap" (algWithParameters [{ name := "op", kind := .metaRef }] [] [] [.param "op"]), privateProp "G" (alg ["t", "x"] [] [] [.param "x"])] [.resolve "N"])
#guard prfObserve prfNestedExtension == "dotCall .count of R.Arguments > dotCall .count of R.Arguments > demandCycle"

/-- `Cap(meta op) = op` / `G(t, x) = x` / `R = Cap(T.G(1))` / `N = R.Arguments.count` / `T = N.Algorithm` / `R.Invoke()` -/
def prfNestedExtensionInvoke : Expr :=
  .algorithmExpr (alg [] [] [privateProp "R" (alg [] [] [] [(.call (.resolve "Cap") [(.dotCall (.resolve "T") "G" (some [.num 1]))])]), privateProp "N" (alg [] [] [] [(.dotCall (.dotCall (.resolve "R") "Arguments" none) "count" none)]), privateProp "T" (.alias none [] [] ((.dotCall (.resolve "N") "Algorithm" none))), privateProp "Cap" (algWithParameters [{ name := "op", kind := .metaRef }] [] [] [.param "op"]), privateProp "G" (alg ["t", "x"] [] [] [.param "x"])] [(.dotCall (.resolve "R") "Invoke" (some []))])
#guard prfObserve prfNestedExtensionInvoke == "dotCall .Invoke of R > dotCall .G of T > dotCall .count of R.Arguments > demandCycle"

/-- `Cap(meta op) = op` / `G(t, x) = x` / `Use(r) = if(r.Arguments.count == 1, r, r)` / `R1 = Cap(T.G(1))` / `R2 = Use(R1)` / `T = R2.Algorithm` / `R1.Arguments.count` -/
def prfThroughCall : Expr :=
  .algorithmExpr (alg [] [] [privateProp "R1" (alg [] [] [] [(.call (.resolve "Cap") [(.dotCall (.resolve "T") "G" (some [.num 1]))])]), privateProp "R2" (alg [] [] [] [(.call (.resolve "Use") [.resolve "R1"])]), privateProp "T" (.alias none [] [] ((.dotCall (.resolve "R2") "Algorithm" none))), privateProp "Cap" (algWithParameters [{ name := "op", kind := .metaRef }] [] [] [.param "op"]), privateProp "G" (alg ["t", "x"] [] [] [.param "x"]), privateProp "Use" (alg ["r"] [] [] [(.call (.resolve "if") [(.comparison (.dotCall (.dotCall (.param "r") "Arguments" none) "count" none) [{ op := .eq, operand := (.num 1) }]), .param "r", .param "r"])])] [(.dotCall (.dotCall (.resolve "R1") "Arguments" none) "count" none)])
#guard prfObserve prfThroughCall == "dotCall .count of R1.Arguments > call Use > call if > dotCall .count of r.Arguments > demandCycle"

/-- `Cap(meta op) = op` / `G(t, x) = x` / `Use(r) = if(r.Arguments.count == 1, r, r)` / `R1 = Cap(T.G(1))` / `R2 = Use(R1)` / `T = R2.Algorithm` / `R1.Invoke()` -/
def prfThroughCallInvoke : Expr :=
  .algorithmExpr (alg [] [] [privateProp "R1" (alg [] [] [] [(.call (.resolve "Cap") [(.dotCall (.resolve "T") "G" (some [.num 1]))])]), privateProp "R2" (alg [] [] [] [(.call (.resolve "Use") [.resolve "R1"])]), privateProp "T" (.alias none [] [] ((.dotCall (.resolve "R2") "Algorithm" none))), privateProp "Cap" (algWithParameters [{ name := "op", kind := .metaRef }] [] [] [.param "op"]), privateProp "G" (alg ["t", "x"] [] [] [.param "x"]), privateProp "Use" (alg ["r"] [] [] [(.call (.resolve "if") [(.comparison (.dotCall (.dotCall (.param "r") "Arguments" none) "count" none) [{ op := .eq, operand := (.num 1) }]), .param "r", .param "r"])])] [(.dotCall (.resolve "R1") "Invoke" (some []))])
#guard prfObserve prfThroughCallInvoke == "dotCall .Invoke of R1 > dotCall .G of T > call Use > call if > dotCall .count of r.Arguments > demandCycle"

/-- `Cap(meta op) = op` / `G(t, x) = x` / `Use(r) = if(r.Arguments.count == 1, r, r)` / `R1 = Cap(T.G(1))` / `R2 = Use(R1)` / `T = R2.Algorithm` / `Id(x) = x` / `Id(T.G(1))` -/
def prfThroughCallSecondPlan : Expr :=
  .algorithmExpr (alg [] [] [privateProp "R1" (alg [] [] [] [(.call (.resolve "Cap") [(.dotCall (.resolve "T") "G" (some [.num 1]))])]), privateProp "R2" (alg [] [] [] [(.call (.resolve "Use") [.resolve "R1"])]), privateProp "T" (.alias none [] [] ((.dotCall (.resolve "R2") "Algorithm" none))), privateProp "Cap" (algWithParameters [{ name := "op", kind := .metaRef }] [] [] [.param "op"]), privateProp "G" (alg ["t", "x"] [] [] [.param "x"]), privateProp "Use" (alg ["r"] [] [] [(.call (.resolve "if") [(.comparison (.dotCall (.dotCall (.param "r") "Arguments" none) "count" none) [{ op := .eq, operand := (.num 1) }]), .param "r", .param "r"])]), privateProp "Id" (alg ["x"] [] [] [.param "x"])] [(.call (.resolve "Id") [(.dotCall (.resolve "T") "G" (some [.num 1]))])])
#guard prfObserve prfThroughCallSecondPlan == "call Id > dotCall .G of T > call Use > call if > dotCall .count of r.Arguments > demandCycle"

/-- `Cap(meta op) = op` / `G(t, x) = x` / `Use(r) = if(r.Arguments.count == 1, r, r)` / `R1 = Cap(T.G(1))` / `R2 = Use(R1)` / `T = R2.Algorithm` / `T(5)` -/
def prfThroughCallDirect : Expr :=
  .algorithmExpr (alg [] [] [privateProp "R1" (alg [] [] [] [(.call (.resolve "Cap") [(.dotCall (.resolve "T") "G" (some [.num 1]))])]), privateProp "R2" (alg [] [] [] [(.call (.resolve "Use") [.resolve "R1"])]), privateProp "T" (.alias none [] [] ((.dotCall (.resolve "R2") "Algorithm" none))), privateProp "Cap" (algWithParameters [{ name := "op", kind := .metaRef }] [] [] [.param "op"]), privateProp "G" (alg ["t", "x"] [] [] [.param "x"]), privateProp "Use" (alg ["r"] [] [] [(.call (.resolve "if") [(.comparison (.dotCall (.dotCall (.param "r") "Arguments" none) "count" none) [{ op := .eq, operand := (.num 1) }]), .param "r", .param "r"])])] [(.call (.resolve "T") [.num 5])])
#guard prfObserve prfThroughCallDirect == "call T > call Use > call if > dotCall .count of r.Arguments > demandCycle"

--------------------------------------------------------------------------------
-- The final heap: a nested failed classification leaves the route unset (December 2026)
--------------------------------------------------------------------------------
-- The state the run ends in (`runResultM`'s state, kept beside the failure): the nested witnesses'
-- ONE plan cell — `T.count()` (`T.G(1)`) — holds NO route and its VALUE was never run, while the
-- successful control records `.extension`. Classifying that plan again from the final heap, with the
-- production classifier, meets the receiver's stored failure — the projection `N.Algorithm` reads `N`'s
-- completed cell — and records nothing on either retry. A successful retry has no known source
-- witness. On that same post-failure heap a failing stand-in records nothing, and a later
-- successful stand-in records its route (`routeOf_fresh`). C# pairs these guards with
-- `PlanRouteFailureContextTests.NestedWitness_EndsWithNoRoute` (the same plan ends with no route, and
-- `Evaluator.PlanRouteOf` after the run fails again and publishes nothing) and with the seam witness
-- `InvocationPlanTests.Route_TemporarilyFailingReceiver_IsClassifiedAgainAfterItCompletes` (a receiver
-- failing in flight, then completing: the next classification publishes).

/-- Only a completed run leaves a heap for subsequent classification. -/
def prfFinalHeap (program : Expr) : Option EvalState :=
  let (outcome, state) := (runResultM program).runState EvalState.empty
  outcome.completed?.map fun _ => state

/-- Find the sole plan by its call shape regardless of where the run allocated it. -/
def prfOnlyPlan (s : EvalState) : Option (Nat × NeedPlan.CallShape) :=
  match (List.range s.needs.size).filterMap (fun a =>
    (NeedPlan.shapeAt? s.needs a).map fun shape => (a, shape)) with
  | [plan] => some plan
  | _ => none

/-- The recorded route and whether the plan's VALUE remains suspended. -/
def prfFinalPlan (program : Expr) : Option (Option PlanRoute × Bool) := do
  let s ← prfFinalHeap program
  let (a, _) ← prfOnlyPlan s
  let cell ← s.needs[a]?
  return (cell.route, cell.state matches .suspended)

/-- Retry the same plan, carrying each attempt's heap into the next. Record the returned outcome and
    the route in the cell after each attempt. A missing plan or cell or an incomplete attempt
    ends the observation without a trace. -/
def prfRetry (program : Expr) (attempts : List (NeedPlan.CallShape → EvalM PlanRoute)) :
    Option (List (Sum String PlanRoute × Option PlanRoute)) := do
  let initial ← prfFinalHeap program
  let mut heap := initial
  let (a, shape) ← prfOnlyPlan heap
  let mut observed := []
  for classify in attempts do
    let (outcome, nextHeap) := (NeedPlan.routeOf classify a shape).runState heap
    let completed ← outcome.completed?
    let cell ← nextHeap.needs[a]?
    let result := match completed with
      | .error err => Sum.inl (prfNeutralError err)
      | .ok route => Sum.inr route
    observed := (result, cell.route) :: observed
    heap := nextHeap
  return observed.reverse

#guard prfFinalPlan prfNestedCount == some (none, true)
#guard (prfFinalPlan prfNestedCountInvoke).map Prod.fst == some none
#guard prfFinalPlan prfNestedExtension == some (none, true)
#guard (prfFinalPlan prfNestedCountSuccess).map Prod.fst == some (some .extension)

def prfStoredFailure : Sum String PlanRoute × Option PlanRoute :=
  (.inl "dotCall .count of R.Arguments > demandCycle", none)

#guard prfRetry prfNestedCount [productionPlanRoute.classify, productionPlanRoute.classify]
  == some [prfStoredFailure, prfStoredFailure]
#guard prfRetry prfNestedExtension [productionPlanRoute.classify] == some [prfStoredFailure]

-- The seam witness's successful member route is Lean's ordinary call route. Check the first failure,
-- the later success, then the retained success when the classifier supplied would fail.
def prfStandInFailure : NeedPlan.CallShape → EvalM PlanRoute := fun _ => throw .demandCycle
def prfStandInMember : NeedPlan.CallShape → EvalM PlanRoute := fun _ => pure .call

-- Even a raw incomplete attempt that retains the cell cannot supply a failure or a retry heap.
#guard (prfRetry prfNestedCount [fun _ => ⟨fun s => (.incomplete, s)⟩, prfStandInMember]).isNone

#guard prfRetry prfNestedCount [prfStandInFailure, prfStandInMember, prfStandInFailure]
  == some [(.inl "demandCycle", none), (.inr .call, some .call), (.inr .call, some .call)]

end PlanRouteFailureContext

end KatLangTests
