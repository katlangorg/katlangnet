import KatLang

/-!
GENERATED FILE - DO NOT EDIT BY HAND.

Canonical executable language specification, Lean half
(source corpus: conformance/cases.json).

Each `#guard` pins the CANONICAL expectation of one specification case —
not an observed value. The C# runner (LanguageSpecRunnerTests) asserts the
C# engine matches the same canonical neutral observation, so together the
two builds keep Lean, C#, and the specification aligned case-by-case.
This is bounded differential validation over the Lean-guarded partition,
not a formal verification of the evaluators.

Partition (machine-checked by the `specCaseIds.length` guard below):
- specification surface cases: 1047
- excluded parse-level cases (Lean has no surface parser): 189
- other shared cases outside the Lean model (each carries an explicit reason in the corpus): 24
- Lean-guarded cases: 834
- probe observations (checked by surface runners): 1882
- cache-publication pilot (KL-06): 15 cases guard their published zero-argument cache entries
  (12 with entries, 3 with an empty cache; 2 of them fail);
  the other 819 programs have no cache observation, which is not an empty cache;
  each expectation is HAND-WRITTEN in the corpus (`ExpectedCachePublications`), and the
  C# runner requires the same entries of C#

Regenerate from the repo root with:
  $env:KATLANG_REGENERATE_LANGUAGE_SPEC = "1"
  dotnet test .\dotnet\KatLang.slnx --filter LanguageSpecArtifacts
-/

namespace LanguageSpecCases
open KatLang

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
  | .localOnlyProperty _ _ _ => "localOnlyProperty"
  | .notAnAlgorithm _ => "notAnAlgorithm"
  | .illegalInOpen _ => "illegalInOpen"
  | .badOpenForm _ => "badOpenForm"
  | .illegalInEval _ => "illegalInEval"
  | .ambiguousOpen _ _ => "ambiguousOpen"
  | .duplicateProperty _ => "duplicateProperty"
  | .duplicateBranchPattern => "duplicateBranchPattern"
  | .explicitParamsRequireOutput => "explicitParamsRequireOutput"
  | .unresolvedImplicitParams _ => "unresolvedImplicitParams"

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
  /-- A route was incomplete (RUN-03), so there is no error to compare. -/
  | incomplete
  deriving BEq, Repr

def exposureKind : PropExposure -> String
  | .exported => "exported"
  | .localCapturedAncestorParams _ => "captured"
  | .localConditional => "conditional"

partial def sharedError : Error -> Option SharedErrorPayload
  | .withContext _ inner => sharedError inner
  | .arityMismatch expected actual => some { kind := "arity", counts := [expected, actual] }
  | .badArity => some { kind := "badArity" }
  | .branchArityMismatch _ expected actual => some { kind := "branchArity", counts := [expected, actual] }
  | .branchOutputArityMismatch _ expected actual => some { kind := "branchOutputArity", counts := [expected, actual] }
  | .unknownName name => some { kind := "unknownName", names := [name] }
  | .unknownProperty _ name => some { kind := "unknownProperty", names := [name] }
  | .notPublicProperty _ name => some { kind := "notPublicProperty", names := [name] }
  | .localOnlyProperty _ name exposure => some { kind := "localOnlyProperty", names := [name, exposureKind exposure] }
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
    | .illegalInOpen _ | .badOpenForm _ | .illegalInEval _ => none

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

/-- The observation of one case, from the outcomes of its counted and plain runs. An expectation
    is an `ok ...` or `err ...` text, which only two COMPLETED routes that agree give. Two
    completed routes that disagree give `internalMismatch ...`, and an incomplete route
    (`EvalOutcome.incomplete`, RUN-03) gives `incomplete ...`, also when both are incomplete:
    that a route established nothing is no agreement. -/
def obsOf (counted : EvalOutcome CountedResult) (plain : EvalOutcome Result) : String :=
  match counted, plain with
  | .ok (r, n), .ok r2 =>
      if r == r2 then s!"ok raw={neutral r} n={n}"
      else s!"internalMismatch counted={neutral r} plain={neutral r2}"
  | .error e1, .error e2 =>
      if errCategory e1 == errCategory e2 then s!"err {errCategory e1}"
      else s!"internalMismatch countedErr={errCategory e1} plainErr={errCategory e2}"
  | .ok (r, _), .error e2 => s!"internalMismatch counted=ok:{neutral r} plain=err:{errCategory e2}"
  | .error e1, .ok r2 => s!"internalMismatch counted=err:{errCategory e1} plain=ok:{neutral r2}"
  | .incomplete, .incomplete => "incomplete counted and plain"
  | .incomplete, _ => "incomplete counted"
  | _, .incomplete => "incomplete plain"

/-- Neutral observation string shared verbatim with the C# harness.
    Also cross-checks Lean's plain (`runResult`) and counted evaluators on
    every case (`obsOf`): any disagreement between the two produces an observation
    which can never equal a pinned expectation, so the guard fails and names the case. -/
def obs (c : ProgramCase) : String :=
  obsOf (runEvalM (runCountedM c.expr c.rootRows)) (runResult c.expr c.rootRows)

/-- The shared error fields of one case, from the outcomes of its counted and plain runs. An
    incomplete route has no error, so it is `incomplete`, never `matched`. -/
def errorObsOf (counted : EvalOutcome CountedResult) (plain : EvalOutcome Result) : SharedErrorObservation :=
  match counted, plain with
  | .error e1, .error e2 =>
      if sharedError e1 == sharedError e2 then .matched (sharedError e1)
      else .mismatch
  | .incomplete, _ | _, .incomplete => .incomplete
  | _, _ => .mismatch

/-- Extra guards are emitted only for supported failures, so successful cases incur
    no extra evaluator runs. Both Lean routes must agree independently. -/
def errorObs (c : ProgramCase) : SharedErrorObservation :=
  errorObsOf (runEvalM (runCountedM c.expr c.rootRows)) (runResult c.expr c.rootRows)

-- Run outcome contracts (hand-written outcomes, not evaluator programs): an incomplete route,
-- plain, counted or both, satisfies no completed expectation.
#guard obsOf (.ok (.atom 1, 1)) (.ok (.atom 1)) == "ok raw=1 n=1"
#guard obsOf (.error .divByZero) (.error (.withContext "ignored" .divByZero)) == "err div0"
#guard obsOf .incomplete .incomplete == "incomplete counted and plain"
#guard obsOf .incomplete (.ok (.atom 1)) == "incomplete counted"
#guard obsOf (.error .divByZero) .incomplete == "incomplete plain"
#guard errorObsOf (.error .divByZero) (.error .divByZero) == .matched (some { kind := "div0" })
#guard errorObsOf (.error .divByZero) (.ok (.atom 1)) == .mismatch
#guard errorObsOf .incomplete .incomplete == .incomplete
#guard errorObsOf .incomplete (.error .divByZero) == .incomplete
#guard errorObsOf (.error .divByZero) .incomplete == .incomplete

-- Independent error-constructor projection goldens (not evaluator programs).
#guard sharedError (.arityMismatch 2 1) == (some { kind := "arity", names := [], counts := [2, 1] })
#guard sharedError (.arityMismatch 2 1) == (some { kind := "arity", names := [], counts := [2, 1] })
#guard sharedError .badArity == (some { kind := "badArity", names := [], counts := [] })
#guard sharedError (.branchArityMismatch "F" 2 1) == (some { kind := "branchArity", names := [], counts := [2, 1] })
#guard sharedError (.branchOutputArityMismatch "F" 3 2) == (some { kind := "branchOutputArity", names := [], counts := [3, 2] })
#guard sharedError (.unknownName "x") == (some { kind := "unknownName", names := ["x"], counts := [] })
#guard sharedError (.unknownProperty "object" "x") == (some { kind := "unknownProperty", names := ["x"], counts := [] })
#guard sharedError (.notPublicProperty "object" "x") == (some { kind := "notPublicProperty", names := ["x"], counts := [] })
#guard sharedError (.localOnlyProperty "object" "x" .exported) == (some { kind := "localOnlyProperty", names := ["x", "exported"], counts := [] })
#guard sharedError (.localOnlyProperty "object" "x" .localConditional) == (some { kind := "localOnlyProperty", names := ["x", "conditional"], counts := [] })
#guard sharedError (.localOnlyProperty "object" "x" (.localCapturedAncestorParams ["a"])) == (some { kind := "localOnlyProperty", names := ["x", "captured"], counts := [] })
#guard sharedError (.localOnlyProperty "an enclosing call" "alias" .localConditional) == (some { kind := "localOnlyProperty", names := ["alias", "conditional"], counts := [] })
#guard sharedError (.localOnlyProperty "an enclosing call" "A" .exported) == (some { kind := "localOnlyProperty", names := ["A", "exported"], counts := [] })
#guard sharedError (.ambiguousOpen "x" ["M", "N"]) == (some { kind := "ambiguousOpen", names := ["x"], counts := [] })
#guard sharedError (.duplicateProperty "x") == (some { kind := "duplicateProperty", names := ["x"], counts := [] })
#guard sharedError (.unresolvedImplicitParams ["z", "a"]) == (some { kind := "unresolvedImplicitParams", names := ["z", "a"], counts := [] })
#guard sharedError .badIndex == (some { kind := "index", names := [], counts := [] })
#guard sharedError .divByZero == (some { kind := "div0", names := [], counts := [] })
#guard sharedError .demandCycle == (some { kind := "demandCycle", names := [], counts := [] })
#guard sharedError .duplicateBranchPattern == (some { kind := "duplicateBranchPattern", names := [], counts := [] })
#guard sharedError .explicitParamsRequireOutput == (some { kind := "explicitParamsRequireOutput", names := [], counts := [] })
#guard sharedError (.missingOutput .own) == (some { kind := "missingOutput", names := [], counts := [] })
#guard sharedError .spreadMissingOutput == (some { kind := "spreadMissingOutput", names := [], counts := [] })
#guard sharedError (.typeMismatch "message") == none
#guard sharedError (.noMatchingBranch "F") == none
#guard sharedError (.notAnAlgorithm "description") == none
#guard sharedError (.illegalInOpen "reason") == none
#guard sharedError (.badOpenForm "reason") == none
#guard sharedError (.illegalInEval "reason") == none
#guard sharedError (.withContext "context" (.arityMismatch 2 1)) == (some { kind := "arity", names := [], counts := [2, 1] })

/-- KL-06: the comparable publication set of ONE finished run, read from its outcome and its
    final state. `EvalM` keeps the completed state on failure (`runResultWithState` drops it
    there), so a failed run still shows every entry a successful owner published before the
    failure, while a failed owner published none. An incomplete outcome (RUN-03; its state is
    empty and is no evidence) or an owner still active when the run ended has NO comparable publication set
    (C#: the harness requires every owner released): it observes `none`, which no guard
    expects, and never an empty cache (`some []`). -/
def publicationsOf (outcome : EvalOutcome Result) (state : EvalState) : Option ZeroArgPropertyCache :=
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
  { owner := "", hostOwners := [], componentOwners := [], propertyName := "P",
    propertyAlgorithm := "", valEnv := none, bindingContext := none }
#guard (publicationsOf .incomplete EvalState.empty).isNone
#guard (publicationsOf (.ok (.atom 0)) { EvalState.empty with activeZeroArgProperties := [observedEntryProbe] }).isNone
#guard (publicationsOf (.ok (.atom 0)) EvalState.empty).map List.length == some 0
#guard (publicationsOf (.error .divByZero) EvalState.empty).map List.length == some 0
#guard (publicationsOf (.error .divByZero)
    { EvalState.empty with zeroArgPropertyCache := [(observedEntryProbe, (.atom 7, 1))] }).map List.length == some 1
-- need-selected-signature-payload [errors]: Inc(x) = x + 1 \n F(x, y) = x(y) \n F(Inc)
def case_need_selected_signature_payload : Expr :=
  .algorithmExpr (alg [] [] [privateProp "Inc" (alg ["x"] [] [] [(.binary .add (.param "x") (.num 1))]), privateProp "F" (alg ["x", "y"] [] [] [(.call (.param "x") [.param "y"])])] [(.call (.resolve "F") [.resolve "Inc"])])
#guard obs case_need_selected_signature_payload == "err arity"

#guard errorObs case_need_selected_signature_payload == .matched (some { kind := "arity", names := [], counts := [2, 1] })
-- need-variadic-minimum-payload [errors]: F(x, *middle, z) = x + z \n F(1)
def case_need_variadic_minimum_payload : Expr :=
  .algorithmExpr (alg [] [] [privateProp "F" (algWithParameters [{ name := "x" }, { name := "middle", kind := .collecting }, { name := "z" }] [] [] [(.binary .add (.param "x") (.param "z"))])] [(.call (.resolve "F") [.num 1])])
#guard obs case_need_variadic_minimum_payload == "err arity"

#guard errorObs case_need_variadic_minimum_payload == .matched (some { kind := "arity", names := [], counts := [2, 1] })
-- need-closed-core-demand-is-runtime [errors]: A(q) = q + 1 \n F(x) = A + 0 \n F(7)
def case_need_closed_core_demand_is_runtime : Expr :=
  .algorithmExpr (alg [] [] [privateProp "A" (alg ["q"] [] [] [(.binary .add (.param "q") (.num 1))]), privateProp "F" (alg ["x"] [] [] [(.binary .add (.resolve "A") (.num 0))])] [(.call (.resolve "F") [.num 7])])
#guard obs case_need_closed_core_demand_is_runtime == "err arity"

#guard errorObs case_need_closed_core_demand_is_runtime == .matched (some { kind := "arity", names := [], counts := [1, 0] })
-- need-unused-ordinary-argument [variadic-calls]: F(x) = 10 \n F(1 / 0)
def case_need_unused_ordinary_argument : Expr :=
  .algorithmExpr (alg [] [] [privateProp "F" (alg ["x"] [] [] [.num 10])] [(.call (.resolve "F") [(.binary .div (.num 1) (.num 0))])])
#guard obs case_need_unused_ordinary_argument == "ok raw=10 n=1"

-- need-unused-collector-slice [variadic-calls]: F(*xs) = 10 \n F(1, 1 / 0)
def case_need_unused_collector_slice : Expr :=
  .algorithmExpr (alg [] [] [privateProp "F" (algWithParameters [{ name := "xs", kind := .collecting }] [] [] [.num 10])] [(.call (.resolve "F") [.num 1, (.binary .div (.num 1) (.num 0))])])
#guard obs case_need_unused_collector_slice == "ok raw=10 n=1"

-- need-forwarding-preserves-unused-cell [variadic-calls]: G(x) = 10 \n F(x) = G \n F(1 / 0)
def case_need_forwarding_preserves_unused_cell : Expr :=
  .algorithmExpr (alg [] [] [privateProp "G" (alg ["x"] [] [] [.num 10]), privateProp "F" (alg ["x"] [] [] [(.call (.resolve "G") [.param "x"])])] [(.call (.resolve "F") [(.binary .div (.num 1) (.num 0))])])
#guard obs case_need_forwarding_preserves_unused_cell == "ok raw=10 n=1"

-- need-collector-forwarding-preserves-unused-slice [variadic-calls]: G(*xs) = 10 \n F(*xs) = G \n F(1, 1 / 0)
def case_need_collector_forwarding_preserves_unused_slice : Expr :=
  .algorithmExpr (alg [] [] [privateProp "G" (algWithParameters [{ name := "xs", kind := .collecting }] [] [] [.num 10]), privateProp "F" (algWithParameters [{ name := "xs", kind := .collecting }] [] [] [(.call (.resolve "G") [(.sequenceSpread (.param "xs"))])])] [(.call (.resolve "F") [.num 1, (.binary .div (.num 1) (.num 0))])])
#guard obs case_need_collector_forwarding_preserves_unused_slice == "ok raw=10 n=1"

-- need-ordinary-conditional-selects-one-cell [variadic-calls]: Choose(true, yes, no) = yes \n Choose(false, yes, no) = no \n Choose(true, 7, 1 / 0)
def case_need_ordinary_conditional_selects_one_cell : Expr :=
  .algorithmExpr (alg [] [] [privateProp "Choose" (.conditional none [] [⟨.sequenceValue [.litBool true, .bind "yes", .bind "no"], (alg [] [] [] [.param "yes"])⟩, ⟨.sequenceValue [.litBool false, .bind "yes", .bind "no"], (alg [] [] [] [.param "no"])⟩])] [(.call (.resolve "Choose") [.boolLiteral true, .num 7, (.binary .div (.num 1) (.num 0))])])
#guard obs case_need_ordinary_conditional_selects_one_cell == "ok raw=7 n=1"

-- need-family-shares-failed-attempt-value [variadic-calls]: F(0, x) = 7 \n F(n, 0) = n \n F(3, 0)
def case_need_family_shares_failed_attempt_value : Expr :=
  .algorithmExpr (alg [] [] [privateProp "F" (.conditional none [] [⟨.sequenceValue [.litInt 0, .bind "x"], (alg [] [] [] [.num 7])⟩, ⟨.sequenceValue [.bind "n", .litInt 0], (alg [] [] [] [.param "n"])⟩])] [(.call (.resolve "F") [.num 3, .num 0])])
#guard obs case_need_family_shares_failed_attempt_value == "ok raw=3 n=1"

-- need-first-loop-step-can-ignore-initial [variadic-calls]: Step(x) = 7 \n repeat(Step(1 / 0), 1)
def case_need_first_loop_step_can_ignore_initial : Expr :=
  .algorithmExpr (alg [] [] [privateProp "Step" (alg ["x"] [] [] [.num 7])] [(.call (.resolve "repeat") [(.call (.resolve "Step") [(.binary .div (.num 1) (.num 0))]), .num 1])])
#guard obs case_need_first_loop_step_can_ignore_initial == "ok raw=7 n=1"

-- need-closed-demand-can-remain-unused [variadic-calls]: A(q) = q + 1 \n Keep(x) = 7 \n F(x) = Keep(count(A)) \n F(0)
def case_need_closed_demand_can_remain_unused : Expr :=
  .algorithmExpr (alg [] [] [privateProp "A" (alg ["q"] [] [] [(.binary .add (.param "q") (.num 1))]), privateProp "Keep" (alg ["x"] [] [] [.num 7]), privateProp "F" (alg ["x"] [] [] [(.call (.resolve "Keep") [(.call (.resolve "count") [.resolve "A"])])])] [(.call (.resolve "F") [.num 0])])
#guard obs case_need_closed_demand_can_remain_unused == "ok raw=7 n=1"

-- need-wrong-arity-precedes-cell-demand [variadic-calls]: F(x) = x \n F(1 / 0, 2)
def case_need_wrong_arity_precedes_cell_demand : Expr :=
  .algorithmExpr (alg [] [] [privateProp "F" (alg ["x"] [] [] [.param "x"])] [(.call (.resolve "F") [(.binary .div (.num 1) (.num 0)), .num 2])])
#guard obs case_need_wrong_arity_precedes_cell_demand == "err arity"

#guard errorObs case_need_wrong_arity_precedes_cell_demand == .matched (some { kind := "arity", names := [], counts := [1, 2] })
-- need-explicit-spread-precedes-arity [variadic-calls]: F(x) = 7 \n F(9, (1 / 0)*)
def case_need_explicit_spread_precedes_arity : Expr :=
  .algorithmExpr (alg [] [] [privateProp "F" (alg ["x"] [] [] [.num 7])] [(.call (.resolve "F") [.num 9, (.sequenceSpread (.binary .div (.num 1) (.num 0)))])])
#guard obs case_need_explicit_spread_precedes_arity == "err div0"

-- need-collector-demand-materializes-whole-slice [variadic-calls]: F(*xs) = xs \n F(1, 1 / 0)
def case_need_collector_demand_materializes_whole_slice : Expr :=
  .algorithmExpr (alg [] [] [privateProp "F" (algWithParameters [{ name := "xs", kind := .collecting }] [] [] [.param "xs"])] [(.call (.resolve "F") [.num 1, (.binary .div (.num 1) (.num 0))])])
#guard obs case_need_collector_demand_materializes_whole_slice == "err div0"

-- need-callable-projection-does-not-force-value [variadic-calls]: Inc(x) = x + 1 \n Apply(f) = f(4) \n Apply(Inc)
def case_need_callable_projection_does_not_force_value : Expr :=
  .algorithmExpr (alg [] [] [privateProp "Inc" (alg ["x"] [] [] [(.binary .add (.param "x") (.num 1))]), privateProp "Apply" (alg ["f"] [] [] [(.call (.param "f") [.num 4])])] [(.call (.resolve "Apply") [.resolve "Inc"])])
#guard obs case_need_callable_projection_does_not_force_value == "ok raw=5 n=1"

-- need-demand-order-decides-the-first-failure [errors]: F(x, y) = y + x \n F(1 / 0, 'a' + 1)
def case_need_demand_order_decides_the_first_failure : Expr :=
  .algorithmExpr (alg [] [] [privateProp "F" (alg ["x", "y"] [] [] [(.binary .add (.param "y") (.param "x"))])] [(.call (.resolve "F") [(.binary .div (.num 1) (.num 0)), (.binary .add (.stringLiteral "a") (.num 1))])])
#guard obs case_need_demand_order_decides_the_first_failure == "err type"

-- need-wrapper-keeps-builtin-if-selection [conditionals]: MyIf(c, t, e) = if(c, t, e) \n Apply3(f, a, b, c) = f(a, b, c) \n MyIf(true, 1, 1 / 0) \n Apply3(if, false, 1 / 0, 2)
def case_need_wrapper_keeps_builtin_if_selection : Expr :=
  .algorithmExpr (alg [] [] [privateProp "MyIf" (alg ["c", "t", "e"] [] [] [(.call (.resolve "if") [.param "c", .param "t", .param "e"])]), privateProp "Apply3" (alg ["f", "a", "b", "c"] [] [] [(.call (.param "f") [.param "a", .param "b", .param "c"])])] [(.call (.resolve "MyIf") [.boolLiteral true, .num 1, (.binary .div (.num 1) (.num 0))]), (.call (.resolve "Apply3") [.resolve "if", .boolLiteral false, (.binary .div (.num 1) (.num 0)), .num 2])])
#guard obs case_need_wrapper_keeps_builtin_if_selection == "ok raw=S[1, 2] n=2"

-- need-container-call-checks-cardinality-first [errors]: A = { \n     public X = 1 \n } \n A(6)
def case_need_container_call_checks_cardinality_first : Expr :=
  .algorithmExpr (alg [] [] [privateProp "A" (alg [] [] [publicProp "X" (alg [] [] [] [.num 1])] [])] [(.call (.resolve "A") [.num 6])])
#guard obs case_need_container_call_checks_cardinality_first == "err arity"

#guard errorObs case_need_container_call_checks_cardinality_first == .matched (some { kind := "arity", names := [], counts := [0, 1] })
-- need-collection-builtin-demands-its-collection-first [collection-builtins]: take(1 / 0, 'a' + 1)
def case_need_collection_builtin_demands_its_collection_first : Expr :=
  .algorithmExpr (alg [] [] [] [(.call (.resolve "take") [(.binary .div (.num 1) (.num 0)), (.binary .add (.stringLiteral "a") (.num 1))])])
#guard obs case_need_collection_builtin_demands_its_collection_first == "err div0"

-- need-dot-receiver-is-a-supplied-computation [variadic-calls]: Second(a, b) = b \n (1 / 0).Second(2)
def case_need_dot_receiver_is_a_supplied_computation : Expr :=
  .algorithmExpr (alg [] [] [privateProp "Second" (alg ["a", "b"] [] [] [.param "b"])] [(.dotCall (.binary .div (.num 1) (.num 0)) "Second" (some [.num 2]))])
#guard obs case_need_dot_receiver_is_a_supplied_computation == "ok raw=2 n=1"

-- need-dot-receiver-follows-callee-demand-order [variadic-calls]: Flip(a, b) = b + a \n (1 / 0).Flip('a' + 1)
def case_need_dot_receiver_follows_callee_demand_order : Expr :=
  .algorithmExpr (alg [] [] [privateProp "Flip" (alg ["a", "b"] [] [] [(.binary .add (.param "b") (.param "a"))])] [(.dotCall (.binary .div (.num 1) (.num 0)) "Flip" (some [(.binary .add (.stringLiteral "a") (.num 1))]))])
#guard obs case_need_dot_receiver_follows_callee_demand_order == "err type"

-- need-family-binder-keeps-the-callable [conditionals]: Inc(x) = x + 1 \n App(f, 0) = 0 \n App(f, n) = f(n) \n R(z) = App(Inc, 5) \n R(0)
def case_need_family_binder_keeps_the_callable : Expr :=
  .algorithmExpr (alg [] [] [privateProp "Inc" (alg ["x"] [] [] [(.binary .add (.param "x") (.num 1))]), privateProp "App" (.conditional none [] [⟨.sequenceValue [.bind "f", .litInt 0], (alg [] [] [] [.num 0])⟩, ⟨.sequenceValue [.bind "f", .bind "n"], (alg [] [] [] [(.call (.param "f") [.param "n"])])⟩]), privateProp "R" (alg ["z"] [] [] [(.call (.resolve "App") [.resolve "Inc", .num 5])])] [(.call (.resolve "R") [.num 0])])
#guard obs case_need_family_binder_keeps_the_callable == "ok raw=6 n=1"

-- need-deconstruction-runs-on-first-target-demand [deconstruction]: p, q = 1 / 0, 2 \n I(f) = 0 \n I(p), I(q)
def case_need_deconstruction_runs_on_first_target_demand : Expr :=
  .algorithmExpr (alg [] [] [privateProp "$deconstruct$0" (alg [] [] [] [(.binary .div (.num 1) (.num 0)), .num 2]), privateProp "p" (alg [] [] [] [(.call (.algorithmExpr (algWithParameterPatterns [.unpacking [.capture { name := "p" }, .capture { name := "q" }]] [] [] [.param "p"])) [.resolve "$deconstruct$0"])]), privateProp "q" (alg [] [] [] [(.call (.algorithmExpr (algWithParameterPatterns [.unpacking [.capture { name := "p" }, .capture { name := "q" }]] [] [] [.param "q"])) [.resolve "$deconstruct$0"])]), privateProp "I" (alg ["f"] [] [] [.num 0])] [(.call (.resolve "I") [.resolve "p"]), (.call (.resolve "I") [.resolve "q"])])
#guard obs case_need_deconstruction_runs_on_first_target_demand == "ok raw=S[0, 0] n=2"

-- collector-alias-keeps-known-slice [variadic-calls]: Coll(*ys) = 0 \n F(*xs) = { \n     A = xs \n     Coll(A*) \n } \n F(1 / 0)
def case_collector_alias_keeps_known_slice : Expr :=
  .algorithmExpr (alg [] [] [privateProp "Coll" (algWithParameters [{ name := "ys", kind := .collecting }] [] [] [.num 0]), privateProp "F" (algWithParameters [{ name := "xs", kind := .collecting }] [] [{ (privateLocalProp "A" (.localCapturedAncestorParams ["xs"]) (.alias none [] [] (.param "xs"))) with requiredOwnerDepths := some [("xs", some 0)] }] [(.call (.resolve "Coll") [(.sequenceSpread (.resolve "A"))])])] [(.call (.resolve "F") [(.binary .div (.num 1) (.num 0))])])
#guard obs case_collector_alias_keeps_known_slice == "ok raw=0 n=1"

-- collector-alias-keeps-callable-elements [variadic-calls]: Inc(x) = x + 1 \n Apply(f) = f(9) \n Fwd(*fs) = { \n     A = fs \n     Apply(A*) \n } \n Fwd(Inc)
def case_collector_alias_keeps_callable_elements : Expr :=
  .algorithmExpr (alg [] [] [privateProp "Inc" (alg ["x"] [] [] [(.binary .add (.param "x") (.num 1))]), privateProp "Apply" (alg ["f"] [] [] [(.call (.param "f") [.num 9])]), privateProp "Fwd" (algWithParameters [{ name := "fs", kind := .collecting }] [] [{ (privateLocalProp "A" (.localCapturedAncestorParams ["fs"]) (.alias none [] [] (.param "fs"))) with requiredOwnerDepths := some [("fs", some 0)] }] [(.call (.resolve "Apply") [(.sequenceSpread (.resolve "A"))])])] [(.call (.resolve "Fwd") [.resolve "Inc"])])
#guard obs case_collector_alias_keeps_callable_elements == "ok raw=10 n=1"

-- collector-alias-demand-raises-the-element-failure [errors]: Coll(*ys) = ys \n F(*xs) = { \n     A = xs \n     Coll(A*) \n } \n F(1 / 0, 2)
def case_collector_alias_demand_raises_the_element_failure : Expr :=
  .algorithmExpr (alg [] [] [privateProp "Coll" (algWithParameters [{ name := "ys", kind := .collecting }] [] [] [.param "ys"]), privateProp "F" (algWithParameters [{ name := "xs", kind := .collecting }] [] [{ (privateLocalProp "A" (.localCapturedAncestorParams ["xs"]) (.alias none [] [] (.param "xs"))) with requiredOwnerDepths := some [("xs", some 0)] }] [(.call (.resolve "Coll") [(.sequenceSpread (.resolve "A"))])])] [(.call (.resolve "F") [(.binary .div (.num 1) (.num 0)), .num 2])])
#guard obs case_collector_alias_demand_raises_the_element_failure == "err div0"

-- collector-carrier-spread-is-arbitrary [errors]: Coll(*ys) = 0 \n F(*xs) = { \n     A = { xs } \n     Coll(A*) \n } \n F(1 / 0)
def case_collector_carrier_spread_is_arbitrary : Expr :=
  .algorithmExpr (alg [] [] [privateProp "Coll" (algWithParameters [{ name := "ys", kind := .collecting }] [] [] [.num 0]), privateProp "F" (algWithParameters [{ name := "xs", kind := .collecting }] [] [{ (privateLocalProp "A" (.localCapturedAncestorParams ["xs"]) (.alias none [] [] (.param "xs") none false)) with requiredOwnerDepths := some [("xs", some 0)] }] [(.call (.resolve "Coll") [(.sequenceSpread (.resolve "A"))])])] [(.call (.resolve "F") [(.binary .div (.num 1) (.num 0))])])
#guard obs case_collector_carrier_spread_is_arbitrary == "err div0"

-- collector-reference-argument-keeps-known-slice [variadic-calls]: Coll(*ys) = 0 \n Pass(v) = Coll(v*) \n F(*xs) = { \n     A = xs \n     Pass(A) \n } \n F(1 / 0)
def case_collector_reference_argument_keeps_known_slice : Expr :=
  .algorithmExpr (alg [] [] [privateProp "Coll" (algWithParameters [{ name := "ys", kind := .collecting }] [] [] [.num 0]), privateProp "Pass" (alg ["v"] [] [] [(.call (.resolve "Coll") [(.sequenceSpread (.param "v"))])]), privateProp "F" (algWithParameters [{ name := "xs", kind := .collecting }] [] [{ (privateLocalProp "A" (.localCapturedAncestorParams ["xs"]) (.alias none [] [] (.param "xs"))) with requiredOwnerDepths := some [("xs", some 0)] }] [(.call (.resolve "Pass") [.resolve "A"])])] [(.call (.resolve "F") [(.binary .div (.num 1) (.num 0))])])
#guard obs case_collector_reference_argument_keeps_known_slice == "ok raw=0 n=1"

-- collector-reference-argument-is-one-argument [variadic-calls]: Count(*ys) = ys.count \n Pass(v) = Count(v), Count(v*) \n F(*xs) = { \n     A = xs \n     Pass(A) \n } \n F(1 / 0, 2, 3)
def case_collector_reference_argument_is_one_argument : Expr :=
  .algorithmExpr (alg [] [] [privateProp "Count" (algWithParameters [{ name := "ys", kind := .collecting }] [] [] [(.dotCall (.param "ys") "count" none)]), privateProp "Pass" (alg ["v"] [] [] [(.call (.resolve "Count") [.param "v"]), (.call (.resolve "Count") [(.sequenceSpread (.param "v"))])]), privateProp "F" (algWithParameters [{ name := "xs", kind := .collecting }] [] [{ (privateLocalProp "A" (.localCapturedAncestorParams ["xs"]) (.alias none [] [] (.param "xs"))) with requiredOwnerDepths := some [("xs", some 0)] }] [(.call (.resolve "Pass") [.resolve "A"])])] [(.call (.resolve "F") [(.binary .div (.num 1) (.num 0)), .num 2, .num 3])])
#guard obs case_collector_reference_argument_is_one_argument == "ok raw=S[1, 3] n=1"

-- collector-reference-argument-keeps-callable-elements [variadic-calls]: Inc(x) = x + 1 \n Apply(f, *rest) = f(9) \n Pass(v) = Apply(v*) \n F(*xs) = { \n     A = xs \n     Pass(A) \n } \n F(Inc, 1 / 0)
def case_collector_reference_argument_keeps_callable_elements : Expr :=
  .algorithmExpr (alg [] [] [privateProp "Inc" (alg ["x"] [] [] [(.binary .add (.param "x") (.num 1))]), privateProp "Apply" (algWithParameters [{ name := "f" }, { name := "rest", kind := .collecting }] [] [] [(.call (.param "f") [.num 9])]), privateProp "Pass" (alg ["v"] [] [] [(.call (.resolve "Apply") [(.sequenceSpread (.param "v"))])]), privateProp "F" (algWithParameters [{ name := "xs", kind := .collecting }] [] [{ (privateLocalProp "A" (.localCapturedAncestorParams ["xs"]) (.alias none [] [] (.param "xs"))) with requiredOwnerDepths := some [("xs", some 0)] }] [(.call (.resolve "Pass") [.resolve "A"])])] [(.call (.resolve "F") [.resolve "Inc", (.binary .div (.num 1) (.num 0))])])
#guard obs case_collector_reference_argument_keeps_callable_elements == "ok raw=10 n=1"

-- collector-reference-argument-arity-precedes-elements [errors]: Two(a, b) = a \n Pass(v) = Two(v*) \n F(*xs) = { \n     A = xs \n     Pass(A) \n } \n F(1 / 0)
def case_collector_reference_argument_arity_precedes_elements : Expr :=
  .algorithmExpr (alg [] [] [privateProp "Two" (alg ["a", "b"] [] [] [.param "a"]), privateProp "Pass" (alg ["v"] [] [] [(.call (.resolve "Two") [(.sequenceSpread (.param "v"))])]), privateProp "F" (algWithParameters [{ name := "xs", kind := .collecting }] [] [{ (privateLocalProp "A" (.localCapturedAncestorParams ["xs"]) (.alias none [] [] (.param "xs"))) with requiredOwnerDepths := some [("xs", some 0)] }] [(.call (.resolve "Pass") [.resolve "A"])])] [(.call (.resolve "F") [(.binary .div (.num 1) (.num 0))])])
#guard obs case_collector_reference_argument_arity_precedes_elements == "err arity"

-- collector-reference-argument-carrier-stays-arbitrary [errors]: Coll(*ys) = 0 \n Pass(v) = Coll(v*) \n F(*xs) = { \n     A = { xs } \n     Pass(A) \n } \n F(1 / 0)
def case_collector_reference_argument_carrier_stays_arbitrary : Expr :=
  .algorithmExpr (alg [] [] [privateProp "Coll" (algWithParameters [{ name := "ys", kind := .collecting }] [] [] [.num 0]), privateProp "Pass" (alg ["v"] [] [] [(.call (.resolve "Coll") [(.sequenceSpread (.param "v"))])]), privateProp "F" (algWithParameters [{ name := "xs", kind := .collecting }] [] [{ (privateLocalProp "A" (.localCapturedAncestorParams ["xs"]) (.alias none [] [] (.param "xs") none false)) with requiredOwnerDepths := some [("xs", some 0)] }] [(.call (.resolve "Pass") [.resolve "A"])])] [(.call (.resolve "F") [(.binary .div (.num 1) (.num 0))])])
#guard obs case_collector_reference_argument_carrier_stays_arbitrary == "err div0"

-- selective-collector-count-reads-positions [variadic-calls]: CountItems(*xs) = xs.count \n CountItems(1 / 0)
def case_selective_collector_count_reads_positions : Expr :=
  .algorithmExpr (alg [] [] [privateProp "CountItems" (algWithParameters [{ name := "xs", kind := .collecting }] [] [] [(.dotCall (.param "xs") "count" none)])] [(.call (.resolve "CountItems") [(.binary .div (.num 1) (.num 0))])])
#guard obs case_selective_collector_count_reads_positions == "ok raw=1 n=1"

-- selective-collector-selection-demands-selected-positions [variadic-calls]: F(*xs) = xs[1, 0, 1] \n F(10, 20, 1 / 0)
def case_selective_collector_selection_demands_selected_positions : Expr :=
  .algorithmExpr (alg [] [] [privateProp "F" (algWithParameters [{ name := "xs", kind := .collecting }] [] [] [(.index (.param "xs") [.num 1, .num 0, .num 1])])] [(.call (.resolve "F") [.num 10, .num 20, (.binary .div (.num 1) (.num 0))])])
#guard obs case_selective_collector_selection_demands_selected_positions == "ok raw=S[20, 10, 20] n=1"

-- selective-collector-first-selects-one-element [variadic-calls]: FirstItem(*xs) = xs[0] \n FirstItem(10, 1 / 0)
def case_selective_collector_first_selects_one_element : Expr :=
  .algorithmExpr (alg [] [] [privateProp "FirstItem" (algWithParameters [{ name := "xs", kind := .collecting }] [] [] [(.index (.param "xs") [.num 0])])] [(.call (.resolve "FirstItem") [.num 10, (.binary .div (.num 1) (.num 0))])])
#guard obs case_selective_collector_first_selects_one_element == "ok raw=10 n=1"

-- selective-collector-take-demands-its-prefix [variadic-calls]: Prefix(*xs) = xs.take(1) \n Prefix(10, 1 / 0)
def case_selective_collector_take_demands_its_prefix : Expr :=
  .algorithmExpr (alg [] [] [privateProp "Prefix" (algWithParameters [{ name := "xs", kind := .collecting }] [] [] [(.dotCall (.param "xs") "take" (some [.num 1]))])] [(.call (.resolve "Prefix") [.num 10, (.binary .div (.num 1) (.num 0))])])
#guard obs case_selective_collector_take_demands_its_prefix == "ok raw=L[10] n=1"

-- selective-collector-take-needs-the-prefix-element [errors]: Prefix(*xs) = xs.take(2) \n Prefix(10, 1 / 0)
def case_selective_collector_take_needs_the_prefix_element : Expr :=
  .algorithmExpr (alg [] [] [privateProp "Prefix" (algWithParameters [{ name := "xs", kind := .collecting }] [] [] [(.dotCall (.param "xs") "take" (some [.num 2]))])] [(.call (.resolve "Prefix") [.num 10, (.binary .div (.num 1) (.num 0))])])
#guard obs case_selective_collector_take_needs_the_prefix_element == "err div0"

-- selective-collector-effects-follow-first-demand [variadic-calls]: F(*xs) = xs[1], xs[0], xs[1] \n F(tick(), tick())
def case_selective_collector_effects_follow_first_demand : Expr :=
  .algorithmExpr (alg [] [] [privateProp "F" (algWithParameters [{ name := "xs", kind := .collecting }] [] [] [(.index (.param "xs") [.num 1]), (.index (.param "xs") [.num 0]), (.index (.param "xs") [.num 1])])] [(.call (.resolve "F") [(.call (.resolve "tick") []), (.call (.resolve "tick") [])])])
#guard obs case_selective_collector_effects_follow_first_demand == "ok raw=S[1, 2, 1] n=1"

-- selective-collector-reads-through-a-transparent-reference [variadic-calls]: F(*xs) = { \n     A = xs \n     Box = { \n         public B = A \n         0 \n     } \n     A.count, Box.B[0] \n } \n F(10, 1 / 0)
def case_selective_collector_reads_through_a_transparent_reference : Expr :=
  .algorithmExpr (alg [] [] [privateProp "F" (algWithParameters [{ name := "xs", kind := .collecting }] [] [{ (privateLocalProp "A" (.localCapturedAncestorParams ["xs"]) (.alias none [] [] (.param "xs"))) with requiredOwnerDepths := some [("xs", some 0)] }, privateProp "Box" (alg [] [] [{ (publicLocalProp "B" (.localCapturedAncestorParams ["xs"]) (.alias none [] [] (.resolve "A"))) with requiredOwnerDepths := some [("xs", some 1)] }] [.num 0])] [(.dotCall (.resolve "A") "count" none), (.index (.dotCall (.resolve "Box") "B" none) [.num 0])])] [(.call (.resolve "F") [.num 10, (.binary .div (.num 1) (.num 0))])])
#guard obs case_selective_collector_reads_through_a_transparent_reference == "ok raw=S[2, 10] n=1"

-- selective-collector-whole-value-stays-eager [errors]: F(*xs) = xs \n F(1 / 0)
def case_selective_collector_whole_value_stays_eager : Expr :=
  .algorithmExpr (alg [] [] [privateProp "F" (algWithParameters [{ name := "xs", kind := .collecting }] [] [] [.param "xs"])] [(.call (.resolve "F") [(.binary .div (.num 1) (.num 0))])])
#guard obs case_selective_collector_whole_value_stays_eager == "err div0"

-- selective-collector-written-list-stays-eager [errors]: F(*xs) = [xs*][0] \n F(10, 1 / 0)
def case_selective_collector_written_list_stays_eager : Expr :=
  .algorithmExpr (alg [] [] [privateProp "F" (algWithParameters [{ name := "xs", kind := .collecting }] [] [] [(.index (.listLiteral [(.sequenceSpread (.param "xs"))]) [.num 0])])] [(.call (.resolve "F") [.num 10, (.binary .div (.num 1) (.num 0))])])
#guard obs case_selective_collector_written_list_stays_eager == "err div0"

-- selective-collector-carrier-stays-eager [errors]: F(*xs) = { \n     A = { xs } \n     A.count \n } \n F(1 / 0)
def case_selective_collector_carrier_stays_eager : Expr :=
  .algorithmExpr (alg [] [] [privateProp "F" (algWithParameters [{ name := "xs", kind := .collecting }] [] [{ (privateLocalProp "A" (.localCapturedAncestorParams ["xs"]) (.alias none [] [] (.param "xs") none false)) with requiredOwnerDepths := some [("xs", some 0)] }] [(.dotCall (.resolve "A") "count" none)])] [(.call (.resolve "F") [(.binary .div (.num 1) (.num 0))])])
#guard obs case_selective_collector_carrier_stays_eager == "err div0"

-- collector-member-path-keeps-known-slice [variadic-calls]: Coll(*ys) = 0 \n F(*xs) = { \n     Box = { \n         public A = xs \n         0 \n     } \n     Coll(Box.A*) \n } \n F(1 / 0)
def case_collector_member_path_keeps_known_slice : Expr :=
  .algorithmExpr (alg [] [] [privateProp "Coll" (algWithParameters [{ name := "ys", kind := .collecting }] [] [] [.num 0]), privateProp "F" (algWithParameters [{ name := "xs", kind := .collecting }] [] [privateProp "Box" (alg [] [] [{ (publicLocalProp "A" (.localCapturedAncestorParams ["xs"]) (.alias none [] [] (.param "xs"))) with requiredOwnerDepths := some [("xs", some 1)] }] [.num 0])] [(.call (.resolve "Coll") [(.sequenceSpread (.dotCall (.resolve "Box") "A" none))])])] [(.call (.resolve "F") [(.binary .div (.num 1) (.num 0))])])
#guard obs case_collector_member_path_keeps_known_slice == "ok raw=0 n=1"

-- collector-member-path-keeps-callable-elements [variadic-calls]: Inc(x) = x + 1 \n Apply(f) = f(9) \n Fwd(*fs) = { \n     Box = { \n         public A = fs \n         0 \n     } \n     Apply(Box.A*) \n } \n Fwd(Inc)
def case_collector_member_path_keeps_callable_elements : Expr :=
  .algorithmExpr (alg [] [] [privateProp "Inc" (alg ["x"] [] [] [(.binary .add (.param "x") (.num 1))]), privateProp "Apply" (alg ["f"] [] [] [(.call (.param "f") [.num 9])]), privateProp "Fwd" (algWithParameters [{ name := "fs", kind := .collecting }] [] [privateProp "Box" (alg [] [] [{ (publicLocalProp "A" (.localCapturedAncestorParams ["fs"]) (.alias none [] [] (.param "fs"))) with requiredOwnerDepths := some [("fs", some 1)] }] [.num 0])] [(.call (.resolve "Apply") [(.sequenceSpread (.dotCall (.resolve "Box") "A" none))])])] [(.call (.resolve "Fwd") [.resolve "Inc"])])
#guard obs case_collector_member_path_keeps_callable_elements == "ok raw=10 n=1"

-- collector-member-path-demand-raises-the-element-failure [errors]: Coll(*ys) = ys \n F(*xs) = { \n     Box = { \n         public A = xs \n         0 \n     } \n     Coll(Box.A*) \n } \n F(1 / 0, 2)
def case_collector_member_path_demand_raises_the_element_failure : Expr :=
  .algorithmExpr (alg [] [] [privateProp "Coll" (algWithParameters [{ name := "ys", kind := .collecting }] [] [] [.param "ys"]), privateProp "F" (algWithParameters [{ name := "xs", kind := .collecting }] [] [privateProp "Box" (alg [] [] [{ (publicLocalProp "A" (.localCapturedAncestorParams ["xs"]) (.alias none [] [] (.param "xs"))) with requiredOwnerDepths := some [("xs", some 1)] }] [.num 0])] [(.call (.resolve "Coll") [(.sequenceSpread (.dotCall (.resolve "Box") "A" none))])])] [(.call (.resolve "F") [(.binary .div (.num 1) (.num 0)), .num 2])])
#guard obs case_collector_member_path_demand_raises_the_element_failure == "err div0"

-- collector-member-nontransparent-spread-is-arbitrary [errors]: Coll(*ys) = 0 \n F(*xs) = { \n     Box = { \n         public A = { xs } \n         0 \n     } \n     Coll(Box.A*) \n } \n F(1 / 0)
def case_collector_member_nontransparent_spread_is_arbitrary : Expr :=
  .algorithmExpr (alg [] [] [privateProp "Coll" (algWithParameters [{ name := "ys", kind := .collecting }] [] [] [.num 0]), privateProp "F" (algWithParameters [{ name := "xs", kind := .collecting }] [] [privateProp "Box" (alg [] [] [{ (publicLocalProp "A" (.localCapturedAncestorParams ["xs"]) (.alias none [] [] (.param "xs") none false)) with requiredOwnerDepths := some [("xs", some 1)] }] [.num 0])] [(.call (.resolve "Coll") [(.sequenceSpread (.dotCall (.resolve "Box") "A" none))])])] [(.call (.resolve "F") [(.binary .div (.num 1) (.num 0))])])
#guard obs case_collector_member_nontransparent_spread_is_arbitrary == "err div0"

-- collected-callable-survives-explicit-respread [variadic-calls]: Inc(x) = x + 1 \n Apply(f) = f(9) \n Fwd(*fs) = Apply(fs*) \n Fwd(Inc)
def case_collected_callable_survives_explicit_respread : Expr :=
  .algorithmExpr (alg [] [] [privateProp "Inc" (alg ["x"] [] [] [(.binary .add (.param "x") (.num 1))]), privateProp "Apply" (alg ["f"] [] [] [(.call (.param "f") [.num 9])]), privateProp "Fwd" (algWithParameters [{ name := "fs", kind := .collecting }] [] [] [(.call (.resolve "Apply") [(.sequenceSpread (.param "fs"))])])] [(.call (.resolve "Fwd") [.resolve "Inc"])])
#guard obs case_collected_callable_survives_explicit_respread == "ok raw=10 n=1"

-- first-program [arithmetic]: 2 + 3 * 4
def case_first_program : Expr :=
  .algorithmExpr (alg [] [] [] [(.binary .add (.num 2) (.binary .mul (.num 3) (.num 4)))])
#guard obs case_first_program == "ok raw=14 n=1"

-- boolean-values-and-equality [arithmetic]: true \n false \n [true, 1, false, 0] \n true == 1 \n 1 == true \n false != 0 \n 0 != false \n distinct([true, 1, false, 0, true])
def case_boolean_values_and_equality : Expr :=
  .algorithmExpr (alg [] [] [] [.boolLiteral true, .boolLiteral false, (.listLiteral [.boolLiteral true, .num 1, .boolLiteral false, .num 0]), (.comparison (.boolLiteral true) [{ op := .eq, operand := (.num 1) }]), (.comparison (.num 1) [{ op := .eq, operand := (.boolLiteral true) }]), (.comparison (.boolLiteral false) [{ op := .ne, operand := (.num 0) }]), (.comparison (.num 0) [{ op := .ne, operand := (.boolLiteral false) }]), (.call (.resolve "distinct") [(.listLiteral [.boolLiteral true, .num 1, .boolLiteral false, .num 0, .boolLiteral true])])])
#guard obs case_boolean_values_and_equality == "ok raw=S[true, false, L[true, 1, false, 0], false, false, true, true, L[true, 1, false, 0]] n=8"

-- boolean-predicates-and-patterns [conditionals]: F(true) = false \n F(false) = true \n F(true) \n F(false) \n range(-2, 2).filter{x >= 0} \n range(-2, 2).map{x >= 0}.contains(true) \n if(not 1 == 1, 10, 20)
def case_boolean_predicates_and_patterns : Expr :=
  .algorithmExpr (alg [] [] [privateProp "F" (.conditional none [] [⟨.litBool true, (alg [] [] [] [.boolLiteral false])⟩, ⟨.litBool false, (alg [] [] [] [.boolLiteral true])⟩])] [(.call (.resolve "F") [.boolLiteral true]), (.call (.resolve "F") [.boolLiteral false]), (.dotCall (.call (.resolve "range") [(.unary .minus (.num 2)), .num 2]) "filter" (some [(.algorithmExpr (alg ["x"] [] [] [(.comparison (.param "x") [{ op := .ge, operand := (.num 0) }])]))])), (.dotCall (.dotCall (.call (.resolve "range") [(.unary .minus (.num 2)), .num 2]) "map" (some [(.algorithmExpr (alg ["x"] [] [] [(.comparison (.param "x") [{ op := .ge, operand := (.num 0) }])]))])) "contains" (some [.boolLiteral true])), (.call (.resolve "if") [(.unary .not (.comparison (.num 1) [{ op := .eq, operand := (.num 1) }])), .num 10, .num 20])])
#guard obs case_boolean_predicates_and_patterns == "ok raw=S[false, true, L[0, 1, 2], true, 20] n=5"

-- boolean-loop-state-transition [conditionals]: S(x) = if(x == true, 0, true), x != 0 \n S(true).while
def case_boolean_loop_state_transition : Expr :=
  .algorithmExpr (alg [] [] [privateProp "S" (alg ["x"] [] [] [(.call (.resolve "if") [(.comparison (.param "x") [{ op := .eq, operand := (.boolLiteral true) }]), .num 0, .boolLiteral true]), (.comparison (.param "x") [{ op := .ne, operand := (.num 0) }])])] [(.dotCall (.call (.resolve "S") [.boolLiteral true]) "while" none)])
#guard obs case_boolean_loop_state_transition == "ok raw=0 n=1"

-- boolean-predicate-rejects-visible-empty [conditionals]: F(x) = true, () \n range(0, 2).filter(F).count
def case_boolean_predicate_rejects_visible_empty : Expr :=
  .algorithmExpr (alg [] [] [privateProp "F" (alg ["x"] [] [] [.boolLiteral true, .emptySequence])] [(.dotCall (.dotCall (.call (.resolve "range") [.num 0, .num 2]) "filter" (some [.resolve "F"])) "count" none)])
#guard obs case_boolean_predicate_rejects_visible_empty == "err type"

-- logical-and-or-short-circuit [conditionals]: Safe(n, d) = d != 0 and n / d > 1 \n Safe(10, 0) \n Safe(10, 2) \n false and 1 / 0 > 0 \n true or 1 / 0 > 0
def case_logical_and_or_short_circuit : Expr :=
  .algorithmExpr (alg [] [] [privateProp "Safe" (alg ["n", "d"] [] [] [(.binary .and (.comparison (.param "d") [{ op := .ne, operand := (.num 0) }]) (.comparison (.binary .div (.param "n") (.param "d")) [{ op := .gt, operand := (.num 1) }]))])] [(.call (.resolve "Safe") [.num 10, .num 0]), (.call (.resolve "Safe") [.num 10, .num 2]), (.binary .and (.boolLiteral false) (.comparison (.binary .div (.num 1) (.num 0)) [{ op := .gt, operand := (.num 0) }])), (.binary .or (.boolLiteral true) (.comparison (.binary .div (.num 1) (.num 0)) [{ op := .gt, operand := (.num 0) }]))])
#guard obs case_logical_and_or_short_circuit == "ok raw=S[false, true, false, true] n=4"

-- logical-short-circuit-skips-effects [conditionals]: false and tick() == 1, true or tick() == 1, tick()
def case_logical_short_circuit_skips_effects : Expr :=
  .algorithmExpr (alg [] [] [] [(.binary .and (.boolLiteral false) (.comparison (.call (.resolve "tick") []) [{ op := .eq, operand := (.num 1) }])), (.binary .or (.boolLiteral true) (.comparison (.call (.resolve "tick") []) [{ op := .eq, operand := (.num 1) }])), (.call (.resolve "tick") [])])
#guard obs case_logical_short_circuit_skips_effects == "ok raw=S[false, true, 1] n=3"

-- logical-left-operand-is-judged-first [errors]: 1 and 1 / 0 > 0
def case_logical_left_operand_is_judged_first : Expr :=
  .algorithmExpr (alg [] [] [] [(.binary .and (.num 1) (.comparison (.binary .div (.num 1) (.num 0)) [{ op := .gt, operand := (.num 0) }]))])
#guard obs case_logical_left_operand_is_judged_first == "err type"

-- xor-binds-between-or-and-and [arithmetic]: true or false xor true \n true xor true and false
def case_xor_binds_between_or_and_and : Expr :=
  .algorithmExpr (alg [] [] [] [(.binary .or (.boolLiteral true) (.binary .xor (.boolLiteral false) (.boolLiteral true))), (.binary .xor (.boolLiteral true) (.binary .and (.boolLiteral true) (.boolLiteral false)))])
#guard obs case_xor_binds_between_or_and_and == "ok raw=S[true, true] n=2"

-- power-unary-precedence [arithmetic]: -2 ^ 2 \n (-2) ^ 2 \n 2 ^ 3 ^ 2
def case_power_unary_precedence : Expr :=
  .algorithmExpr (alg [] [] [] [(.unary .minus (.binary .pow (.num 2) (.num 2))), (.binary .pow (.unary .minus (.num 2)) (.num 2)), (.binary .pow (.num 2) (.binary .pow (.num 3) (.num 2)))])
#guard obs case_power_unary_precedence == "ok raw=S[-4, 4, 512] n=3"

-- not-binds-below-comparisons [arithmetic]: not 5 > 3 \n not 2 > 3 \n not 5 == 5 \n not 5 == 4 \n not true == false \n not true == 1
def case_not_binds_below_comparisons : Expr :=
  .algorithmExpr (alg [] [] [] [(.unary .not (.comparison (.num 5) [{ op := .gt, operand := (.num 3) }])), (.unary .not (.comparison (.num 2) [{ op := .gt, operand := (.num 3) }])), (.unary .not (.comparison (.num 5) [{ op := .eq, operand := (.num 5) }])), (.unary .not (.comparison (.num 5) [{ op := .eq, operand := (.num 4) }])), (.unary .not (.comparison (.boolLiteral true) [{ op := .eq, operand := (.boolLiteral false) }])), (.unary .not (.comparison (.boolLiteral true) [{ op := .eq, operand := (.num 1) }]))])
#guard obs case_not_binds_below_comparisons == "ok raw=S[false, true, false, true, true, true] n=6"

-- comparison-chains-compare-adjacent-pairs [arithmetic]: 1 < 2 < 3 \n 1 < 2 <= 2 == 2 != 3 \n 1 == 1 == 1 \n 1 != 2 != 1 \n 1 != 1 != 1 \n 3 < 2 < 1 \n 1 == 1 < 2 \n 1 < 2 == true
def case_comparison_chains_compare_adjacent_pairs : Expr :=
  .algorithmExpr (alg [] [] [] [(.comparison (.num 1) [{ op := .lt, operand := (.num 2) }, { op := .lt, operand := (.num 3) }]), (.comparison (.num 1) [{ op := .lt, operand := (.num 2) }, { op := .le, operand := (.num 2) }, { op := .eq, operand := (.num 2) }, { op := .ne, operand := (.num 3) }]), (.comparison (.num 1) [{ op := .eq, operand := (.num 1) }, { op := .eq, operand := (.num 1) }]), (.comparison (.num 1) [{ op := .ne, operand := (.num 2) }, { op := .ne, operand := (.num 1) }]), (.comparison (.num 1) [{ op := .ne, operand := (.num 1) }, { op := .ne, operand := (.num 1) }]), (.comparison (.num 3) [{ op := .lt, operand := (.num 2) }, { op := .lt, operand := (.num 1) }]), (.comparison (.num 1) [{ op := .eq, operand := (.num 1) }, { op := .lt, operand := (.num 2) }]), (.comparison (.num 1) [{ op := .lt, operand := (.num 2) }, { op := .eq, operand := (.boolLiteral true) }])])
#guard obs case_comparison_chains_compare_adjacent_pairs == "ok raw=S[true, true, true, true, false, false, true, false] n=8"

-- comparison-chain-boolean-and-arithmetic-operands [arithmetic]: true == true == true \n true != false != true \n true == 1 == false \n true == true == false \n 1 + 1 < 3 == 2 + 0 \n -2 ^ 2 < 0 == true
def case_comparison_chain_boolean_and_arithmetic_operands : Expr :=
  .algorithmExpr (alg [] [] [] [(.comparison (.boolLiteral true) [{ op := .eq, operand := (.boolLiteral true) }, { op := .eq, operand := (.boolLiteral true) }]), (.comparison (.boolLiteral true) [{ op := .ne, operand := (.boolLiteral false) }, { op := .ne, operand := (.boolLiteral true) }]), (.comparison (.boolLiteral true) [{ op := .eq, operand := (.num 1) }, { op := .eq, operand := (.boolLiteral false) }]), (.comparison (.boolLiteral true) [{ op := .eq, operand := (.boolLiteral true) }, { op := .eq, operand := (.boolLiteral false) }]), (.comparison (.binary .add (.num 1) (.num 1)) [{ op := .lt, operand := (.num 3) }, { op := .eq, operand := (.binary .add (.num 2) (.num 0)) }]), (.comparison (.unary .minus (.binary .pow (.num 2) (.num 2))) [{ op := .lt, operand := (.num 0) }, { op := .eq, operand := (.boolLiteral true) }])])
#guard obs case_comparison_chain_boolean_and_arithmetic_operands == "ok raw=S[true, true, false, false, false, false] n=6"

-- comparison-chain-is-eager-after-false [errors]: 3 < 2 < true
def case_comparison_chain_is_eager_after_false : Expr :=
  .algorithmExpr (alg [] [] [] [(.comparison (.num 3) [{ op := .lt, operand := (.num 2) }, { op := .lt, operand := (.boolLiteral true) }])])
#guard obs case_comparison_chain_is_eager_after_false == "err type"

-- integer-division-truncates [arithmetic]: -7 div 2 \n -7 mod 2 \n 7 div 2
def case_integer_division_truncates : Expr :=
  .algorithmExpr (alg [] [] [] [(.binary .idiv (.unary .minus (.num 7)) (.num 2)), (.binary .mod (.unary .minus (.num 7)) (.num 2)), (.binary .idiv (.num 7) (.num 2))])
#guard obs case_integer_division_truncates == "ok raw=S[-3, -1, 3] n=3"

-- integer-division-exact-quotient [arithmetic]: X = 8999999999999999999999999999999999 \n X div 3 \n X mod 3 \n X == 3 * (X div 3) + (X mod 3) \n Y = 3e32 \n (13 * Y - 1) div Y \n (12 * Y + 1) div Y \n -X div 3 \n X div -3 \n -X div -3 \n 1e34 div 7 \n 1e34 mod 7 \n 1e40 div 1e5
def case_integer_division_exact_quotient : Expr :=
  .algorithmExpr (alg [] [] [privateProp "X" (alg [] [] [] [.num 8999999999999999999999999999999999]), privateProp "Y" (alg [] [] [] [.num 300000000000000000000000000000000])] [(.binary .idiv (.resolve "X") (.num 3)), (.binary .mod (.resolve "X") (.num 3)), (.comparison (.resolve "X") [{ op := .eq, operand := (.binary .add (.binary .mul (.num 3) (.binary .idiv (.resolve "X") (.num 3))) (.binary .mod (.resolve "X") (.num 3))) }]), (.binary .idiv (.binary .sub (.binary .mul (.num 13) (.resolve "Y")) (.num 1)) (.resolve "Y")), (.binary .idiv (.binary .add (.binary .mul (.num 12) (.resolve "Y")) (.num 1)) (.resolve "Y")), (.binary .idiv (.unary .minus (.resolve "X")) (.num 3)), (.binary .idiv (.resolve "X") (.unary .minus (.num 3))), (.binary .idiv (.unary .minus (.resolve "X")) (.unary .minus (.num 3))), (.binary .idiv (.num 10000000000000000000000000000000000) (.num 7)), (.binary .mod (.num 10000000000000000000000000000000000) (.num 7)), (.binary .idiv (.num 10000000000000000000000000000000000000000) (.num 100000))])
#guard obs case_integer_division_exact_quotient == "ok raw=S[2999999999999999999999999999999999, 2, true, 12, 12, -2999999999999999999999999999999999, -2999999999999999999999999999999999, 2999999999999999999999999999999999, 1428571428571428571428571428571428, 4, 100000000000000000000000000000000000] n=11"

-- property-access-and-call [arithmetic]: # Define a property: \n Answer = 42 \n  \n # Property-style access: \n Answer \n  \n # Explicit zero-parameter call: \n Answer()
def case_property_access_and_call : Expr :=
  .algorithmExpr (alg [] [] [privateProp "Answer" (alg [] [] [] [.num 42])] [.resolve "Answer", (.call (.resolve "Answer") [])])
#guard obs case_property_access_and_call == "ok raw=S[42, 42] n=2"

-- output-is-ordinary-property [arithmetic]: Output = 5 \n Output
def case_output_is_ordinary_property : Expr :=
  .algorithmExpr (alg [] [] [privateProp "Output" (alg [] [] [] [.num 5])] [.resolve "Output"])
#guard obs case_output_is_ordinary_property == "ok raw=5 n=1"

-- empty-literal [empty-and-singleton]: ()
def case_empty_literal : Expr :=
  .algorithmExpr (alg [] [] [] [.emptySequence])
#guard obs case_empty_literal == "ok raw=S[] n=1"

-- empty-wrapped [empty-and-singleton]: (())
def case_empty_wrapped : Expr :=
  .algorithmExpr (alg [] [] [] [.emptySequence])
#guard obs case_empty_wrapped == "ok raw=S[] n=1"

-- empty-wrapped-twice [empty-and-singleton]: ((()))
def case_empty_wrapped_twice : Expr :=
  .algorithmExpr (alg [] [] [] [.emptySequence])
#guard obs case_empty_wrapped_twice == "ok raw=S[] n=1"

-- singleton-paren [empty-and-singleton]: (7)
def case_singleton_paren : Expr :=
  .algorithmExpr (alg [] [] [] [.num 7])
#guard obs case_singleton_paren == "ok raw=7 n=1"

-- singleton-paren-deep [empty-and-singleton]: (((7)))
def case_singleton_paren_deep : Expr :=
  .algorithmExpr (alg [] [] [] [.num 7])
#guard obs case_singleton_paren_deep == "ok raw=7 n=1"

-- empty-eq-family [empty-and-singleton]: () == ()      # true \n () == (())    # true \n () != (())    # false \n count(())     # 0 \n count((()))   # 0
def case_empty_eq_family : Expr :=
  .algorithmExpr (alg [] [] [] [(.comparison (.emptySequence) [{ op := .eq, operand := (.emptySequence) }]), (.comparison (.emptySequence) [{ op := .eq, operand := (.emptySequence) }]), (.comparison (.emptySequence) [{ op := .ne, operand := (.emptySequence) }]), (.call (.resolve "count") [.emptySequence]), (.call (.resolve "count") [.emptySequence])])
#guard obs case_empty_eq_family == "ok raw=S[true, true, false, 0, 0] n=5"

-- empty-capture [empty-and-singleton]: A = () \n A
def case_empty_capture : Expr :=
  .algorithmExpr (alg [] [] [privateProp "A" (alg [] [] [] [.emptySequence])] [.resolve "A"])
#guard obs case_empty_capture == "ok raw=S[] n=1"

-- supply-three-rows [item-supply-vs-value]: 10, 20, 30
def case_supply_three_rows : Expr :=
  .algorithmExpr (alg [] [] [] [.num 10, .num 20, .num 30])
#guard obs case_supply_three_rows == "ok raw=S[10, 20, 30] n=3"

-- value-three-items [item-supply-vs-value]: (1 + 1, 2 + 2, 3 + 3)
def case_value_three_items : Expr :=
  .algorithmExpr (alg [] [] [] [(.capture [(.binary .add (.num 1) (.num 1)), (.binary .add (.num 2) (.num 2)), (.binary .add (.num 3) (.num 3))])])
#guard obs case_value_three_items == "ok raw=S[2, 4, 6] n=1"

-- capture-supply [item-supply-vs-value]: A = 1, 2, 3 \n A
def case_capture_supply : Expr :=
  .algorithmExpr (alg [] [] [privateProp "A" (alg [] [] [] [.num 1, .num 2, .num 3])] [.resolve "A"])
#guard obs case_capture_supply == "ok raw=S[1, 2, 3] n=1"

-- capture-supply-spread [item-supply-vs-value]: A = 1, 2, 3 \n A*, 997
def case_capture_supply_spread : Expr :=
  .algorithmExpr (alg [] [] [privateProp "A" (alg [] [] [] [.num 1, .num 2, .num 3])] [(.sequenceSpread (.resolve "A")), .num 997])
#guard obs case_capture_supply_spread == "ok raw=S[1, 2, 3, 997] n=4"

-- call-reentry-identity [item-supply-vs-value]: I(a) = a \n A = 1, 2, 3 \n I(I(A))
def case_call_reentry_identity : Expr :=
  .algorithmExpr (alg [] [] [privateProp "A" (alg [] [] [] [.num 1, .num 2, .num 3]), privateProp "I" (alg ["a"] [] [] [.param "a"])] [(.call (.resolve "I") [(.call (.resolve "I") [.resolve "A"])])])
#guard obs case_call_reentry_identity == "ok raw=S[1, 2, 3] n=1"

-- call-value-boundary [item-supply-vs-value]: F(*a) = a \n F(5, 9) \n F(5, 9)*, 997
def case_call_value_boundary : Expr :=
  .algorithmExpr (alg [] [] [privateProp "F" (algWithParameters [{ name := "a", kind := .collecting }] [] [] [.param "a"])] [(.call (.resolve "F") [.num 5, .num 9]), (.sequenceSpread (.call (.resolve "F") [.num 5, .num 9])), .num 997])
#guard obs case_call_value_boundary == "ok raw=S[L[5, 9], 5, 9, 997] n=4"

-- loop-result-is-one-value [item-supply-vs-value]: Fibonacci(a, b) = b, a + b \n Fibonacci(0, 1).repeat(10) \n Fibonacci(0, 1).repeat(10)*, \n Fibonacci(0, 1).repeat(10), 7
def case_loop_result_is_one_value : Expr :=
  .algorithmExpr (alg [] [] [privateProp "Fibonacci" (alg ["a", "b"] [] [] [.param "b", (.binary .add (.param "a") (.param "b"))])] [(.dotCall (.call (.resolve "Fibonacci") [.num 0, .num 1]) "repeat" (some [.num 10])), (.sequenceSpread (.dotCall (.call (.resolve "Fibonacci") [.num 0, .num 1]) "repeat" (some [.num 10]))), (.dotCall (.call (.resolve "Fibonacci") [.num 0, .num 1]) "repeat" (some [.num 10])), .num 7])
#guard obs case_loop_result_is_one_value == "ok raw=S[S[55, 89], 55, 89, S[55, 89], 7] n=5"

-- loop-step-patterns-only-bind [item-supply-vs-value]: Dup(x, x) = { (x + 1, x + 1)* } \n Same(x, x) = { x + 1, x + 1 } \n Step((a, b)) = (b, a + b) \n Dup(1, 1).repeat(2), Same(1, 1).repeat(2), Step((0, 1)).repeat(3)
def case_loop_step_patterns_only_bind : Expr :=
  .algorithmExpr (alg [] [] [privateProp "Dup" (alg ["x", "x"] [] [] [(.sequenceSpread (.capture [(.binary .add (.param "x") (.num 1)), (.binary .add (.param "x") (.num 1))]))]), privateProp "Same" (alg ["x", "x"] [] [] [(.binary .add (.param "x") (.num 1)), (.binary .add (.param "x") (.num 1))]), privateProp "Step" (algWithParameterPatterns [.sequenceValue [.capture { name := "a" }, .capture { name := "b" }]] [] [] [(.capture [.param "b", (.binary .add (.param "a") (.param "b"))])])] [(.dotCall (.call (.resolve "Dup") [.num 1, .num 1]) "repeat" (some [.num 2])), (.dotCall (.call (.resolve "Same") [.num 1, .num 1]) "repeat" (some [.num 2])), (.dotCall (.call (.resolve "Step") [(.capture [.num 0, .num 1])]) "repeat" (some [.num 3]))])
#guard obs case_loop_step_patterns_only_bind == "ok raw=S[S[3, 3], S[3, 3], S[2, 3]] n=3"

-- loop-nested-step-row-is-one-slot [item-supply-vs-value]: Fibonacci(a, b) = b, a + b \n Two(a, b) = { repeat(Fibonacci(a, b), 2)* } \n Two(0, 1).repeat(3)
def case_loop_nested_step_row_is_one_slot : Expr :=
  .algorithmExpr (alg [] [] [privateProp "Fibonacci" (alg ["a", "b"] [] [] [.param "b", (.binary .add (.param "a") (.param "b"))]), privateProp "Two" (alg ["a", "b"] [] [] [(.sequenceSpread (.call (.resolve "repeat") [(.call (.resolve "Fibonacci") [.param "a", .param "b"]), .num 2]))])] [(.dotCall (.call (.resolve "Two") [.num 0, .num 1]) "repeat" (some [.num 3]))])
#guard obs case_loop_nested_step_row_is_one_slot == "ok raw=S[8, 13] n=1"

-- loop-step-clause-family [conditionals]: Step(0) = 0 \n Step(n) = n - 1 \n repeat(Step(3), 2), Step(3).repeat(5), Step(Step(3))
def case_loop_step_clause_family : Expr :=
  .algorithmExpr (alg [] [] [privateProp "Step" (.conditional none [] [⟨.litInt 0, (alg [] [] [] [.num 0])⟩, ⟨.bind "n", (alg [] [] [] [(.binary .sub (.param "n") (.num 1))])⟩])] [(.call (.resolve "repeat") [(.call (.resolve "Step") [.num 3]), .num 2]), (.dotCall (.call (.resolve "Step") [.num 3]) "repeat" (some [.num 5])), (.call (.resolve "Step") [(.call (.resolve "Step") [.num 3])])])
#guard obs case_loop_step_clause_family == "ok raw=S[1, 0, 1] n=3"

-- loop-step-family-while [conditionals]: Countdown(0) = 0, false \n Countdown(n) = n - 1, true \n Countdown(3).while
def case_loop_step_family_while : Expr :=
  .algorithmExpr (alg [] [] [privateProp "Countdown" (.conditional none [] [⟨.litInt 0, (alg [] [] [] [.num 0, .boolLiteral false])⟩, ⟨.bind "n", (alg [] [] [] [(.binary .sub (.param "n") (.num 1)), .boolLiteral true])⟩])] [(.dotCall (.call (.resolve "Countdown") [.num 3]) "while" none)])
#guard obs case_loop_step_family_while == "ok raw=0 n=1"

-- loop-while-condition-first-skips-transition [conditionals]: Step(x) = 10 / (x - 1), x > 1 \n Step(1).while
def case_loop_while_condition_first_skips_transition : Expr :=
  .algorithmExpr (alg [] [] [privateProp "Step" (alg ["x"] [] [] [(.binary .div (.num 10) (.binary .sub (.param "x") (.num 1))), (.comparison (.param "x") [{ op := .gt, operand := (.num 1) }])])] [(.dotCall (.call (.resolve "Step") [.num 1]) "while" none)])
#guard obs case_loop_while_condition_first_skips_transition == "ok raw=1 n=1"

-- loop-while-condition-first-trailing-empty-spread [conditionals]: Tail(n) = () \n Step(n) = n + 1, n < 2, Tail(n)* \n Step(0).while
def case_loop_while_condition_first_trailing_empty_spread : Expr :=
  .algorithmExpr (alg [] [] [privateProp "Tail" (alg ["n"] [] [] [.emptySequence]), privateProp "Step" (alg ["n"] [] [] [(.binary .add (.param "n") (.num 1)), (.comparison (.param "n") [{ op := .lt, operand := (.num 2) }]), (.sequenceSpread (.call (.resolve "Tail") [.param "n"]))])] [(.dotCall (.call (.resolve "Step") [.num 0]) "while" none)])
#guard obs case_loop_while_condition_first_trailing_empty_spread == "ok raw=2 n=1"

-- loop-while-condition-first-row-granular [conditionals]: Pack(x) = x - 1, x > 1 \n Step(x) = Pack(x)* \n Step(3).while
def case_loop_while_condition_first_row_granular : Expr :=
  .algorithmExpr (alg [] [] [privateProp "Pack" (alg ["x"] [] [] [(.binary .sub (.param "x") (.num 1)), (.comparison (.param "x") [{ op := .gt, operand := (.num 1) }])]), privateProp "Step" (alg ["x"] [] [] [(.sequenceSpread (.call (.resolve "Pack") [.param "x"]))])] [(.dotCall (.call (.resolve "Step") [.num 3]) "while" none)])
#guard obs case_loop_while_condition_first_row_granular == "ok raw=1 n=1"

-- loop-step-family-multi-slot [conditionals]: Gcd(a, 0) = a, 0, false \n Gcd(a, b) = b, a mod b, true \n Gcd(48, 18).while[0]
def case_loop_step_family_multi_slot : Expr :=
  .algorithmExpr (alg [] [] [privateProp "Gcd" (.conditional none [] [⟨.sequenceValue [.bind "a", .litInt 0], (alg [] [] [] [.param "a", .num 0, .boolLiteral false])⟩, ⟨.sequenceValue [.bind "a", .bind "b"], (alg [] [] [] [.param "b", (.binary .mod (.param "a") (.param "b")), .boolLiteral true])⟩])] [(.index (.dotCall (.call (.resolve "Gcd") [.num 48, .num 18]) "while" none) [.num 0])])
#guard obs case_loop_step_family_multi_slot == "ok raw=6 n=1"

-- loop-step-builtin-is-one-row-wrapper [collection-builtins]: C(c) = count(c) \n repeat(count([1, 2]), 1) == repeat(C([1, 2]), 1), count([1, 2]).repeat(1)
def case_loop_step_builtin_is_one_row_wrapper : Expr :=
  .algorithmExpr (alg [] [] [privateProp "C" (alg ["c"] [] [] [(.call (.resolve "count") [.param "c"])])] [(.comparison (.call (.resolve "repeat") [(.call (.resolve "count") [(.listLiteral [.num 1, .num 2])]), .num 1]) [{ op := .eq, operand := (.call (.resolve "repeat") [(.call (.resolve "C") [(.listLiteral [.num 1, .num 2])]), .num 1]) }]), (.dotCall (.call (.resolve "count") [(.listLiteral [.num 1, .num 2])]) "repeat" (some [.num 1]))])
#guard obs case_loop_step_builtin_is_one_row_wrapper == "ok raw=S[true, 2] n=2"

-- loop-step-builtin-empty-result-is-one-slot [empty-visible-vs-spread]: while(first([()]))
def case_loop_step_builtin_empty_result_is_one_slot : Expr :=
  .algorithmExpr (alg [] [] [] [(.call (.resolve "while") [(.call (.resolve "first") [(.listLiteral [.emptySequence])])])])
#guard obs case_loop_step_builtin_empty_result_is_one_slot == "err type"

-- loop-step-alias-follows-target [name-resolution]: Step(0) = 0 \n Step(n) = n - 1 \n A = Step \n C = count \n repeat(A(3), 2), repeat(C([1, 2]), 1)
def case_loop_step_alias_follows_target : Expr :=
  .algorithmExpr (alg [] [] [privateProp "A" (.alias none [] [] (.resolve "Step")), privateProp "C" (.alias none [] [] (.resolve "count")), privateProp "Step" (.conditional none [] [⟨.litInt 0, (alg [] [] [] [.num 0])⟩, ⟨.bind "n", (alg [] [] [] [(.binary .sub (.param "n") (.num 1))])⟩])] [(.call (.resolve "repeat") [(.call (.resolve "A") [.num 3]), .num 2]), (.call (.resolve "repeat") [(.call (.resolve "C") [(.listLiteral [.num 1, .num 2])]), .num 1])])
#guard obs case_loop_step_alias_follows_target == "ok raw=S[1, 2] n=2"

-- loop-step-value-is-rejected [errors]: Run(f) = repeat(f(0), 1) \n Run(5)
def case_loop_step_value_is_rejected : Expr :=
  .algorithmExpr (alg [] [] [privateProp "Run" (alg ["f"] [] [] [(.call (.resolve "repeat") [(.call (.param "f") [.num 0]), .num 1])])] [(.call (.resolve "Run") [.num 5])])
#guard obs case_loop_step_value_is_rejected == "err notAnAlgorithm"

-- loop-step-zero-iterations-never-projects [item-supply-vs-value]: Run(f, s) = repeat(f(s), 0) \n Run(5, 1), Run(1 / 0, 5)
def case_loop_step_zero_iterations_never_projects : Expr :=
  .algorithmExpr (alg [] [] [privateProp "Run" (alg ["f", "s"] [] [] [(.call (.resolve "repeat") [(.call (.param "f") [.param "s"]), .num 0])])] [(.call (.resolve "Run") [.num 5, .num 1]), (.call (.resolve "Run") [(.binary .div (.num 1) (.num 0)), .num 5])])
#guard obs case_loop_step_zero_iterations_never_projects == "ok raw=S[1, 5] n=2"

-- loop-step-runtime-alias-callee-setup-projects-nothing [item-supply-vs-value]: Cap(meta r) = r \n Mark(t, v) = if(t >= 0, v, v) \n Box(k) = k + 1 \n F(y) = { \n   R = y \n   A = R.Algorithm \n   repeat(A(1), 0), tick() \n } \n F(Mark(tick(), Cap(Box(0))).Algorithm)
def case_loop_step_runtime_alias_callee_setup_projects_nothing : Expr :=
  .algorithmExpr (alg [] [] [privateProp "Cap" (algWithParameters [{ name := "r", kind := .metaRef }] [] [] [.param "r"]), privateProp "Mark" (alg ["t", "v"] [] [] [(.call (.resolve "if") [(.comparison (.param "t") [{ op := .ge, operand := (.num 0) }]), .param "v", .param "v"])]), privateProp "Box" (alg ["k"] [] [] [(.binary .add (.param "k") (.num 1))]), privateProp "F" (alg ["y"] [] [{ (privateLocalProp "R" (.localCapturedAncestorParams ["y"]) (.alias none [] [] (.param "y"))) with requiredOwnerDepths := some [("y", some 0)] }, { (privateLocalProp "A" (.localCapturedAncestorParams ["y"]) (.alias none [] [] ((.dotCall (.resolve "R") "Algorithm" none)))) with requiredOwnerDepths := some [("y", some 0)] }] [(.call (.resolve "repeat") [(.call (.resolve "A") [.num 1]), .num 0]), (.call (.resolve "tick") [])])] [(.call (.resolve "F") [(.dotCall (.call (.resolve "Mark") [(.call (.resolve "tick") []), (.call (.resolve "Cap") [(.call (.resolve "Box") [.num 0])])]) "Algorithm" none)])])
#guard obs case_loop_step_runtime_alias_callee_setup_projects_nothing == "ok raw=S[1, 1] n=1"

-- loop-step-runtime-alias-member-route-setup-projects-nothing [item-supply-vs-value]: Cap(meta r) = r \n Mark(t, v) = if(t >= 0, v, v) \n Box(k) = { \n   public Algorithm = 5 \n   k \n } \n F(y) = { \n   R = y \n   A = R.Algorithm \n   repeat(A(1), 0), tick() \n } \n F(Mark(tick(), Cap(Box(0))).Algorithm)
def case_loop_step_runtime_alias_member_route_setup_projects_nothing : Expr :=
  .algorithmExpr (alg [] [] [privateProp "Cap" (algWithParameters [{ name := "r", kind := .metaRef }] [] [] [.param "r"]), privateProp "Mark" (alg ["t", "v"] [] [] [(.call (.resolve "if") [(.comparison (.param "t") [{ op := .ge, operand := (.num 0) }]), .param "v", .param "v"])]), privateProp "Box" (alg ["k"] [] [publicProp "Algorithm" (alg [] [] [] [.num 5])] [.param "k"]), privateProp "F" (alg ["y"] [] [{ (privateLocalProp "R" (.localCapturedAncestorParams ["y"]) (.alias none [] [] (.param "y"))) with requiredOwnerDepths := some [("y", some 0)] }, { (privateLocalProp "A" (.localCapturedAncestorParams ["y"]) (.alias none [] [] ((.dotCall (.resolve "R") "Algorithm" none)))) with requiredOwnerDepths := some [("y", some 0)] }] [(.call (.resolve "repeat") [(.call (.resolve "A") [.num 1]), .num 0]), (.call (.resolve "tick") [])])] [(.call (.resolve "F") [(.dotCall (.call (.resolve "Mark") [(.call (.resolve "tick") []), (.call (.resolve "Cap") [(.call (.resolve "Box") [.num 0])])]) "Algorithm" none)])])
#guard obs case_loop_step_runtime_alias_member_route_setup_projects_nothing == "ok raw=S[1, 1] n=1"

-- loop-step-runtime-alias-callee-projects-when-the-step-runs [item-supply-vs-value]: Cap(meta r) = r \n Mark(t, v) = if(t >= 0, v, v) \n K(x) = x + 1 \n Ref = Cap(K(1)) \n F(y) = { \n   R = y \n   A = R.Algorithm \n   repeat(A(1), tick()), tick() \n } \n F(Mark(tick(), Cap(Ref())).Algorithm)
def case_loop_step_runtime_alias_callee_projects_when_the_step_runs : Expr :=
  .algorithmExpr (alg [] [] [privateProp "Ref" (alg [] [] [] [(.call (.resolve "Cap") [(.call (.resolve "K") [.num 1])])]), privateProp "Cap" (algWithParameters [{ name := "r", kind := .metaRef }] [] [] [.param "r"]), privateProp "Mark" (alg ["t", "v"] [] [] [(.call (.resolve "if") [(.comparison (.param "t") [{ op := .ge, operand := (.num 0) }]), .param "v", .param "v"])]), privateProp "K" (alg ["x"] [] [] [(.binary .add (.param "x") (.num 1))]), privateProp "F" (alg ["y"] [] [{ (privateLocalProp "R" (.localCapturedAncestorParams ["y"]) (.alias none [] [] (.param "y"))) with requiredOwnerDepths := some [("y", some 0)] }, { (privateLocalProp "A" (.localCapturedAncestorParams ["y"]) (.alias none [] [] ((.dotCall (.resolve "R") "Algorithm" none)))) with requiredOwnerDepths := some [("y", some 0)] }] [(.call (.resolve "repeat") [(.call (.resolve "A") [.num 1]), (.call (.resolve "tick") [])]), (.call (.resolve "tick") [])])] [(.call (.resolve "F") [(.dotCall (.call (.resolve "Mark") [(.call (.resolve "tick") []), (.call (.resolve "Cap") [(.call (.resolve "Ref") [])])]) "Algorithm" none)])])
#guard obs case_loop_step_runtime_alias_callee_projects_when_the_step_runs == "ok raw=S[2, 3] n=1"

-- loop-step-extension-runtime-alias-projects-when-the-step-runs [item-supply-vs-value]: Cap(meta r) = r \n Mark(t, v) = if(t >= 0, v, v) \n K(x) = x + 1 \n Ref = Cap(K(1)) \n F(y) = { \n   R = y \n   A = R.Algorithm \n   repeat(5.A(), 0), repeat(5.A(), tick()), tick() \n } \n F(Mark(tick(), Cap(Ref())).Algorithm)
def case_loop_step_extension_runtime_alias_projects_when_the_step_runs : Expr :=
  .algorithmExpr (alg [] [] [privateProp "Ref" (alg [] [] [] [(.call (.resolve "Cap") [(.call (.resolve "K") [.num 1])])]), privateProp "Cap" (algWithParameters [{ name := "r", kind := .metaRef }] [] [] [.param "r"]), privateProp "Mark" (alg ["t", "v"] [] [] [(.call (.resolve "if") [(.comparison (.param "t") [{ op := .ge, operand := (.num 0) }]), .param "v", .param "v"])]), privateProp "K" (alg ["x"] [] [] [(.binary .add (.param "x") (.num 1))]), privateProp "F" (alg ["y"] [] [{ (privateLocalProp "R" (.localCapturedAncestorParams ["y"]) (.alias none [] [] (.param "y"))) with requiredOwnerDepths := some [("y", some 0)] }, { (privateLocalProp "A" (.localCapturedAncestorParams ["y"]) (.alias none [] [] ((.dotCall (.resolve "R") "Algorithm" none)))) with requiredOwnerDepths := some [("y", some 0)] }] [(.call (.resolve "repeat") [(.dotCall (.num 5) "A" (some [])), .num 0]), (.call (.resolve "repeat") [(.dotCall (.num 5) "A" (some [])), (.call (.resolve "tick") [])]), (.call (.resolve "tick") [])])] [(.call (.resolve "F") [(.dotCall (.call (.resolve "Mark") [(.call (.resolve "tick") []), (.call (.resolve "Cap") [(.call (.resolve "Ref") [])])]) "Algorithm" none)])])
#guard obs case_loop_step_extension_runtime_alias_projects_when_the_step_runs == "ok raw=S[5, 6, 3] n=1"

#guard cacheEntries case_loop_step_extension_runtime_alias_projects_when_the_step_runs "A" == some 0
#guard cacheEntries case_loop_step_extension_runtime_alias_projects_when_the_step_runs "R" == some 0
#guard cacheEntries case_loop_step_extension_runtime_alias_projects_when_the_step_runs "Ref" == some 1
#guard cacheTotal case_loop_step_extension_runtime_alias_projects_when_the_step_runs == some 1
-- loop-step-inline-algorithm-setup-projects-nothing [item-supply-vs-value]: Cap(meta r) = r \n Mark(t, v) = if(t >= 0, v, v) \n K(x) = x + 1 \n Ref = Cap(K(1)) \n F(y) = { \n   R = y \n   repeat((R.Algorithm)(1), 0), tick() \n } \n F(Mark(tick(), Cap(Ref())).Algorithm)
def case_loop_step_inline_algorithm_setup_projects_nothing : Expr :=
  .algorithmExpr (alg [] [] [privateProp "Ref" (alg [] [] [] [(.call (.resolve "Cap") [(.call (.resolve "K") [.num 1])])]), privateProp "Cap" (algWithParameters [{ name := "r", kind := .metaRef }] [] [] [.param "r"]), privateProp "Mark" (alg ["t", "v"] [] [] [(.call (.resolve "if") [(.comparison (.param "t") [{ op := .ge, operand := (.num 0) }]), .param "v", .param "v"])]), privateProp "K" (alg ["x"] [] [] [(.binary .add (.param "x") (.num 1))]), privateProp "F" (alg ["y"] [] [{ (privateLocalProp "R" (.localCapturedAncestorParams ["y"]) (.alias none [] [] (.param "y"))) with requiredOwnerDepths := some [("y", some 0)] }] [(.call (.resolve "repeat") [(.call (.dotCall (.resolve "R") "Algorithm" none) [.num 1]), .num 0]), (.call (.resolve "tick") [])])] [(.call (.resolve "F") [(.dotCall (.call (.resolve "Mark") [(.call (.resolve "tick") []), (.call (.resolve "Cap") [(.call (.resolve "Ref") [])])]) "Algorithm" none)])])
#guard obs case_loop_step_inline_algorithm_setup_projects_nothing == "ok raw=S[1, 1] n=1"

#guard cacheEntries case_loop_step_inline_algorithm_setup_projects_nothing "R" == some 0
#guard cacheEntries case_loop_step_inline_algorithm_setup_projects_nothing "Ref" == some 0
#guard cacheTotal case_loop_step_inline_algorithm_setup_projects_nothing == some 0
-- loop-step-inline-algorithm-projects-when-the-step-runs [item-supply-vs-value]: Cap(meta r) = r \n Mark(t, v) = if(t >= 0, v, v) \n K(x) = x + 1 \n Ref = Cap(K(1)) \n F(y) = { \n   R = y \n   repeat((R.Algorithm)(1), tick()), tick() \n } \n F(Mark(tick(), Cap(Ref())).Algorithm)
def case_loop_step_inline_algorithm_projects_when_the_step_runs : Expr :=
  .algorithmExpr (alg [] [] [privateProp "Ref" (alg [] [] [] [(.call (.resolve "Cap") [(.call (.resolve "K") [.num 1])])]), privateProp "Cap" (algWithParameters [{ name := "r", kind := .metaRef }] [] [] [.param "r"]), privateProp "Mark" (alg ["t", "v"] [] [] [(.call (.resolve "if") [(.comparison (.param "t") [{ op := .ge, operand := (.num 0) }]), .param "v", .param "v"])]), privateProp "K" (alg ["x"] [] [] [(.binary .add (.param "x") (.num 1))]), privateProp "F" (alg ["y"] [] [{ (privateLocalProp "R" (.localCapturedAncestorParams ["y"]) (.alias none [] [] (.param "y"))) with requiredOwnerDepths := some [("y", some 0)] }] [(.call (.resolve "repeat") [(.call (.dotCall (.resolve "R") "Algorithm" none) [.num 1]), (.call (.resolve "tick") [])]), (.call (.resolve "tick") [])])] [(.call (.resolve "F") [(.dotCall (.call (.resolve "Mark") [(.call (.resolve "tick") []), (.call (.resolve "Cap") [(.call (.resolve "Ref") [])])]) "Algorithm" none)])])
#guard obs case_loop_step_inline_algorithm_projects_when_the_step_runs == "ok raw=S[2, 3] n=1"

#guard cacheEntries case_loop_step_inline_algorithm_projects_when_the_step_runs "R" == some 0
#guard cacheEntries case_loop_step_inline_algorithm_projects_when_the_step_runs "Ref" == some 1
#guard cacheTotal case_loop_step_inline_algorithm_projects_when_the_step_runs == some 1
-- loop-step-inline-algorithm-failing-receiver-fails-at-the-first-iteration [item-supply-vs-value]: Cap(meta r) = r \n Boom(t, v) = if(t / 0 >= 0, v, v) \n K(x) = x + 1 \n Ref = Cap(K(1)) \n F(y) = { \n   R = y \n   repeat((R.Algorithm)(1), tick()), tick() \n } \n F(Boom(tick(), Cap(Ref())).Algorithm)
def case_loop_step_inline_algorithm_failing_receiver_fails_at_the_first_iteration : Expr :=
  .algorithmExpr (alg [] [] [privateProp "Ref" (alg [] [] [] [(.call (.resolve "Cap") [(.call (.resolve "K") [.num 1])])]), privateProp "Cap" (algWithParameters [{ name := "r", kind := .metaRef }] [] [] [.param "r"]), privateProp "Boom" (alg ["t", "v"] [] [] [(.call (.resolve "if") [(.comparison (.binary .div (.param "t") (.num 0)) [{ op := .ge, operand := (.num 0) }]), .param "v", .param "v"])]), privateProp "K" (alg ["x"] [] [] [(.binary .add (.param "x") (.num 1))]), privateProp "F" (alg ["y"] [] [{ (privateLocalProp "R" (.localCapturedAncestorParams ["y"]) (.alias none [] [] (.param "y"))) with requiredOwnerDepths := some [("y", some 0)] }] [(.call (.resolve "repeat") [(.call (.dotCall (.resolve "R") "Algorithm" none) [.num 1]), (.call (.resolve "tick") [])]), (.call (.resolve "tick") [])])] [(.call (.resolve "F") [(.dotCall (.call (.resolve "Boom") [(.call (.resolve "tick") []), (.call (.resolve "Cap") [(.call (.resolve "Ref") [])])]) "Algorithm" none)])])
#guard obs case_loop_step_inline_algorithm_failing_receiver_fails_at_the_first_iteration == "err div0"

-- loop-step-member-check-runtime-receiver-dotted-zero-iterations [access-boundaries]: G(x) = { \n     public F(z) = z + x \n     0 \n } \n Use(y) = repeat(y.F(1), 0) \n Use(G)
def case_loop_step_member_check_runtime_receiver_dotted_zero_iterations : Expr :=
  .algorithmExpr (alg [] [] [privateProp "G" (alg ["x"] [] [{ (publicLocalProp "F" (.localCapturedAncestorParams ["x"]) (alg ["z"] [] [] [(.binary .add (.param "z") (.param "x"))])) with requiredOwnerDepths := some [("x", some 0)] }] [.num 0]), privateProp "Use" (alg ["y"] [] [] [(.call (.resolve "repeat") [(.dotCall (.param "y") "F" (some [.num 1])), .num 0])])] [(.call (.resolve "Use") [.resolve "G"])])
#guard obs case_loop_step_member_check_runtime_receiver_dotted_zero_iterations == "ok raw=1 n=1"

-- loop-step-member-check-runtime-receiver-grouped-zero-iterations [access-boundaries]: G(x) = { \n     public F(z) = z + x \n     0 \n } \n Use(y) = repeat((y.F)(1), 0) \n Use(G)
def case_loop_step_member_check_runtime_receiver_grouped_zero_iterations : Expr :=
  .algorithmExpr (alg [] [] [privateProp "G" (alg ["x"] [] [{ (publicLocalProp "F" (.localCapturedAncestorParams ["x"]) (alg ["z"] [] [] [(.binary .add (.param "z") (.param "x"))])) with requiredOwnerDepths := some [("x", some 0)] }] [.num 0]), privateProp "Use" (alg ["y"] [] [] [(.call (.resolve "repeat") [(.call (.dotCall (.param "y") "F" none) [.num 1]), .num 0])])] [(.call (.resolve "Use") [.resolve "G"])])
#guard obs case_loop_step_member_check_runtime_receiver_grouped_zero_iterations == "ok raw=1 n=1"

-- loop-step-member-check-runtime-receiver-dotted-one-iteration [access-boundaries]: G(x) = { \n     public F(z) = z + x \n     0 \n } \n Use(y) = repeat(y.F(1), 1) \n Use(G)
def case_loop_step_member_check_runtime_receiver_dotted_one_iteration : Expr :=
  .algorithmExpr (alg [] [] [privateProp "G" (alg ["x"] [] [{ (publicLocalProp "F" (.localCapturedAncestorParams ["x"]) (alg ["z"] [] [] [(.binary .add (.param "z") (.param "x"))])) with requiredOwnerDepths := some [("x", some 0)] }] [.num 0]), privateProp "Use" (alg ["y"] [] [] [(.call (.resolve "repeat") [(.dotCall (.param "y") "F" (some [.num 1])), .num 1])])] [(.call (.resolve "Use") [.resolve "G"])])
#guard obs case_loop_step_member_check_runtime_receiver_dotted_one_iteration == "err localOnlyProperty"

-- loop-step-member-check-runtime-receiver-grouped-one-iteration [access-boundaries]: G(x) = { \n     public F(z) = z + x \n     0 \n } \n Use(y) = repeat((y.F)(1), 1) \n Use(G)
def case_loop_step_member_check_runtime_receiver_grouped_one_iteration : Expr :=
  .algorithmExpr (alg [] [] [privateProp "G" (alg ["x"] [] [{ (publicLocalProp "F" (.localCapturedAncestorParams ["x"]) (alg ["z"] [] [] [(.binary .add (.param "z") (.param "x"))])) with requiredOwnerDepths := some [("x", some 0)] }] [.num 0]), privateProp "Use" (alg ["y"] [] [] [(.call (.resolve "repeat") [(.call (.dotCall (.param "y") "F" none) [.num 1]), .num 1])])] [(.call (.resolve "Use") [.resolve "G"])])
#guard obs case_loop_step_member_check_runtime_receiver_grouped_one_iteration == "err localOnlyProperty"

-- loop-step-member-check-runtime-receiver-dotted-counted [access-boundaries]: G(x) = { \n     public F(z) = z + x \n     0 \n } \n Use(y) = repeat(y.F(1), tick()), tick() \n Use(G)
def case_loop_step_member_check_runtime_receiver_dotted_counted : Expr :=
  .algorithmExpr (alg [] [] [privateProp "G" (alg ["x"] [] [{ (publicLocalProp "F" (.localCapturedAncestorParams ["x"]) (alg ["z"] [] [] [(.binary .add (.param "z") (.param "x"))])) with requiredOwnerDepths := some [("x", some 0)] }] [.num 0]), privateProp "Use" (alg ["y"] [] [] [(.call (.resolve "repeat") [(.dotCall (.param "y") "F" (some [.num 1])), (.call (.resolve "tick") [])]), (.call (.resolve "tick") [])])] [(.call (.resolve "Use") [.resolve "G"])])
#guard obs case_loop_step_member_check_runtime_receiver_dotted_counted == "err localOnlyProperty"

-- loop-step-member-check-runtime-receiver-grouped-counted [access-boundaries]: G(x) = { \n     public F(z) = z + x \n     0 \n } \n Use(y) = repeat((y.F)(1), tick()), tick() \n Use(G)
def case_loop_step_member_check_runtime_receiver_grouped_counted : Expr :=
  .algorithmExpr (alg [] [] [privateProp "G" (alg ["x"] [] [{ (publicLocalProp "F" (.localCapturedAncestorParams ["x"]) (alg ["z"] [] [] [(.binary .add (.param "z") (.param "x"))])) with requiredOwnerDepths := some [("x", some 0)] }] [.num 0]), privateProp "Use" (alg ["y"] [] [] [(.call (.resolve "repeat") [(.call (.dotCall (.param "y") "F" none) [.num 1]), (.call (.resolve "tick") [])]), (.call (.resolve "tick") [])])] [(.call (.resolve "Use") [.resolve "G"])])
#guard obs case_loop_step_member_check_runtime_receiver_grouped_counted == "err localOnlyProperty"

-- loop-step-algorithm-member-check-runtime-receiver-dotted-zero-iterations [access-boundaries]: G(x) = { \n     public Algorithm(z) = z + x \n     0 \n } \n Use(y) = repeat(y.Algorithm(1), 0) \n Use(G)
def case_loop_step_algorithm_member_check_runtime_receiver_dotted_zero_iterations : Expr :=
  .algorithmExpr (alg [] [] [privateProp "G" (alg ["x"] [] [{ (publicLocalProp "Algorithm" (.localCapturedAncestorParams ["x"]) (alg ["z"] [] [] [(.binary .add (.param "z") (.param "x"))])) with requiredOwnerDepths := some [("x", some 0)] }] [.num 0]), privateProp "Use" (alg ["y"] [] [] [(.call (.resolve "repeat") [(.dotCall (.param "y") "Algorithm" (some [.num 1])), .num 0])])] [(.call (.resolve "Use") [.resolve "G"])])
#guard obs case_loop_step_algorithm_member_check_runtime_receiver_dotted_zero_iterations == "ok raw=1 n=1"

-- loop-step-algorithm-member-check-runtime-receiver-grouped-zero-iterations [access-boundaries]: G(x) = { \n     public Algorithm(z) = z + x \n     0 \n } \n Use(y) = repeat((y.Algorithm)(1), 0) \n Use(G)
def case_loop_step_algorithm_member_check_runtime_receiver_grouped_zero_iterations : Expr :=
  .algorithmExpr (alg [] [] [privateProp "G" (alg ["x"] [] [{ (publicLocalProp "Algorithm" (.localCapturedAncestorParams ["x"]) (alg ["z"] [] [] [(.binary .add (.param "z") (.param "x"))])) with requiredOwnerDepths := some [("x", some 0)] }] [.num 0]), privateProp "Use" (alg ["y"] [] [] [(.call (.resolve "repeat") [(.call (.dotCall (.param "y") "Algorithm" none) [.num 1]), .num 0])])] [(.call (.resolve "Use") [.resolve "G"])])
#guard obs case_loop_step_algorithm_member_check_runtime_receiver_grouped_zero_iterations == "ok raw=1 n=1"

-- loop-step-algorithm-member-check-runtime-receiver-dotted-one-iteration [access-boundaries]: G(x) = { \n     public Algorithm(z) = z + x \n     0 \n } \n Use(y) = repeat(y.Algorithm(1), 1) \n Use(G)
def case_loop_step_algorithm_member_check_runtime_receiver_dotted_one_iteration : Expr :=
  .algorithmExpr (alg [] [] [privateProp "G" (alg ["x"] [] [{ (publicLocalProp "Algorithm" (.localCapturedAncestorParams ["x"]) (alg ["z"] [] [] [(.binary .add (.param "z") (.param "x"))])) with requiredOwnerDepths := some [("x", some 0)] }] [.num 0]), privateProp "Use" (alg ["y"] [] [] [(.call (.resolve "repeat") [(.dotCall (.param "y") "Algorithm" (some [.num 1])), .num 1])])] [(.call (.resolve "Use") [.resolve "G"])])
#guard obs case_loop_step_algorithm_member_check_runtime_receiver_dotted_one_iteration == "err localOnlyProperty"

-- loop-step-algorithm-member-check-runtime-receiver-grouped-one-iteration [access-boundaries]: G(x) = { \n     public Algorithm(z) = z + x \n     0 \n } \n Use(y) = repeat((y.Algorithm)(1), 1) \n Use(G)
def case_loop_step_algorithm_member_check_runtime_receiver_grouped_one_iteration : Expr :=
  .algorithmExpr (alg [] [] [privateProp "G" (alg ["x"] [] [{ (publicLocalProp "Algorithm" (.localCapturedAncestorParams ["x"]) (alg ["z"] [] [] [(.binary .add (.param "z") (.param "x"))])) with requiredOwnerDepths := some [("x", some 0)] }] [.num 0]), privateProp "Use" (alg ["y"] [] [] [(.call (.resolve "repeat") [(.call (.dotCall (.param "y") "Algorithm" none) [.num 1]), .num 1])])] [(.call (.resolve "Use") [.resolve "G"])])
#guard obs case_loop_step_algorithm_member_check_runtime_receiver_grouped_one_iteration == "err localOnlyProperty"

-- loop-step-algorithm-member-check-runtime-receiver-dotted-counted [access-boundaries]: G(x) = { \n     public Algorithm(z) = z + x \n     0 \n } \n Use(y) = repeat(y.Algorithm(1), tick()), tick() \n Use(G)
def case_loop_step_algorithm_member_check_runtime_receiver_dotted_counted : Expr :=
  .algorithmExpr (alg [] [] [privateProp "G" (alg ["x"] [] [{ (publicLocalProp "Algorithm" (.localCapturedAncestorParams ["x"]) (alg ["z"] [] [] [(.binary .add (.param "z") (.param "x"))])) with requiredOwnerDepths := some [("x", some 0)] }] [.num 0]), privateProp "Use" (alg ["y"] [] [] [(.call (.resolve "repeat") [(.dotCall (.param "y") "Algorithm" (some [.num 1])), (.call (.resolve "tick") [])]), (.call (.resolve "tick") [])])] [(.call (.resolve "Use") [.resolve "G"])])
#guard obs case_loop_step_algorithm_member_check_runtime_receiver_dotted_counted == "err localOnlyProperty"

-- loop-step-algorithm-member-check-runtime-receiver-grouped-counted [access-boundaries]: G(x) = { \n     public Algorithm(z) = z + x \n     0 \n } \n Use(y) = repeat((y.Algorithm)(1), tick()), tick() \n Use(G)
def case_loop_step_algorithm_member_check_runtime_receiver_grouped_counted : Expr :=
  .algorithmExpr (alg [] [] [privateProp "G" (alg ["x"] [] [{ (publicLocalProp "Algorithm" (.localCapturedAncestorParams ["x"]) (alg ["z"] [] [] [(.binary .add (.param "z") (.param "x"))])) with requiredOwnerDepths := some [("x", some 0)] }] [.num 0]), privateProp "Use" (alg ["y"] [] [] [(.call (.resolve "repeat") [(.call (.dotCall (.param "y") "Algorithm" none) [.num 1]), (.call (.resolve "tick") [])]), (.call (.resolve "tick") [])])] [(.call (.resolve "Use") [.resolve "G"])])
#guard obs case_loop_step_algorithm_member_check_runtime_receiver_grouped_counted == "err localOnlyProperty"

-- loop-step-algorithm-member-admission-waits-for-the-first-iteration [access-boundaries]: Cap(meta r) = r \n Hold(v) = { \n   G(x) = if(x == 0, [v], repeat(v, 0)) \n   Cap(G(0)) \n } \n F(y) = { \n   Box = { public Algorithm(k) = if(true, k + 1, y + 0) } \n   P = A(0) \n   Q = P[0] \n   Sel(k) = if(k == 0, Hold(Box.Algorithm(5)), if(k == 1, P, if(k == 2, Q, 7))) \n   Cap(Sel(0)) \n } \n B = F(1).Algorithm \n A = B(0).Algorithm \n B(7), A(0), A(1), B(1)
def case_loop_step_algorithm_member_admission_waits_for_the_first_iteration : Expr :=
  .algorithmExpr (alg [] [] [privateProp "B" (.alias none [] [] ((.dotCall (.call (.resolve "F") [.num 1]) "Algorithm" none))), privateProp "A" (.alias none [] [] ((.dotCall (.call (.resolve "B") [.num 0]) "Algorithm" none))), privateProp "Cap" (algWithParameters [{ name := "r", kind := .metaRef }] [] [] [.param "r"]), privateProp "Hold" (alg ["v"] [] [{ (privateLocalProp "G" (.localCapturedAncestorParams ["v"]) (alg ["x"] [] [] [(.call (.resolve "if") [(.comparison (.param "x") [{ op := .eq, operand := (.num 0) }]), (.listLiteral [.param "v"]), (.call (.resolve "repeat") [.param "v", .num 0])])])) with requiredOwnerDepths := some [("v", some 0)] }] [(.call (.resolve "Cap") [(.call (.resolve "G") [.num 0])])]), privateProp "F" (alg ["y"] [] [privateProp "Box" (alg [] [] [{ (publicLocalProp "Algorithm" (.localCapturedAncestorParams ["y"]) (alg ["k"] [] [] [(.call (.resolve "if") [.boolLiteral true, (.binary .add (.param "k") (.num 1)), (.binary .add (.param "y") (.num 0))])])) with requiredOwnerDepths := some [("y", some 1)] }] []), privateProp "P" (alg [] [] [] [(.call (.resolve "A") [.num 0])]), privateProp "Q" (alg [] [] [] [(.index (.resolve "P") [.num 0])]), { (privateLocalProp "Sel" (.localCapturedAncestorParams ["y"]) (alg ["k"] [] [] [(.call (.resolve "if") [(.comparison (.param "k") [{ op := .eq, operand := (.num 0) }]), (.call (.resolve "Hold") [(.dotCall (.resolve "Box") "Algorithm" (some [.num 5]))]), (.call (.resolve "if") [(.comparison (.param "k") [{ op := .eq, operand := (.num 1) }]), .resolve "P", (.call (.resolve "if") [(.comparison (.param "k") [{ op := .eq, operand := (.num 2) }]), .resolve "Q", .num 7])])])])) with requiredOwnerDepths := some [("y", some 0)] }] [(.call (.resolve "Cap") [(.call (.resolve "Sel") [.num 0])])])] [(.call (.resolve "B") [.num 7]), (.call (.resolve "A") [.num 0]), (.call (.resolve "A") [.num 1]), (.call (.resolve "B") [.num 1])])
#guard obs case_loop_step_algorithm_member_admission_waits_for_the_first_iteration == "ok raw=S[7, L[6], 5, L[6]] n=4"

-- loop-step-member-selection-reads-a-runtime-receiver-at-the-setup [item-supply-vs-value]: Cap(meta r) = r \n Mark(t, v) = if(t >= 0, v, v) \n Box(k) = { \n     public Step(z) = z * 10 \n     k \n } \n F(y) = { \n   R = y \n   repeat(R.Step(1), 0), tick() \n } \n F(Mark(tick(), Cap(Box(0))).Algorithm)
def case_loop_step_member_selection_reads_a_runtime_receiver_at_the_setup : Expr :=
  .algorithmExpr (alg [] [] [privateProp "Cap" (algWithParameters [{ name := "r", kind := .metaRef }] [] [] [.param "r"]), privateProp "Mark" (alg ["t", "v"] [] [] [(.call (.resolve "if") [(.comparison (.param "t") [{ op := .ge, operand := (.num 0) }]), .param "v", .param "v"])]), privateProp "Box" (alg ["k"] [] [publicProp "Step" (alg ["z"] [] [] [(.binary .mul (.param "z") (.num 10))])] [.param "k"]), privateProp "F" (alg ["y"] [] [{ (privateLocalProp "R" (.localCapturedAncestorParams ["y"]) (.alias none [] [] (.param "y"))) with requiredOwnerDepths := some [("y", some 0)] }] [(.call (.resolve "repeat") [(.dotCall (.resolve "R") "Step" (some [.num 1])), .num 0]), (.call (.resolve "tick") [])])] [(.call (.resolve "F") [(.dotCall (.call (.resolve "Mark") [(.call (.resolve "tick") []), (.call (.resolve "Cap") [(.call (.resolve "Box") [.num 0])])]) "Algorithm" none)])])
#guard obs case_loop_step_member_selection_reads_a_runtime_receiver_at_the_setup == "ok raw=S[1, 2] n=1"

-- loop-step-grouped-member-step-reads-its-receiver-at-the-first-iteration [item-supply-vs-value]: Cap(meta r) = r \n Mark(t, v) = if(t >= 0, v, v) \n Box(k) = { \n     public Step(z) = z * 10 \n     k \n } \n F(y) = { \n   R = y \n   repeat((R.Step)(1), 0), tick() \n } \n F(Mark(tick(), Cap(Box(0))).Algorithm)
def case_loop_step_grouped_member_step_reads_its_receiver_at_the_first_iteration : Expr :=
  .algorithmExpr (alg [] [] [privateProp "Cap" (algWithParameters [{ name := "r", kind := .metaRef }] [] [] [.param "r"]), privateProp "Mark" (alg ["t", "v"] [] [] [(.call (.resolve "if") [(.comparison (.param "t") [{ op := .ge, operand := (.num 0) }]), .param "v", .param "v"])]), privateProp "Box" (alg ["k"] [] [publicProp "Step" (alg ["z"] [] [] [(.binary .mul (.param "z") (.num 10))])] [.param "k"]), privateProp "F" (alg ["y"] [] [{ (privateLocalProp "R" (.localCapturedAncestorParams ["y"]) (.alias none [] [] (.param "y"))) with requiredOwnerDepths := some [("y", some 0)] }] [(.call (.resolve "repeat") [(.call (.dotCall (.resolve "R") "Step" none) [.num 1]), .num 0]), (.call (.resolve "tick") [])])] [(.call (.resolve "F") [(.dotCall (.call (.resolve "Mark") [(.call (.resolve "tick") []), (.call (.resolve "Cap") [(.call (.resolve "Box") [.num 0])])]) "Algorithm" none)])])
#guard obs case_loop_step_grouped_member_step_reads_its_receiver_at_the_first_iteration == "ok raw=S[1, 1] n=1"

-- loop-step-grouped-algorithm-step-reads-its-receiver-at-the-first-iteration [item-supply-vs-value]: Cap(meta r) = r \n Mark(t, v) = if(t >= 0, v, v) \n Box(k) = { \n     public Step(z) = z * 10 \n     k \n } \n F(y) = { \n   R = y \n   repeat((R.Algorithm)(1), 0), tick() \n } \n F(Mark(tick(), Cap(Box(0))).Algorithm)
def case_loop_step_grouped_algorithm_step_reads_its_receiver_at_the_first_iteration : Expr :=
  .algorithmExpr (alg [] [] [privateProp "Cap" (algWithParameters [{ name := "r", kind := .metaRef }] [] [] [.param "r"]), privateProp "Mark" (alg ["t", "v"] [] [] [(.call (.resolve "if") [(.comparison (.param "t") [{ op := .ge, operand := (.num 0) }]), .param "v", .param "v"])]), privateProp "Box" (alg ["k"] [] [publicProp "Step" (alg ["z"] [] [] [(.binary .mul (.param "z") (.num 10))])] [.param "k"]), privateProp "F" (alg ["y"] [] [{ (privateLocalProp "R" (.localCapturedAncestorParams ["y"]) (.alias none [] [] (.param "y"))) with requiredOwnerDepths := some [("y", some 0)] }] [(.call (.resolve "repeat") [(.call (.dotCall (.resolve "R") "Algorithm" none) [.num 1]), .num 0]), (.call (.resolve "tick") [])])] [(.call (.resolve "F") [(.dotCall (.call (.resolve "Mark") [(.call (.resolve "tick") []), (.call (.resolve "Cap") [(.call (.resolve "Box") [.num 0])])]) "Algorithm" none)])])
#guard obs case_loop_step_grouped_algorithm_step_reads_its_receiver_at_the_first_iteration == "ok raw=S[1, 1] n=1"

-- loop-step-member-access-is-checked-at-the-first-iteration-zero-iterations [access-boundaries]: Cap(meta r) = r \n Mark(t, v) = if(t >= 0, v, v) \n Box(k) = { \n     public Step(z) = z + k \n     k \n } \n F(y) = { \n   R = y \n   repeat(R.Step(1), 0), tick() \n } \n F(Mark(tick(), Cap(Box(0))).Algorithm)
def case_loop_step_member_access_is_checked_at_the_first_iteration_zero_iterations : Expr :=
  .algorithmExpr (alg [] [] [privateProp "Cap" (algWithParameters [{ name := "r", kind := .metaRef }] [] [] [.param "r"]), privateProp "Mark" (alg ["t", "v"] [] [] [(.call (.resolve "if") [(.comparison (.param "t") [{ op := .ge, operand := (.num 0) }]), .param "v", .param "v"])]), privateProp "Box" (alg ["k"] [] [{ (publicLocalProp "Step" (.localCapturedAncestorParams ["k"]) (alg ["z"] [] [] [(.binary .add (.param "z") (.param "k"))])) with requiredOwnerDepths := some [("k", some 0)] }] [.param "k"]), privateProp "F" (alg ["y"] [] [{ (privateLocalProp "R" (.localCapturedAncestorParams ["y"]) (.alias none [] [] (.param "y"))) with requiredOwnerDepths := some [("y", some 0)] }] [(.call (.resolve "repeat") [(.dotCall (.resolve "R") "Step" (some [.num 1])), .num 0]), (.call (.resolve "tick") [])])] [(.call (.resolve "F") [(.dotCall (.call (.resolve "Mark") [(.call (.resolve "tick") []), (.call (.resolve "Cap") [(.call (.resolve "Box") [.num 0])])]) "Algorithm" none)])])
#guard obs case_loop_step_member_access_is_checked_at_the_first_iteration_zero_iterations == "ok raw=S[1, 2] n=1"

-- loop-step-member-access-is-checked-at-the-first-iteration-one-iteration [access-boundaries]: Cap(meta r) = r \n Mark(t, v) = if(t >= 0, v, v) \n Box(k) = { \n     public Step(z) = z + k \n     k \n } \n F(y) = { \n   R = y \n   repeat(R.Step(1), 1), tick() \n } \n F(Mark(tick(), Cap(Box(0))).Algorithm)
def case_loop_step_member_access_is_checked_at_the_first_iteration_one_iteration : Expr :=
  .algorithmExpr (alg [] [] [privateProp "Cap" (algWithParameters [{ name := "r", kind := .metaRef }] [] [] [.param "r"]), privateProp "Mark" (alg ["t", "v"] [] [] [(.call (.resolve "if") [(.comparison (.param "t") [{ op := .ge, operand := (.num 0) }]), .param "v", .param "v"])]), privateProp "Box" (alg ["k"] [] [{ (publicLocalProp "Step" (.localCapturedAncestorParams ["k"]) (alg ["z"] [] [] [(.binary .add (.param "z") (.param "k"))])) with requiredOwnerDepths := some [("k", some 0)] }] [.param "k"]), privateProp "F" (alg ["y"] [] [{ (privateLocalProp "R" (.localCapturedAncestorParams ["y"]) (.alias none [] [] (.param "y"))) with requiredOwnerDepths := some [("y", some 0)] }] [(.call (.resolve "repeat") [(.dotCall (.resolve "R") "Step" (some [.num 1])), .num 1]), (.call (.resolve "tick") [])])] [(.call (.resolve "F") [(.dotCall (.call (.resolve "Mark") [(.call (.resolve "tick") []), (.call (.resolve "Cap") [(.call (.resolve "Box") [.num 0])])]) "Algorithm" none)])])
#guard obs case_loop_step_member_access_is_checked_at_the_first_iteration_one_iteration == "err localOnlyProperty"

-- loop-step-member-access-is-checked-at-the-first-iteration-counted [access-boundaries]: Cap(meta r) = r \n Mark(t, v) = if(t >= 0, v, v) \n Box(k) = { \n     public Step(z) = z + k \n     k \n } \n F(y) = { \n   R = y \n   repeat(R.Step(1), tick()), tick() \n } \n F(Mark(tick(), Cap(Box(0))).Algorithm)
def case_loop_step_member_access_is_checked_at_the_first_iteration_counted : Expr :=
  .algorithmExpr (alg [] [] [privateProp "Cap" (algWithParameters [{ name := "r", kind := .metaRef }] [] [] [.param "r"]), privateProp "Mark" (alg ["t", "v"] [] [] [(.call (.resolve "if") [(.comparison (.param "t") [{ op := .ge, operand := (.num 0) }]), .param "v", .param "v"])]), privateProp "Box" (alg ["k"] [] [{ (publicLocalProp "Step" (.localCapturedAncestorParams ["k"]) (alg ["z"] [] [] [(.binary .add (.param "z") (.param "k"))])) with requiredOwnerDepths := some [("k", some 0)] }] [.param "k"]), privateProp "F" (alg ["y"] [] [{ (privateLocalProp "R" (.localCapturedAncestorParams ["y"]) (.alias none [] [] (.param "y"))) with requiredOwnerDepths := some [("y", some 0)] }] [(.call (.resolve "repeat") [(.dotCall (.resolve "R") "Step" (some [.num 1])), (.call (.resolve "tick") [])]), (.call (.resolve "tick") [])])] [(.call (.resolve "F") [(.dotCall (.call (.resolve "Mark") [(.call (.resolve "tick") []), (.call (.resolve "Cap") [(.call (.resolve "Box") [.num 0])])]) "Algorithm" none)])])
#guard obs case_loop_step_member_access_is_checked_at_the_first_iteration_counted == "err localOnlyProperty"

-- loop-step-extension-route-starts-from-the-receiver-zero-iterations [item-supply-vs-value]: Inc(x) = x + 1 \n 5.Inc().repeat(0)
def case_loop_step_extension_route_starts_from_the_receiver_zero_iterations : Expr :=
  .algorithmExpr (alg [] [] [privateProp "Inc" (alg ["x"] [] [] [(.binary .add (.param "x") (.num 1))])] [(.dotCall (.dotCall (.num 5) "Inc" (some [])) "repeat" (some [.num 0]))])
#guard obs case_loop_step_extension_route_starts_from_the_receiver_zero_iterations == "ok raw=5 n=1"

-- loop-step-extension-route-starts-from-the-receiver-two-iterations [item-supply-vs-value]: Inc(x) = x + 1 \n 5.Inc().repeat(2)
def case_loop_step_extension_route_starts_from_the_receiver_two_iterations : Expr :=
  .algorithmExpr (alg [] [] [privateProp "Inc" (alg ["x"] [] [] [(.binary .add (.param "x") (.num 1))])] [(.dotCall (.dotCall (.num 5) "Inc" (some [])) "repeat" (some [.num 2]))])
#guard obs case_loop_step_extension_route_starts_from_the_receiver_two_iterations == "ok raw=7 n=1"

-- loop-step-runtime-receiver-extension-zero-iterations [item-supply-vs-value]: Step(t, z) = t + z \n Use(y) = repeat(y.Step(1), 0), tick() \n Use(if(tick() >= 0, 5, 5))
def case_loop_step_runtime_receiver_extension_zero_iterations : Expr :=
  .algorithmExpr (alg [] [] [privateProp "Step" (alg ["t", "z"] [] [] [(.binary .add (.param "t") (.param "z"))]), privateProp "Use" (alg ["y"] [] [] [(.call (.resolve "repeat") [(.dotCall (.param "y") "Step" (some [.num 1])), .num 0]), (.call (.resolve "tick") [])])] [(.call (.resolve "Use") [(.call (.resolve "if") [(.comparison (.call (.resolve "tick") []) [{ op := .ge, operand := (.num 0) }]), .num 5, .num 5])])])
#guard obs case_loop_step_runtime_receiver_extension_zero_iterations == "ok raw=S[S[5, 1], 2] n=1"

-- loop-step-runtime-receiver-extension-one-iteration [item-supply-vs-value]: Step(t, z) = t + z \n Use(y) = repeat(y.Step(1), 1), tick() \n Use(if(tick() >= 0, 5, 5))
def case_loop_step_runtime_receiver_extension_one_iteration : Expr :=
  .algorithmExpr (alg [] [] [privateProp "Step" (alg ["t", "z"] [] [] [(.binary .add (.param "t") (.param "z"))]), privateProp "Use" (alg ["y"] [] [] [(.call (.resolve "repeat") [(.dotCall (.param "y") "Step" (some [.num 1])), .num 1]), (.call (.resolve "tick") [])])] [(.call (.resolve "Use") [(.call (.resolve "if") [(.comparison (.call (.resolve "tick") []) [{ op := .ge, operand := (.num 0) }]), .num 5, .num 5])])])
#guard obs case_loop_step_runtime_receiver_extension_one_iteration == "ok raw=S[6, 2] n=1"

-- loop-step-runtime-receiver-grouped-extension-zero-iterations [item-supply-vs-value]: Step(t, z) = t + z \n Use(y) = repeat((y.Step)(1), 0), tick() \n Use(if(tick() >= 0, 5, 5))
def case_loop_step_runtime_receiver_grouped_extension_zero_iterations : Expr :=
  .algorithmExpr (alg [] [] [privateProp "Step" (alg ["t", "z"] [] [] [(.binary .add (.param "t") (.param "z"))]), privateProp "Use" (alg ["y"] [] [] [(.call (.resolve "repeat") [(.call (.dotCall (.param "y") "Step" none) [.num 1]), .num 0]), (.call (.resolve "tick") [])])] [(.call (.resolve "Use") [(.call (.resolve "if") [(.comparison (.call (.resolve "tick") []) [{ op := .ge, operand := (.num 0) }]), .num 5, .num 5])])])
#guard obs case_loop_step_runtime_receiver_grouped_extension_zero_iterations == "ok raw=S[1, 1] n=1"

-- loop-step-runtime-receiver-unknown-name-zero-iterations [item-supply-vs-value]: Use(y) = repeat(y.Nope(1), 0), tick() \n Use(if(tick() >= 0, 5, 5))
def case_loop_step_runtime_receiver_unknown_name_zero_iterations : Expr :=
  .algorithmExpr (alg [] [] [privateProp "Use" (alg ["y"] [] [] [(.call (.resolve "repeat") [(.dotCall (.param "y") "Nope" (some [.num 1])), .num 0]), (.call (.resolve "tick") [])])] [(.call (.resolve "Use") [(.call (.resolve "if") [(.comparison (.call (.resolve "tick") []) [{ op := .ge, operand := (.num 0) }]), .num 5, .num 5])])])
#guard obs case_loop_step_runtime_receiver_unknown_name_zero_iterations == "ok raw=S[S[5, 1], 2] n=1"

-- loop-step-runtime-receiver-unknown-name-one-iteration [item-supply-vs-value]: Use(y) = repeat(y.Nope(1), 1), tick() \n Use(if(tick() >= 0, 5, 5))
def case_loop_step_runtime_receiver_unknown_name_one_iteration : Expr :=
  .algorithmExpr (alg [] [] [privateProp "Use" (alg ["y"] [] [] [(.call (.resolve "repeat") [(.dotCall (.param "y") "Nope" (some [.num 1])), .num 1]), (.call (.resolve "tick") [])])] [(.call (.resolve "Use") [(.call (.resolve "if") [(.comparison (.call (.resolve "tick") []) [{ op := .ge, operand := (.num 0) }]), .num 5, .num 5])])])
#guard obs case_loop_step_runtime_receiver_unknown_name_one_iteration == "err unknownName"

-- loop-step-alias-of-runtime-alias-selects-the-declared-member [name-resolution]: Box = { \n   public Algorithm(k) = k + 1 \n   public Inc(k) = k + 1 \n   0 \n } \n F(y) = { \n   R = y \n   A = R.Algorithm \n   repeat(A(5), 1) \n } \n F(Box)
def case_loop_step_alias_of_runtime_alias_selects_the_declared_member : Expr :=
  .algorithmExpr (alg [] [] [privateProp "Box" (alg [] [] [publicProp "Algorithm" (alg ["k"] [] [] [(.binary .add (.param "k") (.num 1))]), publicProp "Inc" (alg ["k"] [] [] [(.binary .add (.param "k") (.num 1))])] [.num 0]), privateProp "F" (alg ["y"] [] [{ (privateLocalProp "R" (.localCapturedAncestorParams ["y"]) (.alias none [] [] (.param "y"))) with requiredOwnerDepths := some [("y", some 0)] }, { (privateLocalProp "A" (.localCapturedAncestorParams ["y"]) (.alias none [] [] ((.dotCall (.resolve "R") "Algorithm" none)))) with requiredOwnerDepths := some [("y", some 0)] }] [(.call (.resolve "repeat") [(.call (.resolve "A") [.num 5]), .num 1])])] [(.call (.resolve "F") [.resolve "Box"])])
#guard obs case_loop_step_alias_of_runtime_alias_selects_the_declared_member == "ok raw=6 n=1"

-- loop-step-alias-of-runtime-alias-calls-the-declared-member [name-resolution]: Box = { \n   public Algorithm(z) = z * 10 \n   0 \n } \n F(y) = { \n   R = y \n   A = R.Algorithm \n   repeat(A(1), 1) \n } \n F(Box)
def case_loop_step_alias_of_runtime_alias_calls_the_declared_member : Expr :=
  .algorithmExpr (alg [] [] [privateProp "Box" (alg [] [] [publicProp "Algorithm" (alg ["z"] [] [] [(.binary .mul (.param "z") (.num 10))])] [.num 0]), privateProp "F" (alg ["y"] [] [{ (privateLocalProp "R" (.localCapturedAncestorParams ["y"]) (.alias none [] [] (.param "y"))) with requiredOwnerDepths := some [("y", some 0)] }, { (privateLocalProp "A" (.localCapturedAncestorParams ["y"]) (.alias none [] [] ((.dotCall (.resolve "R") "Algorithm" none)))) with requiredOwnerDepths := some [("y", some 0)] }] [(.call (.resolve "repeat") [(.call (.resolve "A") [.num 1]), .num 1])])] [(.call (.resolve "F") [.resolve "Box"])])
#guard obs case_loop_step_alias_of_runtime_alias_calls_the_declared_member == "ok raw=10 n=1"

-- loop-step-family-no-match-is-ordinary [conditionals]: F(0) = 1 \n F(1) = 2 \n repeat(F(5), 1)
def case_loop_step_family_no_match_is_ordinary : Expr :=
  .algorithmExpr (alg [] [] [privateProp "F" (.conditional none [] [⟨.litInt 0, (alg [] [] [] [.num 1])⟩, ⟨.litInt 1, (alg [] [] [] [.num 2])⟩])] [(.call (.resolve "repeat") [(.call (.resolve "F") [.num 5]), .num 1])])
#guard obs case_loop_step_family_no_match_is_ordinary == "err branch"

-- loop-step-lazy-builtin-roles [collection-builtins]: repeat(if(false, 1 / 0, 2), 1)
def case_loop_step_lazy_builtin_roles : Expr :=
  .algorithmExpr (alg [] [] [] [(.call (.resolve "repeat") [(.call (.resolve "if") [.boolLiteral false, (.binary .div (.num 1) (.num 0)), .num 2]), .num 1])])
#guard obs case_loop_step_lazy_builtin_roles == "ok raw=2 n=1"

-- loop-step-builtin-argument-blame [errors]: G(z) = repeat(count({ q + 1 }), 1) \n G(0)
def case_loop_step_builtin_argument_blame : Expr :=
  .algorithmExpr (alg [] [] [privateProp "G" (alg ["z"] [] [] [(.call (.resolve "repeat") [(.call (.resolve "count") [(.algorithmExpr (alg ["q"] [] [] [(.binary .add (.param "q") (.num 1))]))]), .num 1])])] [(.call (.resolve "G") [.num 0])])
#guard obs case_loop_step_builtin_argument_blame == "err unresolvedImplicitParams"

-- loop-meta-plain-and-dot [variadic-calls]: Step(x) = x + 1, x < 3 \n Inc(x) = x + 1 \n while(Step(0)), Step(0).while, Step(0).while(), repeat(Inc(0), 5), Inc(0).repeat(5)
def case_loop_meta_plain_and_dot : Expr :=
  .algorithmExpr (alg [] [] [privateProp "Step" (alg ["x"] [] [] [(.binary .add (.param "x") (.num 1)), (.comparison (.param "x") [{ op := .lt, operand := (.num 3) }])]), privateProp "Inc" (alg ["x"] [] [] [(.binary .add (.param "x") (.num 1))])] [(.call (.resolve "while") [(.call (.resolve "Step") [.num 0])]), (.dotCall (.call (.resolve "Step") [.num 0]) "while" none), (.dotCall (.call (.resolve "Step") [.num 0]) "while" (some [])), (.call (.resolve "repeat") [(.call (.resolve "Inc") [.num 0]), .num 5]), (.dotCall (.call (.resolve "Inc") [.num 0]) "repeat" (some [.num 5]))])
#guard obs case_loop_meta_plain_and_dot == "ok raw=S[3, 3, 3, 5, 5] n=5"

-- loop-meta-no-implicit-provenance [errors]: Step(x) = x + 1, x < 3 \n Start = Step(0) \n Start.while
def case_loop_meta_no_implicit_provenance : Expr :=
  .algorithmExpr (alg [] [] [privateProp "Start" (alg [] [] [] [(.call (.resolve "Step") [.num 0])]), privateProp "Step" (alg ["x"] [] [] [(.binary .add (.param "x") (.num 1)), (.comparison (.param "x") [{ op := .lt, operand := (.num 3) }])])] [(.dotCall (.resolve "Start") "while" none)])
#guard obs case_loop_meta_no_implicit_provenance == "err notAnAlgorithm"

-- loop-meta-zero-state [empty-visible-vs-spread]: Z = false \n Z().while, Z().repeat(0)
def case_loop_meta_zero_state : Expr :=
  .algorithmExpr (alg [] [] [privateProp "Z" (alg [] [] [] [.boolLiteral false])] [(.dotCall (.call (.resolve "Z") []) "while" none), (.dotCall (.call (.resolve "Z") []) "repeat" (some [.num 0]))])
#guard obs case_loop_meta_zero_state == "ok raw=S[S[], S[]] n=2"

-- loop-meta-spread-before-count [errors]: Inc(x) = x + 1 \n Inc([1][5]*).repeat(1 / 0)
def case_loop_meta_spread_before_count : Expr :=
  .algorithmExpr (alg [] [] [privateProp "Inc" (alg ["x"] [] [] [(.binary .add (.param "x") (.num 1))])] [(.dotCall (.call (.resolve "Inc") [(.sequenceSpread (.index (.listLiteral [.num 1]) [.num 5]))]) "repeat" (some [(.binary .div (.num 1) (.num 0))]))])
#guard obs case_loop_meta_spread_before_count == "err index"

-- loop-meta-qualified-step [name-resolution]: Box = { S(x) = x + 1, x < 3 } \n Box.S(0).while
def case_loop_meta_qualified_step : Expr :=
  .algorithmExpr (alg [] [] [privateProp "Box" (alg [] [] [privateProp "S" (alg ["x"] [] [] [(.binary .add (.param "x") (.num 1)), (.comparison (.param "x") [{ op := .lt, operand := (.num 3) }])])] [])] [(.dotCall (.dotCall (.resolve "Box") "S" (some [.num 0])) "while" none)])
#guard obs case_loop_meta_qualified_step == "ok raw=3 n=1"

-- loop-meta-exact-arity [errors]: Step(x) = x + 1, x < 3 \n while(Step, 0)
def case_loop_meta_exact_arity : Expr :=
  .algorithmExpr (alg [] [] [privateProp "Step" (alg ["x"] [] [] [(.binary .add (.param "x") (.num 1)), (.comparison (.param "x") [{ op := .lt, operand := (.num 3) }])])] [(.call (.resolve "while") [.resolve "Step", .num 0])])
#guard obs case_loop_meta_exact_arity == "err arity"

-- loop-meta-forwarding [variadic-calls]: Step(x) = x + 1, x < 3 \n W(step) = while(step) \n W(Step(0))
def case_loop_meta_forwarding : Expr :=
  .algorithmExpr (alg [] [] [privateProp "Step" (alg ["x"] [] [] [(.binary .add (.param "x") (.num 1)), (.comparison (.param "x") [{ op := .lt, operand := (.num 3) }])]), privateProp "W" (alg ["step"] [] [] [(.call (.resolve "while") [.param "step"])])] [(.call (.resolve "W") [(.call (.resolve "Step") [.num 0])])])
#guard obs case_loop_meta_forwarding == "ok raw=3 n=1"

-- property-value-boundary [item-supply-vs-value]: Coordinates = 10, 20 \n Coordinates \n Coordinates*, 997
def case_property_value_boundary : Expr :=
  .algorithmExpr (alg [] [] [privateProp "Coordinates" (alg [] [] [] [.num 10, .num 20])] [.resolve "Coordinates", (.sequenceSpread (.resolve "Coordinates")), .num 997])
#guard obs case_property_value_boundary == "ok raw=S[S[10, 20], 10, 20, 997] n=4"

#guard cacheEntries case_property_value_boundary "Coordinates" == some 1
#guard cacheTotal case_property_value_boundary == some 1
-- spread-capture-count [item-supply-vs-value]: A = [1, 2, 3] \n  \n (A*).count
def case_spread_capture_count : Expr :=
  .algorithmExpr (alg [] [] [privateProp "A" (alg [] [] [] [(.listLiteral [.num 1, .num 2, .num 3])])] [(.dotCall (.capture [(.sequenceSpread (.resolve "A"))]) "count" none)])
#guard obs case_spread_capture_count == "ok raw=3 n=1"

-- repeated-spread-fixed-point [item-supply-vs-value]: Collect(*items) = items \n A = [[1, 2], [3, 4]] \n  \n Collect(A*) \n Collect(A**) \n Collect((A*)*)
def case_repeated_spread_fixed_point : Expr :=
  .algorithmExpr (alg [] [] [privateProp "A" (alg [] [] [] [(.listLiteral [(.listLiteral [.num 1, .num 2]), (.listLiteral [.num 3, .num 4])])]), privateProp "Collect" (algWithParameters [{ name := "items", kind := .collecting }] [] [] [.param "items"])] [(.call (.resolve "Collect") [(.sequenceSpread (.resolve "A"))]), (.call (.resolve "Collect") [(.sequenceSpread (.sequenceSpread (.resolve "A")))]), (.call (.resolve "Collect") [(.sequenceSpread (.capture [(.sequenceSpread (.resolve "A"))]))])])
#guard obs case_repeated_spread_fixed_point == "ok raw=S[L[L[1, 2], L[3, 4]], L[L[1, 2], L[3, 4]], L[L[1, 2], L[3, 4]]] n=3"

-- repeated-spread-singleton-opens [item-supply-vs-value]: Collect(*items) = items \n  \n Collect([[7]]*) \n Collect([[7]]**) \n Collect([7]*) \n Collect([7]**)
def case_repeated_spread_singleton_opens : Expr :=
  .algorithmExpr (alg [] [] [privateProp "Collect" (algWithParameters [{ name := "items", kind := .collecting }] [] [] [.param "items"])] [(.call (.resolve "Collect") [(.sequenceSpread (.listLiteral [(.listLiteral [.num 7])]))]), (.call (.resolve "Collect") [(.sequenceSpread (.sequenceSpread (.listLiteral [(.listLiteral [.num 7])])))]), (.call (.resolve "Collect") [(.sequenceSpread (.listLiteral [.num 7]))]), (.call (.resolve "Collect") [(.sequenceSpread (.sequenceSpread (.listLiteral [.num 7])))])])
#guard obs case_repeated_spread_singleton_opens == "ok raw=S[L[L[7]], L[7], L[7], L[7]] n=4"

-- scalar-spread-neutral [item-supply-vs-value]: Collect(*items) = items \n  \n Collect(5) \n Collect(5*)
def case_scalar_spread_neutral : Expr :=
  .algorithmExpr (alg [] [] [privateProp "Collect" (algWithParameters [{ name := "items", kind := .collecting }] [] [] [.param "items"])] [(.call (.resolve "Collect") [.num 5]), (.call (.resolve "Collect") [(.sequenceSpread (.num 5))])])
#guard obs case_scalar_spread_neutral == "ok raw=S[L[5], L[5]] n=2"

-- select-spread-vs-capture-select [item-supply-vs-value]: A = [[1, 2], [3, 4]] \n  \n (A[0])*, \n (A*)[0]
def case_select_spread_vs_capture_select : Expr :=
  .algorithmExpr (alg [] [] [privateProp "A" (alg [] [] [] [(.listLiteral [(.listLiteral [.num 1, .num 2]), (.listLiteral [.num 3, .num 4])])])] [(.sequenceSpread (.index (.resolve "A") [.num 0])), (.index (.capture [(.sequenceSpread (.resolve "A"))]) [.num 0])])
#guard obs case_select_spread_vs_capture_select == "ok raw=S[1, 2, L[1, 2]] n=3"

-- fixed-call-preserves-boundaries [item-supply-vs-value]: Pair = 10, 20 \n Add(x, y) = x + y \n  \n Add(Pair)
def case_fixed_call_preserves_boundaries : Expr :=
  .algorithmExpr (alg [] [] [privateProp "Pair" (alg [] [] [] [.num 10, .num 20]), privateProp "Add" (alg ["x", "y"] [] [] [(.binary .add (.param "x") (.param "y"))])] [(.call (.resolve "Add") [.resolve "Pair"])])
#guard obs case_fixed_call_preserves_boundaries == "err arity"

#guard errorObs case_fixed_call_preserves_boundaries == .matched (some { kind := "arity", names := [], counts := [2, 1] })
-- spread-fills-remaining-slots [item-supply-vs-value]: Tail = 2, 3 \n Use(a, b, c) = a + b + c \n  \n Use(1, Tail*)
def case_spread_fills_remaining_slots : Expr :=
  .algorithmExpr (alg [] [] [privateProp "Tail" (alg [] [] [] [.num 2, .num 3]), privateProp "Use" (alg ["a", "b", "c"] [] [] [(.binary .add (.binary .add (.param "a") (.param "b")) (.param "c"))])] [(.call (.resolve "Use") [.num 1, (.sequenceSpread (.resolve "Tail"))])])
#guard obs case_spread_fills_remaining_slots == "ok raw=6 n=1"

-- empty-count-one-arg [empty-visible-vs-spread]: count(())
def case_empty_count_one_arg : Expr :=
  .algorithmExpr (alg [] [] [] [(.call (.resolve "count") [.emptySequence])])
#guard obs case_empty_count_one_arg == "ok raw=0 n=1"

-- empty-count-two-args [empty-visible-vs-spread]: count(((), ()))
def case_empty_count_two_args : Expr :=
  .algorithmExpr (alg [] [] [] [(.call (.resolve "count") [(.capture [.emptySequence, .emptySequence])])])
#guard obs case_empty_count_two_args == "ok raw=2 n=1"

-- fixed-empty-arg-visible [empty-visible-vs-spread]: F(a) = a \n F(())
def case_fixed_empty_arg_visible : Expr :=
  .algorithmExpr (alg [] [] [privateProp "F" (alg ["a"] [] [] [.param "a"])] [(.call (.resolve "F") [.emptySequence])])
#guard obs case_fixed_empty_arg_visible == "ok raw=S[] n=1"

-- fixed-empty-spread-zero-items [empty-visible-vs-spread]: F(a) = a \n F(()*)
def case_fixed_empty_spread_zero_items : Expr :=
  .algorithmExpr (alg [] [] [privateProp "F" (alg ["a"] [] [] [.param "a"])] [(.call (.resolve "F") [(.sequenceSpread (.emptySequence))])])
#guard obs case_fixed_empty_spread_zero_items == "err arity"

#guard errorObs case_fixed_empty_spread_zero_items == .matched (some { kind := "arity", names := [], counts := [1, 0] })
-- variadic-empty-arg-vs-spread [empty-visible-vs-spread]: F(*a) = a.count \n F((), ())
def case_variadic_empty_arg_vs_spread : Expr :=
  .algorithmExpr (alg [] [] [privateProp "F" (algWithParameters [{ name := "a", kind := .collecting }] [] [] [(.dotCall (.param "a") "count" none)])] [(.call (.resolve "F") [.emptySequence, .emptySequence])])
#guard obs case_variadic_empty_arg_vs_spread == "ok raw=2 n=1"

-- spread-empty-in-sequence [empty-visible-vs-spread]: (()*, 99)
def case_spread_empty_in_sequence : Expr :=
  .algorithmExpr (alg [] [] [] [(.capture [(.sequenceSpread (.emptySequence)), .num 99])])
#guard obs case_spread_empty_in_sequence == "ok raw=99 n=1"

-- empty-visible-in-sequence [empty-visible-vs-spread]: ((), 99)
def case_empty_visible_in_sequence : Expr :=
  .algorithmExpr (alg [] [] [] [(.capture [.emptySequence, .num 99])])
#guard obs case_empty_visible_in_sequence == "ok raw=S[S[], 99] n=1"

-- empty-visible-at-root [empty-visible-vs-spread]: (), 99
def case_empty_visible_at_root : Expr :=
  .algorithmExpr (alg [] [] [] [.emptySequence, .num 99])
#guard obs case_empty_visible_at_root == "ok raw=S[S[], 99] n=2"

-- spread-pair-collector-binder-and-pattern [item-supply-vs-value]: Coll(*xs) = xs \n Id(x) = x \n AddPair((x, y)) = x + y \n P = [(1, 2)] \n Coll(P*) \n Id(P*) \n AddPair(P*)
def case_spread_pair_collector_binder_and_pattern : Expr :=
  .algorithmExpr (alg [] [] [privateProp "P" (alg [] [] [] [(.listLiteral [(.capture [.num 1, .num 2])])]), privateProp "Coll" (algWithParameters [{ name := "xs", kind := .collecting }] [] [] [.param "xs"]), privateProp "Id" (alg ["x"] [] [] [.param "x"]), privateProp "AddPair" (algWithParameterPatterns [.sequenceValue [.capture { name := "x" }, .capture { name := "y" }]] [] [] [(.binary .add (.param "x") (.param "y"))])] [(.call (.resolve "Coll") [(.sequenceSpread (.resolve "P"))]), (.call (.resolve "Id") [(.sequenceSpread (.resolve "P"))]), (.call (.resolve "AddPair") [(.sequenceSpread (.resolve "P"))])])
#guard obs case_spread_pair_collector_binder_and_pattern == "ok raw=S[L[S[1, 2]], S[1, 2], 3] n=3"

-- decon-pair [deconstruction]: x, y = 1, 2 \n x \n y
def case_decon_pair : Expr :=
  .algorithmExpr (alg [] [] [privateProp "$deconstruct$0" (alg [] [] [] [.num 1, .num 2]), privateProp "x" (alg [] [] [] [(.call (.algorithmExpr (algWithParameterPatterns [.unpacking [.capture { name := "x" }, .capture { name := "y" }]] [] [] [.param "x"])) [.resolve "$deconstruct$0"])]), privateProp "y" (alg [] [] [] [(.call (.algorithmExpr (algWithParameterPatterns [.unpacking [.capture { name := "x" }, .capture { name := "y" }]] [] [] [.param "y"])) [.resolve "$deconstruct$0"])])] [.resolve "x", .resolve "y"])
#guard obs case_decon_pair == "ok raw=S[1, 2] n=2"

-- decon-rhs-implicit-parameter [deconstruction]: F = { \n     a, b = x, 10 \n     a + b \n } \n F(1)
def case_decon_rhs_implicit_parameter : Expr :=
  .algorithmExpr (alg [] [] [privateProp "F" (alg ["x"] [] [{ (privateLocalProp "$deconstruct$0" (.localCapturedAncestorParams ["x"]) (alg [] [] [] [.param "x", .num 10])) with requiredOwnerDepths := some [("x", some 0)] }, { (privateLocalProp "a" (.localCapturedAncestorParams ["x"]) (alg [] [] [] [(.call (.algorithmExpr (algWithParameterPatterns [.unpacking [.capture { name := "a" }, .capture { name := "b" }]] [] [] [.param "a"])) [.resolve "$deconstruct$0"])])) with requiredOwnerDepths := some [("x", some 0)] }, { (privateLocalProp "b" (.localCapturedAncestorParams ["x"]) (alg [] [] [] [(.call (.algorithmExpr (algWithParameterPatterns [.unpacking [.capture { name := "a" }, .capture { name := "b" }]] [] [] [.param "b"])) [.resolve "$deconstruct$0"])])) with requiredOwnerDepths := some [("x", some 0)] }] [(.binary .add (.resolve "a") (.resolve "b"))])] [(.call (.resolve "F") [.num 1])])
#guard obs case_decon_rhs_implicit_parameter == "ok raw=11 n=1"

-- decon-rhs-brace-scope [deconstruction]: F = { \n     Q = 100 \n     a, b = { Q = 7 \n         Q, 10 } \n     a + b \n } \n F
def case_decon_rhs_brace_scope : Expr :=
  .algorithmExpr (alg [] [] [privateProp "F" (alg [] [] [privateProp "Q" (alg [] [] [] [.num 100]), privateProp "$deconstruct$0" (alg [] [] [] [(.algorithmExpr (alg [] [] [privateProp "Q" (alg [] [] [] [.num 7])] [.resolve "Q", .num 10]))]), privateProp "a" (alg [] [] [] [(.call (.algorithmExpr (algWithParameterPatterns [.unpacking [.capture { name := "a" }, .capture { name := "b" }]] [] [] [.param "a"])) [.resolve "$deconstruct$0"])]), privateProp "b" (alg [] [] [] [(.call (.algorithmExpr (algWithParameterPatterns [.unpacking [.capture { name := "a" }, .capture { name := "b" }]] [] [] [.param "b"])) [.resolve "$deconstruct$0"])])] [(.binary .add (.resolve "a") (.resolve "b"))])] [.resolve "F"])
#guard obs case_decon_rhs_brace_scope == "ok raw=17 n=1"

-- decon-rhs-lifted-parameter-order [deconstruction]: P = x * 2 \n R = y * 3 \n F = { \n     a, b = P, 10 \n     R + a + b \n } \n F(1, 2)
def case_decon_rhs_lifted_parameter_order : Expr :=
  .algorithmExpr (alg [] [] [privateProp "P" (alg ["x"] [] [] [(.binary .mul (.param "x") (.num 2))]), privateProp "R" (alg ["y"] [] [] [(.binary .mul (.param "y") (.num 3))]), privateProp "F" (alg ["x", "y"] [] [{ (privateLocalProp "$deconstruct$0" (.localCapturedAncestorParams ["x"]) (alg [] [] [] [(.call (.resolve "P") [.param "x"]), .num 10])) with requiredOwnerDepths := some [("x", some 0)] }, { (privateLocalProp "a" (.localCapturedAncestorParams ["x"]) (alg [] [] [] [(.call (.algorithmExpr (algWithParameterPatterns [.unpacking [.capture { name := "a" }, .capture { name := "b" }]] [] [] [.param "a"])) [.resolve "$deconstruct$0"])])) with requiredOwnerDepths := some [("x", some 0)] }, { (privateLocalProp "b" (.localCapturedAncestorParams ["x"]) (alg [] [] [] [(.call (.algorithmExpr (algWithParameterPatterns [.unpacking [.capture { name := "a" }, .capture { name := "b" }]] [] [] [.param "b"])) [.resolve "$deconstruct$0"])])) with requiredOwnerDepths := some [("x", some 0)] }] [(.binary .add (.binary .add (.call (.resolve "R") [.param "y"]) (.resolve "a")) (.resolve "b"))])] [(.call (.resolve "F") [.num 1, .num 2])])
#guard obs case_decon_rhs_lifted_parameter_order == "ok raw=18 n=1"

-- decon-collecting-tail [deconstruction]: x, *rest = 1, 2, 3 \n rest
def case_decon_collecting_tail : Expr :=
  .algorithmExpr (alg [] [] [privateProp "$deconstruct$0" (alg [] [] [] [.num 1, .num 2, .num 3]), privateProp "x" (alg [] [] [] [(.call (.algorithmExpr (algWithParameterPatterns [.unpacking [.capture { name := "x" }, .capture { name := "rest", kind := .collecting }]] [] [] [.param "x"])) [.resolve "$deconstruct$0"])]), privateProp "rest" (alg [] [] [] [(.call (.algorithmExpr (algWithParameterPatterns [.unpacking [.capture { name := "x" }, .capture { name := "rest", kind := .collecting }]] [] [] [.param "rest"])) [.resolve "$deconstruct$0"])])] [.resolve "rest"])
#guard obs case_decon_collecting_tail == "ok raw=L[2, 3] n=1"

-- decon-collecting-head [deconstruction]: *head, last = 1, 2, 3 \n head \n last
def case_decon_collecting_head : Expr :=
  .algorithmExpr (alg [] [] [privateProp "$deconstruct$0" (alg [] [] [] [.num 1, .num 2, .num 3]), privateProp "head" (alg [] [] [] [(.call (.algorithmExpr (algWithParameterPatterns [.unpacking [.capture { name := "head", kind := .collecting }, .capture { name := "last" }]] [] [] [.param "head"])) [.resolve "$deconstruct$0"])]), privateProp "last" (alg [] [] [] [(.call (.algorithmExpr (algWithParameterPatterns [.unpacking [.capture { name := "head", kind := .collecting }, .capture { name := "last" }]] [] [] [.param "last"])) [.resolve "$deconstruct$0"])])] [.resolve "head", .resolve "last"])
#guard obs case_decon_collecting_head == "ok raw=S[L[1, 2], 3] n=2"

-- decon-collecting-middle [deconstruction]: x, *middle, z = 1, 2, 3, 4 \n middle
def case_decon_collecting_middle : Expr :=
  .algorithmExpr (alg [] [] [privateProp "$deconstruct$0" (alg [] [] [] [.num 1, .num 2, .num 3, .num 4]), privateProp "x" (alg [] [] [] [(.call (.algorithmExpr (algWithParameterPatterns [.unpacking [.capture { name := "x" }, .capture { name := "middle", kind := .collecting }, .capture { name := "z" }]] [] [] [.param "x"])) [.resolve "$deconstruct$0"])]), privateProp "middle" (alg [] [] [] [(.call (.algorithmExpr (algWithParameterPatterns [.unpacking [.capture { name := "x" }, .capture { name := "middle", kind := .collecting }, .capture { name := "z" }]] [] [] [.param "middle"])) [.resolve "$deconstruct$0"])]), privateProp "z" (alg [] [] [] [(.call (.algorithmExpr (algWithParameterPatterns [.unpacking [.capture { name := "x" }, .capture { name := "middle", kind := .collecting }, .capture { name := "z" }]] [] [] [.param "z"])) [.resolve "$deconstruct$0"])])] [.resolve "middle"])
#guard obs case_decon_collecting_middle == "ok raw=L[2, 3] n=1"

-- decon-empty-collecting [deconstruction]: x, *rest = 1 \n rest \n x
def case_decon_empty_collecting : Expr :=
  .algorithmExpr (alg [] [] [privateProp "$deconstruct$0" (alg [] [] [] [.num 1]), privateProp "x" (alg [] [] [] [(.call (.algorithmExpr (algWithParameterPatterns [.unpacking [.capture { name := "x" }, .capture { name := "rest", kind := .collecting }]] [] [] [.param "x"])) [.resolve "$deconstruct$0"])]), privateProp "rest" (alg [] [] [] [(.call (.algorithmExpr (algWithParameterPatterns [.unpacking [.capture { name := "x" }, .capture { name := "rest", kind := .collecting }]] [] [] [.param "rest"])) [.resolve "$deconstruct$0"])])] [.resolve "rest", .resolve "x"])
#guard obs case_decon_empty_collecting == "ok raw=S[L[], 1] n=2"

-- decon-arity-under [deconstruction]: x, y = 1 \n x
def case_decon_arity_under : Expr :=
  .algorithmExpr (alg [] [] [privateProp "$deconstruct$0" (alg [] [] [] [.num 1]), privateProp "x" (alg [] [] [] [(.call (.algorithmExpr (algWithParameterPatterns [.unpacking [.capture { name := "x" }, .capture { name := "y" }]] [] [] [.param "x"])) [.resolve "$deconstruct$0"])]), privateProp "y" (alg [] [] [] [(.call (.algorithmExpr (algWithParameterPatterns [.unpacking [.capture { name := "x" }, .capture { name := "y" }]] [] [] [.param "y"])) [.resolve "$deconstruct$0"])])] [.resolve "x"])
#guard obs case_decon_arity_under == "err arity"

#guard errorObs case_decon_arity_under == .matched (some { kind := "arity", names := [], counts := [2, 1] })
-- decon-arity-over [deconstruction]: x, y = 1, 2, 3 \n x
def case_decon_arity_over : Expr :=
  .algorithmExpr (alg [] [] [privateProp "$deconstruct$0" (alg [] [] [] [.num 1, .num 2, .num 3]), privateProp "x" (alg [] [] [] [(.call (.algorithmExpr (algWithParameterPatterns [.unpacking [.capture { name := "x" }, .capture { name := "y" }]] [] [] [.param "x"])) [.resolve "$deconstruct$0"])]), privateProp "y" (alg [] [] [] [(.call (.algorithmExpr (algWithParameterPatterns [.unpacking [.capture { name := "x" }, .capture { name := "y" }]] [] [] [.param "y"])) [.resolve "$deconstruct$0"])])] [.resolve "x"])
#guard obs case_decon_arity_over == "err arity"

#guard errorObs case_decon_arity_over == .matched (some { kind := "arity", names := [], counts := [2, 3] })
-- decon-unpacks-stored-value [deconstruction]: A = 1, 2, 3 \n x, y, z = A \n y
def case_decon_unpacks_stored_value : Expr :=
  .algorithmExpr (alg [] [] [privateProp "A" (alg [] [] [] [.num 1, .num 2, .num 3]), privateProp "$deconstruct$0" (alg [] [] [] [.resolve "A"]), privateProp "x" (alg [] [] [] [(.call (.algorithmExpr (algWithParameterPatterns [.unpacking [.capture { name := "x" }, .capture { name := "y" }, .capture { name := "z" }]] [] [] [.param "x"])) [.resolve "$deconstruct$0"])]), privateProp "y" (alg [] [] [] [(.call (.algorithmExpr (algWithParameterPatterns [.unpacking [.capture { name := "x" }, .capture { name := "y" }, .capture { name := "z" }]] [] [] [.param "y"])) [.resolve "$deconstruct$0"])]), privateProp "z" (alg [] [] [] [(.call (.algorithmExpr (algWithParameterPatterns [.unpacking [.capture { name := "x" }, .capture { name := "y" }, .capture { name := "z" }]] [] [] [.param "z"])) [.resolve "$deconstruct$0"])])] [.resolve "y"])
#guard obs case_decon_unpacks_stored_value == "ok raw=2 n=1"

-- decon-named-spread-intermediate-binds-its-element [deconstruction]: Points = [(10, 20)] \n Point = Points* \n x, y = Point \n x, y
def case_decon_named_spread_intermediate_binds_its_element : Expr :=
  .algorithmExpr (alg [] [] [privateProp "Points" (alg [] [] [] [(.listLiteral [(.capture [.num 10, .num 20])])]), privateProp "Point" (alg [] [] [] [(.sequenceSpread (.resolve "Points"))]), privateProp "$deconstruct$0" (alg [] [] [] [.resolve "Point"]), privateProp "x" (alg [] [] [] [(.call (.algorithmExpr (algWithParameterPatterns [.unpacking [.capture { name := "x" }, .capture { name := "y" }]] [] [] [.param "x"])) [.resolve "$deconstruct$0"])]), privateProp "y" (alg [] [] [] [(.call (.algorithmExpr (algWithParameterPatterns [.unpacking [.capture { name := "x" }, .capture { name := "y" }]] [] [] [.param "y"])) [.resolve "$deconstruct$0"])])] [.resolve "x", .resolve "y"])
#guard obs case_decon_named_spread_intermediate_binds_its_element == "ok raw=S[10, 20] n=2"

-- decon-list-spread-binds-each-whole-item [deconstruction]: x, y = [(10, 20), (30, 40)]* \n x, y
def case_decon_list_spread_binds_each_whole_item : Expr :=
  .algorithmExpr (alg [] [] [privateProp "$deconstruct$0" (alg [] [] [] [(.sequenceSpread (.listLiteral [(.capture [.num 10, .num 20]), (.capture [.num 30, .num 40])]))]), privateProp "x" (alg [] [] [] [(.call (.algorithmExpr (algWithParameterPatterns [.unpacking [.capture { name := "x" }, .capture { name := "y" }]] [] [] [.param "x"])) [.resolve "$deconstruct$0"])]), privateProp "y" (alg [] [] [] [(.call (.algorithmExpr (algWithParameterPatterns [.unpacking [.capture { name := "x" }, .capture { name := "y" }]] [] [] [.param "y"])) [.resolve "$deconstruct$0"])])] [.resolve "x", .resolve "y"])
#guard obs case_decon_list_spread_binds_each_whole_item == "ok raw=S[S[10, 20], S[30, 40]] n=2"

-- decon-tutorial-full [deconstruction]: A = 1, 2, 3, 4, 5 \n  \n x, *y, z = A \n x \n y \n z
def case_decon_tutorial_full : Expr :=
  .algorithmExpr (alg [] [] [privateProp "A" (alg [] [] [] [.num 1, .num 2, .num 3, .num 4, .num 5]), privateProp "$deconstruct$0" (alg [] [] [] [.resolve "A"]), privateProp "x" (alg [] [] [] [(.call (.algorithmExpr (algWithParameterPatterns [.unpacking [.capture { name := "x" }, .capture { name := "y", kind := .collecting }, .capture { name := "z" }]] [] [] [.param "x"])) [.resolve "$deconstruct$0"])]), privateProp "y" (alg [] [] [] [(.call (.algorithmExpr (algWithParameterPatterns [.unpacking [.capture { name := "x" }, .capture { name := "y", kind := .collecting }, .capture { name := "z" }]] [] [] [.param "y"])) [.resolve "$deconstruct$0"])]), privateProp "z" (alg [] [] [] [(.call (.algorithmExpr (algWithParameterPatterns [.unpacking [.capture { name := "x" }, .capture { name := "y", kind := .collecting }, .capture { name := "z" }]] [] [] [.param "z"])) [.resolve "$deconstruct$0"])])] [.resolve "x", .resolve "y", .resolve "z"])
#guard obs case_decon_tutorial_full == "ok raw=S[1, L[2, 3, 4], 5] n=3"

-- decon-lone-collecting [deconstruction]: *all = 1, 2, 3 \n all
def case_decon_lone_collecting : Expr :=
  .algorithmExpr (alg [] [] [privateProp "$deconstruct$0" (alg [] [] [] [.num 1, .num 2, .num 3]), privateProp "all" (alg [] [] [] [(.call (.algorithmExpr (algWithParameterPatterns [.unpacking [.capture { name := "all", kind := .collecting }]] [] [] [.param "all"])) [.resolve "$deconstruct$0"])])] [.resolve "all"])
#guard obs case_decon_lone_collecting == "ok raw=L[1, 2, 3] n=1"

-- variadic-grouped-and-spread [variadic-calls]: A = 1, 2, 3, 4, 5 \n  \n G(*x) = x.sum \n  \n G(A*) \n G(1, 2, 3, 4, 5)
def case_variadic_grouped_and_spread : Expr :=
  .algorithmExpr (alg [] [] [privateProp "A" (alg [] [] [] [.num 1, .num 2, .num 3, .num 4, .num 5]), privateProp "G" (algWithParameters [{ name := "x", kind := .collecting }] [] [] [(.dotCall (.param "x") "sum" none)])] [(.call (.resolve "G") [(.sequenceSpread (.resolve "A"))]), (.call (.resolve "G") [.num 1, .num 2, .num 3, .num 4, .num 5])])
#guard obs case_variadic_grouped_and_spread == "ok raw=S[15, 15] n=2"

-- variadic-siblings-preserved [variadic-calls]: A = 1, 2 \n B = 3, 4 \n  \n G(*x) = x.count \n  \n G(A, B) \n G(A*, B*)
def case_variadic_siblings_preserved : Expr :=
  .algorithmExpr (alg [] [] [privateProp "A" (alg [] [] [] [.num 1, .num 2]), privateProp "B" (alg [] [] [] [.num 3, .num 4]), privateProp "G" (algWithParameters [{ name := "x", kind := .collecting }] [] [] [(.dotCall (.param "x") "count" none)])] [(.call (.resolve "G") [.resolve "A", .resolve "B"]), (.call (.resolve "G") [(.sequenceSpread (.resolve "A")), (.sequenceSpread (.resolve "B"))])])
#guard obs case_variadic_siblings_preserved == "ok raw=S[2, 4] n=2"

-- variadic-capture-collects-list [variadic-calls]: F(*x) = x \n F(1, 2, 3)
def case_variadic_capture_collects_list : Expr :=
  .algorithmExpr (alg [] [] [privateProp "F" (algWithParameters [{ name := "x", kind := .collecting }] [] [] [.param "x"])] [(.call (.resolve "F") [.num 1, .num 2, .num 3])])
#guard obs case_variadic_capture_collects_list == "ok raw=L[1, 2, 3] n=1"

-- variadic-forwarding-list-spread [variadic-calls]: Target(*items) = items \n Forward(*items) = Target(items*) \n  \n Forward(1, 2) \n Forward([1, 2])
def case_variadic_forwarding_list_spread : Expr :=
  .algorithmExpr (alg [] [] [privateProp "Target" (algWithParameters [{ name := "items", kind := .collecting }] [] [] [.param "items"]), privateProp "Forward" (algWithParameters [{ name := "items", kind := .collecting }] [] [] [(.call (.resolve "Target") [(.sequenceSpread (.param "items"))])])] [(.call (.resolve "Forward") [.num 1, .num 2]), (.call (.resolve "Forward") [(.listLiteral [.num 1, .num 2])])])
#guard obs case_variadic_forwarding_list_spread == "ok raw=S[L[1, 2], L[L[1, 2]]] n=2"

-- implicit-forwarding-source-kind [variadic-calls]: Target(tag, *items) = items \n Use(tag, items) = Target \n UseVariadic(tag, *items) = Target \n  \n Use(0, [1, 2]) \n Use(0, (1, 2)) \n UseVariadic(0, 1, 2)
def case_implicit_forwarding_source_kind : Expr :=
  .algorithmExpr (alg [] [] [privateProp "Target" (algWithParameters [{ name := "tag" }, { name := "items", kind := .collecting }] [] [] [.param "items"]), privateProp "Use" (alg ["tag", "items"] [] [] [(.call (.resolve "Target") [.param "tag", .param "items"])]), privateProp "UseVariadic" (algWithParameters [{ name := "tag" }, { name := "items", kind := .collecting }] [] [] [(.call (.resolve "Target") [.param "tag", (.sequenceSpread (.param "items"))])])] [(.call (.resolve "Use") [.num 0, (.listLiteral [.num 1, .num 2])]), (.call (.resolve "Use") [.num 0, (.capture [.num 1, .num 2])]), (.call (.resolve "UseVariadic") [.num 0, .num 1, .num 2])])
#guard obs case_implicit_forwarding_source_kind == "ok raw=S[L[L[1, 2]], L[S[1, 2]], L[1, 2]] n=3"

-- variadic-receiver-distinction [variadic-calls]: Inspect(*items) = items \n A = [1, 2, 3] \n  \n Inspect(A) \n Inspect(A*)
def case_variadic_receiver_distinction : Expr :=
  .algorithmExpr (alg [] [] [privateProp "A" (alg [] [] [] [(.listLiteral [.num 1, .num 2, .num 3])]), privateProp "Inspect" (algWithParameters [{ name := "items", kind := .collecting }] [] [] [.param "items"])] [(.call (.resolve "Inspect") [.resolve "A"]), (.call (.resolve "Inspect") [(.sequenceSpread (.resolve "A"))])])
#guard obs case_variadic_receiver_distinction == "ok raw=S[L[L[1, 2, 3]], L[1, 2, 3]] n=2"

-- dot-receiver-passes-a-value [variadic-calls]: Mean(*Vector) = Vector.sum / Vector.count \n  \n Mean(1, 2, 3) \n (1, 2, 3)*.Mean \n [1, 2, 3]*.Mean
def case_dot_receiver_passes_a_value : Expr :=
  .algorithmExpr (alg [] [] [privateProp "Mean" (algWithParameters [{ name := "Vector", kind := .collecting }] [] [] [(.binary .div (.dotCall (.param "Vector") "sum" none) (.dotCall (.param "Vector") "count" none))])] [(.call (.resolve "Mean") [.num 1, .num 2, .num 3]), (.call (.resolve "Mean") [(.sequenceSpread (.capture [.num 1, .num 2, .num 3]))]), (.call (.resolve "Mean") [(.sequenceSpread (.listLiteral [.num 1, .num 2, .num 3]))])])
#guard obs case_dot_receiver_passes_a_value == "ok raw=S[2, 2, 2] n=3"

-- values-stay-values [variadic-calls]: Coll(*xs) = xs \n Cnt(*xs) = xs.count \n CntValue(x) = x.count \n  \n Coll((1, 2)) \n Coll([1, 2]) \n Coll((1, 2)*) \n Cnt((10, 7)) \n CntValue((10, 7))
def case_values_stay_values : Expr :=
  .algorithmExpr (alg [] [] [privateProp "Coll" (algWithParameters [{ name := "xs", kind := .collecting }] [] [] [.param "xs"]), privateProp "Cnt" (algWithParameters [{ name := "xs", kind := .collecting }] [] [] [(.dotCall (.param "xs") "count" none)]), privateProp "CntValue" (alg ["x"] [] [] [(.dotCall (.param "x") "count" none)])] [(.call (.resolve "Coll") [(.capture [.num 1, .num 2])]), (.call (.resolve "Coll") [(.listLiteral [.num 1, .num 2])]), (.call (.resolve "Coll") [(.sequenceSpread (.capture [.num 1, .num 2]))]), (.call (.resolve "Cnt") [(.capture [.num 10, .num 7])]), (.call (.resolve "CntValue") [(.capture [.num 10, .num 7])])])
#guard obs case_values_stay_values == "ok raw=S[L[S[1, 2]], L[L[1, 2]], L[1, 2], 1, 2] n=5"

-- callback-element-is-one-argument [collection-builtins]: AddPair((x, y)) = x + y \n LAddPair([x, y]) = x + y \n  \n map([(1, 2)], AddPair) \n map([[1, 2]], LAddPair)
def case_callback_element_is_one_argument : Expr :=
  .algorithmExpr (alg [] [] [privateProp "AddPair" (algWithParameterPatterns [.sequenceValue [.capture { name := "x" }, .capture { name := "y" }]] [] [] [(.binary .add (.param "x") (.param "y"))]), privateProp "LAddPair" (algWithParameterPatterns [.listValue [.capture { name := "x" }, .capture { name := "y" }]] [] [] [(.binary .add (.param "x") (.param "y"))])] [(.call (.resolve "map") [(.listLiteral [(.capture [.num 1, .num 2])]), .resolve "AddPair"]), (.call (.resolve "map") [(.listLiteral [(.listLiteral [.num 1, .num 2])]), .resolve "LAddPair"])])
#guard obs case_callback_element_is_one_argument == "ok raw=S[L[3], L[3]] n=2"

-- parentheses-group-syntax [item-supply-vs-value]: Collect(*items) = items \n S = 1, 2 \n L = [1, 2] \n E = () \n  \n Collect(S), Collect((S)), Collect(((S))) \n Collect(L), Collect((L)) \n Collect(E), Collect((E)) \n S.Collect, (S).Collect, ((S)).Collect \n E*.Collect, (E)*.Collect
def case_parentheses_group_syntax : Expr :=
  .algorithmExpr (alg [] [] [privateProp "S" (alg [] [] [] [.num 1, .num 2]), privateProp "L" (alg [] [] [] [(.listLiteral [.num 1, .num 2])]), privateProp "E" (alg [] [] [] [.emptySequence]), privateProp "Collect" (algWithParameters [{ name := "items", kind := .collecting }] [] [] [.param "items"])] [(.call (.resolve "Collect") [.resolve "S"]), (.call (.resolve "Collect") [.resolve "S"]), (.call (.resolve "Collect") [.resolve "S"]), (.call (.resolve "Collect") [.resolve "L"]), (.call (.resolve "Collect") [.resolve "L"]), (.call (.resolve "Collect") [.resolve "E"]), (.call (.resolve "Collect") [.resolve "E"]), (.dotCall (.resolve "S") "Collect" none), (.dotCall (.resolve "S") "Collect" none), (.dotCall (.resolve "S") "Collect" none), (.call (.resolve "Collect") [(.sequenceSpread (.resolve "E"))]), (.call (.resolve "Collect") [(.sequenceSpread (.resolve "E"))])])
#guard obs case_parentheses_group_syntax == "ok raw=S[L[S[1, 2]], L[S[1, 2]], L[S[1, 2]], L[L[1, 2]], L[L[1, 2]], L[S[]], L[S[]], L[S[1, 2]], L[S[1, 2]], L[S[1, 2]], L[], L[]] n=12"

-- mixed-collecting-parameter [variadic-calls]: F(x, *y, z) = x + y.sum + z \n F(1, 2, 3, 4, 5)
def case_mixed_collecting_parameter : Expr :=
  .algorithmExpr (alg [] [] [privateProp "F" (algWithParameters [{ name := "x" }, { name := "y", kind := .collecting }, { name := "z" }] [] [] [(.binary .add (.binary .add (.param "x") (.dotCall (.param "y") "sum" none)) (.param "z"))])] [(.call (.resolve "F") [.num 1, .num 2, .num 3, .num 4, .num 5])])
#guard obs case_mixed_collecting_parameter == "ok raw=15 n=1"

-- mixed-front-back-family [variadic-calls]: Arg = 1, 2, 3 \n  \n Head(first, *rest) = first \n Tail(first, *rest) = rest \n Init(*init, last) = init \n Last(*init, last) = last \n  \n Head(1, (2, 3)) \n Tail(1, (2, 3)) \n Init((1, 2), 3) \n Last(Arg, 3)
def case_mixed_front_back_family : Expr :=
  .algorithmExpr (alg [] [] [privateProp "Arg" (alg [] [] [] [.num 1, .num 2, .num 3]), privateProp "Head" (algWithParameters [{ name := "first" }, { name := "rest", kind := .collecting }] [] [] [.param "first"]), privateProp "Tail" (algWithParameters [{ name := "first" }, { name := "rest", kind := .collecting }] [] [] [.param "rest"]), privateProp "Init" (algWithParameters [{ name := "init", kind := .collecting }, { name := "last" }] [] [] [.param "init"]), privateProp "Last" (algWithParameters [{ name := "init", kind := .collecting }, { name := "last" }] [] [] [.param "last"])] [(.call (.resolve "Head") [.num 1, (.capture [.num 2, .num 3])]), (.call (.resolve "Tail") [.num 1, (.capture [.num 2, .num 3])]), (.call (.resolve "Init") [(.capture [.num 1, .num 2]), .num 3]), (.call (.resolve "Last") [.resolve "Arg", .num 3])])
#guard obs case_mixed_front_back_family == "ok raw=S[1, L[S[2, 3]], L[S[1, 2]], 3] n=4"

-- collecting-minimum-arity [variadic-calls]: F(first, *middle, last) = middle \n  \n F(1, 2) \n F(1, 2, 3)
def case_collecting_minimum_arity : Expr :=
  .algorithmExpr (alg [] [] [privateProp "F" (algWithParameters [{ name := "first" }, { name := "middle", kind := .collecting }, { name := "last" }] [] [] [.param "middle"])] [(.call (.resolve "F") [.num 1, .num 2]), (.call (.resolve "F") [.num 1, .num 2, .num 3])])
#guard obs case_collecting_minimum_arity == "ok raw=S[L[], L[2]] n=2"

-- variadic-grouped-vs-spread [variadic-calls]: H(h, *t) = t \n H((1, 2))
def case_variadic_grouped_vs_spread : Expr :=
  .algorithmExpr (alg [] [] [privateProp "H" (algWithParameters [{ name := "h" }, { name := "t", kind := .collecting }] [] [] [.param "t"])] [(.call (.resolve "H") [(.capture [.num 1, .num 2])])])
#guard obs case_variadic_grouped_vs_spread == "ok raw=L[] n=1"

-- variadic-nested-not-flattened [variadic-calls]: Arg = (1, 2), (3, 4) \n  \n Many(*values) = values.count \n Flattened = atoms(Arg).count \n  \n Many(Arg*) \n Flattened
def case_variadic_nested_not_flattened : Expr :=
  .algorithmExpr (alg [] [] [privateProp "Arg" (alg [] [] [] [(.capture [.num 1, .num 2]), (.capture [.num 3, .num 4])]), privateProp "Flattened" (alg [] [] [] [(.dotCall (.call (.resolve "atoms") [.resolve "Arg"]) "count" none)]), privateProp "Many" (algWithParameters [{ name := "values", kind := .collecting }] [] [] [(.dotCall (.param "values") "count" none)])] [(.call (.resolve "Many") [(.sequenceSpread (.resolve "Arg"))]), .resolve "Flattened"])
#guard obs case_variadic_nested_not_flattened == "ok raw=S[2, 4] n=2"

-- supply-vs-value-patterns [variadic-calls]: CountValues(*values) = values.count \n CountSequenceValue((*values)) = values.count \n  \n CountValues() \n CountValues(1, 2, 3) \n CountValues((1, 2, 3)) \n CountSequenceValue((1, 2, 3))
def case_supply_vs_value_patterns : Expr :=
  .algorithmExpr (alg [] [] [privateProp "CountValues" (algWithParameters [{ name := "values", kind := .collecting }] [] [] [(.dotCall (.param "values") "count" none)]), privateProp "CountSequenceValue" (algWithParameterPatterns [.sequenceValue [.capture { name := "values", kind := .collecting }]] [] [] [(.dotCall (.param "values") "count" none)])] [(.call (.resolve "CountValues") []), (.call (.resolve "CountValues") [.num 1, .num 2, .num 3]), (.call (.resolve "CountValues") [(.capture [.num 1, .num 2, .num 3])]), (.call (.resolve "CountSequenceValue") [(.capture [.num 1, .num 2, .num 3])])])
#guard obs case_supply_vs_value_patterns == "ok raw=S[0, 3, 1, 3] n=4"

-- list-patterns-cover-every-cardinality [lists]: L([*xs]) = xs \n Only([x]) = x \n Pair([x, y]) = x + y \n Ends([first, *middle, last]) = first, middle, last \n  \n L([]), L([1]), L([1, 2]) \n Only([10]) \n Pair([10, 20]) \n Ends([1, 2, 3, 4])
def case_list_patterns_cover_every_cardinality : Expr :=
  .algorithmExpr (alg [] [] [privateProp "L" (algWithParameterPatterns [.listValue [.capture { name := "xs", kind := .collecting }]] [] [] [.param "xs"]), privateProp "Only" (algWithParameterPatterns [.listValue [.capture { name := "x" }]] [] [] [.param "x"]), privateProp "Pair" (algWithParameterPatterns [.listValue [.capture { name := "x" }, .capture { name := "y" }]] [] [] [(.binary .add (.param "x") (.param "y"))]), privateProp "Ends" (algWithParameterPatterns [.listValue [.capture { name := "first" }, .capture { name := "middle", kind := .collecting }, .capture { name := "last" }]] [] [] [.param "first", .param "middle", .param "last"])] [(.call (.resolve "L") [(.listLiteral [])]), (.call (.resolve "L") [(.listLiteral [.num 1])]), (.call (.resolve "L") [(.listLiteral [.num 1, .num 2])]), (.call (.resolve "Only") [(.listLiteral [.num 10])]), (.call (.resolve "Pair") [(.listLiteral [.num 10, .num 20])]), (.call (.resolve "Ends") [(.listLiteral [.num 1, .num 2, .num 3, .num 4])])])
#guard obs case_list_patterns_cover_every_cardinality == "ok raw=S[L[], L[1], L[1, 2], 10, 30, S[1, L[2, 3], 4]] n=6"

-- nested-structural-patterns-keep-their-kind [variadic-calls]: F(([x, y], z)) = x + y + z \n G([(x, y), z]) = x + y + z \n  \n F(([10, 20], 30)) \n G([(1, 2), 3])
def case_nested_structural_patterns_keep_their_kind : Expr :=
  .algorithmExpr (alg [] [] [privateProp "F" (algWithParameterPatterns [.sequenceValue [.listValue [.capture { name := "x" }, .capture { name := "y" }], .capture { name := "z" }]] [] [] [(.binary .add (.binary .add (.param "x") (.param "y")) (.param "z"))]), privateProp "G" (algWithParameterPatterns [.listValue [.sequenceValue [.capture { name := "x" }, .capture { name := "y" }], .capture { name := "z" }]] [] [] [(.binary .add (.binary .add (.param "x") (.param "y")) (.param "z"))])] [(.call (.resolve "F") [(.capture [(.listLiteral [.num 10, .num 20]), .num 30])]), (.call (.resolve "G") [(.listLiteral [(.capture [.num 1, .num 2]), .num 3])])])
#guard obs case_nested_structural_patterns_keep_their_kind == "ok raw=S[60, 6] n=2"

-- structural-patterns-open-only-their-own-kind [variadic-calls]: PairSum((x, y)) = x + y \n ListSum([x, y]) = x + y \n  \n PairSum((2, 3)) \n ListSum([2, 3])
def case_structural_patterns_open_only_their_own_kind : Expr :=
  .algorithmExpr (alg [] [] [privateProp "PairSum" (algWithParameterPatterns [.sequenceValue [.capture { name := "x" }, .capture { name := "y" }]] [] [] [(.binary .add (.param "x") (.param "y"))]), privateProp "ListSum" (algWithParameterPatterns [.listValue [.capture { name := "x" }, .capture { name := "y" }]] [] [] [(.binary .add (.param "x") (.param "y"))])] [(.call (.resolve "PairSum") [(.capture [.num 2, .num 3])]), (.call (.resolve "ListSum") [(.listLiteral [.num 2, .num 3])])])
#guard obs case_structural_patterns_open_only_their_own_kind == "ok raw=S[5, 5] n=2"

-- binding-failure-outranks-repeated-name-conflict [variadic-calls]: Bad = 1 / 0 \n P(x, x, (a, b)) = a \n  \n P(1, 2, Bad)
def case_binding_failure_outranks_repeated_name_conflict : Expr :=
  .algorithmExpr (alg [] [] [privateProp "Bad" (alg [] [] [] [(.binary .div (.num 1) (.num 0))]), privateProp "P" (algWithParameterPatterns [.capture { name := "x" }, .capture { name := "x" }, .sequenceValue [.capture { name := "a" }, .capture { name := "b" }]] [] [] [.param "a"])] [(.call (.resolve "P") [.num 1, .num 2, .resolve "Bad"])])
#guard obs case_binding_failure_outranks_repeated_name_conflict == "err arity"

#guard errorObs case_binding_failure_outranks_repeated_name_conflict == .matched (some { kind := "badArity", names := [], counts := [] })
-- repeated-name-binding-is-order-independent [variadic-calls]: A = 5 \n B = 2 + 3 \n P(f, f, f) = f \n  \n P(A, 5, B)
def case_repeated_name_binding_is_order_independent : Expr :=
  .algorithmExpr (alg [] [] [privateProp "A" (alg [] [] [] [.num 5]), privateProp "B" (alg [] [] [] [(.binary .add (.num 2) (.num 3))]), privateProp "P" (alg ["f", "f", "f"] [] [] [.param "f"])] [(.call (.resolve "P") [.resolve "A", .num 5, .resolve "B"])])
#guard obs case_repeated_name_binding_is_order_independent == "err type"

-- repeated-name-is-a-constraint-not-a-merge [variadic-calls]: Inc(y) = y + 1 \n P(x, x) = x, x(5) \n  \n P(Inc, 1)
def case_repeated_name_is_a_constraint_not_a_merge : Expr :=
  .algorithmExpr (alg [] [] [privateProp "Inc" (alg ["y"] [] [] [(.binary .add (.param "y") (.num 1))]), privateProp "P" (alg ["x", "x"] [] [] [.param "x", (.call (.param "x") [.num 5])])] [(.call (.resolve "P") [.resolve "Inc", .num 1])])
#guard obs case_repeated_name_is_a_constraint_not_a_merge == "err type"

-- repeated-equal-values-require-one-callable-identity [variadic-calls]: A(*xs) = 5 \n B(*xs) = 5 + xs.count \n P(f, f) = f(1) \n P(A, B)
def case_repeated_equal_values_require_one_callable_identity : Expr :=
  .algorithmExpr (alg [] [] [privateProp "A" (algWithParameters [{ name := "xs", kind := .collecting }] [] [] [.num 5]), privateProp "B" (algWithParameters [{ name := "xs", kind := .collecting }] [] [] [(.binary .add (.num 5) (.dotCall (.param "xs") "count" none))]), privateProp "P" (alg ["f", "f"] [] [] [(.call (.param "f") [.num 1])])] [(.call (.resolve "P") [.resolve "A", .resolve "B"])])
#guard obs case_repeated_equal_values_require_one_callable_identity == "err type"

-- empty-list-pattern-counts-all-filter-matches [lists]: P([]) = 10 \n P(y) = 20 \n P([1, 0].filter{1 / x > 0})
def case_empty_list_pattern_counts_all_filter_matches : Expr :=
  .algorithmExpr (alg [] [] [privateProp "P" (.conditional none [] [⟨.sequenceValue [.listValue []], (alg [] [] [] [.num 10])⟩, ⟨.bind "y", (alg [] [] [] [.num 20])⟩])] [(.call (.resolve "P") [(.dotCall (.listLiteral [.num 1, .num 0]) "filter" (some [(.algorithmExpr (alg ["x"] [] [] [(.comparison (.binary .div (.num 1) (.param "x")) [{ op := .gt, operand := (.num 0) }])]))]))])])
#guard obs case_empty_list_pattern_counts_all_filter_matches == "err div0"

-- forwarding-single-collector-by-shape [variadic-calls]: Get([*xs]) = xs.count \n Use(*items) = [Get][0] \n Use(3, 4)
def case_forwarding_single_collector_by_shape : Expr :=
  .algorithmExpr (alg [] [] [privateProp "Get" (algWithParameterPatterns [.listValue [.capture { name := "xs", kind := .collecting }]] [] [] [(.dotCall (.param "xs") "count" none)]), privateProp "Use" (algWithParameters [{ name := "items", kind := .collecting }] [] [] [(.index (.listLiteral [.resolve "Get"]) [.num 0])])] [(.call (.resolve "Use") [.num 3, .num 4])])
#guard obs case_forwarding_single_collector_by_shape == "err arity"

-- forwarding-grouped-collector-by-the-same-name [variadic-calls]: Get([*xs]) = xs.count \n SameName(*xs) = [Get][0] \n SameName(3, 4)
def case_forwarding_grouped_collector_by_the_same_name : Expr :=
  .algorithmExpr (alg [] [] [privateProp "Get" (algWithParameterPatterns [.listValue [.capture { name := "xs", kind := .collecting }]] [] [] [(.dotCall (.param "xs") "count" none)]), privateProp "SameName" (algWithParameters [{ name := "xs", kind := .collecting }] [] [] [(.index (.listLiteral [(.call (.resolve "Get") [(.listLiteral [(.sequenceSpread (.param "xs"))])])]) [.num 0])])] [(.call (.resolve "SameName") [.num 3, .num 4])])
#guard obs case_forwarding_grouped_collector_by_the_same_name == "ok raw=2 n=1"

-- forwarding-grouped-collector-by-an-explicit-call [variadic-calls]: Get([*xs]) = xs.count \n Explicit(*items) = Get([items*]) \n Explicit(3, 4)
def case_forwarding_grouped_collector_by_an_explicit_call : Expr :=
  .algorithmExpr (alg [] [] [privateProp "Get" (algWithParameterPatterns [.listValue [.capture { name := "xs", kind := .collecting }]] [] [] [(.dotCall (.param "xs") "count" none)]), privateProp "Explicit" (algWithParameters [{ name := "items", kind := .collecting }] [] [] [(.call (.resolve "Get") [(.listLiteral [(.sequenceSpread (.param "items"))])])])] [(.call (.resolve "Explicit") [.num 3, .num 4])])
#guard obs case_forwarding_grouped_collector_by_an_explicit_call == "ok raw=2 n=1"

-- forwarding-grouped-collector-from-an-enclosing-binding [name-resolution]: Plain(xs) = xs.count \n Grouped([*xs]) = xs.count \n Outer(*xs) = { \n     Use(*items) = [Plain, Grouped] \n     Use(3, 4) \n } \n Outer(1, 2, 3)
def case_forwarding_grouped_collector_from_an_enclosing_binding : Expr :=
  .algorithmExpr (alg [] [] [privateProp "Plain" (alg ["xs"] [] [] [(.dotCall (.param "xs") "count" none)]), privateProp "Grouped" (algWithParameterPatterns [.listValue [.capture { name := "xs", kind := .collecting }]] [] [] [(.dotCall (.param "xs") "count" none)]), privateProp "Outer" (algWithParameters [{ name := "xs", kind := .collecting }] [] [{ (privateLocalProp "Use" (.localCapturedAncestorParams ["xs"]) (algWithParameters [{ name := "items", kind := .collecting }] [] [] [(.listLiteral [(.call (.resolve "Plain") [.param "xs"]), (.call (.resolve "Grouped") [(.listLiteral [(.sequenceSpread (.param "xs"))])])])])) with requiredOwnerDepths := some [("xs", some 0)] }] [(.call (.resolve "Use") [.num 3, .num 4])])] [(.call (.resolve "Outer") [.num 1, .num 2, .num 3])])
#guard obs case_forwarding_grouped_collector_from_an_enclosing_binding == "ok raw=L[3, 3] n=1"

-- forwarding-grouped-collector-takes-a-fixed-binding-whole [name-resolution]: Get([*xs]) = xs.count \n Outer(xs) = { \n     Use(*items) = [Get][0] \n     Use(3, 4) \n } \n Outer([1, 2, 3])
def case_forwarding_grouped_collector_takes_a_fixed_binding_whole : Expr :=
  .algorithmExpr (alg [] [] [privateProp "Get" (algWithParameterPatterns [.listValue [.capture { name := "xs", kind := .collecting }]] [] [] [(.dotCall (.param "xs") "count" none)]), privateProp "Outer" (alg ["xs"] [] [{ (privateLocalProp "Use" (.localCapturedAncestorParams ["xs"]) (algWithParameters [{ name := "items", kind := .collecting }] [] [] [(.index (.listLiteral [(.call (.resolve "Get") [(.listLiteral [.param "xs"])])]) [.num 0])])) with requiredOwnerDepths := some [("xs", some 0)] }] [(.call (.resolve "Use") [.num 3, .num 4])])] [(.call (.resolve "Outer") [(.listLiteral [.num 1, .num 2, .num 3])])])
#guard obs case_forwarding_grouped_collector_takes_a_fixed_binding_whole == "ok raw=1 n=1"

-- forwarding-grouped-collector-own-binding-is-nearest [name-resolution]: Get([*xs]) = xs.count \n Outer(*xs) = { \n     Use(*xs) = [Get][0] \n     Use(3, 4) \n } \n Outer(1, 2, 3)
def case_forwarding_grouped_collector_own_binding_is_nearest : Expr :=
  .algorithmExpr (alg [] [] [privateProp "Get" (algWithParameterPatterns [.listValue [.capture { name := "xs", kind := .collecting }]] [] [] [(.dotCall (.param "xs") "count" none)]), privateProp "Outer" (algWithParameters [{ name := "xs", kind := .collecting }] [] [privateProp "Use" (algWithParameters [{ name := "xs", kind := .collecting }] [] [] [(.index (.listLiteral [(.call (.resolve "Get") [(.listLiteral [(.sequenceSpread (.param "xs"))])])]) [.num 0])])] [(.call (.resolve "Use") [.num 3, .num 4])])] [(.call (.resolve "Outer") [.num 1, .num 2, .num 3])])
#guard obs case_forwarding_grouped_collector_own_binding_is_nearest == "ok raw=2 n=1"

-- forwarding-grouped-collector-property-is-never-a-source [errors]: Get([*xs]) = xs.count \n F = { \n     xs = [7, 8, 9] \n     Use(*items) = [Get][0] \n     Use(3, 4) \n } \n F
def case_forwarding_grouped_collector_property_is_never_a_source : Expr :=
  .algorithmExpr (alg [] [] [privateProp "F" (alg [] [] [privateProp "xs" (alg [] [] [] [(.listLiteral [.num 7, .num 8, .num 9])]), privateProp "Use" (algWithParameters [{ name := "items", kind := .collecting }] [] [] [(.index (.listLiteral [.resolve "Get"]) [.num 0])])] [(.call (.resolve "Use") [.num 3, .num 4])]), privateProp "Get" (algWithParameterPatterns [.listValue [.capture { name := "xs", kind := .collecting }]] [] [] [(.dotCall (.param "xs") "count" none)])] [.resolve "F"])
#guard obs case_forwarding_grouped_collector_property_is_never_a_source == "err arity"

-- forwarding-grouped-collector-into-an-inferring-body [variadic-calls]: Get([*xs]) = xs.count \n Outer(*items) = { \n     Use = [Get][0] \n     Use([3, 4, 5]) \n } \n Outer(1, 2)
def case_forwarding_grouped_collector_into_an_inferring_body : Expr :=
  .algorithmExpr (alg [] [] [privateProp "Get" (algWithParameterPatterns [.listValue [.capture { name := "xs", kind := .collecting }]] [] [] [(.dotCall (.param "xs") "count" none)]), privateProp "Outer" (algWithParameters [{ name := "items", kind := .collecting }] [] [privateProp "Use" (algWithParameterPatterns [.listValue [.capture { name := "xs", kind := .collecting }]] [] [] [(.index (.listLiteral [(.call (.resolve "Get") [(.listLiteral [(.sequenceSpread (.param "xs"))])])]) [.num 0])])] [(.call (.resolve "Use") [(.listLiteral [.num 3, .num 4, .num 5])])])] [(.call (.resolve "Outer") [.num 1, .num 2])])
#guard obs case_forwarding_grouped_collector_into_an_inferring_body == "ok raw=3 n=1"

-- implicit-forwarding-is-by-binding-name [variadic-calls]: F(x) = x + 1 \n G(x) = x * 2 \n H = F + G \n  \n Common(x, x) = x \n Twice = Common * 2 \n  \n H(3) \n Twice(7)
def case_implicit_forwarding_is_by_binding_name : Expr :=
  .algorithmExpr (alg [] [] [privateProp "H" (alg ["x"] [] [] [(.binary .add (.call (.resolve "F") [.param "x"]) (.call (.resolve "G") [.param "x"]))]), privateProp "Twice" (alg ["x"] [] [] [(.binary .mul (.call (.resolve "Common") [.param "x", .param "x"]) (.num 2))]), privateProp "F" (alg ["x"] [] [] [(.binary .add (.param "x") (.num 1))]), privateProp "G" (alg ["x"] [] [] [(.binary .mul (.param "x") (.num 2))]), privateProp "Common" (alg ["x", "x"] [] [] [.param "x"])] [(.call (.resolve "H") [.num 3]), (.call (.resolve "Twice") [.num 7])])
#guard obs case_implicit_forwarding_is_by_binding_name == "ok raw=S[10, 14] n=2"

-- formula-lifting-is-one-law-for-every-callable [variadic-calls]: Lib = { \n     public Inc(x) = x + 1 \n } \n E(0) = 100 \n E(n) = n \n Total = count + 0 \n Next = Lib.Inc + 0 \n Fam = E + 1 \n  \n Total((1, 2, 3)) \n Next(4) \n Fam(0)
def case_formula_lifting_is_one_law_for_every_callable : Expr :=
  .algorithmExpr (alg [] [] [privateProp "Lib" (alg [] [] [publicProp "Inc" (alg ["x"] [] [] [(.binary .add (.param "x") (.num 1))])] []), privateProp "Total" (alg ["collection"] [] [] [(.binary .add (.call (.resolve "count") [.param "collection"]) (.num 0))]), privateProp "Next" (alg ["x"] [] [] [(.binary .add (.dotCall (.resolve "Lib") "Inc" (some [.param "x"])) (.num 0))]), privateProp "Fam" (alg ["n"] [] [] [(.binary .add (.call (.resolve "E") [.param "n"]) (.num 1))]), privateProp "E" (.conditional none [] [⟨.litInt 0, (alg [] [] [] [.num 100])⟩, ⟨.bind "n", (alg [] [] [] [.param "n"])⟩])] [(.call (.resolve "Total") [(.capture [.num 1, .num 2, .num 3])]), (.call (.resolve "Next") [.num 4]), (.call (.resolve "Fam") [.num 0])])
#guard obs case_formula_lifting_is_one_law_for_every_callable == "ok raw=S[3, 5, 101] n=3"

-- formula-lifting-follows-the-consumers-role [variadic-calls]: Inc(x) = x + 1 \n Apply(f) = f(10) \n  \n Values = [Inc, Inc * 2] \n Kept = Apply(Inc) \n Branch = if(true, Inc, 0) \n  \n Values(4) \n Kept \n Branch(4)
def case_formula_lifting_follows_the_consumers_role : Expr :=
  .algorithmExpr (alg [] [] [privateProp "Values" (alg ["x"] [] [] [(.listLiteral [(.call (.resolve "Inc") [.param "x"]), (.binary .mul (.call (.resolve "Inc") [.param "x"]) (.num 2))])]), privateProp "Kept" (alg [] [] [] [(.call (.resolve "Apply") [.resolve "Inc"])]), privateProp "Branch" (alg ["x"] [] [] [(.call (.resolve "if") [.boolLiteral true, (.call (.resolve "Inc") [.param "x"]), .num 0])]), privateProp "Inc" (alg ["x"] [] [] [(.binary .add (.param "x") (.num 1))]), privateProp "Apply" (alg ["f"] [] [] [(.call (.param "f") [.num 10])])] [(.call (.resolve "Values") [.num 4]), .resolve "Kept", (.call (.resolve "Branch") [.num 4])])
#guard obs case_formula_lifting_follows_the_consumers_role == "ok raw=S[L[5, 10], 11, 5] n=3"

-- root-row-block-head-is-elaborated [variadic-calls]: Inc(x) = x + 1 \n { \n     public K = if(true, 5, Inc) \n     0 \n }.K
def case_root_row_block_head_is_elaborated : Expr :=
  .algorithmExpr (alg [] [] [privateProp "Inc" (alg ["x"] [] [] [(.binary .add (.param "x") (.num 1))])] [(.dotCall (.algorithmExpr (alg [] [] [publicProp "K" (alg ["x"] [] [] [(.call (.resolve "if") [.boolLiteral true, .num 5, (.call (.resolve "Inc") [.param "x"])])])] [.num 0])) "K" none)])
#guard obs case_root_row_block_head_is_elaborated == "err arity"

#guard errorObs case_root_row_block_head_is_elaborated == .matched (some { kind := "arity", names := [], counts := [1, 0] })
-- repeated-name-wrapper-keeps-independent-arguments [variadic-calls]: Common(x, x) = x \n Both(a, b) = Common(a, b) \n Twice(v) = Common(v, v) \n Some = Common \n  \n Both(7, 7) \n Twice(8) \n Some(9, 9)
def case_repeated_name_wrapper_keeps_independent_arguments : Expr :=
  .algorithmExpr (alg [] [] [privateProp "Some" (.alias none [] [] (.resolve "Common")), privateProp "Common" (alg ["x", "x"] [] [] [.param "x"]), privateProp "Both" (alg ["a", "b"] [] [] [(.call (.resolve "Common") [.param "a", .param "b"])]), privateProp "Twice" (alg ["v"] [] [] [(.call (.resolve "Common") [.param "v", .param "v"])])] [(.call (.resolve "Both") [.num 7, .num 7]), (.call (.resolve "Twice") [.num 8]), (.call (.resolve "Some") [.num 9, .num 9])])
#guard obs case_repeated_name_wrapper_keeps_independent_arguments == "ok raw=S[7, 8, 9] n=3"

-- implicit-forwarding-preserves-structural-kind [variadic-calls]: Single([x]) = x \n A = Single \n Add((x, y)) = x + y \n B = Add \n C((*xs)) = xs.count \n Count = C \n G([x]) = Single \n  \n A([7]) \n A([[7]]) \n B((10, 20)) \n Count((1, 2, 3)) \n G([7])
def case_implicit_forwarding_preserves_structural_kind : Expr :=
  .algorithmExpr (alg [] [] [privateProp "A" (.alias none [] [] (.resolve "Single")), privateProp "B" (.alias none [] [] (.resolve "Add")), privateProp "Count" (.alias none [] [] (.resolve "C")), privateProp "Single" (algWithParameterPatterns [.listValue [.capture { name := "x" }]] [] [] [.param "x"]), privateProp "Add" (algWithParameterPatterns [.sequenceValue [.capture { name := "x" }, .capture { name := "y" }]] [] [] [(.binary .add (.param "x") (.param "y"))]), privateProp "C" (algWithParameterPatterns [.sequenceValue [.capture { name := "xs", kind := .collecting }]] [] [] [(.dotCall (.param "xs") "count" none)]), privateProp "G" (algWithParameterPatterns [.listValue [.capture { name := "x" }]] [] [] [(.call (.resolve "Single") [(.listLiteral [.param "x"])])])] [(.call (.resolve "A") [(.listLiteral [.num 7])]), (.call (.resolve "A") [(.listLiteral [(.listLiteral [.num 7])])]), (.call (.resolve "B") [(.capture [.num 10, .num 20])]), (.call (.resolve "Count") [(.capture [.num 1, .num 2, .num 3])]), (.call (.resolve "G") [(.listLiteral [.num 7])])])
#guard obs case_implicit_forwarding_preserves_structural_kind == "ok raw=S[7, L[7], 30, 3, 7] n=5"

-- alias-forwarding-and-explicit-call [name-resolution]: Double(x) = x * 2 \n Other(y) = y * 2 \n  \n Alias = Double \n Forward(x) = Double \n Explicit(x) = Other(x) \n Formula = Double + 1 \n  \n Alias(5) \n Forward(5) \n Explicit(5) \n Formula(5)
def case_alias_forwarding_and_explicit_call : Expr :=
  .algorithmExpr (alg [] [] [privateProp "Alias" (.alias none [] [] (.resolve "Double")), privateProp "Formula" (alg ["x"] [] [] [(.binary .add (.call (.resolve "Double") [.param "x"]) (.num 1))]), privateProp "Double" (alg ["x"] [] [] [(.binary .mul (.param "x") (.num 2))]), privateProp "Other" (alg ["y"] [] [] [(.binary .mul (.param "y") (.num 2))]), privateProp "Forward" (alg ["x"] [] [] [(.call (.resolve "Double") [.param "x"])]), privateProp "Explicit" (alg ["x"] [] [] [(.call (.resolve "Other") [.param "x"])])] [(.call (.resolve "Alias") [.num 5]), (.call (.resolve "Forward") [.num 5]), (.call (.resolve "Explicit") [.num 5]), (.call (.resolve "Formula") [.num 5])])
#guard obs case_alias_forwarding_and_explicit_call == "ok raw=S[10, 10, 10, 11] n=4"

-- alias-structural-forwarding-and-written-call [name-resolution]: Single([x]) = x \n  \n Alias = Single \n SameShape([x]) = Single \n Explicit(x) = Single(x) \n Construct = Single([x]) \n  \n Alias([7]) \n SameShape([7]) \n Explicit([7]) \n Construct(7)
def case_alias_structural_forwarding_and_written_call : Expr :=
  .algorithmExpr (alg [] [] [privateProp "Alias" (.alias none [] [] (.resolve "Single")), privateProp "Construct" (alg ["x"] [] [] [(.call (.resolve "Single") [(.listLiteral [.param "x"])])]), privateProp "Single" (algWithParameterPatterns [.listValue [.capture { name := "x" }]] [] [] [.param "x"]), privateProp "SameShape" (algWithParameterPatterns [.listValue [.capture { name := "x" }]] [] [] [(.call (.resolve "Single") [(.listLiteral [.param "x"])])]), privateProp "Explicit" (alg ["x"] [] [] [(.call (.resolve "Single") [.param "x"])])] [(.call (.resolve "Alias") [(.listLiteral [.num 7])]), (.call (.resolve "SameShape") [(.listLiteral [.num 7])]), (.call (.resolve "Explicit") [(.listLiteral [.num 7])]), (.call (.resolve "Construct") [.num 7])])
#guard obs case_alias_structural_forwarding_and_written_call == "ok raw=S[7, 7, 7, 7] n=4"

-- alias-preserves-the-callee-signature [name-resolution]: Single([x]) = x \n P(x, x) = x \n E((), []) = 1 \n A = Single \n B = A \n C = B \n AP = P \n AE = E \n  \n C([7]) \n C([[7]]) \n AP(5, 5) \n AE((), [])
def case_alias_preserves_the_callee_signature : Expr :=
  .algorithmExpr (alg [] [] [privateProp "A" (.alias none [] [] (.resolve "Single")), privateProp "B" (.alias none [] [] (.resolve "A")), privateProp "C" (.alias none [] [] (.resolve "B")), privateProp "AP" (.alias none [] [] (.resolve "P")), privateProp "AE" (.alias none [] [] (.resolve "E")), privateProp "Single" (algWithParameterPatterns [.listValue [.capture { name := "x" }]] [] [] [.param "x"]), privateProp "P" (alg ["x", "x"] [] [] [.param "x"]), privateProp "E" (algWithParameterPatterns [.sequenceValue [], .listValue []] [] [] [.num 1])] [(.call (.resolve "C") [(.listLiteral [.num 7])]), (.call (.resolve "C") [(.listLiteral [(.listLiteral [.num 7])])]), (.call (.resolve "AP") [.num 5, .num 5]), (.call (.resolve "AE") [.emptySequence, (.listLiteral [])])])
#guard obs case_alias_preserves_the_callee_signature == "ok raw=S[7, L[7], 5, 1] n=4"

-- inline-alias-value-demand-is-the-target-contract [errors]: Inc(x) = x + 1 \n K(z) = count({ Inc }) \n K(1)
def case_inline_alias_value_demand_is_the_target_contract : Expr :=
  .algorithmExpr (alg [] [] [privateProp "Inc" (alg ["x"] [] [] [(.binary .add (.param "x") (.num 1))]), privateProp "K" (alg ["z"] [] [] [(.call (.resolve "count") [(.algorithmExpr (.alias none [] [] (.resolve "Inc") none false))])])] [(.call (.resolve "K") [.num 1])])
#guard obs case_inline_alias_value_demand_is_the_target_contract == "err arity"

-- inline-formula-block-keeps-unresolved-implicit-params [errors]: Inc(x) = x + 1 \n K(z) = count({ Inc + 0 }) \n K(1)
def case_inline_formula_block_keeps_unresolved_implicit_params : Expr :=
  .algorithmExpr (alg [] [] [privateProp "Inc" (alg ["x"] [] [] [(.binary .add (.param "x") (.num 1))]), privateProp "K" (alg ["z"] [] [] [(.call (.resolve "count") [(.algorithmExpr (alg ["x"] [] [] [(.binary .add (.call (.resolve "Inc") [.param "x"]) (.num 0))]))])])] [(.call (.resolve "K") [.num 1])])
#guard obs case_inline_formula_block_keeps_unresolved_implicit_params == "err unresolvedImplicitParams"

-- alias-of-a-builtin-is-the-builtin [name-resolution]: C = count \n I = if \n M = map \n Bad(x) = x / 0 \n  \n C([1, 2, 3]) \n I(true, 1, 1 / 0) \n M([], Bad)
def case_alias_of_a_builtin_is_the_builtin : Expr :=
  .algorithmExpr (alg [] [] [privateProp "C" (.alias none [] [] (.resolve "count")), privateProp "I" (.alias none [] [] (.resolve "if")), privateProp "M" (.alias none [] [] (.resolve "map")), privateProp "Bad" (alg ["x"] [] [] [(.binary .div (.param "x") (.num 0))])] [(.call (.resolve "C") [(.listLiteral [.num 1, .num 2, .num 3])]), (.call (.resolve "I") [.boolLiteral true, .num 1, (.binary .div (.num 1) (.num 0))]), (.call (.resolve "M") [(.listLiteral []), .resolve "Bad"])])
#guard obs case_alias_of_a_builtin_is_the_builtin == "ok raw=S[3, 1, L[]] n=3"

-- alias-of-a-clause-family-dispatches-as-the-family [name-resolution]: Fact(0) = 1 \n Fact(n) = n * Fact(n - 1) \n F = Fact \n  \n F(4)
def case_alias_of_a_clause_family_dispatches_as_the_family : Expr :=
  .algorithmExpr (alg [] [] [privateProp "F" (.alias none [] [] (.resolve "Fact")), privateProp "Fact" (.conditional none [] [⟨.litInt 0, (alg [] [] [] [.num 1])⟩, ⟨.bind "n", (alg [] [] [] [(.binary .mul (.param "n") (.call (.resolve "Fact") [(.binary .sub (.param "n") (.num 1))]))])⟩])] [(.call (.resolve "F") [.num 4])])
#guard obs case_alias_of_a_clause_family_dispatches_as_the_family == "ok raw=24 n=1"

-- alias-arguments-take-the-targets-roles [variadic-calls]: Inc(x) = x + 1 \n I = if \n K = I(c, Inc, 0) \n  \n K(true, 4)
def case_alias_arguments_take_the_targets_roles : Expr :=
  .algorithmExpr (alg [] [] [privateProp "I" (.alias none [] [] (.resolve "if")), privateProp "K" (alg ["c", "x"] [] [] [(.call (.resolve "I") [.param "c", (.call (.resolve "Inc") [.param "x"]), .num 0])]), privateProp "Inc" (alg ["x"] [] [] [(.binary .add (.param "x") (.num 1))])] [(.call (.resolve "K") [.boolLiteral true, .num 4])])
#guard obs case_alias_arguments_take_the_targets_roles == "ok raw=5 n=1"

-- alias-is-the-targets-callable [name-resolution]: P(f, f) = f(7) \n Only(*xs) = 0 \n A = Only \n  \n P(A, Only)
def case_alias_is_the_targets_callable : Expr :=
  .algorithmExpr (alg [] [] [privateProp "A" (.alias none [] [] (.resolve "Only")), privateProp "P" (alg ["f", "f"] [] [] [(.call (.param "f") [.num 7])]), privateProp "Only" (algWithParameters [{ name := "xs", kind := .collecting }] [] [] [.num 0])] [(.call (.resolve "P") [.resolve "A", .resolve "Only"])])
#guard obs case_alias_is_the_targets_callable == "ok raw=0 n=1"

-- reference-members-are-the-targets-carrier-members-its-own [name-resolution]: Lib(x) = { \n   K = 5 \n   x \n } \n A = Lib \n Navigate(f) = f.K \n  \n Lib.K \n A.K \n Navigate(A)
def case_reference_members_are_the_targets_carrier_members_its_own : Expr :=
  .algorithmExpr (alg [] [] [privateProp "A" (.alias none [] [] (.resolve "Lib")), privateProp "Lib" (alg ["x"] [] [privateProp "K" (alg [] [] [] [.num 5])] [.param "x"]), privateProp "Navigate" (alg ["f"] [] [] [(.dotCall (.param "f") "K" none)])] [(.dotCall (.resolve "Lib") "K" none), (.dotCall (.resolve "A") "K" none), (.call (.resolve "Navigate") [.resolve "A"])])
#guard obs case_reference_members_are_the_targets_carrier_members_its_own == "ok raw=S[5, 5, 5] n=3"

-- reference-and-carrier-transport-the-whole-definition [name-resolution]: Box = { \n     public Q = 99 \n     F(x) = x * x \n     F \n } \n A = Box \n B = { Box } \n GetQ(f) = f.Q \n  \n A.Q \n GetQ(A) \n A(3) \n B(3)
def case_reference_and_carrier_transport_the_whole_definition : Expr :=
  .algorithmExpr (alg [] [] [privateProp "Box" (.alias none [] [publicProp "Q" (alg [] [] [] [.num 99]), privateProp "F" (alg ["x"] [] [] [(.binary .mul (.param "x") (.param "x"))])] (.resolve "F") none false), privateProp "A" (.alias none [] [] (.resolve "Box")), privateProp "B" (.alias none [] [] (.resolve "Box") none false), privateProp "GetQ" (alg ["f"] [] [] [(.dotCall (.param "f") "Q" none)])] [(.dotCall (.resolve "A") "Q" none), (.call (.resolve "GetQ") [.resolve "A"]), (.call (.resolve "A") [.num 3]), (.call (.resolve "B") [.num 3])])
#guard obs case_reference_and_carrier_transport_the_whole_definition == "ok raw=S[99, 99, 9, 9] n=4"

-- repeated-name-matches-definitions-by-identity [name-resolution]: A = 7 \n B = 7 \n Alias = A \n Carrier = { A } \n  \n Same(x, x) = true \n Same(x, y) = false \n IsSeven(7) = true \n IsSeven(x) = false \n Equal(x, y) = x == y \n Add(x, y) = x + y \n  \n Same(A, 7) \n Same(7, A) \n Same(A, A()) \n Same(A(), 7) \n Same(A, A) \n Same(A, B) \n Same(A, Alias) \n Same(A, Carrier) \n Same(7, 7) \n Same(7, 8) \n IsSeven(A) \n Equal(A, B) \n Add(1, 1) \n Add(A, A)
def case_repeated_name_matches_definitions_by_identity : Expr :=
  .algorithmExpr (alg [] [] [privateProp "A" (alg [] [] [] [.num 7]), privateProp "B" (alg [] [] [] [.num 7]), privateProp "Alias" (.alias none [] [] (.resolve "A")), privateProp "Carrier" (.alias none [] [] (.resolve "A") none false), privateProp "Same" (.conditional none [] [⟨.sequenceValue [.bind "x", .bind "x"], (alg [] [] [] [.boolLiteral true])⟩, ⟨.sequenceValue [.bind "x", .bind "y"], (alg [] [] [] [.boolLiteral false])⟩]), privateProp "IsSeven" (.conditional none [] [⟨.litInt 7, (alg [] [] [] [.boolLiteral true])⟩, ⟨.bind "x", (alg [] [] [] [.boolLiteral false])⟩]), privateProp "Equal" (alg ["x", "y"] [] [] [(.comparison (.param "x") [{ op := .eq, operand := (.param "y") }])]), privateProp "Add" (alg ["x", "y"] [] [] [(.binary .add (.param "x") (.param "y"))])] [(.call (.resolve "Same") [.resolve "A", .num 7]), (.call (.resolve "Same") [.num 7, .resolve "A"]), (.call (.resolve "Same") [.resolve "A", (.call (.resolve "A") [])]), (.call (.resolve "Same") [(.call (.resolve "A") []), .num 7]), (.call (.resolve "Same") [.resolve "A", .resolve "A"]), (.call (.resolve "Same") [.resolve "A", .resolve "B"]), (.call (.resolve "Same") [.resolve "A", .resolve "Alias"]), (.call (.resolve "Same") [.resolve "A", .resolve "Carrier"]), (.call (.resolve "Same") [.num 7, .num 7]), (.call (.resolve "Same") [.num 7, .num 8]), (.call (.resolve "IsSeven") [.resolve "A"]), (.call (.resolve "Equal") [.resolve "A", .resolve "B"]), (.call (.resolve "Add") [.num 1, .num 1]), (.call (.resolve "Add") [.resolve "A", .resolve "A"])])
#guard obs case_repeated_name_matches_definitions_by_identity == "ok raw=S[false, false, false, true, true, false, true, false, true, false, true, true, 2, 14] n=14"

-- open-through-a-reference-opens-the-target [name-resolution]: Lib = { \n     public K = 7 \n     0 \n } \n Alias = Lib \n P = { \n     open Alias, Lib \n     K \n } \n  \n P
def case_open_through_a_reference_opens_the_target : Expr :=
  .algorithmExpr (alg [] [] [privateProp "Lib" (alg [] [] [publicProp "K" (alg [] [] [] [.num 7])] [.num 0]), privateProp "Alias" (.alias none [] [] (.resolve "Lib")), privateProp "P" (.alias none [.resolve "Alias", .resolve "Lib"] [] (.resolve "K") none false)] [.resolve "P"])
#guard obs case_open_through_a_reference_opens_the_target == "ok raw=7 n=1"

-- member-path-alias-is-a-member-reference [name-resolution]: Box = { G(x) = x * 10 } \n Use(b) = { \n     A = b.G \n     A(3), 3.A \n } \n  \n Use(Box)
def case_member_path_alias_is_a_member_reference : Expr :=
  .algorithmExpr (alg [] [] [privateProp "Box" (alg [] [] [privateProp "G" (alg ["x"] [] [] [(.binary .mul (.param "x") (.num 10))])] []), privateProp "Use" (alg ["b"] [] [{ (privateLocalProp "A" (.localCapturedAncestorParams ["b"]) (.alias none [] [] ((.dotCall (.param "b") "G" none)))) with requiredOwnerDepths := some [("b", some 0)] }] [(.call (.resolve "A") [.num 3]), (.dotCall (.num 3) "A" none)])] [(.call (.resolve "Use") [.resolve "Box"])])
#guard obs case_member_path_alias_is_a_member_reference == "ok raw=S[30, 30] n=1"

-- bare-forwarding-keeps-each-parameter-kind [name-resolution]: Add((a, b)) = a + b \n Coll(*vs) = vs \n Mid([first, *middle, last]) = [first, middle, last] \n Pair((a, b)) = Add \n Many(*vs) = Coll \n Same([first, *middle, last]) = Mid \n  \n Pair((2, 3)) \n Many(1, 2) \n Same([1, 2, 3, 4])
def case_bare_forwarding_keeps_each_parameter_kind : Expr :=
  .algorithmExpr (alg [] [] [privateProp "Add" (algWithParameterPatterns [.sequenceValue [.capture { name := "a" }, .capture { name := "b" }]] [] [] [(.binary .add (.param "a") (.param "b"))]), privateProp "Coll" (algWithParameters [{ name := "vs", kind := .collecting }] [] [] [.param "vs"]), privateProp "Mid" (algWithParameterPatterns [.listValue [.capture { name := "first" }, .capture { name := "middle", kind := .collecting }, .capture { name := "last" }]] [] [] [(.listLiteral [.param "first", .param "middle", .param "last"])]), privateProp "Pair" (algWithParameterPatterns [.sequenceValue [.capture { name := "a" }, .capture { name := "b" }]] [] [] [(.call (.resolve "Add") [(.capture [.param "a", .param "b"])])]), privateProp "Many" (algWithParameters [{ name := "vs", kind := .collecting }] [] [] [(.call (.resolve "Coll") [(.sequenceSpread (.param "vs"))])]), privateProp "Same" (algWithParameterPatterns [.listValue [.capture { name := "first" }, .capture { name := "middle", kind := .collecting }, .capture { name := "last" }]] [] [] [(.call (.resolve "Mid") [(.listLiteral [.param "first", (.sequenceSpread (.param "middle")), .param "last"])])])] [(.call (.resolve "Pair") [(.capture [.num 2, .num 3])]), (.call (.resolve "Many") [.num 1, .num 2]), (.call (.resolve "Same") [(.listLiteral [.num 1, .num 2, .num 3, .num 4])])])
#guard obs case_bare_forwarding_keeps_each_parameter_kind == "ok raw=S[5, L[1, 2], L[1, L[2, 3], 4]] n=3"

-- written-call-infers-its-written-names [name-resolution]: Add((a, b)) = a + b \n Single([a]) = a \n G = Add((x, y)) \n Construct = Single([x]) \n  \n G(2, 3) \n Construct(7)
def case_written_call_infers_its_written_names : Expr :=
  .algorithmExpr (alg [] [] [privateProp "G" (alg ["x", "y"] [] [] [(.call (.resolve "Add") [(.capture [.param "x", .param "y"])])]), privateProp "Construct" (alg ["x"] [] [] [(.call (.resolve "Single") [(.listLiteral [.param "x"])])]), privateProp "Add" (algWithParameterPatterns [.sequenceValue [.capture { name := "a" }, .capture { name := "b" }]] [] [] [(.binary .add (.param "a") (.param "b"))]), privateProp "Single" (algWithParameterPatterns [.listValue [.capture { name := "a" }]] [] [] [.param "a"])] [(.call (.resolve "G") [.num 2, .num 3]), (.call (.resolve "Construct") [.num 7])])
#guard obs case_written_call_infers_its_written_names == "ok raw=S[5, 7] n=2"

-- repeated-callable-success-preserves-both-channels [variadic-calls]: B(*xs) = 5 + xs.count \n Alias = B \n P(f, f, f, f, f) = [f, f(1), map([7], f)] \n P(B, B, B, B, B) \n P(Alias, B, B, Alias, B)
def case_repeated_callable_success_preserves_both_channels : Expr :=
  .algorithmExpr (alg [] [] [privateProp "Alias" (.alias none [] [] (.resolve "B")), privateProp "B" (algWithParameters [{ name := "xs", kind := .collecting }] [] [] [(.binary .add (.num 5) (.dotCall (.param "xs") "count" none))]), privateProp "P" (alg ["f", "f", "f", "f", "f"] [] [] [(.listLiteral [.param "f", (.call (.param "f") [.num 1]), (.call (.resolve "map") [(.listLiteral [.num 7]), .param "f"])])])] [(.call (.resolve "P") [.resolve "B", .resolve "B", .resolve "B", .resolve "B", .resolve "B"]), (.call (.resolve "P") [.resolve "Alias", .resolve "B", .resolve "B", .resolve "Alias", .resolve "B"])])
#guard obs case_repeated_callable_success_preserves_both_channels == "ok raw=S[L[5, 6, L[6]], L[5, 6, L[6]]] n=2"

-- repeated-genuine-aliases-preserve-complete-binding [variadic-calls]: A(*xs) = 5 + xs.count \n P(f, f) = [f, f.count, f(1), map([7], f)] \n Both(left, right) = [P(left, right), P(right, left)] \n Share(original) = Both(original, original) \n Share(A)
def case_repeated_genuine_aliases_preserve_complete_binding : Expr :=
  .algorithmExpr (alg [] [] [privateProp "A" (algWithParameters [{ name := "xs", kind := .collecting }] [] [] [(.binary .add (.num 5) (.dotCall (.param "xs") "count" none))]), privateProp "P" (alg ["f", "f"] [] [] [(.listLiteral [.param "f", (.dotCall (.param "f") "count" none), (.call (.param "f") [.num 1]), (.call (.resolve "map") [(.listLiteral [.num 7]), .param "f"])])]), privateProp "Both" (alg ["left", "right"] [] [] [(.listLiteral [(.call (.resolve "P") [.param "left", .param "right"]), (.call (.resolve "P") [.param "right", .param "left"])])]), privateProp "Share" (alg ["original"] [] [] [(.call (.resolve "Both") [.param "original", .param "original"])])] [(.call (.resolve "Share") [.resolve "A"])])
#guard obs case_repeated_genuine_aliases_preserve_complete_binding == "ok raw=L[L[5, 1, 6, L[6]], L[5, 1, 6, L[6]]] n=1"

-- repeated-callable-identity-includes-captured-activation [variadic-calls]: P(f, f) = f(1) \n Outer(n, previous) = { \n   Inner(*xs) = 5 + n * xs.count \n   if(n == 1, Outer(2, Inner), P(previous, Inner)) \n } \n Outer(1, 0)
def case_repeated_callable_identity_includes_captured_activation : Expr :=
  .algorithmExpr (alg [] [] [privateProp "P" (alg ["f", "f"] [] [] [(.call (.param "f") [.num 1])]), privateProp "Outer" (alg ["n", "previous"] [] [{ (privateLocalProp "Inner" (.localCapturedAncestorParams ["n"]) (algWithParameters [{ name := "xs", kind := .collecting }] [] [] [(.binary .add (.num 5) (.binary .mul (.param "n") (.dotCall (.param "xs") "count" none)))])) with requiredOwnerDepths := some [("n", some 0)] }] [(.call (.resolve "if") [(.comparison (.param "n") [{ op := .eq, operand := (.num 1) }]), (.call (.resolve "Outer") [.num 2, .resolve "Inner"]), (.call (.resolve "P") [.param "previous", .resolve "Inner"])])])] [(.call (.resolve "Outer") [.num 1, .num 0])])
#guard obs case_repeated_callable_identity_includes_captured_activation == "err type"

-- repeated-dot-results-have-distinct-wrapper-identities [variadic-calls]: Obj = { public V = 5 } \n P(f, f) = f \n P(Obj.V, Obj.V)
def case_repeated_dot_results_have_distinct_wrapper_identities : Expr :=
  .algorithmExpr (alg [] [] [privateProp "Obj" (alg [] [] [publicProp "V" (alg [] [] [] [.num 5])] []), privateProp "P" (alg ["f", "f"] [] [] [.param "f"])] [(.call (.resolve "P") [(.dotCall (.resolve "Obj") "V" none), (.dotCall (.resolve "Obj") "V" none)])])
#guard obs case_repeated_dot_results_have_distinct_wrapper_identities == "ok raw=5 n=1"

-- repeated-forwarded-dot-wrapper-keeps-identity [variadic-calls]: Obj = { public V = 5 } \n P(f, f) = f() \n Pass(g) = P(g, g) \n Pass(Obj.V)
def case_repeated_forwarded_dot_wrapper_keeps_identity : Expr :=
  .algorithmExpr (alg [] [] [privateProp "Obj" (alg [] [] [publicProp "V" (alg [] [] [] [.num 5])] []), privateProp "P" (alg ["f", "f"] [] [] [(.call (.param "f") [])]), privateProp "Pass" (alg ["g"] [] [] [(.call (.resolve "P") [.param "g", .param "g"])])] [(.call (.resolve "Pass") [(.dotCall (.resolve "Obj") "V" none)])])
#guard obs case_repeated_forwarded_dot_wrapper_keeps_identity == "ok raw=5 n=1"

-- collecting-pattern-list-merges-after-the-collector [variadic-calls]: Bad = 1 / 0 \n P(x, *rest, x) = x \n  \n P(1, Bad, 2)
def case_collecting_pattern_list_merges_after_the_collector : Expr :=
  .algorithmExpr (alg [] [] [privateProp "Bad" (alg [] [] [] [(.binary .div (.num 1) (.num 0))]), privateProp "P" (algWithParameters [{ name := "x" }, { name := "rest", kind := .collecting }, { name := "x" }] [] [] [.param "x"])] [(.call (.resolve "P") [.num 1, .resolve "Bad", .num 2])])
#guard obs case_collecting_pattern_list_merges_after_the_collector == "err arity"

-- redundant-call-parens-canonical [variadic-calls]: Inner = (1, 2, 3) \n CountSequenceValue((*values)) = values.count \n NestedCount([(*values)]) = values.count \n  \n CountSequenceValue(Inner) \n CountSequenceValue((Inner)) \n CountSequenceValue(((1, 2, 3))) \n NestedCount([(1, 2, 3)]) \n NestedCount(([(1, 2, 3)]))
def case_redundant_call_parens_canonical : Expr :=
  .algorithmExpr (alg [] [] [privateProp "Inner" (alg [] [] [] [(.capture [.num 1, .num 2, .num 3])]), privateProp "CountSequenceValue" (algWithParameterPatterns [.sequenceValue [.capture { name := "values", kind := .collecting }]] [] [] [(.dotCall (.param "values") "count" none)]), privateProp "NestedCount" (algWithParameterPatterns [.listValue [.sequenceValue [.capture { name := "values", kind := .collecting }]]] [] [] [(.dotCall (.param "values") "count" none)])] [(.call (.resolve "CountSequenceValue") [.resolve "Inner"]), (.call (.resolve "CountSequenceValue") [.resolve "Inner"]), (.call (.resolve "CountSequenceValue") [(.capture [.num 1, .num 2, .num 3])]), (.call (.resolve "NestedCount") [(.listLiteral [(.capture [.num 1, .num 2, .num 3])])]), (.call (.resolve "NestedCount") [(.listLiteral [(.capture [.num 1, .num 2, .num 3])])])])
#guard obs case_redundant_call_parens_canonical == "ok raw=S[3, 3, 3, 3, 3] n=5"

-- call-spread-into-conditional-clauses [variadic-calls]: F(0, 0) = 100 \n F(x, y) = x + y \n A = (1, 2) \n F(A*)
def case_call_spread_into_conditional_clauses : Expr :=
  .algorithmExpr (alg [] [] [privateProp "A" (alg [] [] [] [(.capture [.num 1, .num 2])]), privateProp "F" (.conditional none [] [⟨.sequenceValue [.litInt 0, .litInt 0], (alg [] [] [] [.num 100])⟩, ⟨.sequenceValue [.bind "x", .bind "y"], (alg [] [] [] [(.binary .add (.param "x") (.param "y"))])⟩])] [(.call (.resolve "F") [(.sequenceSpread (.resolve "A"))])])
#guard obs case_call_spread_into_conditional_clauses == "ok raw=3 n=1"

-- patterned-user-call-is-one-value-boundary [item-supply-vs-value]: F([x]) = 1, 2 \n F([7])
def case_patterned_user_call_is_one_value_boundary : Expr :=
  .algorithmExpr (alg [] [] [privateProp "F" (algWithParameterPatterns [.listValue [.capture { name := "x" }]] [] [] [.num 1, .num 2])] [(.call (.resolve "F") [(.listLiteral [.num 7])])])
#guard obs case_patterned_user_call_is_one_value_boundary == "ok raw=S[1, 2] n=1"

-- conditional-one-element-list-pattern [conditionals]: F([x]) = x \n F(n) = 0 \n  \n F([7]) \n F([1, 2])
def case_conditional_one_element_list_pattern : Expr :=
  .algorithmExpr (alg [] [] [privateProp "F" (.conditional none [] [⟨.sequenceValue [.listValue [.bind "x"]], (alg [] [] [] [.param "x"])⟩, ⟨.bind "n", (alg [] [] [] [.num 0])⟩])] [(.call (.resolve "F") [(.listLiteral [.num 7])]), (.call (.resolve "F") [(.listLiteral [.num 1, .num 2])])])
#guard obs case_conditional_one_element_list_pattern == "ok raw=S[7, 0] n=2"

-- conditional-sequence-pattern-matches-sequence-values-only [conditionals]: F((x, y)) = x + y \n F(z) = 0 \n  \n F((2, 3)) \n F([2, 3])
def case_conditional_sequence_pattern_matches_sequence_values_only : Expr :=
  .algorithmExpr (alg [] [] [privateProp "F" (.conditional none [] [⟨.sequenceValue [.sequenceValue [.bind "x", .bind "y"]], (alg [] [] [] [(.binary .add (.param "x") (.param "y"))])⟩, ⟨.bind "z", (alg [] [] [] [.num 0])⟩])] [(.call (.resolve "F") [(.capture [.num 2, .num 3])]), (.call (.resolve "F") [(.listLiteral [.num 2, .num 3])])])
#guard obs case_conditional_sequence_pattern_matches_sequence_values_only == "ok raw=S[5, 0] n=2"

-- empty-structural-patterns-are-distinct-heads [conditionals]: Kind(()) = 'empty sequence' \n Kind([]) = 'empty list' \n Kind(x) = 'other' \n  \n Kind(()) \n Kind([]) \n Kind(0)
def case_empty_structural_patterns_are_distinct_heads : Expr :=
  .algorithmExpr (alg [] [] [privateProp "Kind" (.conditional none [] [⟨.sequenceValue [.sequenceValue []], (alg [] [] [] [.stringLiteral "empty sequence"])⟩, ⟨.sequenceValue [.listValue []], (alg [] [] [] [.stringLiteral "empty list"])⟩, ⟨.bind "x", (alg [] [] [] [.stringLiteral "other"])⟩])] [(.call (.resolve "Kind") [.emptySequence]), (.call (.resolve "Kind") [(.listLiteral [])]), (.call (.resolve "Kind") [.num 0])])
#guard obs case_empty_structural_patterns_are_distinct_heads == "ok raw=S['empty sequence', 'empty list', 'other'] n=3"

-- conditional-clause-pair-is-one-output-row [conditionals]: Choose(true) = (1, 2) \n Choose(false) = 0 \n F(x) = Choose(x > 0) \n F(1)
def case_conditional_clause_pair_is_one_output_row : Expr :=
  .algorithmExpr (alg [] [] [privateProp "Choose" (.conditional none [] [⟨.litBool true, (alg [] [] [] [(.capture [.num 1, .num 2])])⟩, ⟨.litBool false, (alg [] [] [] [.num 0])⟩]), privateProp "F" (alg ["x"] [] [] [(.call (.resolve "Choose") [(.comparison (.param "x") [{ op := .gt, operand := (.num 0) }])])])] [(.call (.resolve "F") [.num 1])])
#guard obs case_conditional_clause_pair_is_one_output_row == "ok raw=S[1, 2] n=1"

-- conditional-clause-head-rejects-extra-arguments [conditionals]: F(0) = 1 \n F(n) = 2 \n F(1, 2)
def case_conditional_clause_head_rejects_extra_arguments : Expr :=
  .algorithmExpr (alg [] [] [privateProp "F" (.conditional none [] [⟨.litInt 0, (alg [] [] [] [.num 1])⟩, ⟨.bind "n", (alg [] [] [] [.num 2])⟩])] [(.call (.resolve "F") [.num 1, .num 2])])
#guard obs case_conditional_clause_head_rejects_extra_arguments == "err arity"

-- call-spread-dispatches-before-clause-selection [variadic-calls]: F(0, 0) = 100 \n F(x, y) = x + y \n A = (0, 0) \n F(A*)
def case_call_spread_dispatches_before_clause_selection : Expr :=
  .algorithmExpr (alg [] [] [privateProp "A" (alg [] [] [] [(.capture [.num 0, .num 0])]), privateProp "F" (.conditional none [] [⟨.sequenceValue [.litInt 0, .litInt 0], (alg [] [] [] [.num 100])⟩, ⟨.sequenceValue [.bind "x", .bind "y"], (alg [] [] [] [(.binary .add (.param "x") (.param "y"))])⟩])] [(.call (.resolve "F") [(.sequenceSpread (.resolve "A"))])])
#guard obs case_call_spread_dispatches_before_clause_selection == "ok raw=100 n=1"

-- call-spread-into-patterned-callee [variadic-calls]: F(x, x) = x + 1 \n A = (7, 7) \n F(A*)
def case_call_spread_into_patterned_callee : Expr :=
  .algorithmExpr (alg [] [] [privateProp "A" (alg [] [] [] [(.capture [.num 7, .num 7])]), privateProp "F" (alg ["x", "x"] [] [] [(.binary .add (.param "x") (.num 1))])] [(.call (.resolve "F") [(.sequenceSpread (.resolve "A"))])])
#guard obs case_call_spread_into_patterned_callee == "ok raw=8 n=1"

-- family-list-pattern-collects-tail [conditionals]: Tail([]) = [] \n Tail([head, *rest]) = rest \n  \n Tail(['a', ['b', 'c'], 'd'])
def case_family_list_pattern_collects_tail : Expr :=
  .algorithmExpr (alg [] [] [privateProp "Tail" (.conditional none [] [⟨.sequenceValue [.listValue []], (alg [] [] [] [(.listLiteral [])])⟩, ⟨.sequenceValue [.listValue [.bind "head", .bind "rest" true]], (alg [] [] [] [.param "rest"])⟩])] [(.call (.resolve "Tail") [(.listLiteral [.stringLiteral "a", (.listLiteral [.stringLiteral "b", .stringLiteral "c"]), .stringLiteral "d"])])])
#guard obs case_family_list_pattern_collects_tail == "ok raw=L[L['b', 'c'], 'd'] n=1"

-- literal-clause-sequence-pattern-collects-between-fixed-positions [conditionals]: Payload(('packet', *fields, 'end')) = fields \n  \n Payload(('packet', 10, [20, 30], 'end')) \n Payload(('packet', 'end'))
def case_literal_clause_sequence_pattern_collects_between_fixed_positions : Expr :=
  .algorithmExpr (alg [] [] [privateProp "Payload" (.conditional none [] [⟨.sequenceValue [.sequenceValue [.litString "packet", .bind "fields" true, .litString "end"]], (alg [] [] [] [.param "fields"])⟩])] [(.call (.resolve "Payload") [(.capture [.stringLiteral "packet", .num 10, (.listLiteral [.num 20, .num 30]), .stringLiteral "end"])]), (.call (.resolve "Payload") [(.capture [.stringLiteral "packet", .stringLiteral "end"])])])
#guard obs case_literal_clause_sequence_pattern_collects_between_fixed_positions == "ok raw=S[L[10, L[20, 30]], L[]] n=2"

-- family-collecting-heads-fixed-and-collecting-are-distinct [conditionals]: K([x]) = 'one' \n K([*xs]) = 'any' \n  \n K([1]) \n K([]) \n K([1, 2])
def case_family_collecting_heads_fixed_and_collecting_are_distinct : Expr :=
  .algorithmExpr (alg [] [] [privateProp "K" (.conditional none [] [⟨.sequenceValue [.listValue [.bind "x"]], (alg [] [] [] [.stringLiteral "one"])⟩, ⟨.sequenceValue [.listValue [.bind "xs" true]], (alg [] [] [] [.stringLiteral "any"])⟩])] [(.call (.resolve "K") [(.listLiteral [.num 1])]), (.call (.resolve "K") [(.listLiteral [])]), (.call (.resolve "K") [(.listLiteral [.num 1, .num 2])])])
#guard obs case_family_collecting_heads_fixed_and_collecting_are_distinct == "ok raw=S['one', 'any', 'any'] n=3"

-- family-nested-collector-fallback-and-demand [conditionals]: Deep(('pair', [x, (first, *others)])) = others \n Deep((tag, [x, *more])) = more \n Deep(other) = 'fallback' \n  \n Deep(('pair', [1, (2, 3, 4)])) \n Deep(('other', [1, (2, 3)])) \n Deep(('pair', [1, 2, 3])) \n Deep(('pair', 7)) \n Deep(('none', [1 / 0, 9]))
def case_family_nested_collector_fallback_and_demand : Expr :=
  .algorithmExpr (alg [] [] [privateProp "Deep" (.conditional none [] [⟨.sequenceValue [.sequenceValue [.litString "pair", .listValue [.bind "x", .sequenceValue [.bind "first", .bind "others" true]]]], (alg [] [] [] [.param "others"])⟩, ⟨.sequenceValue [.sequenceValue [.bind "tag", .listValue [.bind "x", .bind "more" true]]], (alg [] [] [] [.param "more"])⟩, ⟨.bind "other", (alg [] [] [] [.stringLiteral "fallback"])⟩])] [(.call (.resolve "Deep") [(.capture [.stringLiteral "pair", (.listLiteral [.num 1, (.capture [.num 2, .num 3, .num 4])])])]), (.call (.resolve "Deep") [(.capture [.stringLiteral "other", (.listLiteral [.num 1, (.capture [.num 2, .num 3])])])]), (.call (.resolve "Deep") [(.capture [.stringLiteral "pair", (.listLiteral [.num 1, .num 2, .num 3])])]), (.call (.resolve "Deep") [(.capture [.stringLiteral "pair", .num 7])]), (.call (.resolve "Deep") [(.capture [.stringLiteral "none", (.listLiteral [(.binary .div (.num 1) (.num 0)), .num 9])])])])
#guard obs case_family_nested_collector_fallback_and_demand == "ok raw=S[L[3, 4], L[S[2, 3]], L[2, 3], 'fallback', L[9]] n=5"

-- family-nested-collector-forwards-the-whole-slot [conditionals]: Target([head, *items]) = items.count \n F([]) = 0 \n F([head, *items]) = Target \n  \n F([1, 2, 3])
def case_family_nested_collector_forwards_the_whole_slot : Expr :=
  .algorithmExpr (alg [] [] [privateProp "Target" (algWithParameterPatterns [.listValue [.capture { name := "head" }, .capture { name := "items", kind := .collecting }]] [] [] [(.dotCall (.param "items") "count" none)]), privateProp "F" (.conditional none [] [⟨.sequenceValue [.listValue []], (alg [] [] [] [.num 0])⟩, ⟨.sequenceValue [.listValue [.bind "head", .bind "items" true]], (alg [] [] [] [(.call (.resolve "Target") [(.listLiteral [.param "head", (.sequenceSpread (.param "items"))])])])⟩])] [(.call (.resolve "F") [(.listLiteral [.num 1, .num 2, .num 3])])])
#guard obs case_family_nested_collector_forwards_the_whole_slot == "ok raw=2 n=1"

-- wrapped-pair-collapses [sequence-construction]: ((1, 2))
def case_wrapped_pair_collapses : Expr :=
  .algorithmExpr (alg [] [] [] [(.capture [.num 1, .num 2])])
#guard obs case_wrapped_pair_collapses == "ok raw=S[1, 2] n=1"

-- pair-of-pairs-preserved [sequence-construction]: ((1, 2), (3, 4))
def case_pair_of_pairs_preserved : Expr :=
  .algorithmExpr (alg [] [] [] [(.capture [(.capture [.num 1, .num 2]), (.capture [.num 3, .num 4])])])
#guard obs case_pair_of_pairs_preserved == "ok raw=S[S[1, 2], S[3, 4]] n=1"

-- pair-then-empty-preserved [sequence-construction]: ((1, 2), ())
def case_pair_then_empty_preserved : Expr :=
  .algorithmExpr (alg [] [] [] [(.capture [(.capture [.num 1, .num 2]), .emptySequence])])
#guard obs case_pair_then_empty_preserved == "ok raw=S[S[1, 2], S[]] n=1"

-- spread-splices-into-sequence [sequence-construction]: x = (1, 2) \n (x*, 99)
def case_spread_splices_into_sequence : Expr :=
  .algorithmExpr (alg [] [] [privateProp "x" (alg [] [] [] [(.capture [.num 1, .num 2])])] [(.capture [(.sequenceSpread (.resolve "x")), .num 99])])
#guard obs case_spread_splices_into_sequence == "ok raw=S[1, 2, 99] n=1"

-- spread-empty-between-siblings [sequence-construction]: (1*, (), 2*)
def case_spread_empty_between_siblings : Expr :=
  .algorithmExpr (alg [] [] [] [(.capture [(.sequenceSpread (.num 1)), .emptySequence, (.sequenceSpread (.num 2))])])
#guard obs case_spread_empty_between_siblings == "ok raw=S[1, S[], 2] n=1"

-- root-spread-beside-slot [sequence-construction]: A = (1, 2) \n A*, 99
def case_root_spread_beside_slot : Expr :=
  .algorithmExpr (alg [] [] [privateProp "A" (alg [] [] [] [(.capture [.num 1, .num 2])])] [(.sequenceSpread (.resolve "A")), .num 99])
#guard obs case_root_spread_beside_slot == "ok raw=S[1, 2, 99] n=3"

-- root-spread-then-value-slot [sequence-construction]: First = 1, 2 \n Second = 3, 4 \n  \n First*, Second
def case_root_spread_then_value_slot : Expr :=
  .algorithmExpr (alg [] [] [privateProp "First" (alg [] [] [] [.num 1, .num 2]), privateProp "Second" (alg [] [] [] [.num 3, .num 4])] [(.sequenceSpread (.resolve "First")), .resolve "Second"])
#guard obs case_root_spread_then_value_slot == "ok raw=S[1, 2, S[3, 4]] n=3"

-- spread-slots-capture [sequence-construction]: A = 1, 2 \n B = 1*, 2 \n  \n A.count \n B.count
def case_spread_slots_capture : Expr :=
  .algorithmExpr (alg [] [] [privateProp "A" (alg [] [] [] [.num 1, .num 2]), privateProp "B" (alg [] [] [] [(.sequenceSpread (.num 1)), .num 2])] [(.dotCall (.resolve "A") "count" none), (.dotCall (.resolve "B") "count" none)])
#guard obs case_spread_slots_capture == "ok raw=S[2, 2] n=2"

-- spread-one-level-only [sequence-construction]: (1, (2, 3))*, 4
def case_spread_one_level_only : Expr :=
  .algorithmExpr (alg [] [] [] [(.sequenceSpread (.capture [.num 1, (.capture [.num 2, .num 3])])), .num 4])
#guard obs case_spread_one_level_only == "ok raw=S[1, S[2, 3], 4] n=3"

-- captured-supply-of-one-item-is-that-item [empty-and-singleton]: CaptureItems(items) = (items*) \n  \n CaptureItems([]) \n CaptureItems([7]) \n CaptureItems([7, 8]) \n CaptureItems([[7]]) \n [CaptureItems([7]), [7]]
def case_captured_supply_of_one_item_is_that_item : Expr :=
  .algorithmExpr (alg [] [] [privateProp "CaptureItems" (alg ["items"] [] [] [(.capture [(.sequenceSpread (.param "items"))])])] [(.call (.resolve "CaptureItems") [(.listLiteral [])]), (.call (.resolve "CaptureItems") [(.listLiteral [.num 7])]), (.call (.resolve "CaptureItems") [(.listLiteral [.num 7, .num 8])]), (.call (.resolve "CaptureItems") [(.listLiteral [(.listLiteral [.num 7])])]), (.listLiteral [(.call (.resolve "CaptureItems") [(.listLiteral [.num 7])]), (.listLiteral [.num 7])])])
#guard obs case_captured_supply_of_one_item_is_that_item == "ok raw=S[S[], 7, S[7, 8], L[7], L[7, L[7]]] n=5"

-- collecting-parameter-receives-a-list-at-every-length [variadic-calls]: Gather(*items) = items \n  \n Gather() \n Gather(7) \n Gather(7, 8) \n Gather((7, 8))
def case_collecting_parameter_receives_a_list_at_every_length : Expr :=
  .algorithmExpr (alg [] [] [privateProp "Gather" (algWithParameters [{ name := "items", kind := .collecting }] [] [] [.param "items"])] [(.call (.resolve "Gather") []), (.call (.resolve "Gather") [.num 7]), (.call (.resolve "Gather") [.num 7, .num 8]), (.call (.resolve "Gather") [(.capture [.num 7, .num 8])])])
#guard obs case_collecting_parameter_receives_a_list_at_every_length == "ok raw=S[L[], L[7], L[7, 8], L[S[7, 8]]] n=4"

-- one-row-capture-is-the-row-and-a-list-keeps-it [equality-and-indexing]: Row = ('Ada', 10) \n Captured = ([Row]*) \n Rows = [Row] \n  \n Captured[0] \n Rows[0]
def case_one_row_capture_is_the_row_and_a_list_keeps_it : Expr :=
  .algorithmExpr (alg [] [] [privateProp "Row" (alg [] [] [] [(.capture [.stringLiteral "Ada", .num 10])]), privateProp "Captured" (alg [] [] [] [(.capture [(.sequenceSpread (.listLiteral [.resolve "Row"]))])]), privateProp "Rows" (alg [] [] [] [(.listLiteral [.resolve "Row"])])] [(.index (.resolve "Captured") [.num 0]), (.index (.resolve "Rows") [.num 0])])
#guard obs case_one_row_capture_is_the_row_and_a_list_keeps_it == "ok raw=S['Ada', S['Ada', 10]] n=2"

-- dot-access-value-boundary [access-boundaries]: A = { \n     X = 1, 2, 3 \n } \n A.X
def case_dot_access_value_boundary : Expr :=
  .algorithmExpr (alg [] [] [privateProp "A" (alg [] [] [privateProp "X" (alg [] [] [] [.num 1, .num 2, .num 3])] [])] [(.dotCall (.resolve "A") "X" none)])
#guard obs case_dot_access_value_boundary == "ok raw=S[1, 2, 3] n=1"

-- open-local-only-through-capture-row [access-boundaries]: Outer(p) = { \n     open Lib \n     Lib = { public G = { Q = p + 1 \n     (Q) } } \n     G \n } \n Outer(1)
def case_open_local_only_through_capture_row : Expr :=
  .algorithmExpr (alg [] [] [privateProp "Outer" (alg ["p"] [.resolve "Lib"] [privateProp "Lib" (alg [] [] [{ (publicLocalProp "G" (.localCapturedAncestorParams ["p"]) (.alias none [] [{ (privateLocalProp "Q" (.localCapturedAncestorParams ["p"]) (alg [] [] [] [(.binary .add (.param "p") (.num 1))])) with requiredOwnerDepths := some [("p", some 2)] }] (.resolve "Q") none false)) with requiredOwnerDepths := some [("p", some 1)] }] [])] [.resolve "G"])] [(.call (.resolve "Outer") [.num 1])])
#guard obs case_open_local_only_through_capture_row == "ok raw=2 n=1"

-- open-self-contained-beside-same-named-sibling [access-boundaries]: Outer(p) = { \n     open Lib \n     Lib = { \n         public G = { Q = 7 \n         (Q) } \n         Q = p + 1 \n     } \n     G \n } \n Outer(1)
def case_open_self_contained_beside_same_named_sibling : Expr :=
  .algorithmExpr (alg [] [] [privateProp "Outer" (alg ["p"] [.resolve "Lib"] [privateProp "Lib" (alg [] [] [publicProp "G" (.alias none [] [privateProp "Q" (alg [] [] [] [.num 7])] (.resolve "Q") none false), { (privateLocalProp "Q" (.localCapturedAncestorParams ["p"]) (alg [] [] [] [(.binary .add (.param "p") (.num 1))])) with requiredOwnerDepths := some [("p", some 1)] }] [])] [.resolve "G"])] [(.call (.resolve "Outer") [.num 1])])
#guard obs case_open_self_contained_beside_same_named_sibling == "ok raw=7 n=1"

-- zero-param-block-higher-order [access-boundaries]: Call0 = f() \n Call0({42})
def case_zero_param_block_higher_order : Expr :=
  .algorithmExpr (alg [] [] [privateProp "Call0" (alg ["f"] [] [] [(.call (.param "f") [])])] [(.call (.resolve "Call0") [(.algorithmExpr (alg [] [] [] [.num 42]))])])
#guard obs case_zero_param_block_higher_order == "ok raw=42 n=1"

-- dot-member-higher-order-parameter [access-boundaries]: K(a, t) = t(a) \n D(a, t) = a.t \n  \n K(7, {a+1}) \n D(7, {a+1})
def case_dot_member_higher_order_parameter : Expr :=
  .algorithmExpr (alg [] [] [privateProp "K" (alg ["a", "t"] [] [] [(.call (.param "t") [.param "a"])]), privateProp "D" (alg ["a", "t"] [] [] [(.dotMember (.param "a") "t" (.param "t") none)])] [(.call (.resolve "K") [.num 7, (.algorithmExpr (alg ["a"] [] [] [(.binary .add (.param "a") (.num 1))]))]), (.call (.resolve "D") [.num 7, (.algorithmExpr (alg ["a"] [] [] [(.binary .add (.param "a") (.num 1))]))])])
#guard obs case_dot_member_higher_order_parameter == "ok raw=S[8, 8] n=2"

-- dot-member-fallback-implicit-signature [access-boundaries]: K = a.t \n K(7, {a+1})
def case_dot_member_fallback_implicit_signature : Expr :=
  .algorithmExpr (alg [] [] [privateProp "K" (alg ["a", "t"] [] [] [(.dotMember (.param "a") "t" (.param "t") none)])] [(.call (.resolve "K") [.num 7, (.algorithmExpr (alg ["a"] [] [] [(.binary .add (.param "a") (.num 1))]))])])
#guard obs case_dot_member_fallback_implicit_signature == "ok raw=8 n=1"

-- grace-dot-higher-order-implicit [access-boundaries]: K = a~.t \n K({a+1}, 7)
def case_grace_dot_higher_order_implicit : Expr :=
  .algorithmExpr (alg [] [] [privateProp "K" (alg ["t", "a"] [] [] [(.dotMember (.param "a") "t" (.param "t") none)])] [(.call (.resolve "K") [(.algorithmExpr (alg ["a"] [] [] [(.binary .add (.param "a") (.num 1))])), .num 7])])
#guard obs case_grace_dot_higher_order_implicit == "ok raw=8 n=1"

-- grace-dot-keeps-structural-precedence [access-boundaries]: V(x) = 99 \n Obj = { \n     public V = 42 \n     0 \n } \n Read = o~.V \n  \n Obj.V \n Read(Obj)
def case_grace_dot_keeps_structural_precedence : Expr :=
  .algorithmExpr (alg [] [] [privateProp "Obj" (alg [] [] [publicProp "V" (alg [] [] [] [.num 42])] [.num 0]), privateProp "Read" (alg ["o"] [] [] [(.dotCall (.param "o") "V" none)]), privateProp "V" (alg ["x"] [] [] [.num 99])] [(.dotCall (.resolve "Obj") "V" none), (.call (.resolve "Read") [.resolve "Obj"])])
#guard obs case_grace_dot_keeps_structural_precedence == "ok raw=S[42, 42] n=2"

-- dot-member-fallback-in-closed-parameter-list [access-boundaries]: K(x) = x.V \n Obj = {public V = 42} \n  \n K(Obj)
def case_dot_member_fallback_in_closed_parameter_list : Expr :=
  .algorithmExpr (alg [] [] [privateProp "Obj" (alg [] [] [publicProp "V" (alg [] [] [] [.num 42])] []), privateProp "K" (alg ["x"] [] [] [(.dotCall (.param "x") "V" none)])] [(.call (.resolve "K") [.resolve "Obj"])])
#guard obs case_dot_member_fallback_in_closed_parameter_list == "ok raw=42 n=1"

-- dot-fallback-on-known-receiver-stays-valid [access-boundaries]: Lib = { \n     public Double(x) = 2 * x \n } \n Dubel(a, b) = b * 3 \n  \n Lib.Dubel(4)
def case_dot_fallback_on_known_receiver_stays_valid : Expr :=
  .algorithmExpr (alg [] [] [privateProp "Lib" (alg [] [] [publicProp "Double" (alg ["x"] [] [] [(.binary .mul (.num 2) (.param "x"))])] []), privateProp "Dubel" (alg ["a", "b"] [] [] [(.binary .mul (.param "b") (.num 3))])] [(.dotCall (.resolve "Lib") "Dubel" (some [.num 4]))])
#guard obs case_dot_fallback_on_known_receiver_stays_valid == "ok raw=12 n=1"

-- dot-string-declared-member-wins [strings]: Obj = { \n     public string = 5 \n     7 \n } \n  \n Obj.string
def case_dot_string_declared_member_wins : Expr :=
  .algorithmExpr (alg [] [] [privateProp "Obj" (alg [] [] [publicProp "string" (alg [] [] [] [.num 5])] [.num 7])] [(.dotCall (.resolve "Obj") "string" none)])
#guard obs case_dot_string_declared_member_wins == "ok raw=5 n=1"

-- dot-string-intrinsic-on-structural-miss [strings]: string(x) = 99 \n Obj = { \n     public V = 1 \n     7 \n } \n  \n 3.string \n Obj.string \n string(3)
def case_dot_string_intrinsic_on_structural_miss : Expr :=
  .algorithmExpr (alg [] [] [privateProp "Obj" (alg [] [] [publicProp "V" (alg [] [] [] [.num 1])] [.num 7]), privateProp "string" (alg ["x"] [] [] [.num 99])] [(.dotCall (.num 3) "string" none), (.dotCall (.resolve "Obj") "string" none), (.call (.resolve "string") [.num 3])])
#guard obs case_dot_string_intrinsic_on_structural_miss == "ok raw=S['3', '7', 99] n=3"

-- grouped-structural-callee-is-the-member [access-boundaries]: Box = { \n     public G(x) = x * 10 \n } \n Apply(f, v) = f(v) \n  \n Box.G(2) \n (Box.G)(2) \n Apply(Box.G, 2)
def case_grouped_structural_callee_is_the_member : Expr :=
  .algorithmExpr (alg [] [] [privateProp "Box" (alg [] [] [publicProp "G" (alg ["x"] [] [] [(.binary .mul (.param "x") (.num 10))])] []), privateProp "Apply" (alg ["f", "v"] [] [] [(.call (.param "f") [.param "v"])])] [(.dotCall (.resolve "Box") "G" (some [.num 2])), (.call (.dotCall (.resolve "Box") "G" none) [.num 2]), (.call (.resolve "Apply") [(.dotCall (.resolve "Box") "G" none), .num 2])])
#guard obs case_grouped_structural_callee_is_the_member == "ok raw=S[20, 20, 20] n=3"

-- grouped-zero-arg-member-call-is-fresh [access-boundaries]: Box = { \n     public V = 7 \n } \n  \n Box.V \n Box.V() \n (Box.V)()
def case_grouped_zero_arg_member_call_is_fresh : Expr :=
  .algorithmExpr (alg [] [] [privateProp "Box" (alg [] [] [publicProp "V" (alg [] [] [] [.num 7])] [])] [(.dotCall (.resolve "Box") "V" none), (.dotCall (.resolve "Box") "V" (some [])), (.call (.dotCall (.resolve "Box") "V" none) [])])
#guard obs case_grouped_zero_arg_member_call_is_fresh == "ok raw=S[7, 7, 7] n=3"

-- computed-dot-callee-is-not-callable [errors]: Inc(x) = x + 1 \n (5.Inc)()
def case_computed_dot_callee_is_not_callable : Expr :=
  .algorithmExpr (alg [] [] [privateProp "Inc" (alg ["x"] [] [] [(.binary .add (.param "x") (.num 1))])] [(.call (.dotCall (.num 5) "Inc" none) [])])
#guard obs case_computed_dot_callee_is_not_callable == "err notAnAlgorithm"

-- closed-list-may-fallback-name-is-runtime [access-boundaries]: Get(obj) = obj.size \n Obj = { \n     public size = 11 \n } \n size(v) = 77 \n  \n Get(Obj) \n Get(3)
def case_closed_list_may_fallback_name_is_runtime : Expr :=
  .algorithmExpr (alg [] [] [privateProp "Obj" (alg [] [] [publicProp "size" (alg [] [] [] [.num 11])] []), privateProp "Get" (alg ["obj"] [] [] [(.dotCall (.param "obj") "size" none)]), privateProp "size" (alg ["v"] [] [] [.num 77])] [(.call (.resolve "Get") [.resolve "Obj"]), (.call (.resolve "Get") [.num 3])])
#guard obs case_closed_list_may_fallback_name_is_runtime == "ok raw=S[11, 77] n=2"

-- dot-algorithm-selects-the-declared-member [name-resolution]: Box = { \n   public Algorithm(k) = k + 1 \n   0 \n } \n Box.Algorithm(5)
def case_dot_algorithm_selects_the_declared_member : Expr :=
  .algorithmExpr (alg [] [] [privateProp "Box" (alg [] [] [publicProp "Algorithm" (alg ["k"] [] [] [(.binary .add (.param "k") (.num 1))])] [.num 0])] [(.dotCall (.resolve "Box") "Algorithm" (some [.num 5]))])
#guard obs case_dot_algorithm_selects_the_declared_member == "ok raw=6 n=1"

-- dot-algorithm-miss-takes-the-callee-of-a-call-reference [name-resolution]: Cap(meta r) = r \n Inc(k) = k + 1 \n R = Cap(Inc(0)) \n R.Algorithm(5)
def case_dot_algorithm_miss_takes_the_callee_of_a_call_reference : Expr :=
  .algorithmExpr (alg [] [] [privateProp "R" (alg [] [] [] [(.call (.resolve "Cap") [(.call (.resolve "Inc") [.num 0])])]), privateProp "Cap" (algWithParameters [{ name := "r", kind := .metaRef }] [] [] [.param "r"]), privateProp "Inc" (alg ["k"] [] [] [(.binary .add (.param "k") (.num 1))])] [(.dotCall (.resolve "R") "Algorithm" (some [.num 5]))])
#guard obs case_dot_algorithm_miss_takes_the_callee_of_a_call_reference == "ok raw=6 n=1"

-- dot-algorithm-miss-on-a-value-is-not-the-extension [name-resolution]: Algorithm(x) = 99 \n 5.Algorithm
def case_dot_algorithm_miss_on_a_value_is_not_the_extension : Expr :=
  .algorithmExpr (alg [] [] [privateProp "Algorithm" (alg ["x"] [] [] [.num 99])] [(.dotCall (.num 5) "Algorithm" none)])
#guard obs case_dot_algorithm_miss_on_a_value_is_not_the_extension == "err type"

-- dot-algorithm-callee-then-extension [name-resolution]: Cap(meta r) = r \n Inc(k) = k + 1 \n n(f) = f(41) \n R = Cap(Inc(0)) \n R.Algorithm.n
def case_dot_algorithm_callee_then_extension : Expr :=
  .algorithmExpr (alg [] [] [privateProp "R" (alg [] [] [] [(.call (.resolve "Cap") [(.call (.resolve "Inc") [.num 0])])]), privateProp "Cap" (algWithParameters [{ name := "r", kind := .metaRef }] [] [] [.param "r"]), privateProp "Inc" (alg ["k"] [] [] [(.binary .add (.param "k") (.num 1))]), privateProp "n" (alg ["f"] [] [] [(.call (.param "f") [.num 41])])] [(.dotCall (.dotCall (.resolve "R") "Algorithm" none) "n" none)])
#guard obs case_dot_algorithm_callee_then_extension == "ok raw=42 n=1"

-- dot-ordinary-name-miss-takes-the-extension [name-resolution]: Foo(x) = 99 \n 5.Foo
def case_dot_ordinary_name_miss_takes_the_extension : Expr :=
  .algorithmExpr (alg [] [] [privateProp "Foo" (alg ["x"] [] [] [.num 99])] [(.dotCall (.num 5) "Foo" none)])
#guard obs case_dot_ordinary_name_miss_takes_the_extension == "ok raw=99 n=1"

-- open-local-only-member-inside-owner [access-boundaries]: Outer(n) = { \n     open Inner \n     Inner = { \n         public X = n \n     } \n     X + 0 \n } \n Outer(5)
def case_open_local_only_member_inside_owner : Expr :=
  .algorithmExpr (alg [] [] [privateProp "Outer" (alg ["n"] [.resolve "Inner"] [privateProp "Inner" (alg [] [] [{ (publicLocalProp "X" (.localCapturedAncestorParams ["n"]) (.alias none [] [] (.param "n"))) with requiredOwnerDepths := some [("n", some 1)] }] [])] [(.binary .add (.resolve "X") (.num 0))])] [(.call (.resolve "Outer") [.num 5])])
#guard obs case_open_local_only_member_inside_owner == "ok raw=5 n=1"

-- open-local-only-member-read-by-inferring-sibling [access-boundaries]: Outer(p) = { \n     open Lib \n     Lib = { \n         public X = p \n     } \n     Y = X + 0 \n     Y \n } \n Outer(1)
def case_open_local_only_member_read_by_inferring_sibling : Expr :=
  .algorithmExpr (alg [] [] [privateProp "Outer" (alg ["p"] [.resolve "Lib"] [privateProp "Lib" (alg [] [] [{ (publicLocalProp "X" (.localCapturedAncestorParams ["p"]) (.alias none [] [] (.param "p"))) with requiredOwnerDepths := some [("p", some 1)] }] []), { (privateLocalProp "Y" (.localCapturedAncestorParams ["p"]) (alg [] [] [] [(.binary .add (.resolve "X") (.num 0))])) with requiredOwnerDepths := some [("p", some 0)] }] [.resolve "Y"])] [(.call (.resolve "Outer") [.num 1])])
#guard obs case_open_local_only_member_read_by_inferring_sibling == "ok raw=1 n=1"

-- open-block-headed-reference-keeps-requirement [access-boundaries]: F(y) = { \n   open L \n   L = { \n     public Sub = { \n       public Q = y \n       0 \n     } \n   }.Sub \n   A = Q + 0 \n   A \n } \n F(5), F(7)
def case_open_block_headed_reference_keeps_requirement : Expr :=
  .algorithmExpr (alg [] [] [privateProp "F" (alg ["y"] [.resolve "L"] [privateProp "L" (.alias none [] [] ((.dotCall (.algorithmExpr (alg [] [] [publicProp "Sub" (alg [] [] [{ (publicLocalProp "Q" (.localCapturedAncestorParams ["y"]) (.alias none [] [] (.param "y"))) with requiredOwnerDepths := some [("y", some 3)] }] [.num 0])] [])) "Sub" none))), { (privateLocalProp "A" (.localCapturedAncestorParams ["y"]) (alg [] [] [] [(.binary .add (.resolve "Q") (.num 0))])) with requiredOwnerDepths := some [("y", some 0)] }] [.resolve "A"])] [(.call (.resolve "F") [.num 5]), (.call (.resolve "F") [.num 7])])
#guard obs case_open_block_headed_reference_keeps_requirement == "ok raw=S[5, 7] n=2"

-- dot-exported-inline-block-head-member [access-boundaries]: F(y) = { \n   A = { \n     public Q = 1 \n     y + 0 \n   }.Q + 0 \n   A \n } \n F(5), F.A
def case_dot_exported_inline_block_head_member : Expr :=
  .algorithmExpr (alg [] [] [privateProp "F" (alg ["y"] [] [privateProp "A" (alg [] [] [] [(.binary .add (.dotCall (.algorithmExpr (alg [] [] [publicProp "Q" (alg [] [] [] [.num 1])] [(.binary .add (.param "y") (.num 0))])) "Q" none) (.num 0))])] [.resolve "A"])] [(.call (.resolve "F") [.num 5]), (.dotCall (.resolve "F") "A" none)])
#guard obs case_dot_exported_inline_block_head_member == "ok raw=S[1, 1] n=2"

-- dot-exported-value-only-reference [access-boundaries]: F(y) = { \n   Lib = { \n     public Q = 1 \n     y \n   } \n   L = Lib \n   A = L.Q + 0 \n   A \n } \n F(5), F.A
def case_dot_exported_value_only_reference : Expr :=
  .algorithmExpr (alg [] [] [privateProp "F" (alg ["y"] [] [{ (privateLocalProp "Lib" (.localCapturedAncestorParams ["y"]) (.alias none [] [publicProp "Q" (alg [] [] [] [.num 1])] (.param "y") none false)) with requiredOwnerDepths := some [("y", some 0)] }, { (privateLocalProp "L" (.localCapturedAncestorParams ["y"]) (.alias none [] [] (.resolve "Lib"))) with requiredOwnerDepths := some [("y", some 0)] }, privateProp "A" (alg [] [] [] [(.binary .add (.dotCall (.resolve "L") "Q" none) (.num 0))])] [.resolve "A"])] [(.call (.resolve "F") [.num 5]), (.dotCall (.resolve "F") "A" none)])
#guard obs case_dot_exported_value_only_reference == "ok raw=S[1, 1] n=2"

-- open-exported-runtime-reference [access-boundaries]: F(y) = { \n   open L, Other \n   L = y \n   Other = { public Q = 1 } \n   A = Q + 0 \n   A \n } \n F(5), F.A
def case_open_exported_runtime_reference : Expr :=
  .algorithmExpr (alg [] [] [privateProp "F" (alg ["y"] [.resolve "L", .resolve "Other"] [{ (privateLocalProp "L" (.localCapturedAncestorParams ["y"]) (.alias none [] [] (.param "y"))) with requiredOwnerDepths := some [("y", some 0)] }, privateProp "Other" (alg [] [] [publicProp "Q" (alg [] [] [] [.num 1])] []), privateProp "A" (alg [] [] [] [(.binary .add (.resolve "Q") (.num 0))])] [.resolve "A"])] [(.call (.resolve "F") [.num 5]), (.dotCall (.resolve "F") "A" none)])
#guard obs case_open_exported_runtime_reference == "ok raw=S[1, 1] n=2"

-- dot-path-fallback-edges-charge-their-callee [access-boundaries]: F(y) = { \n   T(v) = v + y \n   U(v) = v \n   Box = { public S = 5 } \n   A = Box.S.T.U + 0 \n   A \n } \n F(1), F(2)
def case_dot_path_fallback_edges_charge_their_callee : Expr :=
  .algorithmExpr (alg [] [] [privateProp "F" (alg ["y"] [] [privateProp "Box" (alg [] [] [publicProp "S" (alg [] [] [] [.num 5])] []), { (privateLocalProp "A" (.localCapturedAncestorParams ["y"]) (alg [] [] [] [(.binary .add (.dotCall (.dotCall (.dotCall (.resolve "Box") "S" none) "T" none) "U" none) (.num 0))])) with requiredOwnerDepths := some [("y", some 0)] }, { (privateLocalProp "T" (.localCapturedAncestorParams ["y"]) (alg ["v"] [] [] [(.binary .add (.param "v") (.param "y"))])) with requiredOwnerDepths := some [("y", some 0)] }, privateProp "U" (alg ["v"] [] [] [.param "v"])] [.resolve "A"])] [(.call (.resolve "F") [.num 1]), (.call (.resolve "F") [.num 2])])
#guard obs case_dot_path_fallback_edges_charge_their_callee == "ok raw=S[6, 7] n=2"

-- dot-path-fallback-edges-inline-block-head [access-boundaries]: F(y) = { \n   T(v) = v + y \n   U(v) = v \n   A = { public S = 5 }.S.T.U + 0 \n   A \n } \n F(1), F(2)
def case_dot_path_fallback_edges_inline_block_head : Expr :=
  .algorithmExpr (alg [] [] [privateProp "F" (alg ["y"] [] [{ (privateLocalProp "A" (.localCapturedAncestorParams ["y"]) (alg [] [] [] [(.binary .add (.dotCall (.dotCall (.dotCall (.algorithmExpr (alg [] [] [publicProp "S" (alg [] [] [] [.num 5])] [])) "S" none) "T" none) "U" none) (.num 0))])) with requiredOwnerDepths := some [("y", some 0)] }, { (privateLocalProp "T" (.localCapturedAncestorParams ["y"]) (alg ["v"] [] [] [(.binary .add (.param "v") (.param "y"))])) with requiredOwnerDepths := some [("y", some 0)] }, privateProp "U" (alg ["v"] [] [] [.param "v"])] [.resolve "A"])] [(.call (.resolve "F") [.num 1]), (.call (.resolve "F") [.num 2])])
#guard obs case_dot_path_fallback_edges_inline_block_head == "ok raw=S[6, 7] n=2"

-- deconstruction-source-inline-block-member [deconstruction]: F(y) = { \n   a, b = { public Q = (y, y + 1) }.Q \n   a, b \n } \n F(1), F(2)
def case_deconstruction_source_inline_block_member : Expr :=
  .algorithmExpr (alg [] [] [privateProp "F" (alg ["y"] [] [{ (privateLocalProp "$deconstruct$0" (.localCapturedAncestorParams ["y"]) (alg [] [] [] [(.dotCall (.algorithmExpr (alg [] [] [{ (publicLocalProp "Q" (.localCapturedAncestorParams ["y"]) (alg [] [] [] [(.capture [.param "y", (.binary .add (.param "y") (.num 1))])])) with requiredOwnerDepths := some [("y", some 2)] }] [])) "Q" none)])) with requiredOwnerDepths := some [("y", some 0)] }, { (privateLocalProp "a" (.localCapturedAncestorParams ["y"]) (alg [] [] [] [(.call (.algorithmExpr (algWithParameterPatterns [.unpacking [.capture { name := "a" }, .capture { name := "b" }]] [] [] [.param "a"])) [.resolve "$deconstruct$0"])])) with requiredOwnerDepths := some [("y", some 0)] }, { (privateLocalProp "b" (.localCapturedAncestorParams ["y"]) (alg [] [] [] [(.call (.algorithmExpr (algWithParameterPatterns [.unpacking [.capture { name := "a" }, .capture { name := "b" }]] [] [] [.param "b"])) [.resolve "$deconstruct$0"])])) with requiredOwnerDepths := some [("y", some 0)] }] [.resolve "a", .resolve "b"])] [(.call (.resolve "F") [.num 1]), (.call (.resolve "F") [.num 2])])
#guard obs case_deconstruction_source_inline_block_member == "ok raw=S[S[1, 2], S[2, 3]] n=2"

-- open-two-spellings-one-provider [name-resolution]: Lib = { \n     public Sub = { \n         public X = 1 \n     } \n     public R = { \n         open Sub, Lib.Sub \n         X \n     } \n } \n Lib.R
def case_open_two_spellings_one_provider : Expr :=
  .algorithmExpr (alg [] [] [privateProp "Lib" (alg [] [] [publicProp "Sub" (alg [] [] [publicProp "X" (alg [] [] [] [.num 1])] []), publicProp "R" (.alias none [.resolve "Sub", (.dotCall (.resolve "Lib") "Sub" none)] [] (.resolve "X") none false)] [])] [(.dotCall (.resolve "Lib") "R" none)])
#guard obs case_open_two_spellings_one_provider == "ok raw=1 n=1"

-- ambiguous-open-unused-overlap-is-valid [name-resolution]: open A, B \n A = { \n     public X = 1 \n     public P = 10 \n } \n B = { \n     public X = 2 \n     public Q = 20 \n } \n P + Q
def case_ambiguous_open_unused_overlap_is_valid : Expr :=
  .algorithmExpr (alg [] [.resolve "A", .resolve "B"] [privateProp "A" (alg [] [] [publicProp "X" (alg [] [] [] [.num 1]), publicProp "P" (alg [] [] [] [.num 10])] []), privateProp "B" (alg [] [] [publicProp "X" (alg [] [] [] [.num 2]), publicProp "Q" (alg [] [] [] [.num 20])] [])] [(.binary .add (.resolve "P") (.resolve "Q"))])
#guard obs case_ambiguous_open_unused_overlap_is_valid == "ok raw=30 n=1"

-- dot-chain-structural-member-beats-extension [access-boundaries]: Lib = { \n     public Sub = { \n         public Q = 1 \n     } \n } \n  \n Q(x) = 99 \n  \n Lib.Sub.Q
def case_dot_chain_structural_member_beats_extension : Expr :=
  .algorithmExpr (alg [] [] [privateProp "Lib" (alg [] [] [publicProp "Sub" (alg [] [] [publicProp "Q" (alg [] [] [] [.num 1])] [])] []), privateProp "Q" (alg ["x"] [] [] [.num 99])] [(.dotCall (.dotCall (.resolve "Lib") "Sub" none) "Q" none)])
#guard obs case_dot_chain_structural_member_beats_extension == "ok raw=1 n=1"

-- dot-chain-extension-fallback-composes [access-boundaries]: A = x + 7 \n B = x * 5 \n  \n 3.A.B \n B(A(3)) \n B(3.A)
def case_dot_chain_extension_fallback_composes : Expr :=
  .algorithmExpr (alg [] [] [privateProp "A" (alg ["x"] [] [] [(.binary .add (.param "x") (.num 7))]), privateProp "B" (alg ["x"] [] [] [(.binary .mul (.param "x") (.num 5))])] [(.dotCall (.dotCall (.num 3) "A" none) "B" none), (.call (.resolve "B") [(.call (.resolve "A") [.num 3])]), (.call (.resolve "B") [(.dotCall (.num 3) "A" none)])])
#guard obs case_dot_chain_extension_fallback_composes == "ok raw=S[50, 50, 50] n=3"

-- dot-chain-nested-structural-members [access-boundaries]: A = { \n     public B = { \n         public C = { \n             public D = 7 \n         } \n     } \n } \n D(x) = 93 \n  \n A.B.C.D
def case_dot_chain_nested_structural_members : Expr :=
  .algorithmExpr (alg [] [] [privateProp "A" (alg [] [] [publicProp "B" (alg [] [] [publicProp "C" (alg [] [] [publicProp "D" (alg [] [] [] [.num 7])] [])] [])] []), privateProp "D" (alg ["x"] [] [] [.num 93])] [(.dotCall (.dotCall (.dotCall (.resolve "A") "B" none) "C" none) "D" none)])
#guard obs case_dot_chain_nested_structural_members == "ok raw=7 n=1"

-- capture-suppresses-higher-order-identity [access-boundaries]: Apply = f(9) \n Increment(x) = x + 1 \n Probe(u) = Apply((Increment, Increment)) \n Probe(0)
def case_capture_suppresses_higher_order_identity : Expr :=
  .algorithmExpr (alg [] [] [privateProp "Apply" (alg ["f"] [] [] [(.call (.param "f") [.num 9])]), privateProp "Increment" (alg ["x"] [] [] [(.binary .add (.param "x") (.num 1))]), privateProp "Probe" (alg ["u"] [] [] [(.call (.resolve "Apply") [(.capture [.resolve "Increment", .resolve "Increment"])])])] [(.call (.resolve "Probe") [.num 0])])
#guard obs case_capture_suppresses_higher_order_identity == "err notAnAlgorithm"

-- capture-suppresses-structural-members [access-boundaries]: V(x) = 99 \n Obj = { \n     public V = 7 \n     0 \n } \n  \n Obj.V \n (Obj).V \n (Obj*).V
def case_capture_suppresses_structural_members : Expr :=
  .algorithmExpr (alg [] [] [privateProp "Obj" (alg [] [] [publicProp "V" (alg [] [] [] [.num 7])] [.num 0]), privateProp "V" (alg ["x"] [] [] [.num 99])] [(.dotCall (.resolve "Obj") "V" none), (.dotCall (.resolve "Obj") "V" none), (.dotCall (.capture [(.sequenceSpread (.resolve "Obj"))]) "V" none)])
#guard obs case_capture_suppresses_structural_members == "ok raw=S[7, 7, 99] n=3"

-- output-dotted-access-ordinary [access-boundaries]: A = { \n     Output = 9 \n } \n  \n A.Output
def case_output_dotted_access_ordinary : Expr :=
  .algorithmExpr (alg [] [] [privateProp "A" (alg [] [] [privateProp "Output" (alg [] [] [] [.num 9])] [])] [(.dotCall (.resolve "A") "Output" none)])
#guard obs case_output_dotted_access_ordinary == "ok raw=9 n=1"

-- dot-call-structural-member-is-not-a-lexical-rewrite [access-boundaries]: B(a, c) = a * 100 + c \n Obj = { \n     public B(c) = c + 1 \n } \n  \n Obj.B(5) \n 3.B(5)
def case_dot_call_structural_member_is_not_a_lexical_rewrite : Expr :=
  .algorithmExpr (alg [] [] [privateProp "Obj" (alg [] [] [publicProp "B" (alg ["c"] [] [] [(.binary .add (.param "c") (.num 1))])] []), privateProp "B" (alg ["a", "c"] [] [] [(.binary .add (.binary .mul (.param "a") (.num 100)) (.param "c"))])] [(.dotCall (.resolve "Obj") "B" (some [.num 5])), (.dotCall (.num 3) "B" (some [.num 5]))])
#guard obs case_dot_call_structural_member_is_not_a_lexical_rewrite == "ok raw=S[6, 305] n=2"

-- visibility-private-member-is-structural-not-exported [access-boundaries]: Lib = { \n     public Area = 4 \n     Helper = Area / 2 \n } \n  \n Lib.Area \n Lib.Helper
def case_visibility_private_member_is_structural_not_exported : Expr :=
  .algorithmExpr (alg [] [] [privateProp "Lib" (alg [] [] [publicProp "Area" (alg [] [] [] [.num 4]), privateProp "Helper" (alg [] [] [] [(.binary .div (.resolve "Area") (.num 2))])] [])] [(.dotCall (.resolve "Lib") "Area" none), (.dotCall (.resolve "Lib") "Helper" none)])
#guard obs case_visibility_private_member_is_structural_not_exported == "ok raw=S[4, 2] n=2"

-- property-call-boundary [access-boundaries]: P = 1, 2, 3 \n P()
def case_property_call_boundary : Expr :=
  .algorithmExpr (alg [] [] [privateProp "P" (alg [] [] [] [.num 1, .num 2, .num 3])] [(.call (.resolve "P") [])])
#guard obs case_property_call_boundary == "ok raw=S[1, 2, 3] n=1"

-- builtin-result-reentry [access-boundaries]: x = take((1, 2, 3), 2) \n x
def case_builtin_result_reentry : Expr :=
  .algorithmExpr (alg [] [] [privateProp "x" (alg [] [] [] [(.call (.resolve "take") [(.capture [.num 1, .num 2, .num 3]), .num 2])])] [.resolve "x"])
#guard obs case_builtin_result_reentry == "ok raw=L[1, 2] n=1"

-- zero-arg-access-of-parametrized [access-boundaries]: Add(a, b) = a + b \n  \n Add \n (1, 2)
def case_zero_arg_access_of_parametrized : Expr :=
  .algorithmExpr (alg [] [] [privateProp "Add" (alg ["a", "b"] [] [] [(.binary .add (.param "a") (.param "b"))])] [.resolve "Add", (.capture [.num 1, .num 2])])
#guard obs case_zero_arg_access_of_parametrized == "err arity"

-- unused-open-reference-keeps-member-exported [access-boundaries]: F(y) = { \n     A = { \n         open L \n         1 \n     } \n     Lib = { \n         public Sub = { \n             public Q = 1 \n             y \n         } \n         0 \n     } \n     L = Lib.Sub \n     A \n } \n F.A
def case_unused_open_reference_keeps_member_exported : Expr :=
  .algorithmExpr (alg [] [] [privateProp "F" (alg ["y"] [] [privateProp "A" (alg [] [.resolve "L"] [] [.num 1]), privateProp "Lib" (alg [] [] [{ (publicLocalProp "Sub" (.localCapturedAncestorParams ["y"]) (.alias none [] [publicProp "Q" (alg [] [] [] [.num 1])] (.param "y") none false)) with requiredOwnerDepths := some [("y", some 1)] }] [.num 0]), { (privateLocalProp "L" (.localCapturedAncestorParams ["y"]) (.alias none [] [] ((.dotCall (.resolve "Lib") "Sub" none)))) with requiredOwnerDepths := some [("y", some 0)] }] [.resolve "A"])] [(.dotCall (.resolve "F") "A" none)])
#guard obs case_unused_open_reference_keeps_member_exported == "ok raw=1 n=1"

-- take-prefix [collection-builtins]: take((1, 2, 3, 4, 5), 3)
def case_take_prefix : Expr :=
  .algorithmExpr (alg [] [] [] [(.call (.resolve "take") [(.capture [.num 1, .num 2, .num 3, .num 4, .num 5]), .num 3])])
#guard obs case_take_prefix == "ok raw=L[1, 2, 3] n=1"

-- take-single-survivor [collection-builtins]: take(((1, 2), (3, 4)), 1)
def case_take_single_survivor : Expr :=
  .algorithmExpr (alg [] [] [] [(.call (.resolve "take") [(.capture [(.capture [.num 1, .num 2]), (.capture [.num 3, .num 4])]), .num 1])])
#guard obs case_take_single_survivor == "ok raw=L[S[1, 2]] n=1"

-- take-zero-empty [collection-builtins]: take((1, 2, 3), 0)
def case_take_zero_empty : Expr :=
  .algorithmExpr (alg [] [] [] [(.call (.resolve "take") [(.capture [.num 1, .num 2, .num 3]), .num 0])])
#guard obs case_take_zero_empty == "ok raw=L[] n=1"

-- skip-prefix [collection-builtins]: skip((1, 2, 3, 4, 5), 3)
def case_skip_prefix : Expr :=
  .algorithmExpr (alg [] [] [] [(.call (.resolve "skip") [(.capture [.num 1, .num 2, .num 3, .num 4, .num 5]), .num 3])])
#guard obs case_skip_prefix == "ok raw=L[4, 5] n=1"

-- filter-keeps-matching [collection-builtins]: IsEven = x mod 2 == 0 \n filter((1, 2, 3, 4, 5, 6), IsEven)
def case_filter_keeps_matching : Expr :=
  .algorithmExpr (alg [] [] [privateProp "IsEven" (alg ["x"] [] [] [(.comparison (.binary .mod (.param "x") (.num 2)) [{ op := .eq, operand := (.num 0) }])])] [(.call (.resolve "filter") [(.capture [.num 1, .num 2, .num 3, .num 4, .num 5, .num 6]), .resolve "IsEven"])])
#guard obs case_filter_keeps_matching == "ok raw=L[2, 4, 6] n=1"

-- filter-single-survivor [collection-builtins]: Big(a) = a > 2 \n filter((1, 2, 3), Big)
def case_filter_single_survivor : Expr :=
  .algorithmExpr (alg [] [] [privateProp "Big" (alg ["a"] [] [] [(.comparison (.param "a") [{ op := .gt, operand := (.num 2) }])])] [(.call (.resolve "filter") [(.capture [.num 1, .num 2, .num 3]), .resolve "Big"])])
#guard obs case_filter_single_survivor == "ok raw=L[3] n=1"

-- filter-none-empty [collection-builtins]: No(a) = false \n filter((1, 2, 3), No)
def case_filter_none_empty : Expr :=
  .algorithmExpr (alg [] [] [privateProp "No" (alg ["a"] [] [] [.boolLiteral false])] [(.call (.resolve "filter") [(.capture [.num 1, .num 2, .num 3]), .resolve "No"])])
#guard obs case_filter_none_empty == "ok raw=L[] n=1"

-- map-transforms-items [collection-builtins]: Double = x * 2 \n map((1, 2, 3), Double)
def case_map_transforms_items : Expr :=
  .algorithmExpr (alg [] [] [privateProp "Double" (alg ["x"] [] [] [(.binary .mul (.param "x") (.num 2))])] [(.call (.resolve "map") [(.capture [.num 1, .num 2, .num 3]), .resolve "Double"])])
#guard obs case_map_transforms_items == "ok raw=L[2, 4, 6] n=1"

-- map-single-item [collection-builtins]: M(a) = a \n map((7), M)
def case_map_single_item : Expr :=
  .algorithmExpr (alg [] [] [privateProp "M" (alg ["a"] [] [] [.param "a"])] [(.call (.resolve "map") [.num 7, .resolve "M"])])
#guard obs case_map_single_item == "ok raw=L[7] n=1"

-- map-pair-callback [collection-builtins]: Swap((a, b)) = (b, a) \n map(((1, 2), (3, 4)), Swap)
def case_map_pair_callback : Expr :=
  .algorithmExpr (alg [] [] [privateProp "Swap" (algWithParameterPatterns [.sequenceValue [.capture { name := "a" }, .capture { name := "b" }]] [] [] [(.capture [.param "b", .param "a"])])] [(.call (.resolve "map") [(.capture [(.capture [.num 1, .num 2]), (.capture [.num 3, .num 4])]), .resolve "Swap"])])
#guard obs case_map_pair_callback == "ok raw=L[S[2, 1], S[4, 3]] n=1"

-- clause-family-multirow-callback-is-one-value [collection-builtins]: F(0) = 1, 2 \n F(n) = n, n \n map([0, 3], F)
def case_clause_family_multirow_callback_is_one_value : Expr :=
  .algorithmExpr (alg [] [] [privateProp "F" (.conditional none [] [⟨.litInt 0, (alg [] [] [] [.num 1, .num 2])⟩, ⟨.bind "n", (alg [] [] [] [.param "n", .param "n"])⟩])] [(.call (.resolve "map") [(.listLiteral [.num 0, .num 3]), .resolve "F"])])
#guard obs case_clause_family_multirow_callback_is_one_value == "ok raw=L[S[1, 2], S[3, 3]] n=1"

-- clause-family-multirow-reduce-step-is-one-value [collection-builtins]: R(e, 0) = e, 0 \n R(e, acc) = e, acc \n reduce([1], R, 0)
def case_clause_family_multirow_reduce_step_is_one_value : Expr :=
  .algorithmExpr (alg [] [] [privateProp "R" (.conditional none [] [⟨.sequenceValue [.bind "e", .litInt 0], (alg [] [] [] [.param "e", .num 0])⟩, ⟨.sequenceValue [.bind "e", .bind "acc"], (alg [] [] [] [.param "e", .param "acc"])⟩])] [(.call (.resolve "reduce") [(.listLiteral [.num 1]), .resolve "R", .num 0])])
#guard obs case_clause_family_multirow_reduce_step_is_one_value == "ok raw=S[1, 0] n=1"

-- clause-family-callback-single-value-accepted [collection-builtins]: F(0) = 1, 2 \n P(0) = (1, 2) \n P(n) = (n, n) \n L(0) = [] \n L(n) = [n] \n map([0, 3], P), map([0, 3], L), F(0) == P(0)
def case_clause_family_callback_single_value_accepted : Expr :=
  .algorithmExpr (alg [] [] [privateProp "F" (.conditional none [] [⟨.litInt 0, (alg [] [] [] [.num 1, .num 2])⟩]), privateProp "P" (.conditional none [] [⟨.litInt 0, (alg [] [] [] [(.capture [.num 1, .num 2])])⟩, ⟨.bind "n", (alg [] [] [] [(.capture [.param "n", .param "n"])])⟩]), privateProp "L" (.conditional none [] [⟨.litInt 0, (alg [] [] [] [(.listLiteral [])])⟩, ⟨.bind "n", (alg [] [] [] [(.listLiteral [.param "n"])])⟩])] [(.call (.resolve "map") [(.listLiteral [.num 0, .num 3]), .resolve "P"]), (.call (.resolve "map") [(.listLiteral [.num 0, .num 3]), .resolve "L"]), (.comparison (.call (.resolve "F") [.num 0]) [{ op := .eq, operand := (.call (.resolve "P") [.num 0]) }])])
#guard obs case_clause_family_callback_single_value_accepted == "ok raw=S[L[S[1, 2], S[3, 3]], L[L[], L[3]], true] n=3"

-- callback-result-is-the-ordinary-call-result [collection-builtins]: D(x) = x, x \n G(x) = D(x) \n H(x) = (x, x) \n map([1], D), map([1], G), map([1], H), map([1, 2], D) == [D(1), D(2)]
def case_callback_result_is_the_ordinary_call_result : Expr :=
  .algorithmExpr (alg [] [] [privateProp "D" (alg ["x"] [] [] [.param "x", .param "x"]), privateProp "G" (alg ["x"] [] [] [(.call (.resolve "D") [.param "x"])]), privateProp "H" (alg ["x"] [] [] [(.capture [.param "x", .param "x"])])] [(.call (.resolve "map") [(.listLiteral [.num 1]), .resolve "D"]), (.call (.resolve "map") [(.listLiteral [.num 1]), .resolve "G"]), (.call (.resolve "map") [(.listLiteral [.num 1]), .resolve "H"]), (.comparison (.call (.resolve "map") [(.listLiteral [.num 1, .num 2]), .resolve "D"]) [{ op := .eq, operand := (.listLiteral [(.call (.resolve "D") [.num 1]), (.call (.resolve "D") [.num 2])]) }])])
#guard obs case_callback_result_is_the_ordinary_call_result == "ok raw=S[L[S[1, 1]], L[S[1, 1]], L[S[1, 1]], true] n=4"

-- lazy-list-selection-reads-only-the-selected-position [lists]: [10, 1 / 0][0]
def case_lazy_list_selection_reads_only_the_selected_position : Expr :=
  .algorithmExpr (alg [] [] [] [(.index (.listLiteral [.num 10, (.binary .div (.num 1) (.num 0))]) [.num 0])])
#guard obs case_lazy_list_selection_reads_only_the_selected_position == "ok raw=10 n=1"

-- lazy-map-runs-its-mapper-only-for-the-positions-read [collection-builtins]: [1, 2].map{if(n == 1, 10, 1 / 0)}.first
def case_lazy_map_runs_its_mapper_only_for_the_positions_read : Expr :=
  .algorithmExpr (alg [] [] [] [(.dotCall (.dotCall (.listLiteral [.num 1, .num 2]) "map" (some [(.algorithmExpr (alg ["n"] [] [] [(.call (.resolve "if") [(.comparison (.param "n") [{ op := .eq, operand := (.num 1) }]), .num 10, (.binary .div (.num 1) (.num 0))])]))])) "first" none)])
#guard obs case_lazy_map_runs_its_mapper_only_for_the_positions_read == "ok raw=10 n=1"

-- lazy-filter-discovers-only-the-matches-it-needs [collection-builtins]: [1, 0].filter{1 / n > 0}.take(1)
def case_lazy_filter_discovers_only_the_matches_it_needs : Expr :=
  .algorithmExpr (alg [] [] [] [(.dotCall (.dotCall (.listLiteral [.num 1, .num 0]) "filter" (some [(.algorithmExpr (alg ["n"] [] [] [(.comparison (.binary .div (.num 1) (.param "n")) [{ op := .gt, operand := (.num 0) }])]))])) "take" (some [.num 1]))])
#guard obs case_lazy_filter_discovers_only_the_matches_it_needs == "ok raw=L[1] n=1"

-- lazy-list-positions-are-shared-and-follow-demand-order [lists]: L = [tick(), tick(), tick()] \n L[2, 0, 2], L[0], tick()
def case_lazy_list_positions_are_shared_and_follow_demand_order : Expr :=
  .algorithmExpr (alg [] [] [privateProp "L" (alg [] [] [] [(.listLiteral [(.call (.resolve "tick") []), (.call (.resolve "tick") []), (.call (.resolve "tick") [])])])] [(.index (.resolve "L") [.num 2, .num 0, .num 2]), (.index (.resolve "L") [.num 0]), (.call (.resolve "tick") [])])
#guard obs case_lazy_list_positions_are_shared_and_follow_demand_order == "ok raw=S[S[1, 2, 1], 2, 3] n=3"

-- lazy-list-run-output-is-read-after-it-is-assembled [lists]: L = [tick()] \n L, tick()
def case_lazy_list_run_output_is_read_after_it_is_assembled : Expr :=
  .algorithmExpr (alg [] [] [privateProp "L" (alg [] [] [] [(.listLiteral [(.call (.resolve "tick") [])])])] [.resolve "L", (.call (.resolve "tick") [])])
#guard obs case_lazy_list_run_output_is_read_after_it_is_assembled == "ok raw=S[L[2], 1] n=2"

-- lazy-take-validates-its-count-before-any-position [collection-builtins]: [1 / 0, 2].take(0)
def case_lazy_take_validates_its_count_before_any_position : Expr :=
  .algorithmExpr (alg [] [] [] [(.dotCall (.listLiteral [(.binary .div (.num 1) (.num 0)), .num 2]) "take" (some [.num 0]))])
#guard obs case_lazy_take_validates_its_count_before_any_position == "ok raw=L[] n=1"

-- lazy-list-pattern-checks-cardinality-before-its-fields [deconstruction]: P([a, b]) = b \n P([1 / 0, 2])
def case_lazy_list_pattern_checks_cardinality_before_its_fields : Expr :=
  .algorithmExpr (alg [] [] [privateProp "P" (algWithParameterPatterns [.listValue [.capture { name := "a" }, .capture { name := "b" }]] [] [] [.param "b"])] [(.call (.resolve "P") [(.listLiteral [(.binary .div (.num 1) (.num 0)), .num 2])])])
#guard obs case_lazy_list_pattern_checks_cardinality_before_its_fields == "ok raw=2 n=1"

-- lazy-list-equality-reads-both-operands-whole [equality-and-indexing]: [1, 2 + 1] == [1, 3]
def case_lazy_list_equality_reads_both_operands_whole : Expr :=
  .algorithmExpr (alg [] [] [] [(.comparison (.listLiteral [.num 1, (.binary .add (.num 2) (.num 1))]) [{ op := .eq, operand := (.listLiteral [.num 1, .num 3]) }])])
#guard obs case_lazy_list_equality_reads_both_operands_whole == "ok raw=true n=1"

-- lazy-list-holding-itself-is-a-demand-cycle-when-read-whole [errors]: L = [L] \n L
def case_lazy_list_holding_itself_is_a_demand_cycle_when_read_whole : Expr :=
  .algorithmExpr (alg [] [] [privateProp "L" (alg [] [] [] [(.listLiteral [.resolve "L"])])] [.resolve "L"])
#guard obs case_lazy_list_holding_itself_is_a_demand_cycle_when_read_whole == "err demandCycle"

-- reduce-accumulators-are-evaluated-on-demand [collection-builtins]: Pick(item, acc) = item \n reduce([1, 2], Pick, 1 / 0)
def case_reduce_accumulators_are_evaluated_on_demand : Expr :=
  .algorithmExpr (alg [] [] [privateProp "Pick" (alg ["item", "acc"] [] [] [.param "item"])] [(.call (.resolve "reduce") [(.listLiteral [.num 1, .num 2]), .resolve "Pick", (.binary .div (.num 1) (.num 0))])])
#guard obs case_reduce_accumulators_are_evaluated_on_demand == "ok raw=2 n=1"

-- reduce-demands-only-the-steps-it-needs [collection-builtins]: R(item, acc) = if(item == 1, 1 / 0, item) \n reduce([1, 2], R, 0)
def case_reduce_demands_only_the_steps_it_needs : Expr :=
  .algorithmExpr (alg [] [] [privateProp "R" (alg ["item", "acc"] [] [] [(.call (.resolve "if") [(.comparison (.param "item") [{ op := .eq, operand := (.num 1) }]), (.binary .div (.num 1) (.num 0)), .param "item"])])] [(.call (.resolve "reduce") [(.listLiteral [.num 1, .num 2]), .resolve "R", .num 0])])
#guard obs case_reduce_demands_only_the_steps_it_needs == "ok raw=2 n=1"

-- reduce-effects-follow-accumulator-demand [collection-builtins]: R(item, acc) = tick() * item + acc \n reduce([1, 2], R, 0)
def case_reduce_effects_follow_accumulator_demand : Expr :=
  .algorithmExpr (alg [] [] [privateProp "R" (alg ["item", "acc"] [] [] [(.binary .add (.binary .mul (.call (.resolve "tick") []) (.param "item")) (.param "acc"))])] [(.call (.resolve "reduce") [(.listLiteral [.num 1, .num 2]), .resolve "R", .num 0])])
#guard obs case_reduce_effects_follow_accumulator_demand == "ok raw=4 n=1"

-- reduce-empty-collection-demands-initial-once [collection-builtins]: Pick(item, acc) = item \n reduce([], Pick, tick()), tick()
def case_reduce_empty_collection_demands_initial_once : Expr :=
  .algorithmExpr (alg [] [] [privateProp "Pick" (alg ["item", "acc"] [] [] [.param "item"])] [(.call (.resolve "reduce") [(.listLiteral []), .resolve "Pick", (.call (.resolve "tick") [])]), (.call (.resolve "tick") [])])
#guard obs case_reduce_empty_collection_demands_initial_once == "ok raw=S[1, 2] n=2"

-- map-reads-each-source-position-before-its-transform [collection-builtins]: L = [1 / 0, 2] \n F(x) = 0 \n map(L, F)
def case_map_reads_each_source_position_before_its_transform : Expr :=
  .algorithmExpr (alg [] [] [privateProp "L" (alg [] [] [] [(.listLiteral [(.binary .div (.num 1) (.num 0)), .num 2])]), privateProp "F" (alg ["x"] [] [] [.num 0])] [(.call (.resolve "map") [.resolve "L", .resolve "F"])])
#guard obs case_map_reads_each_source_position_before_its_transform == "err div0"

-- expanded-map-calls-may-skip-indexed-arguments [collection-builtins]: L = [1 / 0, 2] \n F(x) = 0 \n [F(L[0]), F(L[1])]
def case_expanded_map_calls_may_skip_indexed_arguments : Expr :=
  .algorithmExpr (alg [] [] [privateProp "L" (alg [] [] [] [(.listLiteral [(.binary .div (.num 1) (.num 0)), .num 2])]), privateProp "F" (alg ["x"] [] [] [.num 0])] [(.listLiteral [(.call (.resolve "F") [(.index (.resolve "L") [.num 0])]), (.call (.resolve "F") [(.index (.resolve "L") [.num 1])])])])
#guard obs case_expanded_map_calls_may_skip_indexed_arguments == "ok raw=L[0, 0] n=1"

#guard cacheEntries case_expanded_map_calls_may_skip_indexed_arguments "L" == some 0
#guard cacheTotal case_expanded_map_calls_may_skip_indexed_arguments == some 0
-- map-identity-preserves-empty-elements [collection-builtins]: Id(x) = x \n map([(), 1, [], 2], Id)
def case_map_identity_preserves_empty_elements : Expr :=
  .algorithmExpr (alg [] [] [privateProp "Id" (alg ["x"] [] [] [.param "x"])] [(.call (.resolve "map") [(.listLiteral [.emptySequence, .num 1, (.listLiteral []), .num 2]), .resolve "Id"])])
#guard obs case_map_identity_preserves_empty_elements == "ok raw=L[S[], 1, L[], 2] n=1"

-- reduce-accumulator-may-be-empty [collection-builtins]: R(x, acc) = acc \n reduce([1], R, ())
def case_reduce_accumulator_may_be_empty : Expr :=
  .algorithmExpr (alg [] [] [privateProp "R" (alg ["x", "acc"] [] [] [.param "acc"])] [(.call (.resolve "reduce") [(.listLiteral [.num 1]), .resolve "R", .emptySequence])])
#guard obs case_reduce_accumulator_may_be_empty == "ok raw=S[] n=1"

-- callback-variadic-collects [collection-builtins]: Collect(*items) = items \n  \n [7].map(Collect) \n [(1, 2)].map(Collect) \n [[1, 2]].map(Collect)
def case_callback_variadic_collects : Expr :=
  .algorithmExpr (alg [] [] [privateProp "Collect" (algWithParameters [{ name := "items", kind := .collecting }] [] [] [.param "items"])] [(.dotCall (.listLiteral [.num 7]) "map" (some [.resolve "Collect"])), (.dotCall (.listLiteral [(.capture [.num 1, .num 2])]) "map" (some [.resolve "Collect"])), (.dotCall (.listLiteral [(.listLiteral [.num 1, .num 2])]) "map" (some [.resolve "Collect"]))])
#guard obs case_callback_variadic_collects == "ok raw=S[L[L[7]], L[L[S[1, 2]]], L[L[L[1, 2]]]] n=3"

-- callback-mixed-variadic-rows [collection-builtins]: F((first, *middle, last)) = middle \n Rows = [(1, 2, 3, 4)] \n  \n Rows.map(F)
def case_callback_mixed_variadic_rows : Expr :=
  .algorithmExpr (alg [] [] [privateProp "Rows" (alg [] [] [] [(.listLiteral [(.capture [.num 1, .num 2, .num 3, .num 4])])]), privateProp "F" (algWithParameterPatterns [.sequenceValue [.capture { name := "first" }, .capture { name := "middle", kind := .collecting }, .capture { name := "last" }]] [] [] [.param "middle"])] [(.dotCall (.resolve "Rows") "map" (some [.resolve "F"]))])
#guard obs case_callback_mixed_variadic_rows == "ok raw=L[L[2, 3]] n=1"

-- callback-nested-pattern-binds-like-call [collection-builtins]: Head((x, *rest)) = [x, rest] \n  \n Head((7, 8)) \n [(7, 8)].map(Head) \n map([(7, 8), (9, 10, 11)], Head)
def case_callback_nested_pattern_binds_like_call : Expr :=
  .algorithmExpr (alg [] [] [privateProp "Head" (algWithParameterPatterns [.sequenceValue [.capture { name := "x" }, .capture { name := "rest", kind := .collecting }]] [] [] [(.listLiteral [.param "x", .param "rest"])])] [(.call (.resolve "Head") [(.capture [.num 7, .num 8])]), (.dotCall (.listLiteral [(.capture [.num 7, .num 8])]) "map" (some [.resolve "Head"])), (.call (.resolve "map") [(.listLiteral [(.capture [.num 7, .num 8]), (.capture [.num 9, .num 10, .num 11])]), .resolve "Head"])])
#guard obs case_callback_nested_pattern_binds_like_call == "ok raw=S[L[7, L[8]], L[L[7, L[8]]], L[L[7, L[8]], L[9, L[10, 11]]]] n=3"

-- forwarded-callable-keeps-its-algorithm-channel [collection-builtins]: Cnt(*xs) = xs.count \n SumWhile(*s) = s.sum + 1, s.sum + 1 < 3 \n Apply(f, xs) = xs.map(f) \n Loop(g) = while(g(0)) \n Outer(xs) = { \n   Inner(g) = xs.map(g) \n   Inner(Cnt) \n } \n  \n Apply(Cnt, [1, 2]) \n Loop(SumWhile) \n Outer([1, 2])
def case_forwarded_callable_keeps_its_algorithm_channel : Expr :=
  .algorithmExpr (alg [] [] [privateProp "Cnt" (algWithParameters [{ name := "xs", kind := .collecting }] [] [] [(.dotCall (.param "xs") "count" none)]), privateProp "SumWhile" (algWithParameters [{ name := "s", kind := .collecting }] [] [] [(.binary .add (.dotCall (.param "s") "sum" none) (.num 1)), (.comparison (.binary .add (.dotCall (.param "s") "sum" none) (.num 1)) [{ op := .lt, operand := (.num 3) }])]), privateProp "Apply" (alg ["f", "xs"] [] [] [(.dotCall (.param "xs") "map" (some [.param "f"]))]), privateProp "Loop" (alg ["g"] [] [] [(.call (.resolve "while") [(.call (.param "g") [.num 0])])]), privateProp "Outer" (alg ["xs"] [] [{ (privateLocalProp "Inner" (.localCapturedAncestorParams ["xs"]) (alg ["g"] [] [] [(.dotCall (.param "xs") "map" (some [.param "g"]))])) with requiredOwnerDepths := some [("xs", some 0)] }] [(.call (.resolve "Inner") [.resolve "Cnt"])])] [(.call (.resolve "Apply") [.resolve "Cnt", (.listLiteral [.num 1, .num 2])]), (.call (.resolve "Loop") [.resolve "SumWhile"]), (.call (.resolve "Outer") [(.listLiteral [.num 1, .num 2])])])
#guard obs case_forwarded_callable_keeps_its_algorithm_channel == "ok raw=S[L[1, 1], 2, L[1, 1]] n=3"

-- builtin-call-assembly-respects-argument-roles [collection-builtins]: L = L + 1 \n Add(a, b) = a + b \n  \n map([], L) \n filter([], L) \n reduce([], L, 7) \n reduce([1, 2], Add, 10)
def case_builtin_call_assembly_respects_argument_roles : Expr :=
  .algorithmExpr (alg [] [] [privateProp "L" (alg [] [] [] [(.binary .add (.resolve "L") (.num 1))]), privateProp "Add" (alg ["a", "b"] [] [] [(.binary .add (.param "a") (.param "b"))])] [(.call (.resolve "map") [(.listLiteral []), .resolve "L"]), (.call (.resolve "filter") [(.listLiteral []), .resolve "L"]), (.call (.resolve "reduce") [(.listLiteral []), .resolve "L", .num 7]), (.call (.resolve "reduce") [(.listLiteral [.num 1, .num 2]), .resolve "Add", .num 10])])
#guard obs case_builtin_call_assembly_respects_argument_roles == "ok raw=S[L[], L[], 7, 13] n=4"

-- distinct-preserves-first [collection-builtins]: distinct((3, 1, 3, 2, 1, 2))
def case_distinct_preserves_first : Expr :=
  .algorithmExpr (alg [] [] [] [(.call (.resolve "distinct") [(.capture [.num 3, .num 1, .num 3, .num 2, .num 1, .num 2])])])
#guard obs case_distinct_preserves_first == "ok raw=L[3, 1, 2] n=1"

-- distinct-structural-pairs [collection-builtins]: distinct(((1, 2), (1, 2), (3, 4)))
def case_distinct_structural_pairs : Expr :=
  .algorithmExpr (alg [] [] [] [(.call (.resolve "distinct") [(.capture [(.capture [.num 1, .num 2]), (.capture [.num 1, .num 2]), (.capture [.num 3, .num 4])])])])
#guard obs case_distinct_structural_pairs == "ok raw=L[S[1, 2], S[3, 4]] n=1"

-- take-family-tutorial [collection-builtins]: take((1, 2, 3, 4, 5), 3) \n  \n take(((1, 2), (3, 4)), 1) \n  \n range(1, 5).take(2)
def case_take_family_tutorial : Expr :=
  .algorithmExpr (alg [] [] [] [(.call (.resolve "take") [(.capture [.num 1, .num 2, .num 3, .num 4, .num 5]), .num 3]), (.call (.resolve "take") [(.capture [(.capture [.num 1, .num 2]), (.capture [.num 3, .num 4])]), .num 1]), (.dotCall (.call (.resolve "range") [.num 1, .num 5]) "take" (some [.num 2]))])
#guard obs case_take_family_tutorial == "ok raw=S[L[1, 2, 3], L[S[1, 2]], L[1, 2]] n=3"

-- distinct-family-tutorial [collection-builtins]: distinct((3, 1, 3, 2, 1, 2)) \n  \n distinct(((1, 2), (1, 2), (3, 4))) \n  \n Values = 3, 1, 3, 2, 1, 2 \n Values.distinct
def case_distinct_family_tutorial : Expr :=
  .algorithmExpr (alg [] [] [privateProp "Values" (alg [] [] [] [.num 3, .num 1, .num 3, .num 2, .num 1, .num 2])] [(.call (.resolve "distinct") [(.capture [.num 3, .num 1, .num 3, .num 2, .num 1, .num 2])]), (.call (.resolve "distinct") [(.capture [(.capture [.num 1, .num 2]), (.capture [.num 1, .num 2]), (.capture [.num 3, .num 4])])]), (.dotCall (.resolve "Values") "distinct" none)])
#guard obs case_distinct_family_tutorial == "ok raw=S[L[3, 1, 2], L[S[1, 2], S[3, 4]], L[3, 1, 2]] n=3"

-- spread-one-level-family [sequence-construction]: (1, 2)*, 3 \n 1*, (2, 3) \n (1, (2, 3))*, 4
def case_spread_one_level_family : Expr :=
  .algorithmExpr (alg [] [] [] [(.sequenceSpread (.capture [.num 1, .num 2])), .num 3, (.sequenceSpread (.num 1)), (.capture [.num 2, .num 3]), (.sequenceSpread (.capture [.num 1, (.capture [.num 2, .num 3])])), .num 4])
#guard obs case_spread_one_level_family == "ok raw=S[1, 2, 3, 1, S[2, 3], 1, S[2, 3], 4] n=8"

-- distinct-empties-collapse [collection-builtins]: distinct(((), ()))
def case_distinct_empties_collapse : Expr :=
  .algorithmExpr (alg [] [] [] [(.call (.resolve "distinct") [(.capture [.emptySequence, .emptySequence])])])
#guard obs case_distinct_empties_collapse == "ok raw=L[S[]] n=1"

-- order-sorts-atoms [collection-builtins]: order((3, 4, 2, 1, 3, 3))
def case_order_sorts_atoms : Expr :=
  .algorithmExpr (alg [] [] [] [(.call (.resolve "order") [(.capture [.num 3, .num 4, .num 2, .num 1, .num 3, .num 3])])])
#guard obs case_order_sorts_atoms == "ok raw=L[1, 2, 3, 3, 3, 4] n=1"

-- range-inclusive [collection-builtins]: range(1, 5)
def case_range_inclusive : Expr :=
  .algorithmExpr (alg [] [] [] [(.call (.resolve "range") [.num 1, .num 5])])
#guard obs case_range_inclusive == "ok raw=L[1, 2, 3, 4, 5] n=1"

-- range-single-value [collection-builtins]: range(3, 3)
def case_range_single_value : Expr :=
  .algorithmExpr (alg [] [] [] [(.call (.resolve "range") [.num 3, .num 3])])
#guard obs case_range_single_value == "ok raw=L[3] n=1"

-- spread-arguments-keep-written-order [collection-builtins]: Lo = 2 \n Hi = 4 \n range(Lo*, Hi*)
def case_spread_arguments_keep_written_order : Expr :=
  .algorithmExpr (alg [] [] [privateProp "Lo" (alg [] [] [] [.num 2]), privateProp "Hi" (alg [] [] [] [.num 4])] [(.call (.resolve "range") [(.sequenceSpread (.resolve "Lo")), (.sequenceSpread (.resolve "Hi"))])])
#guard obs case_spread_arguments_keep_written_order == "ok raw=L[2, 3, 4] n=1"

-- atoms-recursive-flatten [collection-builtins]: atoms(((1, 2), (3, 4)))
def case_atoms_recursive_flatten : Expr :=
  .algorithmExpr (alg [] [] [] [(.call (.resolve "atoms") [(.capture [(.capture [.num 1, .num 2]), (.capture [.num 3, .num 4])])])])
#guard obs case_atoms_recursive_flatten == "ok raw=L[1, 2, 3, 4] n=1"

-- atoms-exact-list-result [collection-builtins]: atoms(7)
def case_atoms_exact_list_result : Expr :=
  .algorithmExpr (alg [] [] [] [(.call (.resolve "atoms") [.num 7])])
#guard obs case_atoms_exact_list_result == "ok raw=L[7] n=1"

-- atoms-list-traversal [collection-builtins]: atoms([1, 2])
def case_atoms_list_traversal : Expr :=
  .algorithmExpr (alg [] [] [] [(.call (.resolve "atoms") [(.listLiteral [.num 1, .num 2])])])
#guard obs case_atoms_list_traversal == "ok raw=L[1, 2] n=1"

-- atoms-mixed-traversal [collection-builtins]: atoms([(1, 2), [3, [4]]])
def case_atoms_mixed_traversal : Expr :=
  .algorithmExpr (alg [] [] [] [(.call (.resolve "atoms") [(.listLiteral [(.capture [.num 1, .num 2]), (.listLiteral [.num 3, (.listLiteral [.num 4])])])])])
#guard obs case_atoms_mixed_traversal == "ok raw=L[1, 2, 3, 4] n=1"

-- atoms-list-composition [collection-builtins]: [1, 2, 3].skip(1).atoms
def case_atoms_list_composition : Expr :=
  .algorithmExpr (alg [] [] [] [(.dotCall (.dotCall (.listLiteral [.num 1, .num 2, .num 3]) "skip" (some [.num 1])) "atoms" none)])
#guard obs case_atoms_list_composition == "ok raw=L[2, 3] n=1"

-- atoms-no-truthiness [collection-builtins]: if(atoms((1, [2])), 10, 20)
def case_atoms_no_truthiness : Expr :=
  .algorithmExpr (alg [] [] [] [(.call (.resolve "if") [(.call (.resolve "atoms") [(.capture [.num 1, (.listLiteral [.num 2])])]), .num 10, .num 20])])
#guard obs case_atoms_no_truthiness == "err type"

-- sum-of-range-collection [collection-builtins]: sum(range(1, 3))
def case_sum_of_range_collection : Expr :=
  .algorithmExpr (alg [] [] [] [(.call (.resolve "sum") [(.call (.resolve "range") [.num 1, .num 3])])])
#guard obs case_sum_of_range_collection == "ok raw=6 n=1"

-- count-family [collection-builtins]: count(()) \n count((())) \n  \n count(range(1, 5)) \n  \n count((10, 20, 30)) \n  \n count((3, 4, range(1, 5)*, 7)) \n  \n count((range(1, 5)*, 7)) \n  \n count(((1, 2), (3, 4))) \n  \n Data = (7, 6, 4, 2, 1), (1, 2, 3, 4, 5) \n (Data[0]).count
def case_count_family : Expr :=
  .algorithmExpr (alg [] [] [privateProp "Data" (alg [] [] [] [(.capture [.num 7, .num 6, .num 4, .num 2, .num 1]), (.capture [.num 1, .num 2, .num 3, .num 4, .num 5])])] [(.call (.resolve "count") [.emptySequence]), (.call (.resolve "count") [.emptySequence]), (.call (.resolve "count") [(.call (.resolve "range") [.num 1, .num 5])]), (.call (.resolve "count") [(.capture [.num 10, .num 20, .num 30])]), (.call (.resolve "count") [(.capture [.num 3, .num 4, (.sequenceSpread (.call (.resolve "range") [.num 1, .num 5])), .num 7])]), (.call (.resolve "count") [(.capture [(.sequenceSpread (.call (.resolve "range") [.num 1, .num 5])), .num 7])]), (.call (.resolve "count") [(.capture [(.capture [.num 1, .num 2]), (.capture [.num 3, .num 4])])]), (.dotCall (.index (.resolve "Data") [.num 0]) "count" none)])
#guard obs case_count_family == "ok raw=S[0, 0, 5, 3, 8, 6, 2, 5] n=8"

-- count-scalar-and-string [collection-builtins]: count(5)
def case_count_scalar_and_string : Expr :=
  .algorithmExpr (alg [] [] [] [(.call (.resolve "count") [.num 5])])
#guard obs case_count_scalar_and_string == "ok raw=1 n=1"

-- count-dotcount-agree [collection-builtins]: T = (1, 2, 3) \n T.count \n  \n A = 1, 2, 3 \n A.count \n  \n count(A)
def case_count_dotcount_agree : Expr :=
  .algorithmExpr (alg [] [] [privateProp "T" (alg [] [] [] [(.capture [.num 1, .num 2, .num 3])]), privateProp "A" (alg [] [] [] [.num 1, .num 2, .num 3])] [(.dotCall (.resolve "T") "count" none), (.dotCall (.resolve "A") "count" none), (.call (.resolve "count") [.resolve "A"])])
#guard obs case_count_dotcount_agree == "ok raw=S[3, 3, 3] n=3"

-- if-value-boundary [collection-builtins]: X = 1, 2, 3 \n if(true, X, X)
def case_if_value_boundary : Expr :=
  .algorithmExpr (alg [] [] [privateProp "X" (alg [] [] [] [.num 1, .num 2, .num 3])] [(.call (.resolve "if") [.boolLiteral true, .resolve "X", .resolve "X"])])
#guard obs case_if_value_boundary == "ok raw=S[1, 2, 3] n=1"

-- builtin-fixed-collection-arity [collection-builtins]: count((1, 2, 3))
def case_builtin_fixed_collection_arity : Expr :=
  .algorithmExpr (alg [] [] [] [(.call (.resolve "count") [(.capture [.num 1, .num 2, .num 3])])])
#guard obs case_builtin_fixed_collection_arity == "ok raw=3 n=1"

-- reduce-accumulates-value [collection-builtins]: Append(item, (*history)) = (history*, item) \n reduce((2, 3, 4), Append, (0, 1))
def case_reduce_accumulates_value : Expr :=
  .algorithmExpr (alg [] [] [privateProp "Append" (algWithParameterPatterns [.capture { name := "item" }, .sequenceValue [.capture { name := "history", kind := .collecting }]] [] [] [(.capture [(.sequenceSpread (.param "history")), .param "item"])])] [(.call (.resolve "reduce") [(.capture [.num 2, .num 3, .num 4]), .resolve "Append", (.capture [.num 0, .num 1])])])
#guard obs case_reduce_accumulates_value == "ok raw=S[0, 1, 2, 3, 4] n=1"

-- reduce-empty-initial-is-one-value [collection-builtins]: R(x, acc) = acc + x \n Init = 1, 2 \n reduce((), R, Init)
def case_reduce_empty_initial_is_one_value : Expr :=
  .algorithmExpr (alg [] [] [privateProp "Init" (alg [] [] [] [.num 1, .num 2]), privateProp "R" (alg ["x", "acc"] [] [] [(.binary .add (.param "acc") (.param "x"))])] [(.call (.resolve "reduce") [.emptySequence, .resolve "R", .resolve "Init"])])
#guard obs case_reduce_empty_initial_is_one_value == "ok raw=S[1, 2] n=1"

-- contains-reads-nested-elements-before-item [collection-builtins]: contains([[2], [tick()]], [tick()])
def case_contains_reads_nested_elements_before_item : Expr :=
  .algorithmExpr (alg [] [] [] [(.call (.resolve "contains") [(.listLiteral [(.listLiteral [.num 2]), (.listLiteral [(.call (.resolve "tick") [])])]), (.listLiteral [(.call (.resolve "tick") [])])])])
#guard obs case_contains_reads_nested_elements_before_item == "ok raw=true n=1"

-- contains-nested-element-error-before-item [collection-builtins]: contains([1, [1 + 'a']], [1 / 0])
def case_contains_nested_element_error_before_item : Expr :=
  .algorithmExpr (alg [] [] [] [(.call (.resolve "contains") [(.listLiteral [.num 1, (.listLiteral [(.binary .add (.num 1) (.stringLiteral "a"))])]), (.listLiteral [(.binary .div (.num 1) (.num 0))])])])
#guard obs case_contains_nested_element_error_before_item == "err type"

-- contains-empty-still-reads-item [collection-builtins]: contains([], [1 / 0])
def case_contains_empty_still_reads_item : Expr :=
  .algorithmExpr (alg [] [] [] [(.call (.resolve "contains") [(.listLiteral []), (.listLiteral [(.binary .div (.num 1) (.num 0))])])])
#guard obs case_contains_empty_still_reads_item == "err div0"

-- distinct-count-reads-single-element-whole [collection-builtins]: distinct([[1 / 0]]).count
def case_distinct_count_reads_single_element_whole : Expr :=
  .algorithmExpr (alg [] [] [] [(.dotCall (.call (.resolve "distinct") [(.listLiteral [(.listLiteral [(.binary .div (.num 1) (.num 0))])])]) "count" none)])
#guard obs case_distinct_count_reads_single_element_whole == "err div0"

-- eq-structural-nested [equality-and-indexing]: A = 1, (2, 3) \n B = 1, (2, 3) \n A == B
def case_eq_structural_nested : Expr :=
  .algorithmExpr (alg [] [] [privateProp "A" (alg [] [] [] [.num 1, (.capture [.num 2, .num 3])]), privateProp "B" (alg [] [] [] [.num 1, (.capture [.num 2, .num 3])])] [(.comparison (.resolve "A") [{ op := .eq, operand := (.resolve "B") }])])
#guard obs case_eq_structural_nested == "ok raw=true n=1"

-- index-selects-atom [equality-and-indexing]: Nums = 10, 20, 30, 40, 50 \n  \n # Select the third value (index 2): \n Nums[2]
def case_index_selects_atom : Expr :=
  .algorithmExpr (alg [] [] [privateProp "Nums" (alg [] [] [] [.num 10, .num 20, .num 30, .num 40, .num 50])] [(.index (.resolve "Nums") [.num 2])])
#guard obs case_index_selects_atom == "ok raw=30 n=1"

-- index-selects-one-value [equality-and-indexing]: Pairs = (1, 2), (3, 4) \n Pairs[0]
def case_index_selects_one_value : Expr :=
  .algorithmExpr (alg [] [] [privateProp "Pairs" (alg [] [] [] [(.capture [.num 1, .num 2]), (.capture [.num 3, .num 4])])] [(.index (.resolve "Pairs") [.num 0])])
#guard obs case_index_selects_one_value == "ok raw=S[1, 2] n=1"

-- selection-forms-agree [equality-and-indexing]: Coll(*xs) = xs \n Pairs = (1, 2), (3, 4) \n first(Pairs).Coll \n Pairs[0].Coll \n (Pairs[0])*.Coll \n Pairs[0].Coll(3)
def case_selection_forms_agree : Expr :=
  .algorithmExpr (alg [] [] [privateProp "Pairs" (alg [] [] [] [(.capture [.num 1, .num 2]), (.capture [.num 3, .num 4])]), privateProp "Coll" (algWithParameters [{ name := "xs", kind := .collecting }] [] [] [.param "xs"])] [(.dotCall (.call (.resolve "first") [.resolve "Pairs"]) "Coll" none), (.dotCall (.index (.resolve "Pairs") [.num 0]) "Coll" none), (.call (.resolve "Coll") [(.sequenceSpread (.index (.resolve "Pairs") [.num 0]))]), (.dotCall (.index (.resolve "Pairs") [.num 0]) "Coll" (some [.num 3]))])
#guard obs case_selection_forms_agree == "ok raw=S[L[S[1, 2]], L[S[1, 2]], L[1, 2], L[S[1, 2], 3]] n=4"

-- index-nested-stays-intact [equality-and-indexing]: Bags = ((1, 2), (3, 4)), ((5, 6), (7, 8)) \n Bags[0] \n Bags[0][1]
def case_index_nested_stays_intact : Expr :=
  .algorithmExpr (alg [] [] [privateProp "Bags" (alg [] [] [] [(.capture [(.capture [.num 1, .num 2]), (.capture [.num 3, .num 4])]), (.capture [(.capture [.num 5, .num 6]), (.capture [.num 7, .num 8])])])] [(.index (.resolve "Bags") [.num 0]), (.index (.index (.resolve "Bags") [.num 0]) [.num 1])])
#guard obs case_index_nested_stays_intact == "ok raw=S[S[S[1, 2], S[3, 4]], S[3, 4]] n=2"

-- index-empty-item-visible [equality-and-indexing]: x = ((), ()) \n x[0]
def case_index_empty_item_visible : Expr :=
  .algorithmExpr (alg [] [] [privateProp "x" (alg [] [] [] [(.capture [.emptySequence, .emptySequence])])] [(.index (.resolve "x") [.num 0])])
#guard obs case_index_empty_item_visible == "ok raw=S[] n=1"

-- index-out-of-range [equality-and-indexing]: x = (1, 2) \n x[9]
def case_index_out_of_range : Expr :=
  .algorithmExpr (alg [] [] [privateProp "x" (alg [] [] [] [(.capture [.num 1, .num 2])])] [(.index (.resolve "x") [.num 9])])
#guard obs case_index_out_of_range == "err index"

#guard cacheEntries case_index_out_of_range "x" == some 1
#guard cacheTotal case_index_out_of_range == some 1
-- variadic-selection-several-values [equality-and-indexing]: Data = 10, 20, 30 \n Data[2, 0, 2]
def case_variadic_selection_several_values : Expr :=
  .algorithmExpr (alg [] [] [privateProp "Data" (alg [] [] [] [.num 10, .num 20, .num 30])] [(.index (.resolve "Data") [.num 2, .num 0, .num 2])])
#guard obs case_variadic_selection_several_values == "ok raw=S[30, 10, 30] n=1"

-- variadic-selection-keeps-empty-values [equality-and-indexing]: X = ((), [], 1) \n X[0, 1]
def case_variadic_selection_keeps_empty_values : Expr :=
  .algorithmExpr (alg [] [] [privateProp "X" (alg [] [] [] [(.capture [.emptySequence, (.listLiteral []), .num 1])])] [(.index (.resolve "X") [.num 0, .num 1])])
#guard obs case_variadic_selection_keeps_empty_values == "ok raw=S[S[], L[]] n=1"

-- variadic-selection-spread-forms-before-selection [equality-and-indexing]: [10, 20][99, (1 / 0)*]
def case_variadic_selection_spread_forms_before_selection : Expr :=
  .algorithmExpr (alg [] [] [] [(.index (.listLiteral [.num 10, .num 20]) [.num 99, (.sequenceSpread (.binary .div (.num 1) (.num 0)))])])
#guard obs case_variadic_selection_spread_forms_before_selection == "err div0"

-- variadic-selection-shares-the-positional-view [equality-and-indexing]: count('abc') \n 'abc'[0] \n 42[0]
def case_variadic_selection_shares_the_positional_view : Expr :=
  .algorithmExpr (alg [] [] [] [(.call (.resolve "count") [.stringLiteral "abc"]), (.index (.stringLiteral "abc") [.num 0]), (.index (.num 42) [.num 0])])
#guard obs case_variadic_selection_shares_the_positional_view == "ok raw=S[1, 'abc', 42] n=3"

-- variadic-selection-bracket-on-a-later-line-is-a-list [equality-and-indexing]: Data = 10, 20 \n Data \n [0, 1]
def case_variadic_selection_bracket_on_a_later_line_is_a_list : Expr :=
  .algorithmExpr (alg [] [] [privateProp "Data" (alg [] [] [] [.num 10, .num 20])] [.resolve "Data", (.listLiteral [.num 0, .num 1])])
#guard obs case_variadic_selection_bracket_on_a_later_line_is_a_list == "ok raw=S[S[10, 20], L[0, 1]] n=2"

-- variadic-selection-has-no-callable-identity [equality-and-indexing]: K = 5 \n Apply(f) = f() \n Apply([K][0])
def case_variadic_selection_has_no_callable_identity : Expr :=
  .algorithmExpr (alg [] [] [privateProp "K" (alg [] [] [] [.num 5]), privateProp "Apply" (alg ["f"] [] [] [(.call (.param "f") [])])] [(.call (.resolve "Apply") [(.index (.listLiteral [.resolve "K"]) [.num 0])])])
#guard obs case_variadic_selection_has_no_callable_identity == "err notAnAlgorithm"

-- negative-index-selects-no-position [equality-and-indexing]: x = (1, 2) \n x[-1]
def case_negative_index_selects_no_position : Expr :=
  .algorithmExpr (alg [] [] [privateProp "x" (alg [] [] [] [(.capture [.num 1, .num 2])])] [(.index (.resolve "x") [(.unary .minus (.num 1))])])
#guard obs case_negative_index_selects_no_position == "err index"

-- index-captured-requality [equality-and-indexing]: x = ((1, 2), (3, 4)) \n y = x[0] \n y == (1, 2)
def case_index_captured_requality : Expr :=
  .algorithmExpr (alg [] [] [privateProp "x" (alg [] [] [] [(.capture [(.capture [.num 1, .num 2]), (.capture [.num 3, .num 4])])]), privateProp "y" (alg [] [] [] [(.index (.resolve "x") [.num 0])])] [(.comparison (.resolve "y") [{ op := .eq, operand := (.capture [.num 1, .num 2]) }])])
#guard obs case_index_captured_requality == "ok raw=true n=1"

-- output-rows-interleave-definitions [parser-layout]: A = 3 \n A + B \n B = 2
def case_output_rows_interleave_definitions : Expr :=
  .algorithmExpr (alg [] [] [privateProp "A" (alg [] [] [] [.num 3]), privateProp "B" (alg [] [] [] [.num 2])] [(.binary .add (.resolve "A") (.resolve "B"))])
#guard obs case_output_rows_interleave_definitions == "ok raw=5 n=1"

-- trailing-comma-continues-line [parser-layout]: 1, \n 2
def case_trailing_comma_continues_line : Expr :=
  .algorithmExpr (alg [] [] [] [.num 1, .num 2])
#guard obs case_trailing_comma_continues_line == "ok raw=S[1, 2] n=2"

-- star-before-operand-row-is-multiplication [parser-layout]: A = 4 \n B = 6 \n A * \n B
def case_star_before_operand_row_is_multiplication : Expr :=
  .algorithmExpr (alg [] [] [privateProp "A" (alg [] [] [] [.num 4]), privateProp "B" (alg [] [] [] [.num 6])] [(.binary .mul (.resolve "A") (.resolve "B"))])
#guard obs case_star_before_operand_row_is_multiplication == "ok raw=24 n=1"

-- star-before-declaration-or-boundary-is-spread [parser-layout]: A = (1, 2) \n B = 5 \n A*, B
def case_star_before_declaration_or_boundary_is_spread : Expr :=
  .algorithmExpr (alg [] [] [privateProp "A" (alg [] [] [] [(.capture [.num 1, .num 2])]), privateProp "B" (alg [] [] [] [.num 5])] [(.sequenceSpread (.resolve "A")), .resolve "B"])
#guard obs case_star_before_declaration_or_boundary_is_spread == "ok raw=S[1, 2, 5] n=3"

-- line-final-star-in-definition-continues [parser-layout]: A = 2 \n X = A * \n 3 \n X
def case_line_final_star_in_definition_continues : Expr :=
  .algorithmExpr (alg [] [] [privateProp "A" (alg [] [] [] [.num 2]), privateProp "X" (alg [] [] [] [(.binary .mul (.resolve "A") (.num 3))])] [.resolve "X"])
#guard obs case_line_final_star_in_definition_continues == "ok raw=6 n=1"

-- grace-in-branch-nested-block-belongs-to-the-block [name-resolution]: Apply(f) = f(1, 10) \n F(0) = Apply({ y - ~x }) \n F(0)
def case_grace_in_branch_nested_block_belongs_to_the_block : Expr :=
  .algorithmExpr (alg [] [] [privateProp "Apply" (alg ["f"] [] [] [(.call (.param "f") [.num 1, .num 10])]), privateProp "F" (.conditional none [] [⟨.litInt 0, (alg [] [] [] [(.call (.resolve "Apply") [(.algorithmExpr (alg ["x", "y"] [] [] [(.binary .sub (.param "y") (.param "x"))]))])])⟩])] [(.call (.resolve "F") [.num 0])])
#guard obs case_grace_in_branch_nested_block_belongs_to_the_block == "ok raw=9 n=1"

-- grace-saturation-is-valid [parser-layout]: F = ~x + 1 \n A = p - q \n G = A - z~ \n H = ~a + b * 10 \n F(3), G(1, 2, 3), H(1, 2)
def case_grace_saturation_is_valid : Expr :=
  .algorithmExpr (alg [] [] [privateProp "F" (alg ["x"] [] [] [(.binary .add (.param "x") (.num 1))]), privateProp "A" (alg ["p", "q"] [] [] [(.binary .sub (.param "p") (.param "q"))]), privateProp "G" (alg ["z", "p", "q"] [] [] [(.binary .sub (.call (.resolve "A") [.param "p", .param "q"]) (.param "z"))]), privateProp "H" (alg ["a", "b"] [] [] [(.binary .add (.param "a") (.binary .mul (.param "b") (.num 10)))])] [(.call (.resolve "F") [.num 3]), (.call (.resolve "G") [.num 1, .num 2, .num 3]), (.call (.resolve "H") [.num 1, .num 2])])
#guard obs case_grace_saturation_is_valid == "ok raw=S[4, -2, 21] n=3"

-- grace-weights-accumulate [parser-layout]: Weighted = a + 10 * b + 100 * ~~c \n  \n Weighted(1, 2, 3)
def case_grace_weights_accumulate : Expr :=
  .algorithmExpr (alg [] [] [privateProp "Weighted" (alg ["c", "a", "b"] [] [] [(.binary .add (.binary .add (.param "a") (.binary .mul (.num 10) (.param "b"))) (.binary .mul (.num 100) (.param "c")))])] [(.call (.resolve "Weighted") [.num 1, .num 2, .num 3])])
#guard obs case_grace_weights_accumulate == "ok raw=132 n=1"

-- grace-front-first-movement [parser-layout]: A = s * 100 + ~x * 10 + ~y \n B = s~ * 100 + x~ * 10 + y \n C = a * 100 + b~ * 10 + ~~c \n D = a~ * 100 + b * 10 + ~c \n E = ~a * 100 + b * 10 + ~~c \n A(1, 2, 3), B(1, 2, 3), C(1, 2, 3), D(1, 2, 3), E(1, 2, 3)
def case_grace_front_first_movement : Expr :=
  .algorithmExpr (alg [] [] [privateProp "A" (alg ["x", "y", "s"] [] [] [(.binary .add (.binary .add (.binary .mul (.param "s") (.num 100)) (.binary .mul (.param "x") (.num 10))) (.param "y"))]), privateProp "B" (alg ["y", "s", "x"] [] [] [(.binary .add (.binary .add (.binary .mul (.param "s") (.num 100)) (.binary .mul (.param "x") (.num 10))) (.param "y"))]), privateProp "C" (alg ["c", "a", "b"] [] [] [(.binary .add (.binary .add (.binary .mul (.param "a") (.num 100)) (.binary .mul (.param "b") (.num 10))) (.param "c"))]), privateProp "D" (alg ["b", "c", "a"] [] [] [(.binary .add (.binary .add (.binary .mul (.param "a") (.num 100)) (.binary .mul (.param "b") (.num 10))) (.param "c"))]), privateProp "E" (alg ["a", "c", "b"] [] [] [(.binary .add (.binary .add (.binary .mul (.param "a") (.num 100)) (.binary .mul (.param "b") (.num 10))) (.param "c"))])] [(.call (.resolve "A") [.num 1, .num 2, .num 3]), (.call (.resolve "B") [.num 1, .num 2, .num 3]), (.call (.resolve "C") [.num 1, .num 2, .num 3]), (.call (.resolve "D") [.num 1, .num 2, .num 3]), (.call (.resolve "E") [.num 1, .num 2, .num 3])])
#guard obs case_grace_front_first_movement == "ok raw=S[312, 231, 231, 312, 132] n=5"

-- grace-prefix-marker-led-row [parser-layout]: K = { \n   a \n   ~b \n } \n K(10, 20)
def case_grace_prefix_marker_led_row : Expr :=
  .algorithmExpr (alg [] [] [privateProp "K" (alg ["b", "a"] [] [] [.param "a", .param "b"])] [(.call (.resolve "K") [.num 10, .num 20])])
#guard obs case_grace_prefix_marker_led_row == "ok raw=S[20, 10] n=1"

-- adjacency-call-across-space [parser-layout]: Add(a, b) = a + b \n  \n Add(1, 2)    # 3 \n Add (1, 2)   # the same call, 3
def case_adjacency_call_across_space : Expr :=
  .algorithmExpr (alg [] [] [privateProp "Add" (alg ["a", "b"] [] [] [(.binary .add (.param "a") (.param "b"))])] [(.call (.resolve "Add") [.num 1, .num 2]), (.call (.resolve "Add") [.num 1, .num 2])])
#guard obs case_adjacency_call_across_space == "ok raw=S[3, 3] n=2"

-- multiline-call-open-delimiter [parser-layout]: Add(a, b) = a + b \n  \n Add( \n   1, 2 \n )
def case_multiline_call_open_delimiter : Expr :=
  .algorithmExpr (alg [] [] [privateProp "Add" (alg ["a", "b"] [] [] [(.binary .add (.param "a") (.param "b"))])] [(.call (.resolve "Add") [.num 1, .num 2])])
#guard obs case_multiline_call_open_delimiter == "ok raw=3 n=1"

-- newline-grammar-priority-continuation [parser-layout]: P = 10 \n - 2 \n P
def case_newline_grammar_priority_continuation : Expr :=
  .algorithmExpr (alg [] [] [privateProp "P" (alg [] [] [] [(.binary .sub (.num 10) (.num 2))])] [.resolve "P"])
#guard obs case_newline_grammar_priority_continuation == "ok raw=8 n=1"

-- line-final-star-attached-at-eof-is-spread [parser-layout]: A = 1, 2, 3 \n A*
def case_line_final_star_attached_at_eof_is_spread : Expr :=
  .algorithmExpr (alg [] [] [privateProp "A" (alg [] [] [] [.num 1, .num 2, .num 3])] [(.sequenceSpread (.resolve "A"))])
#guard obs case_line_final_star_attached_at_eof_is_spread == "ok raw=S[1, 2, 3] n=3"

-- newline-ends-property-body [parser-layout]: P = 1 \n 2
def case_newline_ends_property_body : Expr :=
  .algorithmExpr (alg [] [] [privateProp "P" (alg [] [] [] [.num 1])] [.num 2])
#guard obs case_newline_ends_property_body == "ok raw=2 n=1"

-- comment-does-not-change-parse [parser-layout]: # comment \n 1 + 1
def case_comment_does_not_change_parse : Expr :=
  .algorithmExpr (alg [] [] [] [(.binary .add (.num 1) (.num 1))])
#guard obs case_comment_does_not_change_parse == "ok raw=2 n=1"

-- spread-binds-before-list [parser-layout]: X(*vals) = vals.count \n b = (1, 2) \n X(7, b*)
def case_spread_binds_before_list : Expr :=
  .algorithmExpr (alg [] [] [privateProp "b" (alg [] [] [] [(.capture [.num 1, .num 2])]), privateProp "X" (algWithParameters [{ name := "vals", kind := .collecting }] [] [] [(.dotCall (.param "vals") "count" none)])] [(.call (.resolve "X") [.num 7, (.sequenceSpread (.resolve "b"))])])
#guard obs case_spread_binds_before_list == "ok raw=3 n=1"

-- dot-chain-continuation [parser-layout]: (1, 2, 3) \n .map { n * 2 } \n .sum
def case_dot_chain_continuation : Expr :=
  .algorithmExpr (alg [] [] [] [(.dotCall (.dotCall (.capture [.num 1, .num 2, .num 3]) "map" (some [(.algorithmExpr (alg ["n"] [] [] [(.binary .mul (.param "n") (.num 2))]))])) "sum" none)])
#guard obs case_dot_chain_continuation == "ok raw=12 n=1"

-- arity-too-many-arguments [errors]: KeepFirst(a, b) = a \n KeepFirst(42, 999, 1)
def case_arity_too_many_arguments : Expr :=
  .algorithmExpr (alg [] [] [privateProp "KeepFirst" (alg ["a", "b"] [] [] [.param "a"])] [(.call (.resolve "KeepFirst") [.num 42, .num 999, .num 1])])
#guard obs case_arity_too_many_arguments == "err arity"

-- missing-output-not-a-value [errors]: A = { \n } \n A
def case_missing_output_not_a_value : Expr :=
  .algorithmExpr (alg [] [] [privateProp "A" (alg [] [] [] [])] [.resolve "A"])
#guard obs case_missing_output_not_a_value == "err missingOutput"

-- spread-preserves-nested-missing-output [errors]: G = { \n     public X = 1 \n } \n H = G + 1 \n H*
def case_spread_preserves_nested_missing_output : Expr :=
  .algorithmExpr (alg [] [] [privateProp "G" (alg [] [] [publicProp "X" (alg [] [] [] [.num 1])] []), privateProp "H" (alg [] [] [] [(.binary .add (.resolve "G") (.num 1))])] [(.sequenceSpread (.resolve "H"))])
#guard obs case_spread_preserves_nested_missing_output == "err missingOutput"

-- missing-output-as-builtin-arg [errors]: count({})
def case_missing_output_as_builtin_arg : Expr :=
  .algorithmExpr (alg [] [] [] [(.call (.resolve "count") [(.algorithmExpr (alg [] [] [] []))])])
#guard obs case_missing_output_as_builtin_arg == "err missingOutput"

-- output-less-argument-is-not-an-omitted-argument [errors]: Coll(*xs) = xs \n Coll({})
def case_output_less_argument_is_not_an_omitted_argument : Expr :=
  .algorithmExpr (alg [] [] [privateProp "Coll" (algWithParameters [{ name := "xs", kind := .collecting }] [] [] [.param "xs"])] [(.call (.resolve "Coll") [(.algorithmExpr (alg [] [] [] []))])])
#guard obs case_output_less_argument_is_not_an_omitted_argument == "err missingOutput"

-- argument-value-outcome-is-final [errors]: Plus(f, x) = f + x \n Plus({x + 1}, 5)
def case_argument_value_outcome_is_final : Expr :=
  .algorithmExpr (alg [] [] [privateProp "Plus" (alg ["f", "x"] [] [] [(.binary .add (.param "f") (.param "x"))])] [(.call (.resolve "Plus") [(.algorithmExpr (alg ["x"] [] [] [(.binary .add (.param "x") (.num 1))])), .num 5])])
#guard obs case_argument_value_outcome_is_final == "err unresolvedImplicitParams"

-- scalar-op-rejects-sequence [errors]: (1, 2) + 1
def case_scalar_op_rejects_sequence : Expr :=
  .algorithmExpr (alg [] [] [] [(.binary .add (.capture [.num 1, .num 2]) (.num 1))])
#guard obs case_scalar_op_rejects_sequence == "err type"

-- empty-sequence-is-not-an-operator-identity [errors]: 10 / ()
def case_empty_sequence_is_not_an_operator_identity : Expr :=
  .algorithmExpr (alg [] [] [] [(.binary .div (.num 10) (.emptySequence))])
#guard obs case_empty_sequence_is_not_an_operator_identity == "err type"

-- order-rejects-non-numeric [errors]: order((1, 'hello'))
def case_order_rejects_non_numeric : Expr :=
  .algorithmExpr (alg [] [] [] [(.call (.resolve "order") [(.capture [.num 1, .stringLiteral "hello"])])])
#guard obs case_order_rejects_non_numeric == "err type"

-- division-by-zero [errors]: 1 / 0
def case_division_by_zero : Expr :=
  .algorithmExpr (alg [] [] [] [(.binary .div (.num 1) (.num 0))])
#guard obs case_division_by_zero == "err div0"

-- invoking-slot-without-callable-is-not-an-algorithm [errors]: map([1, 2], 5)
def case_invoking_slot_without_callable_is_not_an_algorithm : Expr :=
  .algorithmExpr (alg [] [] [] [(.call (.resolve "map") [(.listLiteral [.num 1, .num 2]), .num 5])])
#guard obs case_invoking_slot_without_callable_is_not_an_algorithm == "err notAnAlgorithm"

-- zero-parameter-callable-in-invoking-slot-is-arity [errors]: A = 7 \n map([1, 2], A)
def case_zero_parameter_callable_in_invoking_slot_is_arity : Expr :=
  .algorithmExpr (alg [] [] [privateProp "A" (alg [] [] [] [.num 7])] [(.call (.resolve "map") [(.listLiteral [.num 1, .num 2]), .resolve "A"])])
#guard obs case_zero_parameter_callable_in_invoking_slot_is_arity == "err arity"

-- kind-errors-are-type-mismatch [errors]: -()
def case_kind_errors_are_type_mismatch : Expr :=
  .algorithmExpr (alg [] [] [] [(.unary .minus (.emptySequence))])
#guard obs case_kind_errors_are_type_mismatch == "err type"

-- first-last-empty-is-bad-index [errors]: first(())
def case_first_last_empty_is_bad_index : Expr :=
  .algorithmExpr (alg [] [] [] [(.call (.resolve "first") [.emptySequence])])
#guard obs case_first_last_empty_is_bad_index == "err index"

-- aggregate-empty-is-domain-error [errors]: min(())
def case_aggregate_empty_is_domain_error : Expr :=
  .algorithmExpr (alg [] [] [] [(.call (.resolve "min") [.emptySequence])])
#guard obs case_aggregate_empty_is_domain_error == "err illegalInEval"

-- spread-arguments-fail-left-to-right [errors]: P = 1 / 0 \n Q = 'x' + 1 \n range(P*, Q*)
def case_spread_arguments_fail_left_to_right : Expr :=
  .algorithmExpr (alg [] [] [privateProp "P" (alg [] [] [] [(.binary .div (.num 1) (.num 0))]), privateProp "Q" (alg [] [] [] [(.binary .add (.stringLiteral "x") (.num 1))])] [(.call (.resolve "range") [(.sequenceSpread (.resolve "P")), (.sequenceSpread (.resolve "Q"))])])
#guard obs case_spread_arguments_fail_left_to_right == "err div0"

-- unresolved-implicit-parameter [errors]: Nope
def case_unresolved_implicit_parameter : Expr :=
  .algorithmExpr (alg ["Nope"] [] [] [.param "Nope"])
#guard obs (withRootRows case_unresolved_implicit_parameter [["Nope"]]) == "err unresolvedImplicitParams"

-- string-equality-exact [strings]: 'ab' == 'ab'
def case_string_equality_exact : Expr :=
  .algorithmExpr (alg [] [] [] [(.comparison (.stringLiteral "ab") [{ op := .eq, operand := (.stringLiteral "ab") }])])
#guard obs case_string_equality_exact == "ok raw=true n=1"

-- string-displays-unquoted [strings]: x = 'ab' \n x
def case_string_displays_unquoted : Expr :=
  .algorithmExpr (alg [] [] [privateProp "x" (alg [] [] [] [.stringLiteral "ab"])] [.resolve "x"])
#guard obs case_string_displays_unquoted == "ok raw='ab' n=1"

-- list-literal [lists]: [1, 2, 3]
def case_list_literal : Expr :=
  .algorithmExpr (alg [] [] [] [(.listLiteral [.num 1, .num 2, .num 3])])
#guard obs case_list_literal == "ok raw=L[1, 2, 3] n=1"

-- list-exactness [lists]: [7] == 7 \n [[1, 2]] == [1, 2] \n [[]] == []
def case_list_exactness : Expr :=
  .algorithmExpr (alg [] [] [] [(.comparison (.listLiteral [.num 7]) [{ op := .eq, operand := (.num 7) }]), (.comparison (.listLiteral [(.listLiteral [.num 1, .num 2])]) [{ op := .eq, operand := (.listLiteral [.num 1, .num 2]) }]), (.comparison (.listLiteral [(.listLiteral [])]) [{ op := .eq, operand := (.listLiteral []) }])])
#guard obs case_list_exactness == "ok raw=S[false, false, false] n=3"

-- list-vs-sequence-kind [lists]: [] == () \n [1, 2] == (1, 2)
def case_list_vs_sequence_kind : Expr :=
  .algorithmExpr (alg [] [] [] [(.comparison (.listLiteral []) [{ op := .eq, operand := (.emptySequence) }]), (.comparison (.listLiteral [.num 1, .num 2]) [{ op := .eq, operand := (.capture [.num 1, .num 2]) }])])
#guard obs case_list_vs_sequence_kind == "ok raw=S[false, false] n=2"

-- list-index-selects-element [lists]: [1, 2, 3][0]
def case_list_index_selects_element : Expr :=
  .algorithmExpr (alg [] [] [] [(.index (.listLiteral [.num 1, .num 2, .num 3]) [.num 0])])
#guard obs case_list_index_selects_element == "ok raw=1 n=1"

-- list-index-nested-element-stays-exact [lists]: Rows = [[1, 2], [3, 4]] \n Rows[0] \n Rows[0][1]
def case_list_index_nested_element_stays_exact : Expr :=
  .algorithmExpr (alg [] [] [privateProp "Rows" (alg [] [] [] [(.listLiteral [(.listLiteral [.num 1, .num 2]), (.listLiteral [.num 3, .num 4])])])] [(.index (.resolve "Rows") [.num 0]), (.index (.index (.resolve "Rows") [.num 0]) [.num 1])])
#guard obs case_list_index_nested_element_stays_exact == "ok raw=S[L[1, 2], 2] n=2"

-- list-index-out-of-range [lists]: [][0]
def case_list_index_out_of_range : Expr :=
  .algorithmExpr (alg [] [] [] [(.index (.listLiteral []) [.num 0])])
#guard obs case_list_index_out_of_range == "err index"

-- list-index-builtin-results [lists]: range(1, 3)[2]
def case_list_index_builtin_results : Expr :=
  .algorithmExpr (alg [] [] [] [(.index (.call (.resolve "range") [.num 1, .num 3]) [.num 2])])
#guard obs case_list_index_builtin_results == "ok raw=3 n=1"

-- list-redundant-parens-canonicalize [lists]: ([1, 2]) == [1, 2]
def case_list_redundant_parens_canonicalize : Expr :=
  .algorithmExpr (alg [] [] [] [(.comparison (.listLiteral [.num 1, .num 2]) [{ op := .eq, operand := (.listLiteral [.num 1, .num 2]) }])])
#guard obs case_list_redundant_parens_canonicalize == "ok raw=true n=1"

-- list-spread-capture [lists]: A = [1, 2, 3] \n  \n x = A \n y = (A*) \n  \n x \n y
def case_list_spread_capture : Expr :=
  .algorithmExpr (alg [] [] [privateProp "A" (alg [] [] [] [(.listLiteral [.num 1, .num 2, .num 3])]), privateProp "x" (.alias none [] [] (.resolve "A")), privateProp "y" (alg [] [] [] [(.capture [(.sequenceSpread (.resolve "A"))])])] [.resolve "x", .resolve "y"])
#guard obs case_list_spread_capture == "ok raw=S[L[1, 2, 3], S[1, 2, 3]] n=2"

-- list-spread-edges [lists]: A = [] \n B = [7] \n C = [[7]] \n  \n A*, \n B*, \n C*, 997
def case_list_spread_edges : Expr :=
  .algorithmExpr (alg [] [] [privateProp "A" (alg [] [] [] [(.listLiteral [])]), privateProp "B" (alg [] [] [] [(.listLiteral [.num 7])]), privateProp "C" (alg [] [] [] [(.listLiteral [(.listLiteral [.num 7])])])] [(.sequenceSpread (.resolve "A")), (.sequenceSpread (.resolve "B")), (.sequenceSpread (.resolve "C")), .num 997])
#guard obs case_list_spread_edges == "ok raw=S[7, L[7], 997] n=3"

-- list-literal-spread-elements [lists]: A = 1, 2, 3 \n  \n [A*] \n [0, A*, 4]
def case_list_literal_spread_elements : Expr :=
  .algorithmExpr (alg [] [] [privateProp "A" (alg [] [] [] [.num 1, .num 2, .num 3])] [(.listLiteral [(.sequenceSpread (.resolve "A"))]), (.listLiteral [.num 0, (.sequenceSpread (.resolve "A")), .num 4])])
#guard obs case_list_literal_spread_elements == "ok raw=S[L[1, 2, 3], L[0, 1, 2, 3, 4]] n=2"

-- list-elements-preserve-boundaries [lists]: A = [1, 2] \n B = [3, 4] \n  \n [A, B] \n [A*, B*] \n [A, B*]
def case_list_elements_preserve_boundaries : Expr :=
  .algorithmExpr (alg [] [] [privateProp "A" (alg [] [] [] [(.listLiteral [.num 1, .num 2])]), privateProp "B" (alg [] [] [] [(.listLiteral [.num 3, .num 4])])] [(.listLiteral [.resolve "A", .resolve "B"]), (.listLiteral [(.sequenceSpread (.resolve "A")), (.sequenceSpread (.resolve "B"))]), (.listLiteral [.resolve "A", (.sequenceSpread (.resolve "B"))])])
#guard obs case_list_elements_preserve_boundaries == "ok raw=S[L[L[1, 2], L[3, 4]], L[1, 2, 3, 4], L[L[1, 2], 3, 4]] n=3"

-- list-written-slot-reifies-selection [lists]: S = ((1, 2), (3, 4)) \n  \n [S[0], 5] \n [S[0]*, 5]
def case_list_written_slot_reifies_selection : Expr :=
  .algorithmExpr (alg [] [] [privateProp "S" (alg [] [] [] [(.capture [(.capture [.num 1, .num 2]), (.capture [.num 3, .num 4])])])] [(.listLiteral [(.index (.resolve "S") [.num 0]), .num 5]), (.listLiteral [(.sequenceSpread (.index (.resolve "S") [.num 0])), .num 5])])
#guard obs case_list_written_slot_reifies_selection == "ok raw=S[L[S[1, 2], 5], L[1, 2, 5]] n=2"

-- list-empty-spread-neutral [lists]: [1, []*, 2] \n [1, ()*, 2]
def case_list_empty_spread_neutral : Expr :=
  .algorithmExpr (alg [] [] [] [(.listLiteral [.num 1, (.sequenceSpread (.listLiteral [])), .num 2]), (.listLiteral [.num 1, (.sequenceSpread (.emptySequence)), .num 2])])
#guard obs case_list_empty_spread_neutral == "ok raw=S[L[1, 2], L[1, 2]] n=2"

-- list-call-boundary [lists]: F(a, b, c) = a + b + c \n One(x) = 7 \n  \n A = [1, 2, 3] \n  \n One(A) \n F(A*)
def case_list_call_boundary : Expr :=
  .algorithmExpr (alg [] [] [privateProp "A" (alg [] [] [] [(.listLiteral [.num 1, .num 2, .num 3])]), privateProp "F" (alg ["a", "b", "c"] [] [] [(.binary .add (.binary .add (.param "a") (.param "b")) (.param "c"))]), privateProp "One" (alg ["x"] [] [] [.num 7])] [(.call (.resolve "One") [.resolve "A"]), (.call (.resolve "F") [(.sequenceSpread (.resolve "A"))])])
#guard obs case_list_call_boundary == "ok raw=S[7, 6] n=2"

-- list-lone-deconstruction [lists]: x, y, z = [1, 2, 3] \n  \n x \n y \n z
def case_list_lone_deconstruction : Expr :=
  .algorithmExpr (alg [] [] [privateProp "$deconstruct$0" (alg [] [] [] [(.listLiteral [.num 1, .num 2, .num 3])]), privateProp "x" (alg [] [] [] [(.call (.algorithmExpr (algWithParameterPatterns [.unpacking [.capture { name := "x" }, .capture { name := "y" }, .capture { name := "z" }]] [] [] [.param "x"])) [.resolve "$deconstruct$0"])]), privateProp "y" (alg [] [] [] [(.call (.algorithmExpr (algWithParameterPatterns [.unpacking [.capture { name := "x" }, .capture { name := "y" }, .capture { name := "z" }]] [] [] [.param "y"])) [.resolve "$deconstruct$0"])]), privateProp "z" (alg [] [] [] [(.call (.algorithmExpr (algWithParameterPatterns [.unpacking [.capture { name := "x" }, .capture { name := "y" }, .capture { name := "z" }]] [] [] [.param "z"])) [.resolve "$deconstruct$0"])])] [.resolve "x", .resolve "y", .resolve "z"])
#guard obs case_list_lone_deconstruction == "ok raw=S[1, 2, 3] n=3"

-- list-deconstruction-not-recursive [lists]: x, y = [[1, 2], 3] \n  \n x \n y
def case_list_deconstruction_not_recursive : Expr :=
  .algorithmExpr (alg [] [] [privateProp "$deconstruct$0" (alg [] [] [] [(.listLiteral [(.listLiteral [.num 1, .num 2]), .num 3])]), privateProp "x" (alg [] [] [] [(.call (.algorithmExpr (algWithParameterPatterns [.unpacking [.capture { name := "x" }, .capture { name := "y" }]] [] [] [.param "x"])) [.resolve "$deconstruct$0"])]), privateProp "y" (alg [] [] [] [(.call (.algorithmExpr (algWithParameterPatterns [.unpacking [.capture { name := "x" }, .capture { name := "y" }]] [] [] [.param "y"])) [.resolve "$deconstruct$0"])])] [.resolve "x", .resolve "y"])
#guard obs case_list_deconstruction_not_recursive == "ok raw=S[L[1, 2], 3] n=2"

-- collecting-binding-exact-list [lists]: x, *rest = [1, 2, 3] \n  \n x \n rest
def case_collecting_binding_exact_list : Expr :=
  .algorithmExpr (alg [] [] [privateProp "$deconstruct$0" (alg [] [] [] [(.listLiteral [.num 1, .num 2, .num 3])]), privateProp "x" (alg [] [] [] [(.call (.algorithmExpr (algWithParameterPatterns [.unpacking [.capture { name := "x" }, .capture { name := "rest", kind := .collecting }]] [] [] [.param "x"])) [.resolve "$deconstruct$0"])]), privateProp "rest" (alg [] [] [] [(.call (.algorithmExpr (algWithParameterPatterns [.unpacking [.capture { name := "x" }, .capture { name := "rest", kind := .collecting }]] [] [] [.param "rest"])) [.resolve "$deconstruct$0"])])] [.resolve "x", .resolve "rest"])
#guard obs case_collecting_binding_exact_list == "ok raw=S[1, L[2, 3]] n=2"

-- list-lone-collecting-assignment [lists]: *items = [1, 2, 3] \n items
def case_list_lone_collecting_assignment : Expr :=
  .algorithmExpr (alg [] [] [privateProp "$deconstruct$0" (alg [] [] [] [(.listLiteral [.num 1, .num 2, .num 3])]), privateProp "items" (alg [] [] [] [(.call (.algorithmExpr (algWithParameterPatterns [.unpacking [.capture { name := "items", kind := .collecting }]] [] [] [.param "items"])) [.resolve "$deconstruct$0"])])] [.resolve "items"])
#guard obs case_list_lone_collecting_assignment == "ok raw=L[1, 2, 3] n=1"

-- list-builtin-collection [lists]: count([1, 2, 3])
def case_list_builtin_collection : Expr :=
  .algorithmExpr (alg [] [] [] [(.call (.resolve "count") [(.listLiteral [.num 1, .num 2, .num 3])])])
#guard obs case_list_builtin_collection == "ok raw=3 n=1"

-- callable-argument-parameter-shadowing [access-boundaries]: A = q + 1 \n Add1(x) = x + 1 \n F(x) = Add1(A) \n  \n F(7)
def case_callable_argument_parameter_shadowing : Expr :=
  .algorithmExpr (alg [] [] [privateProp "A" (alg ["q"] [] [] [(.binary .add (.param "q") (.num 1))]), privateProp "Add1" (alg ["x"] [] [] [(.binary .add (.param "x") (.num 1))]), privateProp "F" (alg ["x"] [] [] [(.call (.resolve "Add1") [.resolve "A"])])] [(.call (.resolve "F") [.num 7])])
#guard obs case_callable_argument_parameter_shadowing == "err arity"

-- value-argument-parameter-shadowing [access-boundaries]: Inc(x) = x + 1 \n  \n Apply(f) = { \n     Inner(f) = f(2) \n     Inner(5) \n } \n  \n Apply(Inc)
def case_value_argument_parameter_shadowing : Expr :=
  .algorithmExpr (alg [] [] [privateProp "Inc" (alg ["x"] [] [] [(.binary .add (.param "x") (.num 1))]), privateProp "Apply" (alg ["f"] [] [privateProp "Inner" (alg ["f"] [] [] [(.call (.param "f") [.num 2])])] [(.call (.resolve "Inner") [.num 5])])] [(.call (.resolve "Apply") [.resolve "Inc"])])
#guard obs case_value_argument_parameter_shadowing == "err notAnAlgorithm"

-- value-parameter-shadowing-through-nested-scope [access-boundaries]: Inc(x) = x + 1 \n  \n Apply(f) = { \n     Inner(f) = { \n         Local(y) = f(y) \n         Local(2) \n     } \n     Inner(5) \n } \n  \n Apply(Inc)
def case_value_parameter_shadowing_through_nested_scope : Expr :=
  .algorithmExpr (alg [] [] [privateProp "Inc" (alg ["x"] [] [] [(.binary .add (.param "x") (.num 1))]), privateProp "Apply" (alg ["f"] [] [privateProp "Inner" (alg ["f"] [] [{ (privateLocalProp "Local" (.localCapturedAncestorParams ["f"]) (alg ["y"] [] [] [(.call (.param "f") [.param "y"])])) with requiredOwnerDepths := some [("f", some 0)] }] [(.call (.resolve "Local") [.num 2])])] [(.call (.resolve "Inner") [.num 5])])] [(.call (.resolve "Apply") [.resolve "Inc"])])
#guard obs case_value_parameter_shadowing_through_nested_scope == "err notAnAlgorithm"

-- value-binder-parameter-shadowing [conditionals]: Inc(x) = x + 1 \n  \n Apply(f) = { \n     Inner(0) = 0 \n     Inner(f) = f(2) \n     Inner(5) \n } \n  \n Apply(Inc)
def case_value_binder_parameter_shadowing : Expr :=
  .algorithmExpr (alg [] [] [privateProp "Inc" (alg ["x"] [] [] [(.binary .add (.param "x") (.num 1))]), privateProp "Apply" (alg ["f"] [] [privateProp "Inner" (.conditional none [] [⟨.litInt 0, (alg [] [] [] [.num 0])⟩, ⟨.bind "f", (alg [] [] [] [(.call (.param "f") [.num 2])])⟩])] [(.call (.resolve "Inner") [.num 5])])] [(.call (.resolve "Apply") [.resolve "Inc"])])
#guard obs case_value_binder_parameter_shadowing == "err notAnAlgorithm"

-- ancestor-callable-visible-without-same-named-parameter [access-boundaries]: Inc(x) = x + 1 \n  \n Apply(f) = { \n     Inner(x) = f(x) \n     Inner(5) \n } \n  \n Apply(Inc)
def case_ancestor_callable_visible_without_same_named_parameter : Expr :=
  .algorithmExpr (alg [] [] [privateProp "Inc" (alg ["x"] [] [] [(.binary .add (.param "x") (.num 1))]), privateProp "Apply" (alg ["f"] [] [{ (privateLocalProp "Inner" (.localCapturedAncestorParams ["f"]) (alg ["x"] [] [] [(.call (.param "f") [.param "x"])])) with requiredOwnerDepths := some [("f", some 0)] }] [(.call (.resolve "Inner") [.num 5])])] [(.call (.resolve "Apply") [.resolve "Inc"])])
#guard obs case_ancestor_callable_visible_without_same_named_parameter == "ok raw=6 n=1"

-- forwarded-parameter-leaves-an-opened-reference [name-resolution]: Lib = { public v = 99 } \n Outer = { \n     Inner = { open Lib \n         v \n     } \n     Need = v \n     Inner + Need \n } \n Outer(7)
def case_forwarded_parameter_leaves_an_opened_reference : Expr :=
  .algorithmExpr (alg [] [] [privateProp "Lib" (alg [] [] [publicProp "v" (alg [] [] [] [.num 99])] []), privateProp "Outer" (alg ["v"] [] [privateProp "Inner" (.alias none [.resolve "Lib"] [] (.resolve "v") none false), privateProp "Need" (alg ["v"] [] [] [.param "v"])] [(.binary .add (.resolve "Inner") (.call (.resolve "Need") [.param "v"]))])] [(.call (.resolve "Outer") [.num 7])])
#guard obs case_forwarded_parameter_leaves_an_opened_reference == "ok raw=106 n=1"

-- forwarding-reuses-a-captured-ancestor-parameter [name-resolution]: A = y + 1 \n F(y) = { \n     G = y * 1000 + A \n     H(y) = G \n     H(100) \n } \n F(3)
def case_forwarding_reuses_a_captured_ancestor_parameter : Expr :=
  .algorithmExpr (alg [] [] [privateProp "A" (alg ["y"] [] [] [(.binary .add (.param "y") (.num 1))]), privateProp "F" (alg ["y"] [] [{ (privateLocalProp "G" (.localCapturedAncestorParams ["y"]) (alg [] [] [] [(.binary .add (.binary .mul (.param "y") (.num 1000)) (.call (.resolve "A") [.param "y"]))])) with requiredOwnerDepths := some [("y", some 0)] }, { (privateLocalProp "H" (.localCapturedAncestorParams ["y"]) (alg ["y"] [] [] [.resolve "G"])) with requiredOwnerDepths := some [("y", some 0)] }] [(.call (.resolve "H") [.num 100])])] [(.call (.resolve "F") [.num 3])])
#guard obs case_forwarding_reuses_a_captured_ancestor_parameter == "ok raw=3004 n=1"

-- forwarding-never-supplies-a-property-an-open-or-a-builtin [name-resolution]: v = 99 \n Need(v) = v \n Outer = Need + 1 \n Outer(7)
def case_forwarding_never_supplies_a_property_an_open_or_a_builtin : Expr :=
  .algorithmExpr (alg [] [] [privateProp "v" (alg [] [] [] [.num 99]), privateProp "Outer" (alg ["v"] [] [] [(.binary .add (.call (.resolve "Need") [.param "v"]) (.num 1))]), privateProp "Need" (alg ["v"] [] [] [.param "v"])] [(.call (.resolve "Outer") [.num 7])])
#guard obs case_forwarding_never_supplies_a_property_an_open_or_a_builtin == "ok raw=8 n=1"

-- forwarding-reused-binding-kind-preserves-values [name-resolution]: Target(tag, *items) = items \n Collected(tag, *items) = { \n     G(q) = [Target][0] \n     G(99) \n } \n Fixed(tag, items) = { \n     G(q) = [Target][0] \n     G(99) \n } \n Head(x, *rest) = x + rest.count \n Partial(x) = { \n     H = [Head][0] \n     [H, H(10, 20)] \n } \n [Collected(0, (1, 2), [3], ()), Fixed(0, [(1, 2), [3], ()]), Partial(4)]
def case_forwarding_reused_binding_kind_preserves_values : Expr :=
  .algorithmExpr (alg [] [] [privateProp "Target" (algWithParameters [{ name := "tag" }, { name := "items", kind := .collecting }] [] [] [.param "items"]), privateProp "Collected" (algWithParameters [{ name := "tag" }, { name := "items", kind := .collecting }] [] [{ (privateLocalProp "G" (.localCapturedAncestorParams ["items", "tag"]) (alg ["q"] [] [] [(.index (.listLiteral [(.call (.resolve "Target") [.param "tag", (.sequenceSpread (.param "items"))])]) [.num 0])])) with requiredOwnerDepths := some [("items", some 0), ("tag", some 0)] }] [(.call (.resolve "G") [.num 99])]), privateProp "Fixed" (alg ["tag", "items"] [] [{ (privateLocalProp "G" (.localCapturedAncestorParams ["items", "tag"]) (alg ["q"] [] [] [(.index (.listLiteral [(.call (.resolve "Target") [.param "tag", .param "items"])]) [.num 0])])) with requiredOwnerDepths := some [("items", some 0), ("tag", some 0)] }] [(.call (.resolve "G") [.num 99])]), privateProp "Head" (algWithParameters [{ name := "x" }, { name := "rest", kind := .collecting }] [] [] [(.binary .add (.param "x") (.dotCall (.param "rest") "count" none))]), privateProp "Partial" (alg ["x"] [] [{ (privateLocalProp "H" (.localCapturedAncestorParams ["x"]) (algWithParameters [{ name := "rest", kind := .collecting }] [] [] [(.index (.listLiteral [(.call (.resolve "Head") [.param "x", (.sequenceSpread (.param "rest"))])]) [.num 0])])) with requiredOwnerDepths := some [("x", some 0)] }] [(.listLiteral [.resolve "H", (.call (.resolve "H") [.num 10, .num 20])])])] [(.listLiteral [(.call (.resolve "Collected") [.num 0, (.capture [.num 1, .num 2]), (.listLiteral [.num 3]), .emptySequence]), (.call (.resolve "Fixed") [.num 0, (.listLiteral [(.capture [.num 1, .num 2]), (.listLiteral [.num 3]), .emptySequence])]), (.call (.resolve "Partial") [.num 4])])])
#guard obs case_forwarding_reused_binding_kind_preserves_values == "ok raw=L[L[S[1, 2], L[3], S[]], L[L[S[1, 2], L[3], S[]]], L[4, 6]] n=1"

-- ownership-captured-parameter-beats-outer-property [name-resolution]: v = 99 \n Outer(v) = { \n     Inner = v + 1 \n     Inner \n } \n Outer(7)
def case_ownership_captured_parameter_beats_outer_property : Expr :=
  .algorithmExpr (alg [] [] [privateProp "v" (alg [] [] [] [.num 99]), privateProp "Outer" (alg ["v"] [] [{ (privateLocalProp "Inner" (.localCapturedAncestorParams ["v"]) (alg [] [] [] [(.binary .add (.param "v") (.num 1))])) with requiredOwnerDepths := some [("v", some 0)] }] [.resolve "Inner"])] [(.call (.resolve "Outer") [.num 7])])
#guard obs case_ownership_captured_parameter_beats_outer_property == "ok raw=8 n=1"

-- ownership-nearest-enclosing-parameter-wins [name-resolution]: v = 99 \n Outer(v) = { \n     Mid(v) = { \n         Inner = v + 1 \n         Inner \n     } \n     Mid(7) \n } \n Outer(20)
def case_ownership_nearest_enclosing_parameter_wins : Expr :=
  .algorithmExpr (alg [] [] [privateProp "v" (alg [] [] [] [.num 99]), privateProp "Outer" (alg ["v"] [] [privateProp "Mid" (alg ["v"] [] [{ (privateLocalProp "Inner" (.localCapturedAncestorParams ["v"]) (alg [] [] [] [(.binary .add (.param "v") (.num 1))])) with requiredOwnerDepths := some [("v", some 0)] }] [.resolve "Inner"])] [(.call (.resolve "Mid") [.num 7])])] [(.call (.resolve "Outer") [.num 20])])
#guard obs case_ownership_nearest_enclosing_parameter_wins == "ok raw=8 n=1"

-- ownership-nearest-property-declaration-wins [name-resolution]: P = 1 \n Mid = { \n     P = 2 \n     Leaf = P \n     Leaf \n } \n Mid
def case_ownership_nearest_property_declaration_wins : Expr :=
  .algorithmExpr (alg [] [] [privateProp "P" (alg [] [] [] [.num 1]), privateProp "Mid" (.alias none [] [privateProp "P" (alg [] [] [] [.num 2]), privateProp "Leaf" (.alias none [] [] (.resolve "P"))] (.resolve "Leaf") none false)] [.resolve "Mid"])
#guard obs case_ownership_nearest_property_declaration_wins == "ok raw=2 n=1"

-- ownership-parameter-beats-prelude-alias [name-resolution]: Outer(pi) = { \n     Inner = pi + 1 \n     Inner \n } \n Outer(7)
def case_ownership_parameter_beats_prelude_alias : Expr :=
  .algorithmExpr (alg [] [] [privateProp "Outer" (alg ["pi"] [] [{ (privateLocalProp "Inner" (.localCapturedAncestorParams ["pi"]) (alg [] [] [] [(.binary .add (.param "pi") (.num 1))])) with requiredOwnerDepths := some [("pi", some 0)] }] [.resolve "Inner"])] [(.call (.resolve "Outer") [.num 7])])
#guard obs case_ownership_parameter_beats_prelude_alias == "ok raw=8 n=1"

-- ownership-parameter-beats-opened-name [name-resolution]: Lib = { \n     public v = 99 \n } \n Outer(v) = { \n     open Lib \n     Inner = v + 1 \n     Inner \n } \n Outer(7)
def case_ownership_parameter_beats_opened_name : Expr :=
  .algorithmExpr (alg [] [] [privateProp "Lib" (alg [] [] [publicProp "v" (alg [] [] [] [.num 99])] []), privateProp "Outer" (alg ["v"] [.resolve "Lib"] [{ (privateLocalProp "Inner" (.localCapturedAncestorParams ["v"]) (alg [] [] [] [(.binary .add (.param "v") (.num 1))])) with requiredOwnerDepths := some [("v", some 0)] }] [.resolve "Inner"])] [(.call (.resolve "Outer") [.num 7])])
#guard obs case_ownership_parameter_beats_opened_name == "ok raw=8 n=1"

-- clause-family-nested-in-branch-body-binds-its-own-binders [conditionals]: n = 99 \n F(0) = { \n   G(0) = 'zero' \n   G(n) = n \n   G(5) \n } \n F(k) = k \n  \n F(0)
def case_clause_family_nested_in_branch_body_binds_its_own_binders : Expr :=
  .algorithmExpr (alg [] [] [privateProp "n" (alg [] [] [] [.num 99]), privateProp "F" (.conditional none [] [⟨.litInt 0, (alg [] [] [privateProp "G" (.conditional none [] [⟨.litInt 0, (alg [] [] [] [.stringLiteral "zero"])⟩, ⟨.bind "n", (alg [] [] [] [.param "n"])⟩])] [(.call (.resolve "G") [.num 5])])⟩, ⟨.bind "k", (alg [] [] [] [.param "k"])⟩])] [(.call (.resolve "F") [.num 0])])
#guard obs case_clause_family_nested_in_branch_body_binds_its_own_binders == "ok raw=5 n=1"

-- conditional-branch-pattern-is-a-closed-input-specification [conditionals]: A = x + 1 \n F(0) = A + 0 \n F(n) = n \n  \n F(0)
def case_conditional_branch_pattern_is_a_closed_input_specification : Expr :=
  .algorithmExpr (alg [] [] [privateProp "A" (alg ["x"] [] [] [(.binary .add (.param "x") (.num 1))]), privateProp "F" (.conditional none [] [⟨.litInt 0, (alg [] [] [] [(.binary .add (.resolve "A") (.num 0))])⟩, ⟨.bind "n", (alg [] [] [] [.param "n"])⟩])] [(.call (.resolve "F") [.num 0])])
#guard obs case_conditional_branch_pattern_is_a_closed_input_specification == "err arity"

-- conditional-branch-inline-open-exposes-members-to-the-branch [conditionals]: F(0) = { \n   open { \n     public Helper = 5 \n   } \n   Helper \n } \n F(n) = n \n  \n F(0)
def case_conditional_branch_inline_open_exposes_members_to_the_branch : Expr :=
  .algorithmExpr (alg [] [] [privateProp "F" (.conditional none [] [⟨.litInt 0, (alg [] [(.algorithmExpr (alg [] [] [publicProp "Helper" (alg [] [] [] [.num 5])] []))] [] [.resolve "Helper"])⟩, ⟨.bind "n", (alg [] [] [] [.param "n"])⟩])] [(.call (.resolve "F") [.num 0])])
#guard obs case_conditional_branch_inline_open_exposes_members_to_the_branch == "ok raw=5 n=1"

-- conditional-branch-inline-open-does-not-shadow-an-enclosing-open-in-sibling-branches [conditionals]: open Lib \n Lib = { \n   public Helper = 7 \n } \n F(0) = { \n   open { \n     public Helper = 5 \n   } \n   Helper \n } \n F(1) = Helper \n F(n) = n \n  \n F(0), F(1), F(2)
def case_conditional_branch_inline_open_does_not_shadow_an_enclosing_open_in_sibling_branches : Expr :=
  .algorithmExpr (alg [] [.resolve "Lib"] [privateProp "Lib" (alg [] [] [publicProp "Helper" (alg [] [] [] [.num 7])] []), privateProp "F" (.conditional none [] [⟨.litInt 0, (alg [] [(.algorithmExpr (alg [] [] [publicProp "Helper" (alg [] [] [] [.num 5])] []))] [] [.resolve "Helper"])⟩, ⟨.litInt 1, (alg [] [] [] [.resolve "Helper"])⟩, ⟨.bind "n", (alg [] [] [] [.param "n"])⟩])] [(.call (.resolve "F") [.num 0]), (.call (.resolve "F") [.num 1]), (.call (.resolve "F") [.num 2])])
#guard obs case_conditional_branch_inline_open_does_not_shadow_an_enclosing_open_in_sibling_branches == "ok raw=S[5, 7, 2] n=3"

-- conditional-branch-local-library-is-openable-within-the-branch [conditionals]: F(0) = { \n   Lib = { \n     public X = 1 \n   } \n   G = { \n     open Lib \n     X \n   } \n   G \n } \n F(n) = n \n  \n F(0)
def case_conditional_branch_local_library_is_openable_within_the_branch : Expr :=
  .algorithmExpr (alg [] [] [privateProp "F" (.conditional none [] [⟨.litInt 0, (alg [] [] [privateProp "Lib" (alg [] [] [publicProp "X" (alg [] [] [] [.num 1])] []), privateProp "G" (.alias none [.resolve "Lib"] [] (.resolve "X") none false)] [.resolve "G"])⟩, ⟨.bind "n", (alg [] [] [] [.param "n"])⟩])] [(.call (.resolve "F") [.num 0])])
#guard obs case_conditional_branch_local_library_is_openable_within_the_branch == "ok raw=1 n=1"

-- builtin-callable-is-an-ordinary-prelude-binding [name-resolution]: if(x) = x + 1 \n  \n if(7) \n 7.if \n if((7)*)
def case_builtin_callable_is_an_ordinary_prelude_binding : Expr :=
  .algorithmExpr (alg [] [] [privateProp "if" (alg ["x"] [] [] [(.binary .add (.param "x") (.num 1))])] [(.call (.resolve "if") [.num 7]), (.dotCall (.num 7) "if" none), (.call (.resolve "if") [(.sequenceSpread (.num 7))])])
#guard obs case_builtin_callable_is_an_ordinary_prelude_binding == "ok raw=S[8, 8, 8] n=3"

-- no-arity-based-callable-selection [name-resolution]: if(x) = x + 1 \n  \n if(true, 2, 3)
def case_no_arity_based_callable_selection : Expr :=
  .algorithmExpr (alg [] [] [privateProp "if" (alg ["x"] [] [] [(.binary .add (.param "x") (.num 1))])] [(.call (.resolve "if") [.boolLiteral true, .num 2, .num 3])])
#guard obs case_no_arity_based_callable_selection == "err arity"

-- if-composition-forms-agree [conditionals]: Cond = true \n Branches = (10, 20) \n Apply3(f, a, b, c) = f(a, b, c) \n  \n if(Cond, 10, 20) \n Cond.if(10, 20) \n if(Cond, Branches*) \n Cond.if(Branches*) \n Apply3(if, Cond, 10, 20)
def case_if_composition_forms_agree : Expr :=
  .algorithmExpr (alg [] [] [privateProp "Cond" (alg [] [] [] [.boolLiteral true]), privateProp "Branches" (alg [] [] [] [(.capture [.num 10, .num 20])]), privateProp "Apply3" (alg ["f", "a", "b", "c"] [] [] [(.call (.param "f") [.param "a", .param "b", .param "c"])])] [(.call (.resolve "if") [.resolve "Cond", .num 10, .num 20]), (.dotCall (.resolve "Cond") "if" (some [.num 10, .num 20])), (.call (.resolve "if") [.resolve "Cond", (.sequenceSpread (.resolve "Branches"))]), (.dotCall (.resolve "Cond") "if" (some [(.sequenceSpread (.resolve "Branches"))])), (.call (.resolve "Apply3") [.resolve "if", .resolve "Cond", .num 10, .num 20])])
#guard obs case_if_composition_forms_agree == "ok raw=S[10, 10, 10, 10, 10] n=5"

-- if-arity-is-uniform-across-spellings [conditionals]: if(true, 2)
def case_if_arity_is_uniform_across_spellings : Expr :=
  .algorithmExpr (alg [] [] [] [(.call (.resolve "if") [.boolLiteral true, .num 2])])
#guard obs case_if_arity_is_uniform_across_spellings == "err arity"

-- if-laziness-follows-the-resolved-identity [conditionals]: Boom = 1 / 0 \n  \n if(true, 10, Boom) \n false.if(Boom, 20)
def case_if_laziness_follows_the_resolved_identity : Expr :=
  .algorithmExpr (alg [] [] [privateProp "Boom" (alg [] [] [] [(.binary .div (.num 1) (.num 0))])] [(.call (.resolve "if") [.boolLiteral true, .num 10, .resolve "Boom"]), (.dotCall (.boolLiteral false) "if" (some [.resolve "Boom", .num 20]))])
#guard obs case_if_laziness_follows_the_resolved_identity == "ok raw=S[10, 20] n=2"

-- lazy-slot-demand-is-the-ordinary-zero-argument-demand [conditionals]: Inc(x) = x + 1 \n Probe(u) = if(true, Inc, 0) \n Probe(0)
def case_lazy_slot_demand_is_the_ordinary_zero_argument_demand : Expr :=
  .algorithmExpr (alg [] [] [privateProp "Inc" (alg ["x"] [] [] [(.binary .add (.param "x") (.num 1))]), privateProp "Probe" (alg ["u"] [] [] [(.call (.resolve "if") [.boolLiteral true, .resolve "Inc", .num 0])])] [(.call (.resolve "Probe") [.num 0])])
#guard obs case_lazy_slot_demand_is_the_ordinary_zero_argument_demand == "err arity"

-- lazy-slot-demand-covers-every-builtin-value-slot [collection-builtins]: Inc(x) = x + 1 \n Step(s) = s + 1 \n Probe(u) = repeat(Step(0), Inc) \n Probe(0)
def case_lazy_slot_demand_covers_every_builtin_value_slot : Expr :=
  .algorithmExpr (alg [] [] [privateProp "Inc" (alg ["x"] [] [] [(.binary .add (.param "x") (.num 1))]), privateProp "Step" (alg ["s"] [] [] [(.binary .add (.param "s") (.num 1))]), privateProp "Probe" (alg ["u"] [] [] [(.call (.resolve "repeat") [(.call (.resolve "Step") [.num 0]), .resolve "Inc"])])] [(.call (.resolve "Probe") [.num 0])])
#guard obs case_lazy_slot_demand_covers_every_builtin_value_slot == "err arity"

-- dot-string-receiver-is-a-zero-argument-value-demand [strings]: Inc(x) = x + 1 \n Probe(u) = Inc.string \n Probe(0)
def case_dot_string_receiver_is_a_zero_argument_value_demand : Expr :=
  .algorithmExpr (alg [] [] [privateProp "Inc" (alg ["x"] [] [] [(.binary .add (.param "x") (.num 1))]), privateProp "Probe" (alg ["u"] [] [] [(.dotCall (.resolve "Inc") "string" none)])] [(.call (.resolve "Probe") [.num 0])])
#guard obs case_dot_string_receiver_is_a_zero_argument_value_demand == "err arity"

-- dot-string-parameter-receiver-reports-the-written-argument [strings]: Show(v) = v.string \n Show({ x + 1 })
def case_dot_string_parameter_receiver_reports_the_written_argument : Expr :=
  .algorithmExpr (alg [] [] [privateProp "Show" (alg ["v"] [] [] [(.dotCall (.param "v") "string" none)])] [(.call (.resolve "Show") [(.algorithmExpr (alg ["x"] [] [] [(.binary .add (.param "x") (.num 1))]))])])
#guard obs case_dot_string_parameter_receiver_reports_the_written_argument == "err unresolvedImplicitParams"

-- zero-argument-demand-follows-actual-call-arity [variadic-calls]: Only(*xs) = xs \n Only
def case_zero_argument_demand_follows_actual_call_arity : Expr :=
  .algorithmExpr (alg [] [] [privateProp "Only" (algWithParameters [{ name := "xs", kind := .collecting }] [] [] [.param "xs"])] [.resolve "Only"])
#guard obs case_zero_argument_demand_follows_actual_call_arity == "ok raw=L[] n=1"

-- zero-argument-callable-name-is-read-not-lifted [variadic-calls]: Cnt(*xs) = xs.count \n Pair(*xs) = 10, 20 \n Alias = Cnt \n Twice(*items) = Cnt + Cnt \n  \n Cnt + 1, [Cnt], Cnt == Cnt, Pair[1] \n Alias, Alias() \n Twice(1, 2, 3)
def case_zero_argument_callable_name_is_read_not_lifted : Expr :=
  .algorithmExpr (alg [] [] [privateProp "Alias" (.alias none [] [] (.resolve "Cnt")), privateProp "Cnt" (algWithParameters [{ name := "xs", kind := .collecting }] [] [] [(.dotCall (.param "xs") "count" none)]), privateProp "Pair" (algWithParameters [{ name := "xs", kind := .collecting }] [] [] [.num 10, .num 20]), privateProp "Twice" (algWithParameters [{ name := "items", kind := .collecting }] [] [] [(.binary .add (.resolve "Cnt") (.resolve "Cnt"))])] [(.binary .add (.resolve "Cnt") (.num 1)), (.listLiteral [.resolve "Cnt"]), (.comparison (.resolve "Cnt") [{ op := .eq, operand := (.resolve "Cnt") }]), (.index (.resolve "Pair") [.num 1]), .resolve "Alias", (.call (.resolve "Alias") []), (.call (.resolve "Twice") [.num 1, .num 2, .num 3])])
#guard obs case_zero_argument_callable_name_is_read_not_lifted == "ok raw=S[1, L[0], true, 20, 0, 0, 0] n=7"

-- same-arity-user-if-keeps-user-identity [name-resolution]: if(a, b, c) = a + b + c \n if(1, 10, 20) \n 1.if(10, 20)
def case_same_arity_user_if_keeps_user_identity : Expr :=
  .algorithmExpr (alg [] [] [privateProp "if" (alg ["a", "b", "c"] [] [] [(.binary .add (.binary .add (.param "a") (.param "b")) (.param "c"))])] [(.call (.resolve "if") [.num 1, .num 10, .num 20]), (.dotCall (.num 1) "if" (some [.num 10, .num 20]))])
#guard obs case_same_arity_user_if_keeps_user_identity == "ok raw=S[31, 31] n=2"

-- parameter-named-if-carries-the-supplied-callable [name-resolution]: Apply(if, x) = { Inner = if(x) \n  Inner } \n Inc(x) = x + 1 \n Apply(Inc, 7)
def case_parameter_named_if_carries_the_supplied_callable : Expr :=
  .algorithmExpr (alg [] [] [privateProp "Apply" (alg ["if", "x"] [] [{ (privateLocalProp "Inner" (.localCapturedAncestorParams ["if", "x"]) (alg [] [] [] [(.call (.param "if") [.param "x"])])) with requiredOwnerDepths := some [("if", some 0), ("x", some 0)] }] [.resolve "Inner"]), privateProp "Inc" (alg ["x"] [] [] [(.binary .add (.param "x") (.num 1))])] [(.call (.resolve "Apply") [.resolve "Inc", .num 7])])
#guard obs case_parameter_named_if_carries_the_supplied_callable == "ok raw=8 n=1"

-- if-spread-builds-values-before-branch-selection [conditionals]: Risky = (10, 1 / 0) \n if(true, Risky*)
def case_if_spread_builds_values_before_branch_selection : Expr :=
  .algorithmExpr (alg [] [] [privateProp "Risky" (alg [] [] [] [(.capture [.num 10, (.binary .div (.num 1) (.num 0))])])] [(.call (.resolve "if") [.boolLiteral true, (.sequenceSpread (.resolve "Risky"))])])
#guard obs case_if_spread_builds_values_before_branch_selection == "err div0"

#guard cacheEntries case_if_spread_builds_values_before_branch_selection "Risky" == some 0
#guard cacheTotal case_if_spread_builds_values_before_branch_selection == some 0
-- dot-string-intrinsic-rejects-arguments [strings]: A = 42 \n A.string(1)
def case_dot_string_intrinsic_rejects_arguments : Expr :=
  .algorithmExpr (alg [] [] [privateProp "A" (alg [] [] [] [.num 42])] [(.dotCall (.resolve "A") "string" (some [.num 1]))])
#guard obs case_dot_string_intrinsic_rejects_arguments == "err arity"

-- grace-in-redundant-group-is-grace-on-the-name [name-resolution]: V(x) = x * 2 \n F = b + (~a).V \n F(5, 1)
def case_grace_in_redundant_group_is_grace_on_the_name : Expr :=
  .algorithmExpr (alg [] [] [privateProp "F" (alg ["a", "b"] [] [] [(.binary .add (.param "b") (.dotCall (.param "a") "V" none))]), privateProp "V" (alg ["x"] [] [] [(.binary .mul (.param "x") (.num 2))])] [(.call (.resolve "F") [.num 5, .num 1])])
#guard obs case_grace_in_redundant_group_is_grace_on_the_name == "ok raw=11 n=1"

-- string-single-quoted-text-is-raw [strings]: '{x}' \n 'C:\temp' \n 'say "hi"'
def case_string_single_quoted_text_is_raw : Expr :=
  .algorithmExpr (alg [] [] [] [.stringLiteral "{x}", .stringLiteral "C:\\temp", .stringLiteral "say \"hi\""])
#guard obs case_string_single_quoted_text_is_raw == "ok raw=S['{x}', 'C:\\temp', 'say \"hi\"'] n=3"

-- string-literal-pattern-selects-a-clause [strings]: Greeting('en') = 'Hello' \n Greeting('lv') = 'Sveiki' \n Greeting(x) = '?' \n  \n Greeting('lv') \n Greeting('de') \n Greeting(5)
def case_string_literal_pattern_selects_a_clause : Expr :=
  .algorithmExpr (alg [] [] [privateProp "Greeting" (.conditional none [] [⟨.litString "en", (alg [] [] [] [.stringLiteral "Hello"])⟩, ⟨.litString "lv", (alg [] [] [] [.stringLiteral "Sveiki"])⟩, ⟨.bind "x", (alg [] [] [] [.stringLiteral "?"])⟩])] [(.call (.resolve "Greeting") [.stringLiteral "lv"]), (.call (.resolve "Greeting") [.stringLiteral "de"]), (.call (.resolve "Greeting") [.num 5])])
#guard obs case_string_literal_pattern_selects_a_clause == "ok raw=S['Sveiki', '?', '?'] n=3"

-- string-and-number-stay-separate-items [strings]: Total = 3 + 8 \n 'Total', Total \n ['a', 1, 'b']
def case_string_and_number_stay_separate_items : Expr :=
  .algorithmExpr (alg [] [] [privateProp "Total" (alg [] [] [] [(.binary .add (.num 3) (.num 8))])] [.stringLiteral "Total", .resolve "Total", (.listLiteral [.stringLiteral "a", .num 1, .stringLiteral "b"])])
#guard obs case_string_and_number_stay_separate_items == "ok raw=S['Total', 11, L['a', 1, 'b']] n=3"

-- meta-capture-invokes-the-original-call [name-resolution]: Square(x) = x * x \n Capture(meta operation) = operation \n R = Capture(Square(5)) \n  \n R.Invoke() \n R.Invoke()
def case_meta_capture_invokes_the_original_call : Expr :=
  .algorithmExpr (alg [] [] [privateProp "R" (alg [] [] [] [(.call (.resolve "Capture") [(.call (.resolve "Square") [.num 5])])]), privateProp "Square" (alg ["x"] [] [] [(.binary .mul (.param "x") (.param "x"))]), privateProp "Capture" (algWithParameters [{ name := "operation", kind := .metaRef }] [] [] [.param "operation"])] [(.dotCall (.resolve "R") "Invoke" (some [])), (.dotCall (.resolve "R") "Invoke" (some []))])
#guard obs case_meta_capture_invokes_the_original_call == "ok raw=S[25, 25] n=2"

-- meta-capture-sees-through-forwarding-and-value [name-resolution]: Square(x) = x * x \n Capture(meta op) = op \n Fwd(y) = Capture(y) \n Use(v) = v + Fwd(v).Invoke() \n  \n Use(Square(3))
def case_meta_capture_sees_through_forwarding_and_value : Expr :=
  .algorithmExpr (alg [] [] [privateProp "Square" (alg ["x"] [] [] [(.binary .mul (.param "x") (.param "x"))]), privateProp "Capture" (algWithParameters [{ name := "op", kind := .metaRef }] [] [] [.param "op"]), privateProp "Fwd" (alg ["y"] [] [] [(.call (.resolve "Capture") [.param "y"])]), privateProp "Use" (alg ["v"] [] [] [(.binary .add (.param "v") (.dotCall (.call (.resolve "Fwd") [.param "v"]) "Invoke" (some [])))])] [(.call (.resolve "Use") [(.call (.resolve "Square") [.num 3])])])
#guard obs case_meta_capture_sees_through_forwarding_and_value == "ok raw=18 n=1"

-- meta-refuses-anything-but-a-written-call [errors]: Square(x) = x * x \n Capture(meta op) = op \n Y = Square(5) \n Capture(Y)
def case_meta_refuses_anything_but_a_written_call : Expr :=
  .algorithmExpr (alg [] [] [privateProp "Y" (alg [] [] [] [(.call (.resolve "Square") [.num 5])]), privateProp "Square" (alg ["x"] [] [] [(.binary .mul (.param "x") (.param "x"))]), privateProp "Capture" (algWithParameters [{ name := "op", kind := .metaRef }] [] [] [.param "op"])] [(.call (.resolve "Capture") [.resolve "Y"])])
#guard obs case_meta_refuses_anything_but_a_written_call == "err notAnAlgorithm"

-- invoke-needs-its-argument-list [errors]: Square(x) = x * x \n Capture(meta op) = op \n R = Capture(Square(5)) \n R.Invoke
def case_invoke_needs_its_argument_list : Expr :=
  .algorithmExpr (alg [] [] [privateProp "R" (alg [] [] [] [(.call (.resolve "Capture") [(.call (.resolve "Square") [.num 5])])]), privateProp "Square" (alg ["x"] [] [] [(.binary .mul (.param "x") (.param "x"))]), privateProp "Capture" (algWithParameters [{ name := "op", kind := .metaRef }] [] [] [.param "op"])] [(.dotCall (.resolve "R") "Invoke" none)])
#guard obs case_invoke_needs_its_argument_list == "err illegalInEval"

-- invoke-is-not-an-extension-call [name-resolution]: Invoke(r) = r + 1 \n Invoke(4)
def case_invoke_is_not_an_extension_call : Expr :=
  .algorithmExpr (alg [] [] [privateProp "Invoke" (alg ["r"] [] [] [(.binary .add (.param "r") (.num 1))])] [(.call (.resolve "Invoke") [.num 4])])
#guard obs case_invoke_is_not_an_extension_call == "ok raw=5 n=1"

-- call-reference-never-leaves-its-run [errors]: Square(x) = x * x \n Capture(meta op) = op \n Capture(Square(5))
def case_call_reference_never_leaves_its_run : Expr :=
  .algorithmExpr (alg [] [] [privateProp "Square" (alg ["x"] [] [] [(.binary .mul (.param "x") (.param "x"))]), privateProp "Capture" (algWithParameters [{ name := "op", kind := .metaRef }] [] [] [.param "op"])] [(.call (.resolve "Capture") [(.call (.resolve "Square") [.num 5])])])
#guard obs case_call_reference_never_leaves_its_run == "err type"

-- call-reference-arguments-view [name-resolution]: Add(x, y) = x + y \n Capture(meta op) = op \n R = Capture(Add(10, 20)) \n  \n R.Arguments.count \n R.Arguments[0] \n R.Arguments[1]
def case_call_reference_arguments_view : Expr :=
  .algorithmExpr (alg [] [] [privateProp "R" (alg [] [] [] [(.call (.resolve "Capture") [(.call (.resolve "Add") [.num 10, .num 20])])]), privateProp "Add" (alg ["x", "y"] [] [] [(.binary .add (.param "x") (.param "y"))]), privateProp "Capture" (algWithParameters [{ name := "op", kind := .metaRef }] [] [] [.param "op"])] [(.dotCall (.dotCall (.resolve "R") "Arguments" none) "count" none), (.index (.dotCall (.resolve "R") "Arguments" none) [.num 0]), (.index (.dotCall (.resolve "R") "Arguments" none) [.num 1])])
#guard obs case_call_reference_arguments_view == "ok raw=S[2, 10, 20] n=3"

-- arguments-spread-forwards-the-original-arguments [name-resolution]: Add(x, y) = x + y \n First(x, y) = x \n Capture(meta op) = op \n R = Capture(Add(5, 1 / 0)) \n  \n First(R.Arguments*)
def case_arguments_spread_forwards_the_original_arguments : Expr :=
  .algorithmExpr (alg [] [] [privateProp "R" (alg [] [] [] [(.call (.resolve "Capture") [(.call (.resolve "Add") [.num 5, (.binary .div (.num 1) (.num 0))])])]), privateProp "Add" (alg ["x", "y"] [] [] [(.binary .add (.param "x") (.param "y"))]), privateProp "First" (alg ["x", "y"] [] [] [.param "x"]), privateProp "Capture" (algWithParameters [{ name := "op", kind := .metaRef }] [] [] [.param "op"])] [(.call (.resolve "First") [(.sequenceSpread (.dotCall (.resolve "R") "Arguments" none))])])
#guard obs case_arguments_spread_forwards_the_original_arguments == "ok raw=5 n=1"

-- arguments-view-is-not-a-collection [errors]: Add(x, y) = x + y \n Capture(meta op) = op \n R = Capture(Add(10, 20)) \n [R.Arguments*]
def case_arguments_view_is_not_a_collection : Expr :=
  .algorithmExpr (alg [] [] [privateProp "R" (alg [] [] [] [(.call (.resolve "Capture") [(.call (.resolve "Add") [.num 10, .num 20])])]), privateProp "Add" (alg ["x", "y"] [] [] [(.binary .add (.param "x") (.param "y"))]), privateProp "Capture" (algWithParameters [{ name := "op", kind := .metaRef }] [] [] [.param "op"])] [(.listLiteral [(.sequenceSpread (.dotCall (.resolve "R") "Arguments" none))])])
#guard obs case_arguments_view_is_not_a_collection == "err type"

-- arguments-is-not-an-extension-call [name-resolution]: Arguments(r) = r + 1 \n Arguments(4)
def case_arguments_is_not_an_extension_call : Expr :=
  .algorithmExpr (alg [] [] [privateProp "Arguments" (alg ["r"] [] [] [(.binary .add (.param "r") (.num 1))])] [(.call (.resolve "Arguments") [.num 4])])
#guard obs case_arguments_is_not_an_extension_call == "ok raw=5 n=1"

-- call-reference-algorithm-projection [name-resolution]: Square(x) = x * x \n Capture(meta op) = op \n R = Capture(Square(5)) \n  \n R.Algorithm(8) \n (R.Algorithm)(8) \n R.Invoke()
def case_call_reference_algorithm_projection : Expr :=
  .algorithmExpr (alg [] [] [privateProp "R" (alg [] [] [] [(.call (.resolve "Capture") [(.call (.resolve "Square") [.num 5])])]), privateProp "Square" (alg ["x"] [] [] [(.binary .mul (.param "x") (.param "x"))]), privateProp "Capture" (algWithParameters [{ name := "op", kind := .metaRef }] [] [] [.param "op"])] [(.dotCall (.resolve "R") "Algorithm" (some [.num 8])), (.call (.dotCall (.resolve "R") "Algorithm" none) [.num 8]), (.dotCall (.resolve "R") "Invoke" (some []))])
#guard obs case_call_reference_algorithm_projection == "ok raw=S[64, 64, 25] n=3"

-- call-reference-algorithm-loops [variadic-calls]: Step(x) = x + 1, x < 3 \n Loop(meta operation) = operation.Algorithm(operation.Arguments*).while \n  \n Step(0).Loop
def case_call_reference_algorithm_loops : Expr :=
  .algorithmExpr (alg [] [] [privateProp "Step" (alg ["x"] [] [] [(.binary .add (.param "x") (.num 1)), (.comparison (.param "x") [{ op := .lt, operand := (.num 3) }])]), privateProp "Loop" (algWithParameters [{ name := "operation", kind := .metaRef }] [] [] [(.dotCall (.dotCall (.param "operation") "Algorithm" (some [(.sequenceSpread (.dotCall (.param "operation") "Arguments" none))])) "while" none)])] [(.dotCall (.call (.resolve "Step") [.num 0]) "Loop" none)])
#guard obs case_call_reference_algorithm_loops == "ok raw=3 n=1"

-- algorithm-is-not-an-extension-call [name-resolution]: Algorithm(r) = r + 1 \n Algorithm(4)
def case_algorithm_is_not_an_extension_call : Expr :=
  .algorithmExpr (alg [] [] [privateProp "Algorithm" (alg ["r"] [] [] [(.binary .add (.param "r") (.num 1))])] [(.call (.resolve "Algorithm") [.num 4])])
#guard obs case_algorithm_is_not_an_extension_call == "ok raw=5 n=1"

-- algorithm-projection-cycle [errors]: Hold(g) = Capture(g(0)) \n Capture(meta op) = op \n R = Hold(R.Algorithm) \n R.Algorithm(1)
def case_algorithm_projection_cycle : Expr :=
  .algorithmExpr (alg [] [] [privateProp "R" (alg [] [] [] [(.call (.resolve "Hold") [(.dotCall (.resolve "R") "Algorithm" none)])]), privateProp "Hold" (alg ["g"] [] [] [(.call (.resolve "Capture") [(.call (.param "g") [.num 0])])]), privateProp "Capture" (algWithParameters [{ name := "op", kind := .metaRef }] [] [] [.param "op"])] [(.dotCall (.resolve "R") "Algorithm" (some [.num 1]))])
#guard obs case_algorithm_projection_cycle == "err demandCycle"

-- runtime-alias-of-a-parameter [name-resolution]: Square(x) = x * x \n Apply(f, x) = f(x) \n Use(f) = { \n     A = f \n     A(9), 2.A, Apply(A, 4) \n } \n  \n Use(Square)
def case_runtime_alias_of_a_parameter : Expr :=
  .algorithmExpr (alg [] [] [privateProp "Square" (alg ["x"] [] [] [(.binary .mul (.param "x") (.param "x"))]), privateProp "Apply" (alg ["f", "x"] [] [] [(.call (.param "f") [.param "x"])]), privateProp "Use" (alg ["f"] [] [{ (privateLocalProp "A" (.localCapturedAncestorParams ["f"]) (.alias none [] [] (.param "f"))) with requiredOwnerDepths := some [("f", some 0)] }] [(.call (.resolve "A") [.num 9]), (.dotCall (.num 2) "A" none), (.call (.resolve "Apply") [.resolve "A", .num 4])])] [(.call (.resolve "Use") [.resolve "Square"])])
#guard obs case_runtime_alias_of_a_parameter == "ok raw=S[81, 4, 16] n=1"

-- runtime-alias-of-a-projection [name-resolution]: Square(x) = x * x \n Capture(meta op) = op \n R = Capture(Square(5)) \n A = R.Algorithm \n B = A \n  \n A(9) \n B(3) \n [1, 2].map(A)
def case_runtime_alias_of_a_projection : Expr :=
  .algorithmExpr (alg [] [] [privateProp "R" (alg [] [] [] [(.call (.resolve "Capture") [(.call (.resolve "Square") [.num 5])])]), privateProp "A" (.alias none [] [] ((.dotCall (.resolve "R") "Algorithm" none))), privateProp "B" (.alias none [] [] (.resolve "A")), privateProp "Square" (alg ["x"] [] [] [(.binary .mul (.param "x") (.param "x"))]), privateProp "Capture" (algWithParameters [{ name := "op", kind := .metaRef }] [] [] [.param "op"])] [(.call (.resolve "A") [.num 9]), (.call (.resolve "B") [.num 3]), (.dotCall (.listLiteral [.num 1, .num 2]) "map" (some [.resolve "A"]))])
#guard obs case_runtime_alias_of_a_projection == "ok raw=S[81, 9, L[1, 4]] n=3"

-- runtime-alias-of-a-parameter-member [name-resolution]: G(o) = o + 100 \n Box = { G(x) = x * 10 } \n Use(b) = { \n     A = b.G \n     A(3) \n } \n  \n Use(Box)
def case_runtime_alias_of_a_parameter_member : Expr :=
  .algorithmExpr (alg [] [] [privateProp "Box" (alg [] [] [privateProp "G" (alg ["x"] [] [] [(.binary .mul (.param "x") (.num 10))])] []), privateProp "G" (alg ["o"] [] [] [(.binary .add (.param "o") (.num 100))]), privateProp "Use" (alg ["b"] [] [{ (privateLocalProp "A" (.localCapturedAncestorParams ["b"]) (.alias none [] [] ((.dotCall (.param "b") "G" none)))) with requiredOwnerDepths := some [("b", some 0)] }] [(.call (.resolve "A") [.num 3])])] [(.call (.resolve "Use") [.resolve "Box"])])
#guard obs case_runtime_alias_of_a_parameter_member == "ok raw=30 n=1"

-- runtime-alias-transport-reads-the-target-members [access-boundaries]: Lib(*xs) = { \n     public K = 99 \n     0 \n } \n K(v) = 7 \n Navigate(f) = f.K \n Use(f) = { \n     A = f \n     Navigate(A), A.K \n } \n  \n Use(Lib)
def case_runtime_alias_transport_reads_the_target_members : Expr :=
  .algorithmExpr (alg [] [] [privateProp "Lib" (algWithParameters [{ name := "xs", kind := .collecting }] [] [publicProp "K" (alg [] [] [] [.num 99])] [.num 0]), privateProp "K" (alg ["v"] [] [] [.num 7]), privateProp "Navigate" (alg ["f"] [] [] [(.dotCall (.param "f") "K" none)]), privateProp "Use" (alg ["f"] [] [{ (privateLocalProp "A" (.localCapturedAncestorParams ["f"]) (.alias none [] [] (.param "f"))) with requiredOwnerDepths := some [("f", some 0)] }] [(.call (.resolve "Navigate") [.resolve "A"]), (.dotCall (.resolve "A") "K" none)])] [(.call (.resolve "Use") [.resolve "Lib"])])
#guard obs case_runtime_alias_transport_reads_the_target_members == "ok raw=S[99, 99] n=1"

-- runtime-alias-namespace-of-its-own-declarations [access-boundaries]: Outer(n) = { \n     Lib = { public X = 10 \n     n } \n     P = { open Lib \n     X } \n     P + Lib \n } \n  \n Outer(1)
def case_runtime_alias_namespace_of_its_own_declarations : Expr :=
  .algorithmExpr (alg [] [] [privateProp "Outer" (alg ["n"] [] [{ (privateLocalProp "Lib" (.localCapturedAncestorParams ["n"]) (.alias none [] [publicProp "X" (alg [] [] [] [.num 10])] (.param "n") none false)) with requiredOwnerDepths := some [("n", some 0)] }, privateProp "P" (.alias none [.resolve "Lib"] [] (.resolve "X") none false)] [(.binary .add (.resolve "P") (.resolve "Lib"))])] [(.call (.resolve "Outer") [.num 1])])
#guard obs case_runtime_alias_namespace_of_its_own_declarations == "ok raw=11 n=1"

-- runtime-alias-failure-is-not-absence [errors]: R = 5 \n A = R.Algorithm \n  \n A(9)
def case_runtime_alias_failure_is_not_absence : Expr :=
  .algorithmExpr (alg [] [] [privateProp "R" (alg [] [] [] [.num 5]), privateProp "A" (.alias none [] [] ((.dotCall (.resolve "R") "Algorithm" none)))] [(.call (.resolve "A") [.num 9])])
#guard obs case_runtime_alias_failure_is_not_absence == "err type"

-- runtime-alias-cycle [errors]: Capture(meta op) = op \n A = R.Algorithm \n R = Capture(A(1)) \n  \n A(2)
def case_runtime_alias_cycle : Expr :=
  .algorithmExpr (alg [] [] [privateProp "A" (.alias none [] [] ((.dotCall (.resolve "R") "Algorithm" none))), privateProp "R" (alg [] [] [] [(.call (.resolve "Capture") [(.call (.resolve "A") [.num 1])])]), privateProp "Capture" (algWithParameters [{ name := "op", kind := .metaRef }] [] [] [.param "op"])] [(.call (.resolve "A") [.num 2])])
#guard obs case_runtime_alias_cycle == "err demandCycle"

-- runtime-alias-cell-read-and-path-share-one-call [name-resolution]: G(x) = tick() + x * 0 \n F(b) = { \n     B = { \n         public A = b.G \n         A + 0 \n     } \n     B.A, B \n } \n  \n F(5)
def case_runtime_alias_cell_read_and_path_share_one_call : Expr :=
  .algorithmExpr (alg [] [] [privateProp "G" (alg ["x"] [] [] [(.binary .add (.call (.resolve "tick") []) (.binary .mul (.param "x") (.num 0)))]), privateProp "F" (alg ["b"] [] [{ (privateLocalProp "B" (.localCapturedAncestorParams ["b"]) (alg [] [] [{ (publicLocalProp "A" (.localCapturedAncestorParams ["b"]) (.alias none [] [] ((.dotCall (.param "b") "G" none)))) with requiredOwnerDepths := some [("b", some 1)] }] [(.binary .add (.resolve "A") (.num 0))])) with requiredOwnerDepths := some [("b", some 0)] }] [(.dotCall (.resolve "B") "A" none), .resolve "B"])] [(.call (.resolve "F") [.num 5])])
#guard obs case_runtime_alias_cell_read_and_path_share_one_call == "ok raw=S[1, 1] n=1"

-- runtime-alias-cell-explicit-call-is-fresh [name-resolution]: G(x) = tick() + x * 0 \n F(b) = { \n     B = { \n         public A = b.G \n         A + 0 \n     } \n     B, B, B.A, B.A, B(), B.A \n } \n  \n F(5)
def case_runtime_alias_cell_explicit_call_is_fresh : Expr :=
  .algorithmExpr (alg [] [] [privateProp "G" (alg ["x"] [] [] [(.binary .add (.call (.resolve "tick") []) (.binary .mul (.param "x") (.num 0)))]), privateProp "F" (alg ["b"] [] [{ (privateLocalProp "B" (.localCapturedAncestorParams ["b"]) (alg [] [] [{ (publicLocalProp "A" (.localCapturedAncestorParams ["b"]) (.alias none [] [] ((.dotCall (.param "b") "G" none)))) with requiredOwnerDepths := some [("b", some 1)] }] [(.binary .add (.resolve "A") (.num 0))])) with requiredOwnerDepths := some [("b", some 0)] }] [.resolve "B", .resolve "B", (.dotCall (.resolve "B") "A" none), (.dotCall (.resolve "B") "A" none), (.call (.resolve "B") []), (.dotCall (.resolve "B") "A" none)])] [(.call (.resolve "F") [.num 5])])
#guard obs case_runtime_alias_cell_explicit_call_is_fresh == "ok raw=S[1, 1, 1, 1, 2, 1] n=1"

-- runtime-alias-cell-fresh-in-every-call [name-resolution]: Cap(meta r) = r \n Ten(x) = x * 10 \n Hun(x) = x * 100 \n Pick(n) = if(n == 1, Cap(Ten(0)), Cap(Hun(0))) \n Outer(k) = { \n     A = Pick(tick()).Algorithm \n     A(1) \n } \n  \n Outer(0) \n Outer(0)
def case_runtime_alias_cell_fresh_in_every_call : Expr :=
  .algorithmExpr (alg [] [] [privateProp "Cap" (algWithParameters [{ name := "r", kind := .metaRef }] [] [] [.param "r"]), privateProp "Ten" (alg ["x"] [] [] [(.binary .mul (.param "x") (.num 10))]), privateProp "Hun" (alg ["x"] [] [] [(.binary .mul (.param "x") (.num 100))]), privateProp "Pick" (alg ["n"] [] [] [(.call (.resolve "if") [(.comparison (.param "n") [{ op := .eq, operand := (.num 1) }]), (.call (.resolve "Cap") [(.call (.resolve "Ten") [.num 0])]), (.call (.resolve "Cap") [(.call (.resolve "Hun") [.num 0])])])]), privateProp "Outer" (alg ["k"] [] [privateProp "A" (.alias none [] [] ((.dotCall (.call (.resolve "Pick") [(.call (.resolve "tick") [])]) "Algorithm" none)))] [(.call (.resolve "A") [.num 1])])] [(.call (.resolve "Outer") [.num 0]), (.call (.resolve "Outer") [.num 0])])
#guard obs case_runtime_alias_cell_fresh_in_every_call == "ok raw=S[10, 100] n=2"

-- runtime-alias-cell-unused-sibling-changes-nothing [name-resolution]: Cap(meta r) = r \n Ten(x) = x * 10 \n Hun(x) = x * 100 \n Pick(n) = if(n == 1, Cap(Ten(0)), Cap(Hun(0))) \n F(k) = { \n     Outer = { \n         U = k + 0 \n         A = Pick(tick()).Algorithm \n         A(1) \n     } \n     Outer(), Outer() \n } \n  \n F(0)
def case_runtime_alias_cell_unused_sibling_changes_nothing : Expr :=
  .algorithmExpr (alg [] [] [privateProp "Cap" (algWithParameters [{ name := "r", kind := .metaRef }] [] [] [.param "r"]), privateProp "Ten" (alg ["x"] [] [] [(.binary .mul (.param "x") (.num 10))]), privateProp "Hun" (alg ["x"] [] [] [(.binary .mul (.param "x") (.num 100))]), privateProp "Pick" (alg ["n"] [] [] [(.call (.resolve "if") [(.comparison (.param "n") [{ op := .eq, operand := (.num 1) }]), (.call (.resolve "Cap") [(.call (.resolve "Ten") [.num 0])]), (.call (.resolve "Cap") [(.call (.resolve "Hun") [.num 0])])])]), privateProp "F" (alg ["k"] [] [privateProp "Outer" (alg [] [] [{ (privateLocalProp "U" (.localCapturedAncestorParams ["k"]) (alg [] [] [] [(.binary .add (.param "k") (.num 0))])) with requiredOwnerDepths := some [("k", some 1)] }, privateProp "A" (.alias none [] [] ((.dotCall (.call (.resolve "Pick") [(.call (.resolve "tick") [])]) "Algorithm" none)))] [(.call (.resolve "A") [.num 1])])] [(.call (.resolve "Outer") []), (.call (.resolve "Outer") [])])] [(.call (.resolve "F") [.num 0])])
#guard obs case_runtime_alias_cell_unused_sibling_changes_nothing == "ok raw=S[10, 100] n=1"

-- runtime-alias-cell-read-from-outside-after-a-call [name-resolution]: Cap(meta r) = r \n Ten(x) = x * 10 \n Hun(x) = x * 100 \n Pick(n) = if(n == 1, Cap(Ten(0)), Cap(Hun(0))) \n Outer(k) = { \n     public A = Pick(tick()).Algorithm \n     A(1) \n } \n  \n Outer(0) \n Outer.A(1)
def case_runtime_alias_cell_read_from_outside_after_a_call : Expr :=
  .algorithmExpr (alg [] [] [privateProp "Cap" (algWithParameters [{ name := "r", kind := .metaRef }] [] [] [.param "r"]), privateProp "Ten" (alg ["x"] [] [] [(.binary .mul (.param "x") (.num 10))]), privateProp "Hun" (alg ["x"] [] [] [(.binary .mul (.param "x") (.num 100))]), privateProp "Pick" (alg ["n"] [] [] [(.call (.resolve "if") [(.comparison (.param "n") [{ op := .eq, operand := (.num 1) }]), (.call (.resolve "Cap") [(.call (.resolve "Ten") [.num 0])]), (.call (.resolve "Cap") [(.call (.resolve "Hun") [.num 0])])])]), privateProp "Outer" (alg ["k"] [] [publicProp "A" (.alias none [] [] ((.dotCall (.call (.resolve "Pick") [(.call (.resolve "tick") [])]) "Algorithm" none)))] [(.call (.resolve "A") [.num 1])])] [(.call (.resolve "Outer") [.num 0]), (.dotCall (.resolve "Outer") "A" (some [.num 1]))])
#guard obs case_runtime_alias_cell_read_from_outside_after_a_call == "ok raw=S[10, 100] n=2"

-- runtime-alias-map-callback-projects-when-applied [item-supply-vs-value]: Cap(meta r) = r \n Mark(t, v) = if(t >= 0, v, v) \n K(x) = x + 1 \n Ref = Cap(K(1)) \n F(y) = { \n   R = y \n   A = R.Algorithm \n   map([], A), map([tick(), tick()], A)[1], tick() \n } \n F(Mark(tick(), Cap(Ref())).Algorithm)
def case_runtime_alias_map_callback_projects_when_applied : Expr :=
  .algorithmExpr (alg [] [] [privateProp "Ref" (alg [] [] [] [(.call (.resolve "Cap") [(.call (.resolve "K") [.num 1])])]), privateProp "Cap" (algWithParameters [{ name := "r", kind := .metaRef }] [] [] [.param "r"]), privateProp "Mark" (alg ["t", "v"] [] [] [(.call (.resolve "if") [(.comparison (.param "t") [{ op := .ge, operand := (.num 0) }]), .param "v", .param "v"])]), privateProp "K" (alg ["x"] [] [] [(.binary .add (.param "x") (.num 1))]), privateProp "F" (alg ["y"] [] [{ (privateLocalProp "R" (.localCapturedAncestorParams ["y"]) (.alias none [] [] (.param "y"))) with requiredOwnerDepths := some [("y", some 0)] }, { (privateLocalProp "A" (.localCapturedAncestorParams ["y"]) (.alias none [] [] ((.dotCall (.resolve "R") "Algorithm" none)))) with requiredOwnerDepths := some [("y", some 0)] }] [(.call (.resolve "map") [(.listLiteral []), .resolve "A"]), (.index (.call (.resolve "map") [(.listLiteral [(.call (.resolve "tick") []), (.call (.resolve "tick") [])]), .resolve "A"]) [.num 1]), (.call (.resolve "tick") [])])] [(.call (.resolve "F") [(.dotCall (.call (.resolve "Mark") [(.call (.resolve "tick") []), (.call (.resolve "Cap") [(.call (.resolve "Ref") [])])]) "Algorithm" none)])])
#guard obs case_runtime_alias_map_callback_projects_when_applied == "ok raw=S[L[], 2, 3] n=1"

#guard cacheEntries case_runtime_alias_map_callback_projects_when_applied "A" == some 0
#guard cacheEntries case_runtime_alias_map_callback_projects_when_applied "R" == some 0
#guard cacheEntries case_runtime_alias_map_callback_projects_when_applied "Ref" == some 1
#guard cacheTotal case_runtime_alias_map_callback_projects_when_applied == some 1
-- runtime-alias-forwarded-callable-projects-when-called [item-supply-vs-value]: Cap(meta r) = r \n Mark(t, v) = if(t >= 0, v, v) \n K(x) = x + 1 \n Ref = Cap(K(1)) \n G(f) = 0 \n Use(f, t) = if(t > 0, f(t), 0) \n Pass(f) = G(f) \n Fwd(f, t) = Use(f, t) \n F(y) = { \n   R = y \n   A = R.Algorithm \n   Pass(A), Fwd(A, tick()), tick() \n } \n F(Mark(tick(), Cap(Ref())).Algorithm)
def case_runtime_alias_forwarded_callable_projects_when_called : Expr :=
  .algorithmExpr (alg [] [] [privateProp "Ref" (alg [] [] [] [(.call (.resolve "Cap") [(.call (.resolve "K") [.num 1])])]), privateProp "Cap" (algWithParameters [{ name := "r", kind := .metaRef }] [] [] [.param "r"]), privateProp "Mark" (alg ["t", "v"] [] [] [(.call (.resolve "if") [(.comparison (.param "t") [{ op := .ge, operand := (.num 0) }]), .param "v", .param "v"])]), privateProp "K" (alg ["x"] [] [] [(.binary .add (.param "x") (.num 1))]), privateProp "G" (alg ["f"] [] [] [.num 0]), privateProp "Use" (alg ["f", "t"] [] [] [(.call (.resolve "if") [(.comparison (.param "t") [{ op := .gt, operand := (.num 0) }]), (.call (.param "f") [.param "t"]), .num 0])]), privateProp "Pass" (alg ["f"] [] [] [(.call (.resolve "G") [.param "f"])]), privateProp "Fwd" (alg ["f", "t"] [] [] [(.call (.resolve "Use") [.param "f", .param "t"])]), privateProp "F" (alg ["y"] [] [{ (privateLocalProp "R" (.localCapturedAncestorParams ["y"]) (.alias none [] [] (.param "y"))) with requiredOwnerDepths := some [("y", some 0)] }, { (privateLocalProp "A" (.localCapturedAncestorParams ["y"]) (.alias none [] [] ((.dotCall (.resolve "R") "Algorithm" none)))) with requiredOwnerDepths := some [("y", some 0)] }] [(.call (.resolve "Pass") [.resolve "A"]), (.call (.resolve "Fwd") [.resolve "A", (.call (.resolve "tick") [])]), (.call (.resolve "tick") [])])] [(.call (.resolve "F") [(.dotCall (.call (.resolve "Mark") [(.call (.resolve "tick") []), (.call (.resolve "Cap") [(.call (.resolve "Ref") [])])]) "Algorithm" none)])])
#guard obs case_runtime_alias_forwarded_callable_projects_when_called == "ok raw=S[0, 2, 3] n=1"

#guard cacheEntries case_runtime_alias_forwarded_callable_projects_when_called "A" == some 0
#guard cacheEntries case_runtime_alias_forwarded_callable_projects_when_called "R" == some 0
#guard cacheEntries case_runtime_alias_forwarded_callable_projects_when_called "Ref" == some 1
#guard cacheTotal case_runtime_alias_forwarded_callable_projects_when_called == some 1
-- runtime-alias-algorithm-member-grouped-on-a-parameter [name-resolution]: Box = { \n   public Algorithm(z) = z * 10 \n   0 \n } \n F(y) = (y.Algorithm)(1) \n F(Box)
def case_runtime_alias_algorithm_member_grouped_on_a_parameter : Expr :=
  .algorithmExpr (alg [] [] [privateProp "Box" (alg [] [] [publicProp "Algorithm" (alg ["z"] [] [] [(.binary .mul (.param "z") (.num 10))])] [.num 0]), privateProp "F" (alg ["y"] [] [] [(.call (.dotCall (.param "y") "Algorithm" none) [.num 1])])] [(.call (.resolve "F") [.resolve "Box"])])
#guard obs case_runtime_alias_algorithm_member_grouped_on_a_parameter == "ok raw=10 n=1"

-- runtime-alias-algorithm-member-alias-of-a-parameter [name-resolution]: Box = { \n   public Algorithm(z) = z * 10 \n   0 \n } \n F(y) = { \n   A = y.Algorithm \n   A(1) \n } \n F(Box)
def case_runtime_alias_algorithm_member_alias_of_a_parameter : Expr :=
  .algorithmExpr (alg [] [] [privateProp "Box" (alg [] [] [publicProp "Algorithm" (alg ["z"] [] [] [(.binary .mul (.param "z") (.num 10))])] [.num 0]), privateProp "F" (alg ["y"] [] [{ (privateLocalProp "A" (.localCapturedAncestorParams ["y"]) (.alias none [] [] ((.dotCall (.param "y") "Algorithm" none)))) with requiredOwnerDepths := some [("y", some 0)] }] [(.call (.resolve "A") [.num 1])])] [(.call (.resolve "F") [.resolve "Box"])])
#guard obs case_runtime_alias_algorithm_member_alias_of_a_parameter == "ok raw=10 n=1"

-- runtime-alias-algorithm-member-grouped-through-a-runtime-alias [name-resolution]: Box = { \n   public Algorithm(z) = z * 10 \n   0 \n } \n F(y) = { \n   R = y \n   (R.Algorithm)(1) \n } \n F(Box)
def case_runtime_alias_algorithm_member_grouped_through_a_runtime_alias : Expr :=
  .algorithmExpr (alg [] [] [privateProp "Box" (alg [] [] [publicProp "Algorithm" (alg ["z"] [] [] [(.binary .mul (.param "z") (.num 10))])] [.num 0]), privateProp "F" (alg ["y"] [] [{ (privateLocalProp "R" (.localCapturedAncestorParams ["y"]) (.alias none [] [] (.param "y"))) with requiredOwnerDepths := some [("y", some 0)] }] [(.call (.dotCall (.resolve "R") "Algorithm" none) [.num 1])])] [(.call (.resolve "F") [.resolve "Box"])])
#guard obs case_runtime_alias_algorithm_member_grouped_through_a_runtime_alias == "ok raw=10 n=1"

-- runtime-alias-algorithm-member-dotted-through-a-runtime-alias [name-resolution]: Box = { \n   public Algorithm(z) = z * 10 \n   0 \n } \n F(y) = { \n   R = y \n   R.Algorithm(1) \n } \n F(Box)
def case_runtime_alias_algorithm_member_dotted_through_a_runtime_alias : Expr :=
  .algorithmExpr (alg [] [] [privateProp "Box" (alg [] [] [publicProp "Algorithm" (alg ["z"] [] [] [(.binary .mul (.param "z") (.num 10))])] [.num 0]), privateProp "F" (alg ["y"] [] [{ (privateLocalProp "R" (.localCapturedAncestorParams ["y"]) (.alias none [] [] (.param "y"))) with requiredOwnerDepths := some [("y", some 0)] }] [(.dotCall (.resolve "R") "Algorithm" (some [.num 1]))])] [(.call (.resolve "F") [.resolve "Box"])])
#guard obs case_runtime_alias_algorithm_member_dotted_through_a_runtime_alias == "ok raw=10 n=1"

-- runtime-alias-algorithm-member-alias-of-a-static-path [name-resolution]: Box = { \n   public Algorithm(z) = z * 10 \n   0 \n } \n R = Box \n A = R.Algorithm \n A(1)
def case_runtime_alias_algorithm_member_alias_of_a_static_path : Expr :=
  .algorithmExpr (alg [] [] [privateProp "Box" (alg [] [] [publicProp "Algorithm" (alg ["z"] [] [] [(.binary .mul (.param "z") (.num 10))])] [.num 0]), privateProp "R" (.alias none [] [] (.resolve "Box")), privateProp "A" (.alias none [] [] ((.dotCall (.resolve "R") "Algorithm" none)))] [(.call (.resolve "A") [.num 1])])
#guard obs case_runtime_alias_algorithm_member_alias_of_a_static_path == "ok raw=10 n=1"

-- runtime-alias-algorithm-member-alias-of-a-runtime-alias [name-resolution]: Box = { \n   public Algorithm(z) = z * 10 \n   0 \n } \n F(y) = { \n   R = y \n   A = R.Algorithm \n   A(1) \n } \n F(Box)
def case_runtime_alias_algorithm_member_alias_of_a_runtime_alias : Expr :=
  .algorithmExpr (alg [] [] [privateProp "Box" (alg [] [] [publicProp "Algorithm" (alg ["z"] [] [] [(.binary .mul (.param "z") (.num 10))])] [.num 0]), privateProp "F" (alg ["y"] [] [{ (privateLocalProp "R" (.localCapturedAncestorParams ["y"]) (.alias none [] [] (.param "y"))) with requiredOwnerDepths := some [("y", some 0)] }, { (privateLocalProp "A" (.localCapturedAncestorParams ["y"]) (.alias none [] [] ((.dotCall (.resolve "R") "Algorithm" none)))) with requiredOwnerDepths := some [("y", some 0)] }] [(.call (.resolve "A") [.num 1])])] [(.call (.resolve "F") [.resolve "Box"])])
#guard obs case_runtime_alias_algorithm_member_alias_of_a_runtime_alias == "ok raw=10 n=1"

-- runtime-alias-member-dotted-through-a-runtime-alias [name-resolution]: Box = { \n   public Algorithm(k) = k + 1 \n   public Inc(k) = k + 1 \n   0 \n } \n F(y) = { \n   R = y \n   R.Algorithm(5) \n } \n F(Box)
def case_runtime_alias_member_dotted_through_a_runtime_alias : Expr :=
  .algorithmExpr (alg [] [] [privateProp "Box" (alg [] [] [publicProp "Algorithm" (alg ["k"] [] [] [(.binary .add (.param "k") (.num 1))]), publicProp "Inc" (alg ["k"] [] [] [(.binary .add (.param "k") (.num 1))])] [.num 0]), privateProp "F" (alg ["y"] [] [{ (privateLocalProp "R" (.localCapturedAncestorParams ["y"]) (.alias none [] [] (.param "y"))) with requiredOwnerDepths := some [("y", some 0)] }] [(.dotCall (.resolve "R") "Algorithm" (some [.num 5]))])] [(.call (.resolve "F") [.resolve "Box"])])
#guard obs case_runtime_alias_member_dotted_through_a_runtime_alias == "ok raw=6 n=1"

-- runtime-alias-member-algorithm-alias-of-a-runtime-alias [name-resolution]: Box = { \n   public Algorithm(k) = k + 1 \n   public Inc(k) = k + 1 \n   0 \n } \n F(y) = { \n   R = y \n   A = R.Algorithm \n   A(5) \n } \n F(Box)
def case_runtime_alias_member_algorithm_alias_of_a_runtime_alias : Expr :=
  .algorithmExpr (alg [] [] [privateProp "Box" (alg [] [] [publicProp "Algorithm" (alg ["k"] [] [] [(.binary .add (.param "k") (.num 1))]), publicProp "Inc" (alg ["k"] [] [] [(.binary .add (.param "k") (.num 1))])] [.num 0]), privateProp "F" (alg ["y"] [] [{ (privateLocalProp "R" (.localCapturedAncestorParams ["y"]) (.alias none [] [] (.param "y"))) with requiredOwnerDepths := some [("y", some 0)] }, { (privateLocalProp "A" (.localCapturedAncestorParams ["y"]) (.alias none [] [] ((.dotCall (.resolve "R") "Algorithm" none)))) with requiredOwnerDepths := some [("y", some 0)] }] [(.call (.resolve "A") [.num 5])])] [(.call (.resolve "F") [.resolve "Box"])])
#guard obs case_runtime_alias_member_algorithm_alias_of_a_runtime_alias == "ok raw=6 n=1"

-- runtime-alias-member-alias-of-a-runtime-alias [name-resolution]: Box = { \n   public Algorithm(k) = k + 1 \n   public Inc(k) = k + 1 \n   0 \n } \n F(y) = { \n   R = y \n   A = R.Inc \n   A(5) \n } \n F(Box)
def case_runtime_alias_member_alias_of_a_runtime_alias : Expr :=
  .algorithmExpr (alg [] [] [privateProp "Box" (alg [] [] [publicProp "Algorithm" (alg ["k"] [] [] [(.binary .add (.param "k") (.num 1))]), publicProp "Inc" (alg ["k"] [] [] [(.binary .add (.param "k") (.num 1))])] [.num 0]), privateProp "F" (alg ["y"] [] [{ (privateLocalProp "R" (.localCapturedAncestorParams ["y"]) (.alias none [] [] (.param "y"))) with requiredOwnerDepths := some [("y", some 0)] }, { (privateLocalProp "A" (.localCapturedAncestorParams ["y"]) (.alias none [] [] ((.dotCall (.resolve "R") "Inc" none)))) with requiredOwnerDepths := some [("y", some 0)] }] [(.call (.resolve "A") [.num 5])])] [(.call (.resolve "F") [.resolve "Box"])])
#guard obs case_runtime_alias_member_alias_of_a_runtime_alias == "ok raw=6 n=1"

-- runtime-alias-member-algorithm-alias-of-a-parameter [name-resolution]: Box = { \n   public Algorithm(k) = k + 1 \n   public Inc(k) = k + 1 \n   0 \n } \n F(y) = { \n   A = y.Algorithm \n   A(5) \n } \n F(Box)
def case_runtime_alias_member_algorithm_alias_of_a_parameter : Expr :=
  .algorithmExpr (alg [] [] [privateProp "Box" (alg [] [] [publicProp "Algorithm" (alg ["k"] [] [] [(.binary .add (.param "k") (.num 1))]), publicProp "Inc" (alg ["k"] [] [] [(.binary .add (.param "k") (.num 1))])] [.num 0]), privateProp "F" (alg ["y"] [] [{ (privateLocalProp "A" (.localCapturedAncestorParams ["y"]) (.alias none [] [] ((.dotCall (.param "y") "Algorithm" none)))) with requiredOwnerDepths := some [("y", some 0)] }] [(.call (.resolve "A") [.num 5])])] [(.call (.resolve "F") [.resolve "Box"])])
#guard obs case_runtime_alias_member_algorithm_alias_of_a_parameter == "ok raw=6 n=1"

-- runtime-alias-member-alias-of-a-parameter [name-resolution]: Box = { \n   public Algorithm(k) = k + 1 \n   public Inc(k) = k + 1 \n   0 \n } \n F(y) = { \n   A = y.Inc \n   A(5) \n } \n F(Box)
def case_runtime_alias_member_alias_of_a_parameter : Expr :=
  .algorithmExpr (alg [] [] [privateProp "Box" (alg [] [] [publicProp "Algorithm" (alg ["k"] [] [] [(.binary .add (.param "k") (.num 1))]), publicProp "Inc" (alg ["k"] [] [] [(.binary .add (.param "k") (.num 1))])] [.num 0]), privateProp "F" (alg ["y"] [] [{ (privateLocalProp "A" (.localCapturedAncestorParams ["y"]) (.alias none [] [] ((.dotCall (.param "y") "Inc" none)))) with requiredOwnerDepths := some [("y", some 0)] }] [(.call (.resolve "A") [.num 5])])] [(.call (.resolve "F") [.resolve "Box"])])
#guard obs case_runtime_alias_member_alias_of_a_parameter == "ok raw=6 n=1"

-- runtime-alias-member-value-alias-of-a-runtime-alias [name-resolution]: Box = { \n   public V = 7 \n   0 \n } \n F(y) = { \n   R = y \n   A = R.V \n   A, A() \n } \n F(Box)
def case_runtime_alias_member_value_alias_of_a_runtime_alias : Expr :=
  .algorithmExpr (alg [] [] [privateProp "Box" (alg [] [] [publicProp "V" (alg [] [] [] [.num 7])] [.num 0]), privateProp "F" (alg ["y"] [] [{ (privateLocalProp "R" (.localCapturedAncestorParams ["y"]) (.alias none [] [] (.param "y"))) with requiredOwnerDepths := some [("y", some 0)] }, { (privateLocalProp "A" (.localCapturedAncestorParams ["y"]) (.alias none [] [] ((.dotCall (.resolve "R") "V" none)))) with requiredOwnerDepths := some [("y", some 0)] }] [.resolve "A", (.call (.resolve "A") [])])] [(.call (.resolve "F") [.resolve "Box"])])
#guard obs case_runtime_alias_member_value_alias_of_a_runtime_alias == "ok raw=S[7, 7] n=1"

-- runtime-alias-member-path-infers-no-parameter [name-resolution]: Dbl(t) = 2 \n Box = { \n   public Inc(k) = k + 1 \n   0 \n } \n F(y) = { \n   R = y \n   A = R.Twice \n   A(Dbl) \n } \n F(Box)
def case_runtime_alias_member_path_infers_no_parameter : Expr :=
  .algorithmExpr (alg [] [] [privateProp "Box" (alg [] [] [publicProp "Inc" (alg ["k"] [] [] [(.binary .add (.param "k") (.num 1))])] [.num 0]), privateProp "Dbl" (alg ["t"] [] [] [.num 2]), privateProp "F" (alg ["y"] [] [{ (privateLocalProp "R" (.localCapturedAncestorParams ["y"]) (.alias none [] [] (.param "y"))) with requiredOwnerDepths := some [("y", some 0)] }, { (privateLocalProp "A" (.localCapturedAncestorParams ["y"]) (.alias none [] [] ((.dotCall (.resolve "R") "Twice" none)))) with requiredOwnerDepths := some [("y", some 0)] }] [(.call (.resolve "A") [.resolve "Dbl"])])] [(.call (.resolve "F") [.resolve "Box"])])
#guard obs case_runtime_alias_member_path_infers_no_parameter == "err arity"

-- runtime-alias-declared-member-is-the-captured-callee [name-resolution]: Cap(meta r) = r \n Spy(x) = 0 \n Mark(t, v) = if(t >= 0, v, v) \n Box(k) = { \n   public Algorithm = 5 \n   k \n } \n W(v) = if(Spy(v) == 0, Cap(v).Algorithm, 0) \n F(y) = { \n   R = y \n   A = R.Algorithm \n   W(A(1)) \n } \n F(Mark(tick(), Cap(Box(0))).Algorithm)
def case_runtime_alias_declared_member_is_the_captured_callee : Expr :=
  .algorithmExpr (alg [] [] [privateProp "Cap" (algWithParameters [{ name := "r", kind := .metaRef }] [] [] [.param "r"]), privateProp "Spy" (alg ["x"] [] [] [.num 0]), privateProp "Mark" (alg ["t", "v"] [] [] [(.call (.resolve "if") [(.comparison (.param "t") [{ op := .ge, operand := (.num 0) }]), .param "v", .param "v"])]), privateProp "Box" (alg ["k"] [] [publicProp "Algorithm" (alg [] [] [] [.num 5])] [.param "k"]), privateProp "W" (alg ["v"] [] [] [(.call (.resolve "if") [(.comparison (.call (.resolve "Spy") [.param "v"]) [{ op := .eq, operand := (.num 0) }]), (.dotCall (.call (.resolve "Cap") [.param "v"]) "Algorithm" none), .num 0])]), privateProp "F" (alg ["y"] [] [{ (privateLocalProp "R" (.localCapturedAncestorParams ["y"]) (.alias none [] [] (.param "y"))) with requiredOwnerDepths := some [("y", some 0)] }, { (privateLocalProp "A" (.localCapturedAncestorParams ["y"]) (.alias none [] [] ((.dotCall (.resolve "R") "Algorithm" none)))) with requiredOwnerDepths := some [("y", some 0)] }] [(.call (.resolve "W") [(.call (.resolve "A") [.num 1])])])] [(.call (.resolve "F") [(.dotCall (.call (.resolve "Mark") [(.call (.resolve "tick") []), (.call (.resolve "Cap") [(.call (.resolve "Box") [.num 0])])]) "Algorithm" none)])])
#guard obs case_runtime_alias_declared_member_is_the_captured_callee == "ok raw=5 n=1"

-- runtime-alias-declared-member-after-a-projection-and-an-unused-loop [name-resolution]: Cap(meta r) = r \n Spy(x) = 0 \n Mark(t, v) = if(t >= 0, v, v) \n Box(k) = { \n   public Algorithm = 5 \n   k \n } \n W(v) = if(Spy(v) == 0, Cap(v).Algorithm, 0) \n F(y) = { \n   R = y \n   A = R.Algorithm \n   Cap(y(0)).Algorithm(5), repeat(A(0), 0), W(A(1)) \n } \n F(Mark(tick(), Cap(Box(0))).Algorithm)
def case_runtime_alias_declared_member_after_a_projection_and_an_unused_loop : Expr :=
  .algorithmExpr (alg [] [] [privateProp "Cap" (algWithParameters [{ name := "r", kind := .metaRef }] [] [] [.param "r"]), privateProp "Spy" (alg ["x"] [] [] [.num 0]), privateProp "Mark" (alg ["t", "v"] [] [] [(.call (.resolve "if") [(.comparison (.param "t") [{ op := .ge, operand := (.num 0) }]), .param "v", .param "v"])]), privateProp "Box" (alg ["k"] [] [publicProp "Algorithm" (alg [] [] [] [.num 5])] [.param "k"]), privateProp "W" (alg ["v"] [] [] [(.call (.resolve "if") [(.comparison (.call (.resolve "Spy") [.param "v"]) [{ op := .eq, operand := (.num 0) }]), (.dotCall (.call (.resolve "Cap") [.param "v"]) "Algorithm" none), .num 0])]), privateProp "F" (alg ["y"] [] [{ (privateLocalProp "R" (.localCapturedAncestorParams ["y"]) (.alias none [] [] (.param "y"))) with requiredOwnerDepths := some [("y", some 0)] }, { (privateLocalProp "A" (.localCapturedAncestorParams ["y"]) (.alias none [] [] ((.dotCall (.resolve "R") "Algorithm" none)))) with requiredOwnerDepths := some [("y", some 0)] }] [(.dotCall (.call (.resolve "Cap") [(.call (.param "y") [.num 0])]) "Algorithm" (some [.num 5])), (.call (.resolve "repeat") [(.call (.resolve "A") [.num 0]), .num 0]), (.call (.resolve "W") [(.call (.resolve "A") [.num 1])])])] [(.call (.resolve "F") [(.dotCall (.call (.resolve "Mark") [(.call (.resolve "tick") []), (.call (.resolve "Cap") [(.call (.resolve "Box") [.num 0])])]) "Algorithm" none)])])
#guard obs case_runtime_alias_declared_member_after_a_projection_and_an_unused_loop == "ok raw=S[5, 0, 5] n=1"

-- inner-property-lifetime-every-call-is-fresh [name-resolution]: F(x) = { \n     T = tick() \n     T + x \n } \n  \n F(1), F(2)
def case_inner_property_lifetime_every_call_is_fresh : Expr :=
  .algorithmExpr (alg [] [] [privateProp "F" (alg ["x"] [] [privateProp "T" (alg [] [] [] [(.call (.resolve "tick") [])])] [(.binary .add (.resolve "T") (.param "x"))])] [(.call (.resolve "F") [.num 1]), (.call (.resolve "F") [.num 2])])
#guard obs case_inner_property_lifetime_every_call_is_fresh == "ok raw=S[2, 4] n=2"

-- inner-property-lifetime-inside-and-outside-a-call [name-resolution]: F(y) = { \n     public A = tick() \n     A, F.A \n } \n B = F.A + 0 \n C = F.A + 0 \n  \n B, F(10), F(20), C, tick()
def case_inner_property_lifetime_inside_and_outside_a_call : Expr :=
  .algorithmExpr (alg [] [] [privateProp "B" (alg [] [] [] [(.binary .add (.dotCall (.resolve "F") "A" none) (.num 0))]), privateProp "C" (alg [] [] [] [(.binary .add (.dotCall (.resolve "F") "A" none) (.num 0))]), privateProp "F" (alg ["y"] [] [publicProp "A" (alg [] [] [] [(.call (.resolve "tick") [])])] [.resolve "A", (.dotCall (.resolve "F") "A" none)])] [.resolve "B", (.call (.resolve "F") [.num 10]), (.call (.resolve "F") [.num 20]), .resolve "C", (.call (.resolve "tick") [])])
#guard obs case_inner_property_lifetime_inside_and_outside_a_call == "ok raw=S[1, S[2, 2], S[3, 3], 1, 4] n=5"

-- inner-property-lifetime-explicit-call-from-outside [name-resolution]: F(y) = { \n     public A = tick() \n     A \n } \n  \n F.A(), F.A, F.A(), F.A
def case_inner_property_lifetime_explicit_call_from_outside : Expr :=
  .algorithmExpr (alg [] [] [privateProp "F" (alg ["y"] [] [publicProp "A" (alg [] [] [] [(.call (.resolve "tick") [])])] [.resolve "A"])] [(.dotCall (.resolve "F") "A" (some [])), (.dotCall (.resolve "F") "A" none), (.dotCall (.resolve "F") "A" (some [])), (.dotCall (.resolve "F") "A" none)])
#guard obs case_inner_property_lifetime_explicit_call_from_outside == "ok raw=S[1, 1, 2, 1] n=4"

-- inner-property-lifetime-alias-in-every-call [name-resolution]: Cap(meta r) = if(tick() > 0, r, r) \n Inc(x) = x + 1 \n F(y) = { \n     A = Cap(Inc(5)).Algorithm \n     P = A(1) + 0 \n     P + y, A(1), tick() \n } \n  \n F(1), F(2)
def case_inner_property_lifetime_alias_in_every_call : Expr :=
  .algorithmExpr (alg [] [] [privateProp "Cap" (algWithParameters [{ name := "r", kind := .metaRef }] [] [] [(.call (.resolve "if") [(.comparison (.call (.resolve "tick") []) [{ op := .gt, operand := (.num 0) }]), .param "r", .param "r"])]), privateProp "Inc" (alg ["x"] [] [] [(.binary .add (.param "x") (.num 1))]), privateProp "F" (alg ["y"] [] [privateProp "A" (.alias none [] [] ((.dotCall (.call (.resolve "Cap") [(.call (.resolve "Inc") [.num 5])]) "Algorithm" none))), privateProp "P" (alg [] [] [] [(.binary .add (.call (.resolve "A") [.num 1]) (.num 0))])] [(.binary .add (.resolve "P") (.param "y")), (.call (.resolve "A") [.num 1]), (.call (.resolve "tick") [])])] [(.call (.resolve "F") [.num 1]), (.call (.resolve "F") [.num 2])])
#guard obs case_inner_property_lifetime_alias_in_every_call == "ok raw=S[S[3, 2, 2], S[4, 2, 4]] n=2"

-- runtime-alias-self-link-is-a-demand-cycle [errors]: A = A.Algorithm \n  \n A
def case_runtime_alias_self_link_is_a_demand_cycle : Expr :=
  .algorithmExpr (alg [] [] [privateProp "A" (.alias none [] [] ((.dotCall (.resolve "A") "Algorithm" none)))] [.resolve "A"])
#guard obs case_runtime_alias_self_link_is_a_demand_cycle == "err demandCycle"

-- reference-head-resolves-in-its-own-scope [name-resolution]: Lib = { public Inc(x) = x + 1 } \n A = Lib \n F = { \n     open A \n     Lib = { public Dec(x) = x - 1 } \n     G = Inc \n     G(5) \n } \n  \n F
def case_reference_head_resolves_in_its_own_scope : Expr :=
  .algorithmExpr (alg [] [] [privateProp "Lib" (alg [] [] [publicProp "Inc" (alg ["x"] [] [] [(.binary .add (.param "x") (.num 1))])] []), privateProp "A" (.alias none [] [] (.resolve "Lib")), privateProp "F" (alg [] [.resolve "A"] [privateProp "Lib" (alg [] [] [publicProp "Dec" (alg ["x"] [] [] [(.binary .sub (.param "x") (.num 1))])] []), privateProp "G" (.alias none [] [] (.resolve "Inc"))] [(.call (.resolve "G") [.num 5])])] [.resolve "F"])
#guard obs case_reference_head_resolves_in_its_own_scope == "ok raw=6 n=1"

-- reference-receiver-is-its-target-structure [name-resolution]: Lib = { \n     Defaults = { public Rate = 2 } \n     public Cfg = Defaults \n } \n Tax = Lib.Cfg.Rate * 100 \n  \n Tax
def case_reference_receiver_is_its_target_structure : Expr :=
  .algorithmExpr (alg [] [] [privateProp "Lib" (alg [] [] [privateProp "Defaults" (alg [] [] [publicProp "Rate" (alg [] [] [] [.num 2])] []), publicProp "Cfg" (.alias none [] [] (.resolve "Defaults"))] []), privateProp "Tax" (alg [] [] [] [(.binary .mul (.dotCall (.dotCall (.resolve "Lib") "Cfg" none) "Rate" none) (.num 100))])] [.resolve "Tax"])
#guard obs case_reference_receiver_is_its_target_structure == "ok raw=200 n=1"

-- block-headed-reference-navigates-its-block [name-resolution]: A = { \n     V = { public W = 7 } \n     K = V \n }.K \n  \n A.W
def case_block_headed_reference_navigates_its_block : Expr :=
  .algorithmExpr (alg [] [] [privateProp "A" (.alias none [] [] ((.dotCall (.algorithmExpr (alg [] [] [privateProp "V" (alg [] [] [publicProp "W" (alg [] [] [] [.num 7])] []), privateProp "K" (.alias none [] [] (.resolve "V"))] [])) "K" none)))] [(.dotCall (.resolve "A") "W" none)])
#guard obs case_block_headed_reference_navigates_its_block == "ok raw=7 n=1"

-- reference-behind-a-carrier-that-reads-it-back [name-resolution]: A = B \n B = { \n     public F(x) = x * x \n     A.F \n } \n  \n A(3)
def case_reference_behind_a_carrier_that_reads_it_back : Expr :=
  .algorithmExpr (alg [] [] [privateProp "A" (.alias none [] [] (.resolve "B")), privateProp "B" (.alias none [] [publicProp "F" (alg ["x"] [] [] [(.binary .mul (.param "x") (.param "x"))])] ((.dotCall (.resolve "A") "F" none)) none false)] [(.call (.resolve "A") [.num 3])])
#guard obs case_reference_behind_a_carrier_that_reads_it_back == "ok raw=9 n=1"

-- reference-through-a-carrier-reads-the-carriers-member [name-resolution]: Settings = Config \n Config = { \n     public Rate = 2 \n     Default \n } \n Default = Settings.Rate \n  \n Settings
def case_reference_through_a_carrier_reads_the_carriers_member : Expr :=
  .algorithmExpr (alg [] [] [privateProp "Settings" (.alias none [] [] (.resolve "Config")), privateProp "Config" (.alias none [] [publicProp "Rate" (alg [] [] [] [.num 2])] (.resolve "Default") none false), privateProp "Default" (.alias none [] [] ((.dotCall (.resolve "Settings") "Rate" none)))] [.resolve "Settings"])
#guard obs case_reference_through_a_carrier_reads_the_carriers_member == "ok raw=2 n=1"

-- same-shape-references-are-distinct-bindings [name-resolution]: Primary = Config \n Backup = Config \n Config = { \n     public Rate = 2 \n     Backup.Rate \n } \n  \n Primary
def case_same_shape_references_are_distinct_bindings : Expr :=
  .algorithmExpr (alg [] [] [privateProp "Primary" (.alias none [] [] (.resolve "Config")), privateProp "Backup" (.alias none [] [] (.resolve "Config")), privateProp "Config" (.alias none [] [publicProp "Rate" (alg [] [] [] [.num 2])] ((.dotCall (.resolve "Backup") "Rate" none)) none false)] [.resolve "Primary"])
#guard obs case_same_shape_references_are_distinct_bindings == "ok raw=2 n=1"

-- algorithm-member-of-a-reference-behind-a-carrier [name-resolution]: P = C \n C = { \n     public Algorithm = 5 \n     A \n } \n A = P.Algorithm \n  \n P
def case_algorithm_member_of_a_reference_behind_a_carrier : Expr :=
  .algorithmExpr (alg [] [] [privateProp "P" (.alias none [] [] (.resolve "C")), privateProp "C" (.alias none [] [publicProp "Algorithm" (alg [] [] [] [.num 5])] (.resolve "A") none false), privateProp "A" (.alias none [] [] ((.dotCall (.resolve "P") "Algorithm" none)))] [.resolve "P"])
#guard obs case_algorithm_member_of_a_reference_behind_a_carrier == "ok raw=5 n=1"

-- carrier-of-a-parameter-in-every-activation [name-resolution]: Inc(x) = x + 1 \n F(f, n) = { \n     A = { f } \n     if(n == 0, A(5), F(A, n - 1)) \n } \n  \n F(Inc, 1)
def case_carrier_of_a_parameter_in_every_activation : Expr :=
  .algorithmExpr (alg [] [] [privateProp "Inc" (alg ["x"] [] [] [(.binary .add (.param "x") (.num 1))]), privateProp "F" (alg ["f", "n"] [] [{ (privateLocalProp "A" (.localCapturedAncestorParams ["f"]) (.alias none [] [] (.param "f") none false)) with requiredOwnerDepths := some [("f", some 0)] }] [(.call (.resolve "if") [(.comparison (.param "n") [{ op := .eq, operand := (.num 0) }]), (.call (.resolve "A") [.num 5]), (.call (.resolve "F") [.resolve "A", (.binary .sub (.param "n") (.num 1))])])])] [(.call (.resolve "F") [.resolve "Inc", .num 1])])
#guard obs case_carrier_of_a_parameter_in_every_activation == "ok raw=6 n=1"

-- reference-cycle-through-an-open-is-no-alias [name-resolution]: open Lib \n Lib = { public B = A } \n A = B \n Same(x, x) = 0 \n  \n Same(A, A)
def case_reference_cycle_through_an_open_is_no_alias : Expr :=
  .algorithmExpr (alg [] [.resolve "Lib"] [privateProp "Lib" (alg [] [] [publicProp "B" (alg [] [] [] [.resolve "A"])] []), privateProp "A" (alg [] [] [] [.resolve "B"]), privateProp "Same" (alg ["x", "x"] [] [] [.num 0])] [(.call (.resolve "Same") [.resolve "A", .resolve "A"])])
#guard obs case_reference_cycle_through_an_open_is_no_alias == "ok raw=0 n=1"

-- sibling-cycle-member-path-is-read-statically [name-resolution]: A = B.C \n B = Lib \n Lib = { \n     public C = { public X = 1 } \n     public D = A \n } \n  \n A.X
def case_sibling_cycle_member_path_is_read_statically : Expr :=
  .algorithmExpr (alg [] [] [privateProp "A" (.alias none [] [] ((.dotCall (.resolve "B") "C" none))), privateProp "B" (.alias none [] [] (.resolve "Lib")), privateProp "Lib" (alg [] [] [publicProp "C" (alg [] [] [publicProp "X" (alg [] [] [] [.num 1])] []), publicProp "D" (.alias none [] [] (.resolve "A"))] [])] [(.dotCall (.resolve "A") "X" none)])
#guard obs case_sibling_cycle_member_path_is_read_statically == "ok raw=1 n=1"

-- open-block-member-reference-opens-its-target [name-resolution]: open { \n     public Lib = { public K = 7 } \n     public A = Lib \n }.A \n  \n K
def case_open_block_member_reference_opens_its_target : Expr :=
  .algorithmExpr (alg [] [(.dotCall (.algorithmExpr (alg [] [] [publicProp "Lib" (alg [] [] [publicProp "K" (alg [] [] [] [.num 7])] []), publicProp "A" (.alias none [] [] (.resolve "Lib"))] [])) "A" none)] [] [.resolve "K"])
#guard obs case_open_block_member_reference_opens_its_target == "ok raw=7 n=1"

-- block-receiver-reference-member [name-resolution]: V = { public W = 7 } \n Y = { K = V }.K.W + 0 \n  \n Y
def case_block_receiver_reference_member : Expr :=
  .algorithmExpr (alg [] [] [privateProp "V" (alg [] [] [publicProp "W" (alg [] [] [] [.num 7])] []), privateProp "Y" (alg [] [] [] [(.binary .add (.dotCall (.dotCall (.algorithmExpr (alg [] [] [privateProp "K" (.alias none [] [] (.resolve "V"))] [])) "K" none) "W" none) (.num 0))])] [.resolve "Y"])
#guard obs case_block_receiver_reference_member == "ok raw=7 n=1"

-- reference-cycle-only-the-final-providers-close-is-no-alias [name-resolution]: open Back \n A = B \n B = { \n     public N = 5 \n     A \n } \n Back = { public N = G.Z } \n G = { \n     open A \n     public Z = N \n     0 \n } \n Same(x, x) = 0 \n  \n Same(G.Z, G.Z)
def case_reference_cycle_only_the_final_providers_close_is_no_alias : Expr :=
  .algorithmExpr (alg [] [.resolve "Back"] [privateProp "A" (alg [] [] [] [.resolve "B"]), privateProp "B" (alg [] [] [publicProp "N" (alg [] [] [] [.num 5])] [.resolve "A"]), privateProp "Back" (alg [] [] [publicProp "N" (alg [] [] [] [(.dotCall (.resolve "G") "Z" none)])] []), privateProp "G" (alg [] [.resolve "A"] [publicProp "Z" (alg [] [] [] [.resolve "N"])] [.num 0]), privateProp "Same" (alg ["x", "x"] [] [] [.num 0])] [(.call (.resolve "Same") [(.dotCall (.resolve "G") "Z" none), (.dotCall (.resolve "G") "Z" none)])])
#guard obs case_reference_cycle_only_the_final_providers_close_is_no_alias == "ok raw=0 n=1"

-- member-path-through-a-lower-cyclic-receiver-is-no-alias [name-resolution]: X(v) = 0 \n A = B \n B = { \n     public X = D \n     A \n } \n D = { \n     public Q = 7 \n     A.X \n } \n E = D \n Same(x, x) = 0 \n  \n Same(E, D)
def case_member_path_through_a_lower_cyclic_receiver_is_no_alias : Expr :=
  .algorithmExpr (alg [] [] [privateProp "A" (alg [] [] [] [.resolve "B"]), privateProp "B" (alg [] [] [publicProp "X" (alg [] [] [] [.resolve "D"])] [.resolve "A"]), privateProp "D" (alg [] [] [publicProp "Q" (alg [] [] [] [.num 7])] [(.dotCall (.resolve "A") "X" none)]), privateProp "E" (alg [] [] [] [.resolve "D"]), privateProp "X" (alg ["v"] [] [] [.num 0]), privateProp "Same" (alg ["x", "x"] [] [] [.num 0])] [(.call (.resolve "Same") [.resolve "E", .resolve "D"])])
#guard obs case_member_path_through_a_lower_cyclic_receiver_is_no_alias == "err type"

-- reference-head-is-the-parameter-its-own-scope-binds [name-resolution]: F(x) = { \n     A = x \n     G(x) = A.W + 0 \n     G(5) \n } \n  \n F({ public W = 9 })
def case_reference_head_is_the_parameter_its_own_scope_binds : Expr :=
  .algorithmExpr (alg [] [] [privateProp "F" (alg ["x"] [] [{ (privateLocalProp "A" (.localCapturedAncestorParams ["x"]) (.alias none [] [] (.param "x"))) with requiredOwnerDepths := some [("x", some 0)] }, { (privateLocalProp "G" (.localCapturedAncestorParams ["x"]) (alg ["x"] [] [] [(.binary .add (.dotCall (.resolve "A") "W" none) (.num 0))])) with requiredOwnerDepths := some [("x", some 0)] }] [(.call (.resolve "G") [.num 5])])] [(.call (.resolve "F") [(.algorithmExpr (alg [] [] [publicProp "W" (alg [] [] [] [.num 9])] []))])])
#guard obs case_reference_head_is_the_parameter_its_own_scope_binds == "ok raw=9 n=1"

-- tick-counts-executions-in-the-run [arithmetic]: tick(), tick(), tick()
def case_tick_counts_executions_in_the_run : Expr :=
  .algorithmExpr (alg [] [] [] [(.call (.resolve "tick") []), (.call (.resolve "tick") []), (.call (.resolve "tick") [])])
#guard obs case_tick_counts_executions_in_the_run == "ok raw=S[1, 2, 3] n=3"

-- tick-property-is-cached-call-is-fresh [arithmetic]: A = tick() \n A(), A, A(), A
def case_tick_property_is_cached_call_is_fresh : Expr :=
  .algorithmExpr (alg [] [] [privateProp "A" (alg [] [] [] [(.call (.resolve "tick") [])])] [(.call (.resolve "A") []), .resolve "A", (.call (.resolve "A") []), .resolve "A"])
#guard obs case_tick_property_is_cached_call_is_fresh == "ok raw=S[1, 1, 2, 1] n=4"

-- tick-argument-is-one-lazy-computation [arithmetic]: Ignore(x) = 7 \n Twice(x) = x + x \n Ignore(tick()), Twice(tick()), tick()
def case_tick_argument_is_one_lazy_computation : Expr :=
  .algorithmExpr (alg [] [] [privateProp "Ignore" (alg ["x"] [] [] [.num 7]), privateProp "Twice" (alg ["x"] [] [] [(.binary .add (.param "x") (.param "x"))])] [(.call (.resolve "Ignore") [(.call (.resolve "tick") [])]), (.call (.resolve "Twice") [(.call (.resolve "tick") [])]), (.call (.resolve "tick") [])])
#guard obs case_tick_argument_is_one_lazy_computation == "ok raw=S[7, 2, 2] n=3"

-- tick-callable-reference-is-not-an-execution [arithmetic]: T = tick \n Apply(f) = f() \n T(), Apply(tick), tick()
def case_tick_callable_reference_is_not_an_execution : Expr :=
  .algorithmExpr (alg [] [] [privateProp "T" (.alias none [] [] (.resolve "tick")), privateProp "Apply" (alg ["f"] [] [] [(.call (.param "f") [])])] [(.call (.resolve "T") []), (.call (.resolve "Apply") [.resolve "tick"]), (.call (.resolve "tick") [])])
#guard obs case_tick_callable_reference_is_not_an_execution == "ok raw=S[1, 2, 3] n=3"

-- tick-meta-replay-is-fresh [arithmetic]: Replay(meta op) = op.Invoke() + op.Invoke() \n Replay(tick()), tick()
def case_tick_meta_replay_is_fresh : Expr :=
  .algorithmExpr (alg [] [] [privateProp "Replay" (algWithParameters [{ name := "op", kind := .metaRef }] [] [] [(.binary .add (.dotCall (.param "op") "Invoke" (some [])) (.dotCall (.param "op") "Invoke" (some [])))])] [(.call (.resolve "Replay") [(.call (.resolve "tick") [])]), (.call (.resolve "tick") [])])
#guard obs case_tick_meta_replay_is_fresh == "ok raw=S[3, 3] n=2"

-- tick-bare-value-requires-invocation [errors]: tick + 1
def case_tick_bare_value_requires_invocation : Expr :=
  .algorithmExpr (alg [] [] [] [(.binary .add (.resolve "tick") (.num 1))])
#guard obs case_tick_bare_value_requires_invocation == "err illegalInEval"

-- tick-argument-is-an-arity-error [errors]: tick(1 / 0)
def case_tick_argument_is_an_arity_error : Expr :=
  .algorithmExpr (alg [] [] [] [(.call (.resolve "tick") [(.binary .div (.num 1) (.num 0))])])
#guard obs case_tick_argument_is_an_arity_error == "err arity"

#guard errorObs case_tick_argument_is_an_arity_error == .matched (some { kind := "arity", names := [], counts := [0, 1] })
-- tick-is-an-ordinary-shadowable-binding [name-resolution]: tick(x) = x + 100 \n tick(1)
def case_tick_is_an_ordinary_shadowable_binding : Expr :=
  .algorithmExpr (alg [] [] [privateProp "tick" (alg ["x"] [] [] [(.binary .add (.param "x") (.num 100))])] [(.call (.resolve "tick") [.num 1])])
#guard obs case_tick_is_an_ordinary_shadowable_binding == "ok raw=101 n=1"

-- grouped-runtime-member-value-call [name-resolution]: Use(v) = { \n     Box = { \n         public A = v \n         0 \n     } \n     (Box.A)() \n } \n Use(5)
def case_grouped_runtime_member_value_call : Expr :=
  .algorithmExpr (alg [] [] [privateProp "Use" (alg ["v"] [] [privateProp "Box" (alg [] [] [{ (publicLocalProp "A" (.localCapturedAncestorParams ["v"]) (.alias none [] [] (.param "v"))) with requiredOwnerDepths := some [("v", some 1)] }] [.num 0])] [(.call (.dotCall (.resolve "Box") "A" none) [])])] [(.call (.resolve "Use") [.num 5])])
#guard obs case_grouped_runtime_member_value_call == "ok raw=5 n=1"

-- grouped-runtime-member-value-arity [errors]: Use(v) = { \n     Box = { \n         public A = v \n         0 \n     } \n     (Box.A)(1) \n } \n Use(5)
def case_grouped_runtime_member_value_arity : Expr :=
  .algorithmExpr (alg [] [] [privateProp "Use" (alg ["v"] [] [privateProp "Box" (alg [] [] [{ (publicLocalProp "A" (.localCapturedAncestorParams ["v"]) (.alias none [] [] (.param "v"))) with requiredOwnerDepths := some [("v", some 1)] }] [.num 0])] [(.call (.dotCall (.resolve "Box") "A" none) [.num 1])])] [(.call (.resolve "Use") [.num 5])])
#guard obs case_grouped_runtime_member_value_arity == "err arity"

#guard errorObs case_grouped_runtime_member_value_arity == .matched (some { kind := "arity", names := [], counts := [0, 1] })
-- open-reference-private-member-provides-public-names [name-resolution]: open A \n Lib = { \n     Sub = { \n         public Q(x) = x + 1 \n     } \n } \n A = Lib.Sub \n Q(5)
def case_open_reference_private_member_provides_public_names : Expr :=
  .algorithmExpr (alg [] [.resolve "A"] [privateProp "Lib" (alg [] [] [privateProp "Sub" (alg [] [] [publicProp "Q" (alg ["x"] [] [] [(.binary .add (.param "x") (.num 1))])] [])] []), privateProp "A" (.alias none [] [] ((.dotCall (.resolve "Lib") "Sub" none)))] [(.call (.resolve "Q") [.num 5])])
#guard obs case_open_reference_private_member_provides_public_names == "ok raw=6 n=1"

-- open-runtime-link-provides-its-own-namespace [name-resolution]: Cap(meta r) = r \n Inc(x) = x + 1 \n L = Cap(Inc(1)).Algorithm \n K = { \n     open L \n     5 \n } \n K
def case_open_runtime_link_provides_its_own_namespace : Expr :=
  .algorithmExpr (alg [] [] [privateProp "L" (.alias none [] [] ((.dotCall (.call (.resolve "Cap") [(.call (.resolve "Inc") [.num 1])]) "Algorithm" none))), privateProp "K" (alg [] [.resolve "L"] [] [.num 5]), privateProp "Cap" (algWithParameters [{ name := "r", kind := .metaRef }] [] [] [.param "r"]), privateProp "Inc" (alg ["x"] [] [] [(.binary .add (.param "x") (.num 1))])] [.resolve "K"])
#guard obs case_open_runtime_link_provides_its_own_namespace == "ok raw=5 n=1"

-- open-of-a-link-over-a-cyclic-head-compiles-in-every-order [name-resolution]: P5 = { \n     open P3 \n     Z \n } \n P6 = P6 \n P3 = P6.Algorithm \n P5(1)
def case_open_of_a_link_over_a_cyclic_head_compiles_in_every_order : Expr :=
  .algorithmExpr (alg [] [] [privateProp "P5" (alg ["Z"] [.resolve "P3"] [] [.param "Z"]), privateProp "P6" (alg [] [] [] [.resolve "P6"]), privateProp "P3" (.alias none [] [] ((.dotCall (.resolve "P6") "Algorithm" none)))] [(.call (.resolve "P5") [.num 1])])
#guard obs case_open_of_a_link_over_a_cyclic_head_compiles_in_every_order == "ok raw=1 n=1"

-- receiver-expansion-return-through-a-reference [name-resolution]: A = B \n B = { \n     public M = C \n     0 \n } \n C = A.M.abs \n 7
def case_receiver_expansion_return_through_a_reference : Expr :=
  .algorithmExpr (alg [] [] [privateProp "A" (.alias none [] [] (.resolve "B")), privateProp "B" (alg [] [] [publicProp "M" (.alias none [] [] (.resolve "C"))] [.num 0]), privateProp "C" (alg [] [] [] [(.dotCall (.dotCall (.resolve "A") "M" none) "abs" none)])] [.num 7])
#guard obs case_receiver_expansion_return_through_a_reference == "ok raw=7 n=1"

-- receiver-expansion-return-through-a-reference-link [name-resolution]: A = B \n B = { \n     public M = C \n     0 \n } \n C = A.M.Algorithm \n 7
def case_receiver_expansion_return_through_a_reference_link : Expr :=
  .algorithmExpr (alg [] [] [privateProp "A" (.alias none [] [] (.resolve "B")), privateProp "B" (alg [] [] [publicProp "M" (.alias none [] [] (.resolve "C"))] [.num 0]), privateProp "C" (.alias none [] [] ((.dotCall (.dotCall (.resolve "A") "M" none) "Algorithm" none)))] [.num 7])
#guard obs case_receiver_expansion_return_through_a_reference_link == "ok raw=7 n=1"

-- receiver-expansion-return-through-a-self-member [name-resolution]: B = { \n     public M = B \n     public N = C \n     0 \n } \n C = B.M.N.abs \n 7
def case_receiver_expansion_return_through_a_self_member : Expr :=
  .algorithmExpr (alg [] [] [privateProp "B" (alg [] [] [publicProp "M" (.alias none [] [] (.resolve "B")), publicProp "N" (.alias none [] [] (.resolve "C"))] [.num 0]), privateProp "C" (alg [] [] [] [(.dotCall (.dotCall (.dotCall (.resolve "B") "M" none) "N" none) "abs" none)])] [.num 7])
#guard obs case_receiver_expansion_return_through_a_self_member == "ok raw=7 n=1"

-- receiver-expansion-consumed-members-are-no-return [name-resolution]: Q = { \n     public V = 5 \n } \n B = { \n     public M = B \n     public N = Q \n     0 \n } \n C = B.M.M.N \n C.V
def case_receiver_expansion_consumed_members_are_no_return : Expr :=
  .algorithmExpr (alg [] [] [privateProp "Q" (alg [] [] [publicProp "V" (alg [] [] [] [.num 5])] []), privateProp "B" (alg [] [] [publicProp "M" (.alias none [] [] (.resolve "B")), publicProp "N" (.alias none [] [] (.resolve "Q"))] [.num 0]), privateProp "C" (.alias none [] [] ((.dotCall (.dotCall (.dotCall (.resolve "B") "M" none) "M" none) "N" none)))] [(.dotCall (.resolve "C") "V" none)])
#guard obs case_receiver_expansion_consumed_members_are_no_return == "ok raw=5 n=1"

-- open-nested-member-receivers-reach-the-written-depth [name-resolution]: A = { \n     public N = Z \n     public V = 1 \n } \n Z = { \n     public N = A \n     public V = 2 \n } \n C0 = A \n C1 = C0.N \n D2 = C1 \n C2 = D2.N \n C3 = C2.N \n B = { \n     open C3 \n     V \n } \n E = { \n     open C2 \n     V \n } \n B, E
def case_open_nested_member_receivers_reach_the_written_depth : Expr :=
  .algorithmExpr (alg [] [] [privateProp "A" (alg [] [] [publicProp "N" (.alias none [] [] (.resolve "Z")), publicProp "V" (alg [] [] [] [.num 1])] []), privateProp "Z" (alg [] [] [publicProp "N" (.alias none [] [] (.resolve "A")), publicProp "V" (alg [] [] [] [.num 2])] []), privateProp "C0" (.alias none [] [] (.resolve "A")), privateProp "C1" (.alias none [] [] ((.dotCall (.resolve "C0") "N" none))), privateProp "D2" (.alias none [] [] (.resolve "C1")), privateProp "C2" (.alias none [] [] ((.dotCall (.resolve "D2") "N" none))), privateProp "C3" (.alias none [] [] ((.dotCall (.resolve "C2") "N" none))), privateProp "B" (.alias none [.resolve "C3"] [] (.resolve "V") none false), privateProp "E" (.alias none [.resolve "C2"] [] (.resolve "V") none false)] [.resolve "B", .resolve "E"])
#guard obs case_open_nested_member_receivers_reach_the_written_depth == "ok raw=S[2, 1] n=2"

-- dot-nested-member-receivers-reach-the-written-depth [name-resolution]: A = { \n     public N = Z \n     public V = 1 \n } \n Z = { \n     public N = A \n     public V = 2 \n } \n C0 = A \n C1 = C0.N \n D2 = C1 \n C2 = D2.N \n C3 = C2.N \n C3.V, C2.V
def case_dot_nested_member_receivers_reach_the_written_depth : Expr :=
  .algorithmExpr (alg [] [] [privateProp "A" (alg [] [] [publicProp "N" (.alias none [] [] (.resolve "Z")), publicProp "V" (alg [] [] [] [.num 1])] []), privateProp "Z" (alg [] [] [publicProp "N" (.alias none [] [] (.resolve "A")), publicProp "V" (alg [] [] [] [.num 2])] []), privateProp "C0" (.alias none [] [] (.resolve "A")), privateProp "C1" (.alias none [] [] ((.dotCall (.resolve "C0") "N" none))), privateProp "D2" (.alias none [] [] (.resolve "C1")), privateProp "C2" (.alias none [] [] ((.dotCall (.resolve "D2") "N" none))), privateProp "C3" (.alias none [] [] ((.dotCall (.resolve "C2") "N" none)))] [(.dotCall (.resolve "C3") "V" none), (.dotCall (.resolve "C2") "V" none)])
#guard obs case_dot_nested_member_receivers_reach_the_written_depth == "ok raw=S[2, 1] n=2"

-- output-spread-marked-call-spreads-its-rows [item-supply-vs-value]: A(x, y)* = x, y \n A(1, 2) \n A(3, 4)
def case_output_spread_marked_call_spreads_its_rows : Expr :=
  .algorithmExpr (alg [] [] [privateProp "A" (alg ["x", "y"] [] [] [.param "x", .param "y"])] [(.sequenceSpread (.call (.resolve "A") [.num 1, .num 2])), (.sequenceSpread (.call (.resolve "A") [.num 3, .num 4]))])
#guard obs case_output_spread_marked_call_spreads_its_rows == "ok raw=S[1, 2, 3, 4] n=4"

-- output-spread-argument-and-element-slots [item-supply-vs-value]: A(x, y)* = x, y \n Add(x, y) = x + y \n Add(A(1, 2)), [A(1, 2), A(3, 4)]
def case_output_spread_argument_and_element_slots : Expr :=
  .algorithmExpr (alg [] [] [privateProp "A" (alg ["x", "y"] [] [] [.param "x", .param "y"]), privateProp "Add" (alg ["x", "y"] [] [] [(.binary .add (.param "x") (.param "y"))])] [(.call (.resolve "Add") [(.sequenceSpread (.call (.resolve "A") [.num 1, .num 2]))]), (.listLiteral [(.sequenceSpread (.call (.resolve "A") [.num 1, .num 2])), (.sequenceSpread (.call (.resolve "A") [.num 3, .num 4]))])])
#guard obs case_output_spread_argument_and_element_slots == "ok raw=S[3, L[1, 2, 3, 4]] n=2"

-- output-spread-alias-inherits-the-marker [item-supply-vs-value]: A(x, y)* = x, y \n B = A \n [B(3, 4)]
def case_output_spread_alias_inherits_the_marker : Expr :=
  .algorithmExpr (alg [] [] [privateProp "B" (.alias none [] [] (.resolve "A")), privateProp "A" (alg ["x", "y"] [] [] [.param "x", .param "y"])] [(.listLiteral [(.sequenceSpread (.call (.resolve "B") [.num 3, .num 4]))])])
#guard obs case_output_spread_alias_inherits_the_marker == "ok raw=L[3, 4] n=1"

-- output-spread-value-positions-keep-one-value [item-supply-vs-value]: A(x, y)* = x, y \n A(1, 2)[0], count({ A(1, 2) }), count([A(1, 2)])
def case_output_spread_value_positions_keep_one_value : Expr :=
  .algorithmExpr (alg [] [] [privateProp "A" (alg ["x", "y"] [] [] [.param "x", .param "y"])] [(.index (.call (.resolve "A") [.num 1, .num 2]) [.num 0]), (.call (.resolve "count") [(.algorithmExpr (alg [] [] [] [(.sequenceSpread (.call (.resolve "A") [.num 1, .num 2]))]))]), (.call (.resolve "count") [(.listLiteral [(.sequenceSpread (.call (.resolve "A") [.num 1, .num 2]))])])])
#guard obs case_output_spread_value_positions_keep_one_value == "ok raw=S[1, 2, 2] n=3"

-- output-spread-builtin-argument-is-spread-too [errors]: A(x, y)* = x, y \n count(A(1, 2))
def case_output_spread_builtin_argument_is_spread_too : Expr :=
  .algorithmExpr (alg [] [] [privateProp "A" (alg ["x", "y"] [] [] [.param "x", .param "y"])] [(.call (.resolve "count") [(.sequenceSpread (.call (.resolve "A") [.num 1, .num 2]))])])
#guard obs case_output_spread_builtin_argument_is_spread_too == "err arity"

#guard errorObs case_output_spread_builtin_argument_is_spread_too == .matched (some { kind := "arity", names := [], counts := [1, 2] })
-- output-spread-not-through-a-parameter [item-supply-vs-value]: A(x, y)* = x, y \n Apply(f) = count(f(1, 2)) \n Apply(A)
def case_output_spread_not_through_a_parameter : Expr :=
  .algorithmExpr (alg [] [] [privateProp "A" (alg ["x", "y"] [] [] [.param "x", .param "y"]), privateProp "Apply" (alg ["f"] [] [] [(.call (.resolve "count") [(.call (.param "f") [.num 1, .num 2])])])] [(.call (.resolve "Apply") [.resolve "A"])])
#guard obs case_output_spread_not_through_a_parameter == "ok raw=2 n=1"

-- output-spread-lifted-call-spreads [item-supply-vs-value]: A(x, y)* = x, y \n S = [A] \n S(1, 2)
def case_output_spread_lifted_call_spreads : Expr :=
  .algorithmExpr (alg [] [] [privateProp "S" (alg ["x", "y"] [] [] [(.listLiteral [(.sequenceSpread (.call (.resolve "A") [.param "x", .param "y"]))])]), privateProp "A" (alg ["x", "y"] [] [] [.param "x", .param "y"])] [(.call (.resolve "S") [.num 1, .num 2])])
#guard obs case_output_spread_lifted_call_spreads == "ok raw=L[1, 2] n=1"

-- output-spread-loop-step-through-a-wrapper [item-supply-vs-value]: Fib(a, b)* = b, a + b \n Step(a, b) = Fib(a, b) \n Step(0, 1).repeat(10)
def case_output_spread_loop_step_through_a_wrapper : Expr :=
  .algorithmExpr (alg [] [] [privateProp "Fib" (alg ["a", "b"] [] [] [.param "b", (.binary .add (.param "a") (.param "b"))]), privateProp "Step" (alg ["a", "b"] [] [] [(.sequenceSpread (.call (.resolve "Fib") [.param "a", .param "b"]))])] [(.dotCall (.call (.resolve "Step") [.num 0, .num 1]) "repeat" (some [.num 10]))])
#guard obs case_output_spread_loop_step_through_a_wrapper == "ok raw=S[55, 89] n=1"

-- output-spread-marked-call-as-loop-receiver [errors]: Fib(a, b)* = b, a + b \n Fib(0, 1).repeat(10)
def case_output_spread_marked_call_as_loop_receiver : Expr :=
  .algorithmExpr (alg [] [] [privateProp "Fib" (alg ["a", "b"] [] [] [.param "b", (.binary .add (.param "a") (.param "b"))])] [(.call (.resolve "repeat") [(.sequenceSpread (.call (.resolve "Fib") [.num 0, .num 1])), .num 10])])
#guard obs case_output_spread_marked_call_as_loop_receiver == "err arity"

#guard errorObs case_output_spread_marked_call_as_loop_receiver == .matched (some { kind := "arity", names := [], counts := [2, 3] })
-- output-spread-zero-parameter-only-explicit-calls [item-supply-vs-value]: P* = 1, 2 \n count(P), [P()]
def case_output_spread_zero_parameter_only_explicit_calls : Expr :=
  .algorithmExpr (alg [] [] [privateProp "P" (alg [] [] [] [.num 1, .num 2])] [(.call (.resolve "count") [.resolve "P"]), (.listLiteral [(.sequenceSpread (.call (.resolve "P") []))])])
#guard obs case_output_spread_zero_parameter_only_explicit_calls == "ok raw=S[2, L[1, 2]] n=2"

-- output-spread-argument-runs-at-formation [errors]: D(x, y)* = x / y, y \n FirstOf(a, *rest) = a \n FirstOf(5, D(1, 0))
def case_output_spread_argument_runs_at_formation : Expr :=
  .algorithmExpr (alg [] [] [privateProp "D" (alg ["x", "y"] [] [] [(.binary .div (.param "x") (.param "y")), .param "y"]), privateProp "FirstOf" (algWithParameters [{ name := "a" }, { name := "rest", kind := .collecting }] [] [] [.param "a"])] [(.call (.resolve "FirstOf") [.num 5, (.sequenceSpread (.call (.resolve "D") [.num 1, .num 0]))])])
#guard obs case_output_spread_argument_runs_at_formation == "err div0"

-- output-spread-opens-one-level [item-supply-vs-value]: G* = [[1, 2], [3]] \n [G()], (G(), 9)
def case_output_spread_opens_one_level : Expr :=
  .algorithmExpr (alg [] [] [privateProp "G" (alg [] [] [] [(.listLiteral [(.listLiteral [.num 1, .num 2]), (.listLiteral [.num 3])])])] [(.listLiteral [(.sequenceSpread (.call (.resolve "G") []))]), (.capture [(.sequenceSpread (.call (.resolve "G") [])), .num 9])])
#guard obs case_output_spread_opens_one_level == "ok raw=S[L[L[1, 2], L[3]], S[L[1, 2], L[3], 9]] n=2"

-- output-spread-receiver-edge-is-the-lowered-call [item-supply-vs-value]: A(x, y)* = x, y \n Add3(a, b, c) = a + b + c \n H = A(x, y).F(3) \n H(Add3, 1, 2)
def case_output_spread_receiver_edge_is_the_lowered_call : Expr :=
  .algorithmExpr (alg [] [] [privateProp "H" (alg ["F", "x", "y"] [] [] [(.call (.param "F") [(.sequenceSpread (.call (.resolve "A") [.param "x", .param "y"])), .num 3])]), privateProp "A" (alg ["x", "y"] [] [] [.param "x", .param "y"]), privateProp "Add3" (alg ["a", "b", "c"] [] [] [(.binary .add (.binary .add (.param "a") (.param "b")) (.param "c"))])] [(.call (.resolve "H") [.resolve "Add3", .num 1, .num 2])])
#guard obs case_output_spread_receiver_edge_is_the_lowered_call == "ok raw=6 n=1"

-- output-spread-lifted-call-ends-known-positions [errors]: P(x)* = [x] \n Add(a, b) = a + b \n Inc(x) = x + 1 \n H = reduce(P, Add, Inc) \n H(1)
def case_output_spread_lifted_call_ends_known_positions : Expr :=
  .algorithmExpr (alg [] [] [privateProp "H" (alg ["x"] [] [] [(.call (.resolve "reduce") [(.sequenceSpread (.call (.resolve "P") [.param "x"])), .resolve "Add", .resolve "Inc"])]), privateProp "P" (alg ["x"] [] [] [(.listLiteral [.param "x"])]), privateProp "Add" (alg ["a", "b"] [] [] [(.binary .add (.param "a") (.param "b"))]), privateProp "Inc" (alg ["x"] [] [] [(.binary .add (.param "x") (.num 1))])] [(.call (.resolve "H") [.num 1])])
#guard obs case_output_spread_lifted_call_ends_known_positions == "err arity"

-- output-spread-reference-certainly-read [item-supply-vs-value]: Q = [[1, 2], 3] \n P* = Q[0] \n Add(a, b) = a + b \n Inc(x) = x + 1 \n H = reduce(P, Add, Inc) \n H(-3)
def case_output_spread_reference_certainly_read : Expr :=
  .algorithmExpr (alg [] [] [privateProp "Q" (alg [] [] [] [(.listLiteral [(.listLiteral [.num 1, .num 2]), .num 3])]), privateProp "P" (alg [] [] [] [(.index (.resolve "Q") [.num 0])]), privateProp "H" (alg ["x"] [] [] [(.call (.resolve "reduce") [.resolve "P", .resolve "Add", (.call (.resolve "Inc") [.param "x"])])]), privateProp "Add" (alg ["a", "b"] [] [] [(.binary .add (.param "a") (.param "b"))]), privateProp "Inc" (alg ["x"] [] [] [(.binary .add (.param "x") (.num 1))])] [(.call (.resolve "H") [(.unary .minus (.num 3))])])
#guard obs case_output_spread_reference_certainly_read == "ok raw=1 n=1"

-- output-spread-property-captures-range-items [item-supply-vs-value]: R(a, b)* = range(a, b) \n V = R(1, 3) \n V == [1, 2, 3], V == (1, 2, 3)
def case_output_spread_property_captures_range_items : Expr :=
  .algorithmExpr (alg [] [] [privateProp "V" (alg [] [] [] [(.sequenceSpread (.call (.resolve "R") [.num 1, .num 3]))]), privateProp "R" (alg ["a", "b"] [] [] [(.call (.resolve "range") [.param "a", .param "b"])])] [(.comparison (.resolve "V") [{ op := .eq, operand := (.listLiteral [.num 1, .num 2, .num 3]) }]), (.comparison (.resolve "V") [{ op := .eq, operand := (.capture [.num 1, .num 2, .num 3]) }])])
#guard obs case_output_spread_property_captures_range_items == "ok raw=S[false, true] n=2"

-- exposure-shape-member-dot-path-row-capture-inside [access-boundaries]: F(y) = { \n   Lib = { \n     public Sub = { \n       public Q = 1 \n       y \n     } \n     0 \n   } \n   A = Lib.Sub.Q + 0 \n   A \n } \n F(5), F(7)
def case_exposure_shape_member_dot_path_row_capture_inside : Expr :=
  .algorithmExpr (alg [] [] [privateProp "F" (alg ["y"] [] [privateProp "Lib" (alg [] [] [{ (publicLocalProp "Sub" (.localCapturedAncestorParams ["y"]) (.alias none [] [publicProp "Q" (alg [] [] [] [.num 1])] (.param "y") none false)) with requiredOwnerDepths := some [("y", some 1)] }] [.num 0]), { (privateLocalProp "A" (.localCapturedAncestorParams ["y"]) (alg [] [] [] [(.binary .add (.dotCall (.dotCall (.resolve "Lib") "Sub" none) "Q" none) (.num 0))])) with requiredOwnerDepths := some [("y", some 0)] }] [.resolve "A"])] [(.call (.resolve "F") [.num 5]), (.call (.resolve "F") [.num 7])])
#guard obs case_exposure_shape_member_dot_path_row_capture_inside == "ok raw=S[1, 1] n=2"

-- exposure-shape-member-dot-path-member-capture-inside [access-boundaries]: F(y) = { \n   Lib = { \n     public Sub = { \n       public Q = y \n       0 \n     } \n     0 \n   } \n   A = Lib.Sub.Q + 0 \n   A \n } \n F(5), F(7)
def case_exposure_shape_member_dot_path_member_capture_inside : Expr :=
  .algorithmExpr (alg [] [] [privateProp "F" (alg ["y"] [] [privateProp "Lib" (alg [] [] [publicProp "Sub" (alg [] [] [{ (publicLocalProp "Q" (.localCapturedAncestorParams ["y"]) (.alias none [] [] (.param "y"))) with requiredOwnerDepths := some [("y", some 2)] }] [.num 0])] [.num 0]), { (privateLocalProp "A" (.localCapturedAncestorParams ["y"]) (alg [] [] [] [(.binary .add (.dotCall (.dotCall (.resolve "Lib") "Sub" none) "Q" none) (.num 0))])) with requiredOwnerDepths := some [("y", some 0)] }] [.resolve "A"])] [(.call (.resolve "F") [.num 5]), (.call (.resolve "F") [.num 7])])
#guard obs case_exposure_shape_member_dot_path_member_capture_inside == "ok raw=S[5, 7] n=2"

-- exposure-shape-member-dotted-open-row-capture-inside [access-boundaries]: F(y) = { \n   Lib = { \n     public Sub = { \n       public Q = 1 \n       y \n     } \n     0 \n   } \n   A = { \n     open Lib.Sub \n     Q + 0 \n   } \n   A \n } \n F(5), F(7)
def case_exposure_shape_member_dotted_open_row_capture_inside : Expr :=
  .algorithmExpr (alg [] [] [privateProp "F" (alg ["y"] [] [privateProp "Lib" (alg [] [] [{ (publicLocalProp "Sub" (.localCapturedAncestorParams ["y"]) (.alias none [] [publicProp "Q" (alg [] [] [] [.num 1])] (.param "y") none false)) with requiredOwnerDepths := some [("y", some 1)] }] [.num 0]), { (privateLocalProp "A" (.localCapturedAncestorParams ["y"]) (alg [] [(.dotCall (.resolve "Lib") "Sub" none)] [] [(.binary .add (.resolve "Q") (.num 0))])) with requiredOwnerDepths := some [("y", some 0)] }] [.resolve "A"])] [(.call (.resolve "F") [.num 5]), (.call (.resolve "F") [.num 7])])
#guard obs case_exposure_shape_member_dotted_open_row_capture_inside == "ok raw=S[1, 1] n=2"

-- exposure-shape-member-dotted-open-member-capture-inside [access-boundaries]: F(y) = { \n   Lib = { \n     public Sub = { \n       public Q = y \n       0 \n     } \n     0 \n   } \n   A = { \n     open Lib.Sub \n     Q + 0 \n   } \n   A \n } \n F(5), F(7)
def case_exposure_shape_member_dotted_open_member_capture_inside : Expr :=
  .algorithmExpr (alg [] [] [privateProp "F" (alg ["y"] [] [privateProp "Lib" (alg [] [] [publicProp "Sub" (alg [] [] [{ (publicLocalProp "Q" (.localCapturedAncestorParams ["y"]) (.alias none [] [] (.param "y"))) with requiredOwnerDepths := some [("y", some 2)] }] [.num 0])] [.num 0]), { (privateLocalProp "A" (.localCapturedAncestorParams ["y"]) (alg [] [(.dotCall (.resolve "Lib") "Sub" none)] [] [(.binary .add (.resolve "Q") (.num 0))])) with requiredOwnerDepths := some [("y", some 0)] }] [.resolve "A"])] [(.call (.resolve "F") [.num 5]), (.call (.resolve "F") [.num 7])])
#guard obs case_exposure_shape_member_dotted_open_member_capture_inside == "ok raw=S[5, 7] n=2"

-- exposure-shape-member-open-of-reference-row-capture-inside [access-boundaries]: F(y) = { \n   Lib = { \n     public Sub = { \n       public Q = 1 \n       y \n     } \n     0 \n   } \n   L = Lib.Sub \n   A = { \n     open L \n     Q + 0 \n   } \n   A \n } \n F(5), F(7)
def case_exposure_shape_member_open_of_reference_row_capture_inside : Expr :=
  .algorithmExpr (alg [] [] [privateProp "F" (alg ["y"] [] [privateProp "Lib" (alg [] [] [{ (publicLocalProp "Sub" (.localCapturedAncestorParams ["y"]) (.alias none [] [publicProp "Q" (alg [] [] [] [.num 1])] (.param "y") none false)) with requiredOwnerDepths := some [("y", some 1)] }] [.num 0]), { (privateLocalProp "L" (.localCapturedAncestorParams ["y"]) (.alias none [] [] ((.dotCall (.resolve "Lib") "Sub" none)))) with requiredOwnerDepths := some [("y", some 0)] }, { (privateLocalProp "A" (.localCapturedAncestorParams ["y"]) (alg [] [.resolve "L"] [] [(.binary .add (.resolve "Q") (.num 0))])) with requiredOwnerDepths := some [("y", some 0)] }] [.resolve "A"])] [(.call (.resolve "F") [.num 5]), (.call (.resolve "F") [.num 7])])
#guard obs case_exposure_shape_member_open_of_reference_row_capture_inside == "ok raw=S[1, 1] n=2"

-- exposure-shape-member-open-of-reference-member-capture-inside [access-boundaries]: F(y) = { \n   Lib = { \n     public Sub = { \n       public Q = y \n       0 \n     } \n     0 \n   } \n   L = Lib.Sub \n   A = { \n     open L \n     Q + 0 \n   } \n   A \n } \n F(5), F(7)
def case_exposure_shape_member_open_of_reference_member_capture_inside : Expr :=
  .algorithmExpr (alg [] [] [privateProp "F" (alg ["y"] [] [privateProp "Lib" (alg [] [] [publicProp "Sub" (alg [] [] [{ (publicLocalProp "Q" (.localCapturedAncestorParams ["y"]) (.alias none [] [] (.param "y"))) with requiredOwnerDepths := some [("y", some 2)] }] [.num 0])] [.num 0]), privateProp "L" (.alias none [] [] ((.dotCall (.resolve "Lib") "Sub" none))), { (privateLocalProp "A" (.localCapturedAncestorParams ["y"]) (alg [] [.resolve "L"] [] [(.binary .add (.resolve "Q") (.num 0))])) with requiredOwnerDepths := some [("y", some 0)] }] [.resolve "A"])] [(.call (.resolve "F") [.num 5]), (.call (.resolve "F") [.num 7])])
#guard obs case_exposure_shape_member_open_of_reference_member_capture_inside == "ok raw=S[5, 7] n=2"

-- exposure-shape-member-enclosing-open-row-capture-inside [access-boundaries]: F(y) = { \n   open Lib.Sub \n   Lib = { \n     public Sub = { \n       public Q = 1 \n       y \n     } \n     0 \n   } \n   A = Q + 0 \n   A \n } \n F(5), F(7)
def case_exposure_shape_member_enclosing_open_row_capture_inside : Expr :=
  .algorithmExpr (alg [] [] [privateProp "F" (alg ["y"] [(.dotCall (.resolve "Lib") "Sub" none)] [privateProp "Lib" (alg [] [] [{ (publicLocalProp "Sub" (.localCapturedAncestorParams ["y"]) (.alias none [] [publicProp "Q" (alg [] [] [] [.num 1])] (.param "y") none false)) with requiredOwnerDepths := some [("y", some 1)] }] [.num 0]), { (privateLocalProp "A" (.localCapturedAncestorParams ["y"]) (alg [] [] [] [(.binary .add (.resolve "Q") (.num 0))])) with requiredOwnerDepths := some [("y", some 0)] }] [.resolve "A"])] [(.call (.resolve "F") [.num 5]), (.call (.resolve "F") [.num 7])])
#guard obs case_exposure_shape_member_enclosing_open_row_capture_inside == "ok raw=S[1, 1] n=2"

-- exposure-shape-member-enclosing-open-member-capture-inside [access-boundaries]: F(y) = { \n   open Lib.Sub \n   Lib = { \n     public Sub = { \n       public Q = y \n       0 \n     } \n     0 \n   } \n   A = Q + 0 \n   A \n } \n F(5), F(7)
def case_exposure_shape_member_enclosing_open_member_capture_inside : Expr :=
  .algorithmExpr (alg [] [] [privateProp "F" (alg ["y"] [(.dotCall (.resolve "Lib") "Sub" none)] [privateProp "Lib" (alg [] [] [publicProp "Sub" (alg [] [] [{ (publicLocalProp "Q" (.localCapturedAncestorParams ["y"]) (.alias none [] [] (.param "y"))) with requiredOwnerDepths := some [("y", some 2)] }] [.num 0])] [.num 0]), { (privateLocalProp "A" (.localCapturedAncestorParams ["y"]) (alg [] [] [] [(.binary .add (.resolve "Q") (.num 0))])) with requiredOwnerDepths := some [("y", some 0)] }] [.resolve "A"])] [(.call (.resolve "F") [.num 5]), (.call (.resolve "F") [.num 7])])
#guard obs case_exposure_shape_member_enclosing_open_member_capture_inside == "ok raw=S[5, 7] n=2"

-- exposure-shape-reference-dot-path-row-capture-inside [access-boundaries]: F(y) = { \n   Lib = { \n     public Sub = { \n       public Q = 1 \n       y \n     } \n     0 \n   } \n   Ref = Lib \n   A = Ref.Sub.Q + 0 \n   A \n } \n F(5), F(7)
def case_exposure_shape_reference_dot_path_row_capture_inside : Expr :=
  .algorithmExpr (alg [] [] [privateProp "F" (alg ["y"] [] [privateProp "Lib" (alg [] [] [{ (publicLocalProp "Sub" (.localCapturedAncestorParams ["y"]) (.alias none [] [publicProp "Q" (alg [] [] [] [.num 1])] (.param "y") none false)) with requiredOwnerDepths := some [("y", some 1)] }] [.num 0]), privateProp "Ref" (.alias none [] [] (.resolve "Lib")), { (privateLocalProp "A" (.localCapturedAncestorParams ["y"]) (alg [] [] [] [(.binary .add (.dotCall (.dotCall (.resolve "Ref") "Sub" none) "Q" none) (.num 0))])) with requiredOwnerDepths := some [("y", some 0)] }] [.resolve "A"])] [(.call (.resolve "F") [.num 5]), (.call (.resolve "F") [.num 7])])
#guard obs case_exposure_shape_reference_dot_path_row_capture_inside == "ok raw=S[1, 1] n=2"

-- exposure-shape-reference-dot-path-member-capture-inside [access-boundaries]: F(y) = { \n   Lib = { \n     public Sub = { \n       public Q = y \n       0 \n     } \n     0 \n   } \n   Ref = Lib \n   A = Ref.Sub.Q + 0 \n   A \n } \n F(5), F(7)
def case_exposure_shape_reference_dot_path_member_capture_inside : Expr :=
  .algorithmExpr (alg [] [] [privateProp "F" (alg ["y"] [] [privateProp "Lib" (alg [] [] [publicProp "Sub" (alg [] [] [{ (publicLocalProp "Q" (.localCapturedAncestorParams ["y"]) (.alias none [] [] (.param "y"))) with requiredOwnerDepths := some [("y", some 2)] }] [.num 0])] [.num 0]), privateProp "Ref" (.alias none [] [] (.resolve "Lib")), { (privateLocalProp "A" (.localCapturedAncestorParams ["y"]) (alg [] [] [] [(.binary .add (.dotCall (.dotCall (.resolve "Ref") "Sub" none) "Q" none) (.num 0))])) with requiredOwnerDepths := some [("y", some 0)] }] [.resolve "A"])] [(.call (.resolve "F") [.num 5]), (.call (.resolve "F") [.num 7])])
#guard obs case_exposure_shape_reference_dot_path_member_capture_inside == "ok raw=S[5, 7] n=2"

-- exposure-shape-reference-dotted-open-row-capture-inside [access-boundaries]: F(y) = { \n   Lib = { \n     public Sub = { \n       public Q = 1 \n       y \n     } \n     0 \n   } \n   Ref = Lib \n   A = { \n     open Ref.Sub \n     Q + 0 \n   } \n   A \n } \n F(5), F(7)
def case_exposure_shape_reference_dotted_open_row_capture_inside : Expr :=
  .algorithmExpr (alg [] [] [privateProp "F" (alg ["y"] [] [privateProp "Lib" (alg [] [] [{ (publicLocalProp "Sub" (.localCapturedAncestorParams ["y"]) (.alias none [] [publicProp "Q" (alg [] [] [] [.num 1])] (.param "y") none false)) with requiredOwnerDepths := some [("y", some 1)] }] [.num 0]), privateProp "Ref" (.alias none [] [] (.resolve "Lib")), { (privateLocalProp "A" (.localCapturedAncestorParams ["y"]) (alg [] [(.dotCall (.resolve "Ref") "Sub" none)] [] [(.binary .add (.resolve "Q") (.num 0))])) with requiredOwnerDepths := some [("y", some 0)] }] [.resolve "A"])] [(.call (.resolve "F") [.num 5]), (.call (.resolve "F") [.num 7])])
#guard obs case_exposure_shape_reference_dotted_open_row_capture_inside == "ok raw=S[1, 1] n=2"

-- exposure-shape-reference-dotted-open-member-capture-inside [access-boundaries]: F(y) = { \n   Lib = { \n     public Sub = { \n       public Q = y \n       0 \n     } \n     0 \n   } \n   Ref = Lib \n   A = { \n     open Ref.Sub \n     Q + 0 \n   } \n   A \n } \n F(5), F(7)
def case_exposure_shape_reference_dotted_open_member_capture_inside : Expr :=
  .algorithmExpr (alg [] [] [privateProp "F" (alg ["y"] [] [privateProp "Lib" (alg [] [] [publicProp "Sub" (alg [] [] [{ (publicLocalProp "Q" (.localCapturedAncestorParams ["y"]) (.alias none [] [] (.param "y"))) with requiredOwnerDepths := some [("y", some 2)] }] [.num 0])] [.num 0]), privateProp "Ref" (.alias none [] [] (.resolve "Lib")), { (privateLocalProp "A" (.localCapturedAncestorParams ["y"]) (alg [] [(.dotCall (.resolve "Ref") "Sub" none)] [] [(.binary .add (.resolve "Q") (.num 0))])) with requiredOwnerDepths := some [("y", some 0)] }] [.resolve "A"])] [(.call (.resolve "F") [.num 5]), (.call (.resolve "F") [.num 7])])
#guard obs case_exposure_shape_reference_dotted_open_member_capture_inside == "ok raw=S[5, 7] n=2"

-- exposure-shape-reference-open-of-reference-row-capture-inside [access-boundaries]: F(y) = { \n   Lib = { \n     public Sub = { \n       public Q = 1 \n       y \n     } \n     0 \n   } \n   Ref = Lib \n   L = Ref.Sub \n   A = { \n     open L \n     Q + 0 \n   } \n   A \n } \n F(5), F(7)
def case_exposure_shape_reference_open_of_reference_row_capture_inside : Expr :=
  .algorithmExpr (alg [] [] [privateProp "F" (alg ["y"] [] [privateProp "Lib" (alg [] [] [{ (publicLocalProp "Sub" (.localCapturedAncestorParams ["y"]) (.alias none [] [publicProp "Q" (alg [] [] [] [.num 1])] (.param "y") none false)) with requiredOwnerDepths := some [("y", some 1)] }] [.num 0]), privateProp "Ref" (.alias none [] [] (.resolve "Lib")), { (privateLocalProp "L" (.localCapturedAncestorParams ["y"]) (.alias none [] [] ((.dotCall (.resolve "Ref") "Sub" none)))) with requiredOwnerDepths := some [("y", some 0)] }, { (privateLocalProp "A" (.localCapturedAncestorParams ["y"]) (alg [] [.resolve "L"] [] [(.binary .add (.resolve "Q") (.num 0))])) with requiredOwnerDepths := some [("y", some 0)] }] [.resolve "A"])] [(.call (.resolve "F") [.num 5]), (.call (.resolve "F") [.num 7])])
#guard obs case_exposure_shape_reference_open_of_reference_row_capture_inside == "ok raw=S[1, 1] n=2"

-- exposure-shape-reference-open-of-reference-member-capture-inside [access-boundaries]: F(y) = { \n   Lib = { \n     public Sub = { \n       public Q = y \n       0 \n     } \n     0 \n   } \n   Ref = Lib \n   L = Ref.Sub \n   A = { \n     open L \n     Q + 0 \n   } \n   A \n } \n F(5), F(7)
def case_exposure_shape_reference_open_of_reference_member_capture_inside : Expr :=
  .algorithmExpr (alg [] [] [privateProp "F" (alg ["y"] [] [privateProp "Lib" (alg [] [] [publicProp "Sub" (alg [] [] [{ (publicLocalProp "Q" (.localCapturedAncestorParams ["y"]) (.alias none [] [] (.param "y"))) with requiredOwnerDepths := some [("y", some 2)] }] [.num 0])] [.num 0]), privateProp "Ref" (.alias none [] [] (.resolve "Lib")), privateProp "L" (.alias none [] [] ((.dotCall (.resolve "Ref") "Sub" none))), { (privateLocalProp "A" (.localCapturedAncestorParams ["y"]) (alg [] [.resolve "L"] [] [(.binary .add (.resolve "Q") (.num 0))])) with requiredOwnerDepths := some [("y", some 0)] }] [.resolve "A"])] [(.call (.resolve "F") [.num 5]), (.call (.resolve "F") [.num 7])])
#guard obs case_exposure_shape_reference_open_of_reference_member_capture_inside == "ok raw=S[5, 7] n=2"

-- exposure-shape-reference-enclosing-open-row-capture-inside [access-boundaries]: F(y) = { \n   open Ref.Sub \n   Lib = { \n     public Sub = { \n       public Q = 1 \n       y \n     } \n     0 \n   } \n   Ref = Lib \n   A = Q + 0 \n   A \n } \n F(5), F(7)
def case_exposure_shape_reference_enclosing_open_row_capture_inside : Expr :=
  .algorithmExpr (alg [] [] [privateProp "F" (alg ["y"] [(.dotCall (.resolve "Ref") "Sub" none)] [privateProp "Lib" (alg [] [] [{ (publicLocalProp "Sub" (.localCapturedAncestorParams ["y"]) (.alias none [] [publicProp "Q" (alg [] [] [] [.num 1])] (.param "y") none false)) with requiredOwnerDepths := some [("y", some 1)] }] [.num 0]), privateProp "Ref" (.alias none [] [] (.resolve "Lib")), { (privateLocalProp "A" (.localCapturedAncestorParams ["y"]) (alg [] [] [] [(.binary .add (.resolve "Q") (.num 0))])) with requiredOwnerDepths := some [("y", some 0)] }] [.resolve "A"])] [(.call (.resolve "F") [.num 5]), (.call (.resolve "F") [.num 7])])
#guard obs case_exposure_shape_reference_enclosing_open_row_capture_inside == "ok raw=S[1, 1] n=2"

-- exposure-shape-reference-enclosing-open-member-capture-inside [access-boundaries]: F(y) = { \n   open Ref.Sub \n   Lib = { \n     public Sub = { \n       public Q = y \n       0 \n     } \n     0 \n   } \n   Ref = Lib \n   A = Q + 0 \n   A \n } \n F(5), F(7)
def case_exposure_shape_reference_enclosing_open_member_capture_inside : Expr :=
  .algorithmExpr (alg [] [] [privateProp "F" (alg ["y"] [(.dotCall (.resolve "Ref") "Sub" none)] [privateProp "Lib" (alg [] [] [publicProp "Sub" (alg [] [] [{ (publicLocalProp "Q" (.localCapturedAncestorParams ["y"]) (.alias none [] [] (.param "y"))) with requiredOwnerDepths := some [("y", some 2)] }] [.num 0])] [.num 0]), privateProp "Ref" (.alias none [] [] (.resolve "Lib")), { (privateLocalProp "A" (.localCapturedAncestorParams ["y"]) (alg [] [] [] [(.binary .add (.resolve "Q") (.num 0))])) with requiredOwnerDepths := some [("y", some 0)] }] [.resolve "A"])] [(.call (.resolve "F") [.num 5]), (.call (.resolve "F") [.num 7])])
#guard obs case_exposure_shape_reference_enclosing_open_member_capture_inside == "ok raw=S[5, 7] n=2"

-- exposure-shape-carrier-dot-path-row-capture-inside [access-boundaries]: F(y) = { \n   Base = { \n     0 \n   } \n   Car = { \n     public Sub = { \n       public Q = 1 \n       y \n     } \n     Base \n   } \n   A = Car.Sub.Q + 0 \n   A \n } \n F(5), F(7)
def case_exposure_shape_carrier_dot_path_row_capture_inside : Expr :=
  .algorithmExpr (alg [] [] [privateProp "F" (alg ["y"] [] [privateProp "Base" (alg [] [] [] [.num 0]), privateProp "Car" (.alias none [] [{ (publicLocalProp "Sub" (.localCapturedAncestorParams ["y"]) (.alias none [] [publicProp "Q" (alg [] [] [] [.num 1])] (.param "y") none false)) with requiredOwnerDepths := some [("y", some 1)] }] (.resolve "Base") none false), { (privateLocalProp "A" (.localCapturedAncestorParams ["y"]) (alg [] [] [] [(.binary .add (.dotCall (.dotCall (.resolve "Car") "Sub" none) "Q" none) (.num 0))])) with requiredOwnerDepths := some [("y", some 0)] }] [.resolve "A"])] [(.call (.resolve "F") [.num 5]), (.call (.resolve "F") [.num 7])])
#guard obs case_exposure_shape_carrier_dot_path_row_capture_inside == "ok raw=S[1, 1] n=2"

-- exposure-shape-carrier-dot-path-member-capture-inside [access-boundaries]: F(y) = { \n   Base = { \n     0 \n   } \n   Car = { \n     public Sub = { \n       public Q = y \n       0 \n     } \n     Base \n   } \n   A = Car.Sub.Q + 0 \n   A \n } \n F(5), F(7)
def case_exposure_shape_carrier_dot_path_member_capture_inside : Expr :=
  .algorithmExpr (alg [] [] [privateProp "F" (alg ["y"] [] [privateProp "Base" (alg [] [] [] [.num 0]), privateProp "Car" (.alias none [] [publicProp "Sub" (alg [] [] [{ (publicLocalProp "Q" (.localCapturedAncestorParams ["y"]) (.alias none [] [] (.param "y"))) with requiredOwnerDepths := some [("y", some 2)] }] [.num 0])] (.resolve "Base") none false), { (privateLocalProp "A" (.localCapturedAncestorParams ["y"]) (alg [] [] [] [(.binary .add (.dotCall (.dotCall (.resolve "Car") "Sub" none) "Q" none) (.num 0))])) with requiredOwnerDepths := some [("y", some 0)] }] [.resolve "A"])] [(.call (.resolve "F") [.num 5]), (.call (.resolve "F") [.num 7])])
#guard obs case_exposure_shape_carrier_dot_path_member_capture_inside == "ok raw=S[5, 7] n=2"

-- exposure-shape-carrier-dotted-open-row-capture-inside [access-boundaries]: F(y) = { \n   Base = { \n     0 \n   } \n   Car = { \n     public Sub = { \n       public Q = 1 \n       y \n     } \n     Base \n   } \n   A = { \n     open Car.Sub \n     Q + 0 \n   } \n   A \n } \n F(5), F(7)
def case_exposure_shape_carrier_dotted_open_row_capture_inside : Expr :=
  .algorithmExpr (alg [] [] [privateProp "F" (alg ["y"] [] [privateProp "Base" (alg [] [] [] [.num 0]), privateProp "Car" (.alias none [] [{ (publicLocalProp "Sub" (.localCapturedAncestorParams ["y"]) (.alias none [] [publicProp "Q" (alg [] [] [] [.num 1])] (.param "y") none false)) with requiredOwnerDepths := some [("y", some 1)] }] (.resolve "Base") none false), { (privateLocalProp "A" (.localCapturedAncestorParams ["y"]) (alg [] [(.dotCall (.resolve "Car") "Sub" none)] [] [(.binary .add (.resolve "Q") (.num 0))])) with requiredOwnerDepths := some [("y", some 0)] }] [.resolve "A"])] [(.call (.resolve "F") [.num 5]), (.call (.resolve "F") [.num 7])])
#guard obs case_exposure_shape_carrier_dotted_open_row_capture_inside == "ok raw=S[1, 1] n=2"

-- exposure-shape-carrier-dotted-open-member-capture-inside [access-boundaries]: F(y) = { \n   Base = { \n     0 \n   } \n   Car = { \n     public Sub = { \n       public Q = y \n       0 \n     } \n     Base \n   } \n   A = { \n     open Car.Sub \n     Q + 0 \n   } \n   A \n } \n F(5), F(7)
def case_exposure_shape_carrier_dotted_open_member_capture_inside : Expr :=
  .algorithmExpr (alg [] [] [privateProp "F" (alg ["y"] [] [privateProp "Base" (alg [] [] [] [.num 0]), privateProp "Car" (.alias none [] [publicProp "Sub" (alg [] [] [{ (publicLocalProp "Q" (.localCapturedAncestorParams ["y"]) (.alias none [] [] (.param "y"))) with requiredOwnerDepths := some [("y", some 2)] }] [.num 0])] (.resolve "Base") none false), { (privateLocalProp "A" (.localCapturedAncestorParams ["y"]) (alg [] [(.dotCall (.resolve "Car") "Sub" none)] [] [(.binary .add (.resolve "Q") (.num 0))])) with requiredOwnerDepths := some [("y", some 0)] }] [.resolve "A"])] [(.call (.resolve "F") [.num 5]), (.call (.resolve "F") [.num 7])])
#guard obs case_exposure_shape_carrier_dotted_open_member_capture_inside == "ok raw=S[5, 7] n=2"

-- exposure-shape-carrier-open-of-reference-row-capture-inside [access-boundaries]: F(y) = { \n   Base = { \n     0 \n   } \n   Car = { \n     public Sub = { \n       public Q = 1 \n       y \n     } \n     Base \n   } \n   L = Car.Sub \n   A = { \n     open L \n     Q + 0 \n   } \n   A \n } \n F(5), F(7)
def case_exposure_shape_carrier_open_of_reference_row_capture_inside : Expr :=
  .algorithmExpr (alg [] [] [privateProp "F" (alg ["y"] [] [privateProp "Base" (alg [] [] [] [.num 0]), privateProp "Car" (.alias none [] [{ (publicLocalProp "Sub" (.localCapturedAncestorParams ["y"]) (.alias none [] [publicProp "Q" (alg [] [] [] [.num 1])] (.param "y") none false)) with requiredOwnerDepths := some [("y", some 1)] }] (.resolve "Base") none false), { (privateLocalProp "L" (.localCapturedAncestorParams ["y"]) (.alias none [] [] ((.dotCall (.resolve "Car") "Sub" none)))) with requiredOwnerDepths := some [("y", some 0)] }, { (privateLocalProp "A" (.localCapturedAncestorParams ["y"]) (alg [] [.resolve "L"] [] [(.binary .add (.resolve "Q") (.num 0))])) with requiredOwnerDepths := some [("y", some 0)] }] [.resolve "A"])] [(.call (.resolve "F") [.num 5]), (.call (.resolve "F") [.num 7])])
#guard obs case_exposure_shape_carrier_open_of_reference_row_capture_inside == "ok raw=S[1, 1] n=2"

-- exposure-shape-carrier-open-of-reference-member-capture-inside [access-boundaries]: F(y) = { \n   Base = { \n     0 \n   } \n   Car = { \n     public Sub = { \n       public Q = y \n       0 \n     } \n     Base \n   } \n   L = Car.Sub \n   A = { \n     open L \n     Q + 0 \n   } \n   A \n } \n F(5), F(7)
def case_exposure_shape_carrier_open_of_reference_member_capture_inside : Expr :=
  .algorithmExpr (alg [] [] [privateProp "F" (alg ["y"] [] [privateProp "Base" (alg [] [] [] [.num 0]), privateProp "Car" (.alias none [] [publicProp "Sub" (alg [] [] [{ (publicLocalProp "Q" (.localCapturedAncestorParams ["y"]) (.alias none [] [] (.param "y"))) with requiredOwnerDepths := some [("y", some 2)] }] [.num 0])] (.resolve "Base") none false), privateProp "L" (.alias none [] [] ((.dotCall (.resolve "Car") "Sub" none))), { (privateLocalProp "A" (.localCapturedAncestorParams ["y"]) (alg [] [.resolve "L"] [] [(.binary .add (.resolve "Q") (.num 0))])) with requiredOwnerDepths := some [("y", some 0)] }] [.resolve "A"])] [(.call (.resolve "F") [.num 5]), (.call (.resolve "F") [.num 7])])
#guard obs case_exposure_shape_carrier_open_of_reference_member_capture_inside == "ok raw=S[5, 7] n=2"

-- exposure-shape-carrier-enclosing-open-row-capture-inside [access-boundaries]: F(y) = { \n   open Car.Sub \n   Base = { \n     0 \n   } \n   Car = { \n     public Sub = { \n       public Q = 1 \n       y \n     } \n     Base \n   } \n   A = Q + 0 \n   A \n } \n F(5), F(7)
def case_exposure_shape_carrier_enclosing_open_row_capture_inside : Expr :=
  .algorithmExpr (alg [] [] [privateProp "F" (alg ["y"] [(.dotCall (.resolve "Car") "Sub" none)] [privateProp "Base" (alg [] [] [] [.num 0]), privateProp "Car" (.alias none [] [{ (publicLocalProp "Sub" (.localCapturedAncestorParams ["y"]) (.alias none [] [publicProp "Q" (alg [] [] [] [.num 1])] (.param "y") none false)) with requiredOwnerDepths := some [("y", some 1)] }] (.resolve "Base") none false), { (privateLocalProp "A" (.localCapturedAncestorParams ["y"]) (alg [] [] [] [(.binary .add (.resolve "Q") (.num 0))])) with requiredOwnerDepths := some [("y", some 0)] }] [.resolve "A"])] [(.call (.resolve "F") [.num 5]), (.call (.resolve "F") [.num 7])])
#guard obs case_exposure_shape_carrier_enclosing_open_row_capture_inside == "ok raw=S[1, 1] n=2"

-- exposure-shape-carrier-enclosing-open-member-capture-inside [access-boundaries]: F(y) = { \n   open Car.Sub \n   Base = { \n     0 \n   } \n   Car = { \n     public Sub = { \n       public Q = y \n       0 \n     } \n     Base \n   } \n   A = Q + 0 \n   A \n } \n F(5), F(7)
def case_exposure_shape_carrier_enclosing_open_member_capture_inside : Expr :=
  .algorithmExpr (alg [] [] [privateProp "F" (alg ["y"] [(.dotCall (.resolve "Car") "Sub" none)] [privateProp "Base" (alg [] [] [] [.num 0]), privateProp "Car" (.alias none [] [publicProp "Sub" (alg [] [] [{ (publicLocalProp "Q" (.localCapturedAncestorParams ["y"]) (.alias none [] [] (.param "y"))) with requiredOwnerDepths := some [("y", some 2)] }] [.num 0])] (.resolve "Base") none false), { (privateLocalProp "A" (.localCapturedAncestorParams ["y"]) (alg [] [] [] [(.binary .add (.resolve "Q") (.num 0))])) with requiredOwnerDepths := some [("y", some 0)] }] [.resolve "A"])] [(.call (.resolve "F") [.num 5]), (.call (.resolve "F") [.num 7])])
#guard obs case_exposure_shape_carrier_enclosing_open_member_capture_inside == "ok raw=S[5, 7] n=2"

-- exposure-shape-inline-head-dot-path-row-capture-inside [access-boundaries]: F(y) = { \n   A = { \n     public Sub = { \n       public Q = 1 \n       y \n     } \n   }.Sub.Q + 0 \n   A \n } \n F(5), F(7)
def case_exposure_shape_inline_head_dot_path_row_capture_inside : Expr :=
  .algorithmExpr (alg [] [] [privateProp "F" (alg ["y"] [] [{ (privateLocalProp "A" (.localCapturedAncestorParams ["y"]) (alg [] [] [] [(.binary .add (.dotCall (.dotCall (.algorithmExpr (alg [] [] [{ (publicLocalProp "Sub" (.localCapturedAncestorParams ["y"]) (.alias none [] [publicProp "Q" (alg [] [] [] [.num 1])] (.param "y") none false)) with requiredOwnerDepths := some [("y", some 2)] }] [])) "Sub" none) "Q" none) (.num 0))])) with requiredOwnerDepths := some [("y", some 0)] }] [.resolve "A"])] [(.call (.resolve "F") [.num 5]), (.call (.resolve "F") [.num 7])])
#guard obs case_exposure_shape_inline_head_dot_path_row_capture_inside == "ok raw=S[1, 1] n=2"

-- exposure-shape-inline-head-dot-path-member-capture-inside [access-boundaries]: F(y) = { \n   A = { \n     public Sub = { \n       public Q = y \n       0 \n     } \n   }.Sub.Q + 0 \n   A \n } \n F(5), F(7)
def case_exposure_shape_inline_head_dot_path_member_capture_inside : Expr :=
  .algorithmExpr (alg [] [] [privateProp "F" (alg ["y"] [] [{ (privateLocalProp "A" (.localCapturedAncestorParams ["y"]) (alg [] [] [] [(.binary .add (.dotCall (.dotCall (.algorithmExpr (alg [] [] [publicProp "Sub" (alg [] [] [{ (publicLocalProp "Q" (.localCapturedAncestorParams ["y"]) (.alias none [] [] (.param "y"))) with requiredOwnerDepths := some [("y", some 3)] }] [.num 0])] [])) "Sub" none) "Q" none) (.num 0))])) with requiredOwnerDepths := some [("y", some 0)] }] [.resolve "A"])] [(.call (.resolve "F") [.num 5]), (.call (.resolve "F") [.num 7])])
#guard obs case_exposure_shape_inline_head_dot_path_member_capture_inside == "ok raw=S[5, 7] n=2"

-- exposure-shape-inline-head-dotted-open-member-capture-inside [access-boundaries]: F(y) = { \n   A = { \n     open { \n       public Sub = { \n         public Q = y \n         0 \n       } \n     }.Sub \n     Q + 0 \n   } \n   A \n } \n F(5), F(7)
def case_exposure_shape_inline_head_dotted_open_member_capture_inside : Expr :=
  .algorithmExpr (alg [] [] [privateProp "F" (alg ["y"] [] [{ (privateLocalProp "A" (.localCapturedAncestorParams ["y"]) (alg [] [(.dotCall (.algorithmExpr (alg [] [] [publicProp "Sub" (alg [] [] [publicProp "Q" (alg ["y"] [] [] [.param "y"])] [.num 0])] [])) "Sub" none)] [] [(.binary .add (.call (.resolve "Q") [.param "y"]) (.num 0))])) with requiredOwnerDepths := some [("y", some 0)] }] [.resolve "A"])] [(.call (.resolve "F") [.num 5]), (.call (.resolve "F") [.num 7])])
#guard obs case_exposure_shape_inline_head_dotted_open_member_capture_inside == "ok raw=S[5, 7] n=2"

-- exposure-shape-inline-head-open-of-reference-row-capture-inside [access-boundaries]: F(y) = { \n   L = { \n     public Sub = { \n       public Q = 1 \n       y \n     } \n   }.Sub \n   A = { \n     open L \n     Q + 0 \n   } \n   A \n } \n F(5), F(7)
def case_exposure_shape_inline_head_open_of_reference_row_capture_inside : Expr :=
  .algorithmExpr (alg [] [] [privateProp "F" (alg ["y"] [] [{ (privateLocalProp "L" (.localCapturedAncestorParams ["y"]) (.alias none [] [] ((.dotCall (.algorithmExpr (alg [] [] [{ (publicLocalProp "Sub" (.localCapturedAncestorParams ["y"]) (.alias none [] [publicProp "Q" (alg [] [] [] [.num 1])] (.param "y") none false)) with requiredOwnerDepths := some [("y", some 2)] }] [])) "Sub" none)))) with requiredOwnerDepths := some [("y", some 0)] }, { (privateLocalProp "A" (.localCapturedAncestorParams ["y"]) (alg [] [.resolve "L"] [] [(.binary .add (.resolve "Q") (.num 0))])) with requiredOwnerDepths := some [("y", some 0)] }] [.resolve "A"])] [(.call (.resolve "F") [.num 5]), (.call (.resolve "F") [.num 7])])
#guard obs case_exposure_shape_inline_head_open_of_reference_row_capture_inside == "ok raw=S[1, 1] n=2"

-- exposure-shape-inline-head-open-of-reference-member-capture-inside [access-boundaries]: F(y) = { \n   L = { \n     public Sub = { \n       public Q = y \n       0 \n     } \n   }.Sub \n   A = { \n     open L \n     Q + 0 \n   } \n   A \n } \n F(5), F(7)
def case_exposure_shape_inline_head_open_of_reference_member_capture_inside : Expr :=
  .algorithmExpr (alg [] [] [privateProp "F" (alg ["y"] [] [privateProp "L" (.alias none [] [] ((.dotCall (.algorithmExpr (alg [] [] [publicProp "Sub" (alg [] [] [{ (publicLocalProp "Q" (.localCapturedAncestorParams ["y"]) (.alias none [] [] (.param "y"))) with requiredOwnerDepths := some [("y", some 3)] }] [.num 0])] [])) "Sub" none))), { (privateLocalProp "A" (.localCapturedAncestorParams ["y"]) (alg [] [.resolve "L"] [] [(.binary .add (.resolve "Q") (.num 0))])) with requiredOwnerDepths := some [("y", some 0)] }] [.resolve "A"])] [(.call (.resolve "F") [.num 5]), (.call (.resolve "F") [.num 7])])
#guard obs case_exposure_shape_inline_head_open_of_reference_member_capture_inside == "ok raw=S[5, 7] n=2"

-- exposure-shape-inline-head-enclosing-open-member-capture-inside [access-boundaries]: F(y) = { \n   open { \n     public Sub = { \n       public Q = y \n       0 \n     } \n   }.Sub \n   A = Q + 0 \n   A \n } \n F(5), F(7)
def case_exposure_shape_inline_head_enclosing_open_member_capture_inside : Expr :=
  .algorithmExpr (alg [] [] [privateProp "F" (alg ["y"] [(.dotCall (.algorithmExpr (alg [] [] [publicProp "Sub" (alg [] [] [publicProp "Q" (alg ["y"] [] [] [.param "y"])] [.num 0])] [])) "Sub" none)] [{ (privateLocalProp "A" (.localCapturedAncestorParams ["y"]) (alg [] [] [] [(.binary .add (.call (.resolve "Q") [.param "y"]) (.num 0))])) with requiredOwnerDepths := some [("y", some 0)] }] [.resolve "A"])] [(.call (.resolve "F") [.num 5]), (.call (.resolve "F") [.num 7])])
#guard obs case_exposure_shape_inline_head_enclosing_open_member_capture_inside == "ok raw=S[5, 7] n=2"

-- hunt-exposure-inline-block-head-per-call [access-boundaries]: F(y) = { \n   A = { public Q = y * 10 }.Q + 0 \n   A \n } \n F(1), F(2), map([3, 4], F)
def case_hunt_exposure_inline_block_head_per_call : Expr :=
  .algorithmExpr (alg [] [] [privateProp "F" (alg ["y"] [] [{ (privateLocalProp "A" (.localCapturedAncestorParams ["y"]) (alg [] [] [] [(.binary .add (.dotCall (.algorithmExpr (alg [] [] [{ (publicLocalProp "Q" (.localCapturedAncestorParams ["y"]) (alg [] [] [] [(.binary .mul (.param "y") (.num 10))])) with requiredOwnerDepths := some [("y", some 2)] }] [])) "Q" none) (.num 0))])) with requiredOwnerDepths := some [("y", some 0)] }] [.resolve "A"])] [(.call (.resolve "F") [.num 1]), (.call (.resolve "F") [.num 2]), (.call (.resolve "map") [(.listLiteral [.num 3, .num 4]), .resolve "F"])])
#guard obs case_hunt_exposure_inline_block_head_per_call == "ok raw=S[10, 20, L[30, 40]] n=3"

-- hunt-exposure-opened-member-read-per-call [access-boundaries]: F(y) = { \n   open B \n   B = { public Q = y * 10 } \n   R = Q + 0 \n   R \n } \n F(1), F(2), map([3, 4], F)
def case_hunt_exposure_opened_member_read_per_call : Expr :=
  .algorithmExpr (alg [] [] [privateProp "F" (alg ["y"] [.resolve "B"] [privateProp "B" (alg [] [] [{ (publicLocalProp "Q" (.localCapturedAncestorParams ["y"]) (alg [] [] [] [(.binary .mul (.param "y") (.num 10))])) with requiredOwnerDepths := some [("y", some 1)] }] []), { (privateLocalProp "R" (.localCapturedAncestorParams ["y"]) (alg [] [] [] [(.binary .add (.resolve "Q") (.num 0))])) with requiredOwnerDepths := some [("y", some 0)] }] [.resolve "R"])] [(.call (.resolve "F") [.num 1]), (.call (.resolve "F") [.num 2]), (.call (.resolve "map") [(.listLiteral [.num 3, .num 4]), .resolve "F"])])
#guard obs case_hunt_exposure_opened_member_read_per_call == "ok raw=S[10, 20, L[30, 40]] n=3"

-- hunt-exposure-carrier-of-dependent-property-per-call [access-boundaries]: F(y) = { \n   B = y * 10 \n   A = { B } \n   R = A + 0 \n   R \n } \n F(1), F(2), map([3, 4], F)
def case_hunt_exposure_carrier_of_dependent_property_per_call : Expr :=
  .algorithmExpr (alg [] [] [privateProp "F" (alg ["y"] [] [{ (privateLocalProp "B" (.localCapturedAncestorParams ["y"]) (alg [] [] [] [(.binary .mul (.param "y") (.num 10))])) with requiredOwnerDepths := some [("y", some 0)] }, { (privateLocalProp "A" (.localCapturedAncestorParams ["y"]) (.alias none [] [] (.resolve "B") none false)) with requiredOwnerDepths := some [("y", some 0)] }, { (privateLocalProp "R" (.localCapturedAncestorParams ["y"]) (alg [] [] [] [(.binary .add (.resolve "A") (.num 0))])) with requiredOwnerDepths := some [("y", some 0)] }] [.resolve "R"])] [(.call (.resolve "F") [.num 1]), (.call (.resolve "F") [.num 2]), (.call (.resolve "map") [(.listLiteral [.num 3, .num 4]), .resolve "F"])])
#guard obs case_hunt_exposure_carrier_of_dependent_property_per_call == "ok raw=S[10, 20, L[30, 40]] n=3"

-- hunt-exposure-deconstruction-target-per-call [access-boundaries]: F(y) = { \n   a, b = y * 10, y \n   R = a + 0 \n   R \n } \n F(1), F(2), map([3, 4], F)
def case_hunt_exposure_deconstruction_target_per_call : Expr :=
  .algorithmExpr (alg [] [] [privateProp "F" (alg ["y"] [] [{ (privateLocalProp "$deconstruct$0" (.localCapturedAncestorParams ["y"]) (alg [] [] [] [(.binary .mul (.param "y") (.num 10)), .param "y"])) with requiredOwnerDepths := some [("y", some 0)] }, { (privateLocalProp "a" (.localCapturedAncestorParams ["y"]) (alg [] [] [] [(.call (.algorithmExpr (algWithParameterPatterns [.unpacking [.capture { name := "a" }, .capture { name := "b" }]] [] [] [.param "a"])) [.resolve "$deconstruct$0"])])) with requiredOwnerDepths := some [("y", some 0)] }, { (privateLocalProp "b" (.localCapturedAncestorParams ["y"]) (alg [] [] [] [(.call (.algorithmExpr (algWithParameterPatterns [.unpacking [.capture { name := "a" }, .capture { name := "b" }]] [] [] [.param "b"])) [.resolve "$deconstruct$0"])])) with requiredOwnerDepths := some [("y", some 0)] }, { (privateLocalProp "R" (.localCapturedAncestorParams ["y"]) (alg [] [] [] [(.binary .add (.resolve "a") (.num 0))])) with requiredOwnerDepths := some [("y", some 0)] }] [.resolve "R"])] [(.call (.resolve "F") [.num 1]), (.call (.resolve "F") [.num 2]), (.call (.resolve "map") [(.listLiteral [.num 3, .num 4]), .resolve "F"])])
#guard obs case_hunt_exposure_deconstruction_target_per_call == "ok raw=S[10, 20, L[30, 40]] n=3"

-- hunt-exposure-lifted-formula-uses-enclosing-parameter [access-boundaries]: A = y * 10 \n F(y) = { \n   G = A + 0 \n   G \n } \n F(1), F(2), map([3, 4], F)
def case_hunt_exposure_lifted_formula_uses_enclosing_parameter : Expr :=
  .algorithmExpr (alg [] [] [privateProp "A" (alg ["y"] [] [] [(.binary .mul (.param "y") (.num 10))]), privateProp "F" (alg ["y"] [] [{ (privateLocalProp "G" (.localCapturedAncestorParams ["y"]) (alg [] [] [] [(.binary .add (.call (.resolve "A") [.param "y"]) (.num 0))])) with requiredOwnerDepths := some [("y", some 0)] }] [.resolve "G"])] [(.call (.resolve "F") [.num 1]), (.call (.resolve "F") [.num 2]), (.call (.resolve "map") [(.listLiteral [.num 3, .num 4]), .resolve "F"])])
#guard obs case_hunt_exposure_lifted_formula_uses_enclosing_parameter == "ok raw=S[10, 20, L[30, 40]] n=3"

-- hunt-exposure-bare-forwarding-clause-uses-enclosing-parameter [access-boundaries]: Inc(y) = y * 10 \n F(y) = { \n   K(0) = Inc \n   K(n) = n \n   G = K(0) + 0 \n   G \n } \n F(1), F(2), map([3, 4], F)
def case_hunt_exposure_bare_forwarding_clause_uses_enclosing_parameter : Expr :=
  .algorithmExpr (alg [] [] [privateProp "Inc" (alg ["y"] [] [] [(.binary .mul (.param "y") (.num 10))]), privateProp "F" (alg ["y"] [] [{ (privateLocalProp "G" (.localCapturedAncestorParams ["y"]) (alg [] [] [] [(.binary .add (.call (.resolve "K") [.num 0]) (.num 0))])) with requiredOwnerDepths := some [("y", some 0)] }, { (privateLocalProp "K" (.localCapturedAncestorParams ["y"]) (.conditional none [] [⟨.litInt 0, (alg [] [] [] [(.call (.resolve "Inc") [.param "y"])])⟩, ⟨.bind "n", (alg [] [] [] [.param "n"])⟩])) with requiredOwnerDepths := some [("y", some 0)] }] [.resolve "G"])] [(.call (.resolve "F") [.num 1]), (.call (.resolve "F") [.num 2]), (.call (.resolve "map") [(.listLiteral [.num 3, .num 4]), .resolve "F"])])
#guard obs case_hunt_exposure_bare_forwarding_clause_uses_enclosing_parameter == "ok raw=S[10, 20, L[30, 40]] n=3"

-- hunt-exposure-inline-open-target-lifted-with-enclosing-parameter [name-resolution]: F(y) = { \n   open { public Q = y * 10 } \n   A = Q + 0 \n   A \n } \n F(1), F(2), map([3, 4], F)
def case_hunt_exposure_inline_open_target_lifted_with_enclosing_parameter : Expr :=
  .algorithmExpr (alg [] [] [privateProp "F" (alg ["y"] [(.algorithmExpr (alg [] [] [publicProp "Q" (alg ["y"] [] [] [(.binary .mul (.param "y") (.num 10))])] []))] [{ (privateLocalProp "A" (.localCapturedAncestorParams ["y"]) (alg [] [] [] [(.binary .add (.call (.resolve "Q") [.param "y"]) (.num 0))])) with requiredOwnerDepths := some [("y", some 0)] }] [.resolve "A"])] [(.call (.resolve "F") [.num 1]), (.call (.resolve "F") [.num 2]), (.call (.resolve "map") [(.listLiteral [.num 3, .num 4]), .resolve "F"])])
#guard obs case_hunt_exposure_inline_open_target_lifted_with_enclosing_parameter == "ok raw=S[10, 20, L[30, 40]] n=3"

-- hunt-exposure-self-contained-property-fresh-in-every-call [access-boundaries]: F(y) = { \n   A = tick() \n   A + y * 0 \n } \n F(1), F(2), map([3, 4], F)
def case_hunt_exposure_self_contained_property_fresh_in_every_call : Expr :=
  .algorithmExpr (alg [] [] [privateProp "F" (alg ["y"] [] [privateProp "A" (alg [] [] [] [(.call (.resolve "tick") [])])] [(.binary .add (.resolve "A") (.binary .mul (.param "y") (.num 0)))])] [(.call (.resolve "F") [.num 1]), (.call (.resolve "F") [.num 2]), (.call (.resolve "map") [(.listLiteral [.num 3, .num 4]), .resolve "F"])])
#guard obs case_hunt_exposure_self_contained_property_fresh_in_every_call == "ok raw=S[1, 2, L[3, 4]] n=3"

-- hunt-exposure-dependent-property-evaluated-per-call [access-boundaries]: F(y) = { \n   A = tick() + y * 0 \n   A \n } \n F(1), F(2), map([3, 4], F)
def case_hunt_exposure_dependent_property_evaluated_per_call : Expr :=
  .algorithmExpr (alg [] [] [privateProp "F" (alg ["y"] [] [{ (privateLocalProp "A" (.localCapturedAncestorParams ["y"]) (alg [] [] [] [(.binary .add (.call (.resolve "tick") []) (.binary .mul (.param "y") (.num 0)))])) with requiredOwnerDepths := some [("y", some 0)] }] [.resolve "A"])] [(.call (.resolve "F") [.num 1]), (.call (.resolve "F") [.num 2]), (.call (.resolve "map") [(.listLiteral [.num 3, .num 4]), .resolve "F"])])
#guard obs case_hunt_exposure_dependent_property_evaluated_per_call == "ok raw=S[1, 2, L[3, 4]] n=3"

-- hunt-exposure-call-reference-property-per-call [access-boundaries]: Cap(meta r) = r \n Id(v) = v \n F(y) = { \n   R = Cap(Id(y * 10)) \n   R.Invoke() \n } \n F(1), F(2), map([3, 4], F)
def case_hunt_exposure_call_reference_property_per_call : Expr :=
  .algorithmExpr (alg [] [] [privateProp "Cap" (algWithParameters [{ name := "r", kind := .metaRef }] [] [] [.param "r"]), privateProp "Id" (alg ["v"] [] [] [.param "v"]), privateProp "F" (alg ["y"] [] [{ (privateLocalProp "R" (.localCapturedAncestorParams ["y"]) (alg [] [] [] [(.call (.resolve "Cap") [(.call (.resolve "Id") [(.binary .mul (.param "y") (.num 10))])])])) with requiredOwnerDepths := some [("y", some 0)] }] [(.dotCall (.resolve "R") "Invoke" (some []))])] [(.call (.resolve "F") [.num 1]), (.call (.resolve "F") [.num 2]), (.call (.resolve "map") [(.listLiteral [.num 3, .num 4]), .resolve "F"])])
#guard obs case_hunt_exposure_call_reference_property_per_call == "ok raw=S[10, 20, L[30, 40]] n=3"

-- hunt-exposure-member-mixes-exported-and-dependent [access-boundaries]: F(y) = { \n   B = { \n     public P = tick() \n     public Q = P + y \n   } \n   B.Q \n } \n F(10), F(20)
def case_hunt_exposure_member_mixes_exported_and_dependent : Expr :=
  .algorithmExpr (alg [] [] [privateProp "F" (alg ["y"] [] [privateProp "B" (alg [] [] [publicProp "P" (alg [] [] [] [(.call (.resolve "tick") [])]), { (publicLocalProp "Q" (.localCapturedAncestorParams ["y"]) (alg [] [] [] [(.binary .add (.resolve "P") (.param "y"))])) with requiredOwnerDepths := some [("y", some 1)] }] [])] [(.dotCall (.resolve "B") "Q" none)])] [(.call (.resolve "F") [.num 10]), (.call (.resolve "F") [.num 20])])
#guard obs case_hunt_exposure_member_mixes_exported_and_dependent == "ok raw=S[11, 22] n=2"

-- hunt-cache-carrier-call-fresh-bare-read-target [access-boundaries]: P = tick() \n B = { P } \n P, B(), B
def case_hunt_cache_carrier_call_fresh_bare_read_target : Expr :=
  .algorithmExpr (alg [] [] [privateProp "P" (alg [] [] [] [(.call (.resolve "tick") [])]), privateProp "B" (.alias none [] [] (.resolve "P") none false)] [.resolve "P", (.call (.resolve "B") []), .resolve "B"])
#guard obs case_hunt_cache_carrier_call_fresh_bare_read_target == "ok raw=S[1, 2, 1] n=3"

-- hunt-cache-deconstruction-call-establishes-target-entry [deconstruction]: a, b = tick(), 20 \n a(), a, b()
def case_hunt_cache_deconstruction_call_establishes_target_entry : Expr :=
  .algorithmExpr (alg [] [] [privateProp "$deconstruct$0" (alg [] [] [] [(.call (.resolve "tick") []), .num 20]), privateProp "a" (alg [] [] [] [(.call (.algorithmExpr (algWithParameterPatterns [.unpacking [.capture { name := "a" }, .capture { name := "b" }]] [] [] [.param "a"])) [.resolve "$deconstruct$0"])]), privateProp "b" (alg [] [] [] [(.call (.algorithmExpr (algWithParameterPatterns [.unpacking [.capture { name := "a" }, .capture { name := "b" }]] [] [] [.param "b"])) [.resolve "$deconstruct$0"])])] [(.call (.resolve "a") []), .resolve "a", (.call (.resolve "b") [])])
#guard obs case_hunt_cache_deconstruction_call_establishes_target_entry == "ok raw=S[1, 1, 20] n=3"

-- hunt-cache-collecting-only-owner-read-and-calls [access-boundaries]: Only(*xs) = tick() + xs.count \n Only, Only(), Only, Only(5)
def case_hunt_cache_collecting_only_owner_read_and_calls : Expr :=
  .algorithmExpr (alg [] [] [privateProp "Only" (algWithParameters [{ name := "xs", kind := .collecting }] [] [] [(.binary .add (.call (.resolve "tick") []) (.dotCall (.param "xs") "count" none))])] [.resolve "Only", (.call (.resolve "Only") []), .resolve "Only", (.call (.resolve "Only") [.num 5])])
#guard obs case_hunt_cache_collecting_only_owner_read_and_calls == "ok raw=S[1, 2, 1, 4] n=4"

-- hunt-cache-collecting-only-owner-exported-member [access-boundaries]: Only(*xs) = { \n   V = tick() \n   V + xs.count \n } \n Only, Only.V, Only(), Only(7)
def case_hunt_cache_collecting_only_owner_exported_member : Expr :=
  .algorithmExpr (alg [] [] [privateProp "Only" (algWithParameters [{ name := "xs", kind := .collecting }] [] [privateProp "V" (alg [] [] [] [(.call (.resolve "tick") [])])] [(.binary .add (.resolve "V") (.dotCall (.param "xs") "count" none))])] [.resolve "Only", (.dotCall (.resolve "Only") "V" none), (.call (.resolve "Only") []), (.call (.resolve "Only") [.num 7])])
#guard obs case_hunt_cache_collecting_only_owner_exported_member == "ok raw=S[1, 1, 2, 4] n=4"

-- hunt-cache-declared-algorithm-member-grouped-call [access-boundaries]: Box = { public Algorithm = tick() } \n (Box.Algorithm)(), Box.Algorithm, (Box.Algorithm)()
def case_hunt_cache_declared_algorithm_member_grouped_call : Expr :=
  .algorithmExpr (alg [] [] [privateProp "Box" (alg [] [] [publicProp "Algorithm" (alg [] [] [] [(.call (.resolve "tick") [])])] [])] [(.call (.dotCall (.resolve "Box") "Algorithm" none) []), (.dotCall (.resolve "Box") "Algorithm" none), (.call (.dotCall (.resolve "Box") "Algorithm" none) [])])
#guard obs case_hunt_cache_declared_algorithm_member_grouped_call == "ok raw=S[1, 1, 2] n=3"

-- hunt-cache-alias-of-member-path-shares-member-entry [access-boundaries]: Box = { public V = tick() } \n A = Box.V \n A, Box.V, A(), A
def case_hunt_cache_alias_of_member_path_shares_member_entry : Expr :=
  .algorithmExpr (alg [] [] [privateProp "Box" (alg [] [] [publicProp "V" (alg [] [] [] [(.call (.resolve "tick") [])])] []), privateProp "A" (.alias none [] [] ((.dotCall (.resolve "Box") "V" none)))] [.resolve "A", (.dotCall (.resolve "Box") "V" none), (.call (.resolve "A") []), .resolve "A"])
#guard obs case_hunt_cache_alias_of_member_path_shares_member_entry == "ok raw=S[1, 1, 2, 1] n=4"

-- hunt-cache-carrier-own-member-and-forwarded-read [access-boundaries]: P = tick() \n B = { \n   public Q = 99 \n   P \n } \n B.Q, B, B(), P
def case_hunt_cache_carrier_own_member_and_forwarded_read : Expr :=
  .algorithmExpr (alg [] [] [privateProp "P" (alg [] [] [] [(.call (.resolve "tick") [])]), privateProp "B" (.alias none [] [publicProp "Q" (alg [] [] [] [.num 99])] (.resolve "P") none false)] [(.dotCall (.resolve "B") "Q" none), .resolve "B", (.call (.resolve "B") []), .resolve "P"])
#guard obs case_hunt_cache_carrier_own_member_and_forwarded_read == "ok raw=S[99, 1, 2, 1] n=4"

-- hunt-cache-explicit-call-establishes-inner-reads-cached [access-boundaries]: A = tick() \n B = A + tick() \n B(), B, A
def case_hunt_cache_explicit_call_establishes_inner_reads_cached : Expr :=
  .algorithmExpr (alg [] [] [privateProp "A" (alg [] [] [] [(.call (.resolve "tick") [])]), privateProp "B" (alg [] [] [] [(.binary .add (.resolve "A") (.call (.resolve "tick") []))])] [(.call (.resolve "B") []), .resolve "B", .resolve "A"])
#guard obs case_hunt_cache_explicit_call_establishes_inner_reads_cached == "ok raw=S[3, 3, 1] n=3"

-- hunt-cache-reentrant-explicit-call-inside-owner [access-boundaries]: A = tick() + if(tick() < 3, A(), 0) \n A, A
def case_hunt_cache_reentrant_explicit_call_inside_owner : Expr :=
  .algorithmExpr (alg [] [] [privateProp "A" (alg [] [] [] [(.binary .add (.call (.resolve "tick") []) (.call (.resolve "if") [(.comparison (.call (.resolve "tick") []) [{ op := .lt, operand := (.num 3) }]), (.call (.resolve "A") []), .num 0]))])] [.resolve "A", .resolve "A"])
#guard obs case_hunt_cache_reentrant_explicit_call_inside_owner == "ok raw=S[4, 4] n=2"

-- hunt-cache-carrier-call-uses-declaring-activation [access-boundaries]: F(y) = { \n   O = { \n     public V = y * 0 + tick() \n     V \n   } \n   O(), O, O.V \n } \n F(1)
def case_hunt_cache_carrier_call_uses_declaring_activation : Expr :=
  .algorithmExpr (alg [] [] [privateProp "F" (alg ["y"] [] [{ (privateLocalProp "O" (.localCapturedAncestorParams ["y"]) (.alias none [] [{ (publicLocalProp "V" (.localCapturedAncestorParams ["y"]) (alg [] [] [] [(.binary .add (.binary .mul (.param "y") (.num 0)) (.call (.resolve "tick") []))])) with requiredOwnerDepths := some [("y", some 1)] }] (.resolve "V") none false)) with requiredOwnerDepths := some [("y", some 0)] }] [(.call (.resolve "O") []), .resolve "O", (.dotCall (.resolve "O") "V" none)])] [(.call (.resolve "F") [.num 1])])
#guard obs case_hunt_cache_carrier_call_uses_declaring_activation == "ok raw=S[1, 1, 1] n=1"

-- hunt-cache-explicit-owner-call-binds-fresh-activation [access-boundaries]: F(y) = { \n   O = { \n     public V = y * 0 + tick() \n     V + 0 \n   } \n   O(), O, O.V \n } \n F(1)
def case_hunt_cache_explicit_owner_call_binds_fresh_activation : Expr :=
  .algorithmExpr (alg [] [] [privateProp "F" (alg ["y"] [] [{ (privateLocalProp "O" (.localCapturedAncestorParams ["y"]) (alg [] [] [{ (publicLocalProp "V" (.localCapturedAncestorParams ["y"]) (alg [] [] [] [(.binary .add (.binary .mul (.param "y") (.num 0)) (.call (.resolve "tick") []))])) with requiredOwnerDepths := some [("y", some 1)] }] [(.binary .add (.resolve "V") (.num 0))])) with requiredOwnerDepths := some [("y", some 0)] }] [(.call (.resolve "O") []), .resolve "O", (.dotCall (.resolve "O") "V" none)])] [(.call (.resolve "F") [.num 1])])
#guard obs case_hunt_cache_explicit_owner_call_binds_fresh_activation == "ok raw=S[1, 1, 2] n=1"

-- cache-member-first-explicit-owner-call-keeps-its-locals [access-boundaries]: F(k) = { \n     B = { \n         V = k + tick() \n         V + 0 \n     } \n     B.V, B(), B, B.V \n } \n F(0)
def case_cache_member_first_explicit_owner_call_keeps_its_locals : Expr :=
  .algorithmExpr (alg [] [] [privateProp "F" (alg ["k"] [] [{ (privateLocalProp "B" (.localCapturedAncestorParams ["k"]) (alg [] [] [{ (privateLocalProp "V" (.localCapturedAncestorParams ["k"]) (alg [] [] [] [(.binary .add (.param "k") (.call (.resolve "tick") []))])) with requiredOwnerDepths := some [("k", some 1)] }] [(.binary .add (.resolve "V") (.num 0))])) with requiredOwnerDepths := some [("k", some 0)] }] [(.dotCall (.resolve "B") "V" none), (.call (.resolve "B") []), .resolve "B", (.dotCall (.resolve "B") "V" none)])] [(.call (.resolve "F") [.num 0])])
#guard obs case_cache_member_first_explicit_owner_call_keeps_its_locals == "ok raw=S[1, 2, 2, 1] n=1"

-- hunt-cache-explicit-call-owns-empty-key [access-boundaries]: A = tick() + if(tick() < 3, A(), 0) \n A(), A
def case_hunt_cache_explicit_call_owns_empty_key : Expr :=
  .algorithmExpr (alg [] [] [privateProp "A" (alg [] [] [] [(.binary .add (.call (.resolve "tick") []) (.call (.resolve "if") [(.comparison (.call (.resolve "tick") []) [{ op := .lt, operand := (.num 3) }]), (.call (.resolve "A") []), .num 0]))])] [(.call (.resolve "A") []), .resolve "A"])
#guard obs case_hunt_cache_explicit_call_owns_empty_key == "ok raw=S[4, 4] n=2"

-- hunt-cache-deconstruction-in-loop-step-per-round [deconstruction]: Step(n, s) = { \n   a, b = n * 10 + tick(), 0 \n   n + 1, s + a, n < 2 \n } \n Step(0, 0).while, tick()
def case_hunt_cache_deconstruction_in_loop_step_per_round : Expr :=
  .algorithmExpr (alg [] [] [privateProp "Step" (alg ["n", "s"] [] [{ (privateLocalProp "$deconstruct$0" (.localCapturedAncestorParams ["n"]) (alg [] [] [] [(.binary .add (.binary .mul (.param "n") (.num 10)) (.call (.resolve "tick") [])), .num 0])) with requiredOwnerDepths := some [("n", some 0)] }, { (privateLocalProp "a" (.localCapturedAncestorParams ["n"]) (alg [] [] [] [(.call (.algorithmExpr (algWithParameterPatterns [.unpacking [.capture { name := "a" }, .capture { name := "b" }]] [] [] [.param "a"])) [.resolve "$deconstruct$0"])])) with requiredOwnerDepths := some [("n", some 0)] }, { (privateLocalProp "b" (.localCapturedAncestorParams ["n"]) (alg [] [] [] [(.call (.algorithmExpr (algWithParameterPatterns [.unpacking [.capture { name := "a" }, .capture { name := "b" }]] [] [] [.param "b"])) [.resolve "$deconstruct$0"])])) with requiredOwnerDepths := some [("n", some 0)] }] [(.binary .add (.param "n") (.num 1)), (.binary .add (.param "s") (.resolve "a")), (.comparison (.param "n") [{ op := .lt, operand := (.num 2) }])])] [(.dotCall (.call (.resolve "Step") [.num 0, .num 0]) "while" none), (.call (.resolve "tick") [])])
#guard obs case_hunt_cache_deconstruction_in_loop_step_per_round == "ok raw=S[S[2, 13], 3] n=2"

-- hunt-cache-alias-of-collecting-owner [access-boundaries]: Only(*xs) = tick() + xs.count \n A = Only \n A(5), A, Only(), A
def case_hunt_cache_alias_of_collecting_owner : Expr :=
  .algorithmExpr (alg [] [] [privateProp "A" (.alias none [] [] (.resolve "Only")), privateProp "Only" (algWithParameters [{ name := "xs", kind := .collecting }] [] [] [(.binary .add (.call (.resolve "tick") []) (.dotCall (.param "xs") "count" none))])] [(.call (.resolve "A") [.num 5]), .resolve "A", (.call (.resolve "Only") []), .resolve "A"])
#guard obs case_hunt_cache_alias_of_collecting_owner == "ok raw=S[2, 2, 3, 2] n=4"

-- hunt-cache-carrier-forwards-supplied-calls-fresh [access-boundaries]: P(x) = x + tick() \n B = { \n   public Q = 1 \n   P \n } \n B(10), B(10), B.Q
def case_hunt_cache_carrier_forwards_supplied_calls_fresh : Expr :=
  .algorithmExpr (alg [] [] [privateProp "B" (.alias none [] [publicProp "Q" (alg [] [] [] [.num 1])] (.resolve "P") none false), privateProp "P" (alg ["x"] [] [] [(.binary .add (.param "x") (.call (.resolve "tick") []))])] [(.call (.resolve "B") [.num 10]), (.call (.resolve "B") [.num 10]), (.dotCall (.resolve "B") "Q" none)])
#guard obs case_hunt_cache_carrier_forwards_supplied_calls_fresh == "ok raw=S[11, 12, 1] n=3"

-- hunt-runtime-alias-cell-lifetime-exported [access-boundaries]: Cap(meta r) = r \n Mul(t) = t * 10 \n Pick(t) = if(t > 0, Cap(Mul(t)), Cap(Mul(0))) \n F(k) = { \n   A = Pick(tick()).Algorithm \n   A(k) \n } \n F(1), F(2), F(1), tick()
def case_hunt_runtime_alias_cell_lifetime_exported : Expr :=
  .algorithmExpr (alg [] [] [privateProp "Cap" (algWithParameters [{ name := "r", kind := .metaRef }] [] [] [.param "r"]), privateProp "Mul" (alg ["t"] [] [] [(.binary .mul (.param "t") (.num 10))]), privateProp "Pick" (alg ["t"] [] [] [(.call (.resolve "if") [(.comparison (.param "t") [{ op := .gt, operand := (.num 0) }]), (.call (.resolve "Cap") [(.call (.resolve "Mul") [.param "t"])]), (.call (.resolve "Cap") [(.call (.resolve "Mul") [.num 0])])])]), privateProp "F" (alg ["k"] [] [privateProp "A" (.alias none [] [] ((.dotCall (.call (.resolve "Pick") [(.call (.resolve "tick") [])]) "Algorithm" none)))] [(.call (.resolve "A") [.param "k"])])] [(.call (.resolve "F") [.num 1]), (.call (.resolve "F") [.num 2]), (.call (.resolve "F") [.num 1]), (.call (.resolve "tick") [])])
#guard obs case_hunt_runtime_alias_cell_lifetime_exported == "ok raw=S[10, 20, 10, 4] n=4"

-- hunt-runtime-alias-cell-lifetime-local [access-boundaries]: Cap(meta r) = r \n Mul(t) = t * 10 \n Pick(t) = if(t > 0, Cap(Mul(t)), Cap(Mul(0))) \n F(k) = { \n   A = Pick(tick() + k * 0).Algorithm \n   A(k) \n } \n F(1), F(2), F(1), tick()
def case_hunt_runtime_alias_cell_lifetime_local : Expr :=
  .algorithmExpr (alg [] [] [privateProp "Cap" (algWithParameters [{ name := "r", kind := .metaRef }] [] [] [.param "r"]), privateProp "Mul" (alg ["t"] [] [] [(.binary .mul (.param "t") (.num 10))]), privateProp "Pick" (alg ["t"] [] [] [(.call (.resolve "if") [(.comparison (.param "t") [{ op := .gt, operand := (.num 0) }]), (.call (.resolve "Cap") [(.call (.resolve "Mul") [.param "t"])]), (.call (.resolve "Cap") [(.call (.resolve "Mul") [.num 0])])])]), privateProp "F" (alg ["k"] [] [{ (privateLocalProp "A" (.localCapturedAncestorParams ["k"]) (.alias none [] [] ((.dotCall (.call (.resolve "Pick") [(.binary .add (.call (.resolve "tick") []) (.binary .mul (.param "k") (.num 0)))]) "Algorithm" none)))) with requiredOwnerDepths := some [("k", some 0)] }] [(.call (.resolve "A") [.param "k"])])] [(.call (.resolve "F") [.num 1]), (.call (.resolve "F") [.num 2]), (.call (.resolve "F") [.num 1]), (.call (.resolve "tick") [])])
#guard obs case_hunt_runtime_alias_cell_lifetime_local == "ok raw=S[10, 20, 10, 4] n=4"

-- hunt-runtime-alias-cell-lifetime-per-loop-round [access-boundaries]: Cap(meta r) = r \n Mul(t) = t * 10 \n Pick(t) = if(t > 0, Cap(Mul(t)), Cap(Mul(0))) \n Step(n, acc) = { \n   A = Pick(tick() + n * 0).Algorithm \n   n + 1, acc + A(n), n < 3 \n } \n Step(0, 0).while, tick()
def case_hunt_runtime_alias_cell_lifetime_per_loop_round : Expr :=
  .algorithmExpr (alg [] [] [privateProp "Cap" (algWithParameters [{ name := "r", kind := .metaRef }] [] [] [.param "r"]), privateProp "Mul" (alg ["t"] [] [] [(.binary .mul (.param "t") (.num 10))]), privateProp "Pick" (alg ["t"] [] [] [(.call (.resolve "if") [(.comparison (.param "t") [{ op := .gt, operand := (.num 0) }]), (.call (.resolve "Cap") [(.call (.resolve "Mul") [.param "t"])]), (.call (.resolve "Cap") [(.call (.resolve "Mul") [.num 0])])])]), privateProp "Step" (alg ["n", "acc"] [] [{ (privateLocalProp "A" (.localCapturedAncestorParams ["n"]) (.alias none [] [] ((.dotCall (.call (.resolve "Pick") [(.binary .add (.call (.resolve "tick") []) (.binary .mul (.param "n") (.num 0)))]) "Algorithm" none)))) with requiredOwnerDepths := some [("n", some 0)] }] [(.binary .add (.param "n") (.num 1)), (.binary .add (.param "acc") (.call (.resolve "A") [.param "n"])), (.comparison (.param "n") [{ op := .lt, operand := (.num 3) }])])] [(.dotCall (.call (.resolve "Step") [.num 0, .num 0]) "while" none), (.call (.resolve "tick") [])])
#guard obs case_hunt_runtime_alias_cell_lifetime_per_loop_round == "ok raw=S[S[3, 30], 4] n=2"

-- callback-invocation-establishes-no-cache-entry [access-boundaries]: Only(*xs) = tick() \n map([5], Only)[0], Only, Only
def case_callback_invocation_establishes_no_cache_entry : Expr :=
  .algorithmExpr (alg [] [] [privateProp "Only" (algWithParameters [{ name := "xs", kind := .collecting }] [] [] [(.call (.resolve "tick") [])])] [(.index (.call (.resolve "map") [(.listLiteral [.num 5]), .resolve "Only"]) [.num 0]), .resolve "Only", .resolve "Only"])
#guard obs case_callback_invocation_establishes_no_cache_entry == "ok raw=S[1, 2, 2] n=3"

-- cache-inline-carrier-call-establishes-target-entry [access-boundaries]: A = tick() \n Call0(f) = f() \n Call0({ A }), A
def case_cache_inline_carrier_call_establishes_target_entry : Expr :=
  .algorithmExpr (alg [] [] [privateProp "A" (alg [] [] [] [(.call (.resolve "tick") [])]), privateProp "Call0" (alg ["f"] [] [] [(.call (.param "f") [])])] [(.call (.resolve "Call0") [(.algorithmExpr (.alias none [] [] (.resolve "A") none false))]), .resolve "A"])
#guard obs case_cache_inline_carrier_call_establishes_target_entry == "ok raw=S[1, 1] n=2"

-- cache-named-carrier-call-establishes-target-entry [access-boundaries]: A = tick() \n B = { A } \n Call0(f) = f() \n Call0(B), A
def case_cache_named_carrier_call_establishes_target_entry : Expr :=
  .algorithmExpr (alg [] [] [privateProp "A" (alg [] [] [] [(.call (.resolve "tick") [])]), privateProp "B" (.alias none [] [] (.resolve "A") none false), privateProp "Call0" (alg ["f"] [] [] [(.call (.param "f") [])])] [(.call (.resolve "Call0") [.resolve "B"]), .resolve "A"])
#guard obs case_cache_named_carrier_call_establishes_target_entry == "ok raw=S[1, 1] n=2"

-- cache-inline-carrier-second-call-is-fresh [access-boundaries]: A = tick() \n Twice0(f) = f(), f() \n Twice0({ A }), A
def case_cache_inline_carrier_second_call_is_fresh : Expr :=
  .algorithmExpr (alg [] [] [privateProp "A" (alg [] [] [] [(.call (.resolve "tick") [])]), privateProp "Twice0" (alg ["f"] [] [] [(.call (.param "f") []), (.call (.param "f") [])])] [(.call (.resolve "Twice0") [(.algorithmExpr (.alias none [] [] (.resolve "A") none false))]), .resolve "A"])
#guard obs case_cache_inline_carrier_second_call_is_fresh == "ok raw=S[S[1, 2], 1] n=2"

-- cache-anonymous-calculation-block-has-no-publication-binding [access-boundaries]: A = tick() \n Call0(f) = f() \n Call0({ A + 10 }), A
def case_cache_anonymous_calculation_block_has_no_publication_binding : Expr :=
  .algorithmExpr (alg [] [] [privateProp "A" (alg [] [] [] [(.call (.resolve "tick") [])]), privateProp "Call0" (alg ["f"] [] [] [(.call (.param "f") [])])] [(.call (.resolve "Call0") [(.algorithmExpr (alg [] [] [] [(.binary .add (.resolve "A") (.num 10))]))]), .resolve "A"])
#guard obs case_cache_anonymous_calculation_block_has_no_publication_binding == "ok raw=S[11, 1] n=2"

-- cache-inline-carrier-call-never-replaces-established-entry [access-boundaries]: A = tick() \n Call0(f) = f() \n A, Call0({ A }), A
def case_cache_inline_carrier_call_never_replaces_established_entry : Expr :=
  .algorithmExpr (alg [] [] [privateProp "A" (alg [] [] [] [(.call (.resolve "tick") [])]), privateProp "Call0" (alg ["f"] [] [] [(.call (.param "f") [])])] [.resolve "A", (.call (.resolve "Call0") [(.algorithmExpr (.alias none [] [] (.resolve "A") none false))]), .resolve "A"])
#guard obs case_cache_inline_carrier_call_never_replaces_established_entry == "ok raw=S[1, 2, 1] n=3"

-- cache-inline-carrier-forwarded-local-target-keeps-its-call [access-boundaries]: Call0(f) = f() \n Forward(g) = Call0(g) \n F(x) = { \n   L = x * 100 + tick() \n   Forward({ L }), L \n } \n F(1), F(2), F(1)
def case_cache_inline_carrier_forwarded_local_target_keeps_its_call : Expr :=
  .algorithmExpr (alg [] [] [privateProp "Call0" (alg ["f"] [] [] [(.call (.param "f") [])]), privateProp "Forward" (alg ["g"] [] [] [(.call (.resolve "Call0") [.param "g"])]), privateProp "F" (alg ["x"] [] [{ (privateLocalProp "L" (.localCapturedAncestorParams ["x"]) (alg [] [] [] [(.binary .add (.binary .mul (.param "x") (.num 100)) (.call (.resolve "tick") []))])) with requiredOwnerDepths := some [("x", some 0)] }] [(.call (.resolve "Forward") [(.algorithmExpr (.alias none [] [] (.resolve "L") none false))]), .resolve "L"])] [(.call (.resolve "F") [.num 1]), (.call (.resolve "F") [.num 2]), (.call (.resolve "F") [.num 1])])
#guard obs case_cache_inline_carrier_forwarded_local_target_keeps_its_call == "ok raw=S[S[101, 101], S[202, 202], S[103, 103]] n=3"

-- cache-named-carrier-forwarded-local-target-keeps-its-call [access-boundaries]: Call0(f) = f() \n Forward(g) = Call0(g) \n F(x) = { \n   L = x * 100 + tick() \n   B = { L } \n   Forward(B), L \n } \n F(1), F(2), F(1)
def case_cache_named_carrier_forwarded_local_target_keeps_its_call : Expr :=
  .algorithmExpr (alg [] [] [privateProp "Call0" (alg ["f"] [] [] [(.call (.param "f") [])]), privateProp "Forward" (alg ["g"] [] [] [(.call (.resolve "Call0") [.param "g"])]), privateProp "F" (alg ["x"] [] [{ (privateLocalProp "L" (.localCapturedAncestorParams ["x"]) (alg [] [] [] [(.binary .add (.binary .mul (.param "x") (.num 100)) (.call (.resolve "tick") []))])) with requiredOwnerDepths := some [("x", some 0)] }, { (privateLocalProp "B" (.localCapturedAncestorParams ["x"]) (.alias none [] [] (.resolve "L") none false)) with requiredOwnerDepths := some [("x", some 0)] }] [(.call (.resolve "Forward") [.resolve "B"]), .resolve "L"])] [(.call (.resolve "F") [.num 1]), (.call (.resolve "F") [.num 2]), (.call (.resolve "F") [.num 1])])
#guard obs case_cache_named_carrier_forwarded_local_target_keeps_its_call == "ok raw=S[S[101, 101], S[202, 202], S[103, 103]] n=3"

-- cache-inline-carrier-supplied-call-establishes-nothing [access-boundaries]: Only(*xs) = tick() \n Call1(f) = f(5) \n Call1({ Only }), Only
def case_cache_inline_carrier_supplied_call_establishes_nothing : Expr :=
  .algorithmExpr (alg [] [] [privateProp "Only" (algWithParameters [{ name := "xs", kind := .collecting }] [] [] [(.call (.resolve "tick") [])]), privateProp "Call1" (alg ["f"] [] [] [(.call (.param "f") [.num 5])])] [(.call (.resolve "Call1") [(.algorithmExpr (.alias none [] [] (.resolve "Only") none false))]), .resolve "Only"])
#guard obs case_cache_inline_carrier_supplied_call_establishes_nothing == "ok raw=S[1, 2] n=2"

-- cache-inline-carrier-of-parameter-establishes-supplied-target [access-boundaries]: Only(*xs) = tick() \n Call0(f) = f() \n Use(g) = Call0({ g }), g \n Use(Only), Only
def case_cache_inline_carrier_of_parameter_establishes_supplied_target : Expr :=
  .algorithmExpr (alg [] [] [privateProp "Only" (algWithParameters [{ name := "xs", kind := .collecting }] [] [] [(.call (.resolve "tick") [])]), privateProp "Call0" (alg ["f"] [] [] [(.call (.param "f") [])]), privateProp "Use" (alg ["g"] [] [] [(.call (.resolve "Call0") [(.algorithmExpr (.alias none [] [] (.param "g") none false))]), .param "g"])] [(.call (.resolve "Use") [.resolve "Only"]), .resolve "Only"])
#guard obs case_cache_inline_carrier_of_parameter_establishes_supplied_target == "ok raw=S[S[1, 1], 1] n=2"

-- cache-inline-carrier-of-captured-callee-establishes-its-entry [access-boundaries]: Capture(meta c) = c \n A = tick() \n R = Capture(A()) \n Call0(f) = f() \n Call0({ R.Algorithm }), A
def case_cache_inline_carrier_of_captured_callee_establishes_its_entry : Expr :=
  .algorithmExpr (alg [] [] [privateProp "A" (alg [] [] [] [(.call (.resolve "tick") [])]), privateProp "R" (alg [] [] [] [(.call (.resolve "Capture") [(.call (.resolve "A") [])])]), privateProp "Capture" (algWithParameters [{ name := "c", kind := .metaRef }] [] [] [.param "c"]), privateProp "Call0" (alg ["f"] [] [] [(.call (.param "f") [])])] [(.call (.resolve "Call0") [(.algorithmExpr (.alias none [] [] ((.dotCall (.resolve "R") "Algorithm" none)) none false))]), .resolve "A"])
#guard obs case_cache_inline_carrier_of_captured_callee_establishes_its_entry == "ok raw=S[1, 1] n=2"

-- cache-inline-carrier-of-computed-reference-evaluates-it-once [access-boundaries]: Capture(meta c) = c \n Only(*xs) = tick() * 100 \n Mk(n) = if(tick() > 0, Capture(Only(n)), 0) \n Twice0(f) = f(), f() \n Twice0({ Mk(5).Algorithm }), Only, tick()
def case_cache_inline_carrier_of_computed_reference_evaluates_it_once : Expr :=
  .algorithmExpr (alg [] [] [privateProp "Capture" (algWithParameters [{ name := "c", kind := .metaRef }] [] [] [.param "c"]), privateProp "Only" (algWithParameters [{ name := "xs", kind := .collecting }] [] [] [(.binary .mul (.call (.resolve "tick") []) (.num 100))]), privateProp "Mk" (alg ["n"] [] [] [(.call (.resolve "if") [(.comparison (.call (.resolve "tick") []) [{ op := .gt, operand := (.num 0) }]), (.call (.resolve "Capture") [(.call (.resolve "Only") [.param "n"])]), .num 0])]), privateProp "Twice0" (alg ["f"] [] [] [(.call (.param "f") []), (.call (.param "f") [])])] [(.call (.resolve "Twice0") [(.algorithmExpr (.alias none [] [] ((.dotCall (.call (.resolve "Mk") [.num 5]) "Algorithm" none)) none false))]), .resolve "Only", (.call (.resolve "tick") [])])
#guard obs case_cache_inline_carrier_of_computed_reference_evaluates_it_once == "ok raw=S[S[200, 300], 200, 4] n=3"

-- cache-inline-carrier-call-then-read-shares-one-receiver [access-boundaries]: Capture(meta c) = c \n Only(*xs) = tick() * 100 \n Mk(n) = if(tick() > 0, Capture(Only(n)), 0) \n Both(f) = f(), f \n Both({ Mk(5).Algorithm }), tick()
def case_cache_inline_carrier_call_then_read_shares_one_receiver : Expr :=
  .algorithmExpr (alg [] [] [privateProp "Capture" (algWithParameters [{ name := "c", kind := .metaRef }] [] [] [.param "c"]), privateProp "Only" (algWithParameters [{ name := "xs", kind := .collecting }] [] [] [(.binary .mul (.call (.resolve "tick") []) (.num 100))]), privateProp "Mk" (alg ["n"] [] [] [(.call (.resolve "if") [(.comparison (.call (.resolve "tick") []) [{ op := .gt, operand := (.num 0) }]), (.call (.resolve "Capture") [(.call (.resolve "Only") [.param "n"])]), .num 0])]), privateProp "Both" (alg ["f"] [] [] [(.call (.param "f") []), .param "f"])] [(.call (.resolve "Both") [(.algorithmExpr (.alias none [] [] ((.dotCall (.call (.resolve "Mk") [.num 5]) "Algorithm" none)) none false))]), (.call (.resolve "tick") [])])
#guard obs case_cache_inline_carrier_call_then_read_shares_one_receiver == "ok raw=S[S[200, 200], 3] n=2"

-- cache-inline-carrier-read-then-call-shares-one-receiver [access-boundaries]: Capture(meta c) = c \n Only(*xs) = tick() * 100 \n Mk(n) = if(tick() > 0, Capture(Only(n)), 0) \n Both(f) = f, f() \n Both({ Mk(5).Algorithm }), tick()
def case_cache_inline_carrier_read_then_call_shares_one_receiver : Expr :=
  .algorithmExpr (alg [] [] [privateProp "Capture" (algWithParameters [{ name := "c", kind := .metaRef }] [] [] [.param "c"]), privateProp "Only" (algWithParameters [{ name := "xs", kind := .collecting }] [] [] [(.binary .mul (.call (.resolve "tick") []) (.num 100))]), privateProp "Mk" (alg ["n"] [] [] [(.call (.resolve "if") [(.comparison (.call (.resolve "tick") []) [{ op := .gt, operand := (.num 0) }]), (.call (.resolve "Capture") [(.call (.resolve "Only") [.param "n"])]), .num 0])]), privateProp "Both" (alg ["f"] [] [] [.param "f", (.call (.param "f") [])])] [(.call (.resolve "Both") [(.algorithmExpr (.alias none [] [] ((.dotCall (.call (.resolve "Mk") [.num 5]) "Algorithm" none)) none false))]), (.call (.resolve "tick") [])])
#guard obs case_cache_inline_carrier_read_then_call_shares_one_receiver == "ok raw=S[S[200, 300], 4] n=2"

-- cache-inline-carrier-called-from-two-contexts-shares-one-receiver [access-boundaries]: Capture(meta c) = c \n Only(*xs) = tick() * 100 \n Mk(n) = if(tick() > 0, Capture(Only(n)), 0) \n Call(g) = g() \n Two(f) = f(), Call(f) \n Two({ Mk(5).Algorithm }), tick()
def case_cache_inline_carrier_called_from_two_contexts_shares_one_receiver : Expr :=
  .algorithmExpr (alg [] [] [privateProp "Capture" (algWithParameters [{ name := "c", kind := .metaRef }] [] [] [.param "c"]), privateProp "Only" (algWithParameters [{ name := "xs", kind := .collecting }] [] [] [(.binary .mul (.call (.resolve "tick") []) (.num 100))]), privateProp "Mk" (alg ["n"] [] [] [(.call (.resolve "if") [(.comparison (.call (.resolve "tick") []) [{ op := .gt, operand := (.num 0) }]), (.call (.resolve "Capture") [(.call (.resolve "Only") [.param "n"])]), .num 0])]), privateProp "Call" (alg ["g"] [] [] [(.call (.param "g") [])]), privateProp "Two" (alg ["f"] [] [] [(.call (.param "f") []), (.call (.resolve "Call") [.param "f"])])] [(.call (.resolve "Two") [(.algorithmExpr (.alias none [] [] ((.dotCall (.call (.resolve "Mk") [.num 5]) "Algorithm" none)) none false))]), (.call (.resolve "tick") [])])
#guard obs case_cache_inline_carrier_called_from_two_contexts_shares_one_receiver == "ok raw=S[S[200, 300], 4] n=2"

-- cache-inline-carrier-in-a-property-that-is-read-shares-one-receiver [access-boundaries]: Capture(meta c) = c \n Only(*xs) = tick() * 100 \n Mk(n) = if(tick() > 0, Capture(Only(n)), 0) \n Both(f) = f(), f \n Use = Both({ Mk(5).Algorithm }) \n Use, tick()
def case_cache_inline_carrier_in_a_property_that_is_read_shares_one_receiver : Expr :=
  .algorithmExpr (alg [] [] [privateProp "Use" (alg [] [] [] [(.call (.resolve "Both") [(.algorithmExpr (.alias none [] [] ((.dotCall (.call (.resolve "Mk") [.num 5]) "Algorithm" none)) none false))])]), privateProp "Capture" (algWithParameters [{ name := "c", kind := .metaRef }] [] [] [.param "c"]), privateProp "Only" (algWithParameters [{ name := "xs", kind := .collecting }] [] [] [(.binary .mul (.call (.resolve "tick") []) (.num 100))]), privateProp "Mk" (alg ["n"] [] [] [(.call (.resolve "if") [(.comparison (.call (.resolve "tick") []) [{ op := .gt, operand := (.num 0) }]), (.call (.resolve "Capture") [(.call (.resolve "Only") [.param "n"])]), .num 0])]), privateProp "Both" (alg ["f"] [] [] [(.call (.param "f") []), .param "f"])] [.resolve "Use", (.call (.resolve "tick") [])])
#guard obs case_cache_inline_carrier_in_a_property_that_is_read_shares_one_receiver == "ok raw=S[S[200, 200], 3] n=2"

-- cache-inline-carrier-with-a-helper-shares-one-receiver [access-boundaries]: Capture(meta c) = c \n Only(*xs) = tick() * 100 \n Mk(n) = if(tick() > 0, Capture(Only(n)), 0) \n Both(f) = f(), f \n Both({ \n   Helper = 0 \n   Mk(5).Algorithm \n }), tick()
def case_cache_inline_carrier_with_a_helper_shares_one_receiver : Expr :=
  .algorithmExpr (alg [] [] [privateProp "Capture" (algWithParameters [{ name := "c", kind := .metaRef }] [] [] [.param "c"]), privateProp "Only" (algWithParameters [{ name := "xs", kind := .collecting }] [] [] [(.binary .mul (.call (.resolve "tick") []) (.num 100))]), privateProp "Mk" (alg ["n"] [] [] [(.call (.resolve "if") [(.comparison (.call (.resolve "tick") []) [{ op := .gt, operand := (.num 0) }]), (.call (.resolve "Capture") [(.call (.resolve "Only") [.param "n"])]), .num 0])]), privateProp "Both" (alg ["f"] [] [] [(.call (.param "f") []), .param "f"])] [(.call (.resolve "Both") [(.algorithmExpr (.alias none [] [privateProp "Helper" (alg [] [] [] [.num 0])] ((.dotCall (.call (.resolve "Mk") [.num 5]) "Algorithm" none)) none false))]), (.call (.resolve "tick") [])])
#guard obs case_cache_inline_carrier_with_a_helper_shares_one_receiver == "ok raw=S[S[200, 200], 3] n=2"

-- cache-inline-carrier-each-occurrence-has-its-own-receiver [access-boundaries]: Capture(meta c) = c \n Only(*xs) = tick() * 100 \n Mk(n) = if(tick() > 0, Capture(Only(n)), 0) \n Both(f) = f(), f \n Both({ Mk(5).Algorithm }), Both({ Mk(5).Algorithm }), tick()
def case_cache_inline_carrier_each_occurrence_has_its_own_receiver : Expr :=
  .algorithmExpr (alg [] [] [privateProp "Capture" (algWithParameters [{ name := "c", kind := .metaRef }] [] [] [.param "c"]), privateProp "Only" (algWithParameters [{ name := "xs", kind := .collecting }] [] [] [(.binary .mul (.call (.resolve "tick") []) (.num 100))]), privateProp "Mk" (alg ["n"] [] [] [(.call (.resolve "if") [(.comparison (.call (.resolve "tick") []) [{ op := .gt, operand := (.num 0) }]), (.call (.resolve "Capture") [(.call (.resolve "Only") [.param "n"])]), .num 0])]), privateProp "Both" (alg ["f"] [] [] [(.call (.param "f") []), .param "f"])] [(.call (.resolve "Both") [(.algorithmExpr (.alias none [] [] ((.dotCall (.call (.resolve "Mk") [.num 5]) "Algorithm" none)) none false))]), (.call (.resolve "Both") [(.algorithmExpr (.alias none [] [] ((.dotCall (.call (.resolve "Mk") [.num 5]) "Algorithm" none)) none false))]), (.call (.resolve "tick") [])])
#guard obs case_cache_inline_carrier_each_occurrence_has_its_own_receiver == "ok raw=S[S[200, 200], S[400, 200], 5] n=3"

-- cache-inline-carrier-in-a-parameterized-body-belongs-to-the-call [access-boundaries]: Capture(meta c) = c \n Only(*xs) = tick() * 100 \n Mk(n) = if(tick() > 0, Capture(Only(n)), 0) \n Both(f) = f(), f \n Use(k) = Both({ Mk(k).Algorithm }) \n Use(5), tick()
def case_cache_inline_carrier_in_a_parameterized_body_belongs_to_the_call : Expr :=
  .algorithmExpr (alg [] [] [privateProp "Capture" (algWithParameters [{ name := "c", kind := .metaRef }] [] [] [.param "c"]), privateProp "Only" (algWithParameters [{ name := "xs", kind := .collecting }] [] [] [(.binary .mul (.call (.resolve "tick") []) (.num 100))]), privateProp "Mk" (alg ["n"] [] [] [(.call (.resolve "if") [(.comparison (.call (.resolve "tick") []) [{ op := .gt, operand := (.num 0) }]), (.call (.resolve "Capture") [(.call (.resolve "Only") [.param "n"])]), .num 0])]), privateProp "Both" (alg ["f"] [] [] [(.call (.param "f") []), .param "f"]), privateProp "Use" (alg ["k"] [] [] [(.call (.resolve "Both") [(.algorithmExpr (.alias none [] [] ((.dotCall (.call (.resolve "Mk") [.param "k"]) "Algorithm" none)) none false))])])] [(.call (.resolve "Use") [.num 5]), (.call (.resolve "tick") [])])
#guard obs case_cache_inline_carrier_in_a_parameterized_body_belongs_to_the_call == "ok raw=S[S[200, 200], 3] n=2"

-- cache-inline-carrier-in-a-called-property-belongs-to-the-call [access-boundaries]: Capture(meta c) = c \n Only(*xs) = tick() * 100 \n Mk(n) = if(tick() > 0, Capture(Only(n)), 0) \n Both(f) = f(), f \n Use = Both({ Mk(5).Algorithm }) \n Use(), tick()
def case_cache_inline_carrier_in_a_called_property_belongs_to_the_call : Expr :=
  .algorithmExpr (alg [] [] [privateProp "Use" (alg [] [] [] [(.call (.resolve "Both") [(.algorithmExpr (.alias none [] [] ((.dotCall (.call (.resolve "Mk") [.num 5]) "Algorithm" none)) none false))])]), privateProp "Capture" (algWithParameters [{ name := "c", kind := .metaRef }] [] [] [.param "c"]), privateProp "Only" (algWithParameters [{ name := "xs", kind := .collecting }] [] [] [(.binary .mul (.call (.resolve "tick") []) (.num 100))]), privateProp "Mk" (alg ["n"] [] [] [(.call (.resolve "if") [(.comparison (.call (.resolve "tick") []) [{ op := .gt, operand := (.num 0) }]), (.call (.resolve "Capture") [(.call (.resolve "Only") [.param "n"])]), .num 0])]), privateProp "Both" (alg ["f"] [] [] [(.call (.param "f") []), .param "f"])] [(.call (.resolve "Use") []), (.call (.resolve "tick") [])])
#guard obs case_cache_inline_carrier_in_a_called_property_belongs_to_the_call == "ok raw=S[S[200, 200], 3] n=2"

-- cache-inline-carrier-owner-read-member [access-boundaries]: Capture(meta c) = c \n Only(*xs) = tick() * 100 \n Mk(n) = if(n > 0, Capture(Only(n)), 0) \n Use(k) = { \n   Both(f) = f, f.Helper \n   Both({ public Helper = k * 0 + tick() \n          Mk(Helper).Algorithm }) \n } \n Use(5), tick()
def case_cache_inline_carrier_owner_read_member : Expr :=
  .algorithmExpr (alg [] [] [privateProp "Capture" (algWithParameters [{ name := "c", kind := .metaRef }] [] [] [.param "c"]), privateProp "Only" (algWithParameters [{ name := "xs", kind := .collecting }] [] [] [(.binary .mul (.call (.resolve "tick") []) (.num 100))]), privateProp "Mk" (alg ["n"] [] [] [(.call (.resolve "if") [(.comparison (.param "n") [{ op := .gt, operand := (.num 0) }]), (.call (.resolve "Capture") [(.call (.resolve "Only") [.param "n"])]), .num 0])]), privateProp "Use" (alg ["k"] [] [privateProp "Both" (alg ["f"] [] [] [.param "f", (.dotCall (.param "f") "Helper" none)])] [(.call (.resolve "Both") [(.algorithmExpr (.alias none [] [{ (publicLocalProp "Helper" (.localCapturedAncestorParams ["k"]) (alg [] [] [] [(.binary .add (.binary .mul (.param "k") (.num 0)) (.call (.resolve "tick") []))])) with requiredOwnerDepths := some [("k", some 1)] }] ((.dotCall (.call (.resolve "Mk") [.resolve "Helper"]) "Algorithm" none)) none false))])])] [(.call (.resolve "Use") [.num 5]), (.call (.resolve "tick") [])])
#guard obs case_cache_inline_carrier_owner_read_member == "ok raw=S[S[200, 1], 3] n=2"

-- cache-inline-carrier-owner-call-member [access-boundaries]: Capture(meta c) = c \n Only(*xs) = tick() * 100 \n Mk(n) = if(n > 0, Capture(Only(n)), 0) \n Use(k) = { \n   Both(f) = f(), f.Helper \n   Both({ public Helper = k * 0 + tick() \n          Mk(Helper).Algorithm }) \n } \n Use(5), tick()
def case_cache_inline_carrier_owner_call_member : Expr :=
  .algorithmExpr (alg [] [] [privateProp "Capture" (algWithParameters [{ name := "c", kind := .metaRef }] [] [] [.param "c"]), privateProp "Only" (algWithParameters [{ name := "xs", kind := .collecting }] [] [] [(.binary .mul (.call (.resolve "tick") []) (.num 100))]), privateProp "Mk" (alg ["n"] [] [] [(.call (.resolve "if") [(.comparison (.param "n") [{ op := .gt, operand := (.num 0) }]), (.call (.resolve "Capture") [(.call (.resolve "Only") [.param "n"])]), .num 0])]), privateProp "Use" (alg ["k"] [] [privateProp "Both" (alg ["f"] [] [] [(.call (.param "f") []), (.dotCall (.param "f") "Helper" none)])] [(.call (.resolve "Both") [(.algorithmExpr (.alias none [] [{ (publicLocalProp "Helper" (.localCapturedAncestorParams ["k"]) (alg [] [] [] [(.binary .add (.binary .mul (.param "k") (.num 0)) (.call (.resolve "tick") []))])) with requiredOwnerDepths := some [("k", some 1)] }] ((.dotCall (.call (.resolve "Mk") [.resolve "Helper"]) "Algorithm" none)) none false))])])] [(.call (.resolve "Use") [.num 5]), (.call (.resolve "tick") [])])
#guard obs case_cache_inline_carrier_owner_call_member == "ok raw=S[S[200, 1], 3] n=2"

-- cache-inline-carrier-owner-member-read [access-boundaries]: Capture(meta c) = c \n Only(*xs) = tick() * 100 \n Mk(n) = if(n > 0, Capture(Only(n)), 0) \n Use(k) = { \n   Both(f) = f.Helper, f \n   Both({ public Helper = k * 0 + tick() \n          Mk(Helper).Algorithm }) \n } \n Use(5), tick()
def case_cache_inline_carrier_owner_member_read : Expr :=
  .algorithmExpr (alg [] [] [privateProp "Capture" (algWithParameters [{ name := "c", kind := .metaRef }] [] [] [.param "c"]), privateProp "Only" (algWithParameters [{ name := "xs", kind := .collecting }] [] [] [(.binary .mul (.call (.resolve "tick") []) (.num 100))]), privateProp "Mk" (alg ["n"] [] [] [(.call (.resolve "if") [(.comparison (.param "n") [{ op := .gt, operand := (.num 0) }]), (.call (.resolve "Capture") [(.call (.resolve "Only") [.param "n"])]), .num 0])]), privateProp "Use" (alg ["k"] [] [privateProp "Both" (alg ["f"] [] [] [(.dotCall (.param "f") "Helper" none), .param "f"])] [(.call (.resolve "Both") [(.algorithmExpr (.alias none [] [{ (publicLocalProp "Helper" (.localCapturedAncestorParams ["k"]) (alg [] [] [] [(.binary .add (.binary .mul (.param "k") (.num 0)) (.call (.resolve "tick") []))])) with requiredOwnerDepths := some [("k", some 1)] }] ((.dotCall (.call (.resolve "Mk") [.resolve "Helper"]) "Algorithm" none)) none false))])])] [(.call (.resolve "Use") [.num 5]), (.call (.resolve "tick") [])])
#guard obs case_cache_inline_carrier_owner_member_read == "ok raw=S[S[1, 200], 3] n=2"

-- cache-inline-carrier-owner-member-call [access-boundaries]: Capture(meta c) = c \n Only(*xs) = tick() * 100 \n Mk(n) = if(n > 0, Capture(Only(n)), 0) \n Use(k) = { \n   Both(f) = f.Helper, f() \n   Both({ public Helper = k * 0 + tick() \n          Mk(Helper).Algorithm }) \n } \n Use(5), tick()
def case_cache_inline_carrier_owner_member_call : Expr :=
  .algorithmExpr (alg [] [] [privateProp "Capture" (algWithParameters [{ name := "c", kind := .metaRef }] [] [] [.param "c"]), privateProp "Only" (algWithParameters [{ name := "xs", kind := .collecting }] [] [] [(.binary .mul (.call (.resolve "tick") []) (.num 100))]), privateProp "Mk" (alg ["n"] [] [] [(.call (.resolve "if") [(.comparison (.param "n") [{ op := .gt, operand := (.num 0) }]), (.call (.resolve "Capture") [(.call (.resolve "Only") [.param "n"])]), .num 0])]), privateProp "Use" (alg ["k"] [] [privateProp "Both" (alg ["f"] [] [] [(.dotCall (.param "f") "Helper" none), (.call (.param "f") [])])] [(.call (.resolve "Both") [(.algorithmExpr (.alias none [] [{ (publicLocalProp "Helper" (.localCapturedAncestorParams ["k"]) (alg [] [] [] [(.binary .add (.binary .mul (.param "k") (.num 0)) (.call (.resolve "tick") []))])) with requiredOwnerDepths := some [("k", some 1)] }] ((.dotCall (.call (.resolve "Mk") [.resolve "Helper"]) "Algorithm" none)) none false))])])] [(.call (.resolve "Use") [.num 5]), (.call (.resolve "tick") [])])
#guard obs case_cache_inline_carrier_owner_member_call == "ok raw=S[S[1, 200], 3] n=2"

-- cache-named-carrier-owner-read-member [access-boundaries]: Capture(meta c) = c \n Only(*xs) = tick() * 100 \n Mk(n) = if(n > 0, Capture(Only(n)), 0) \n Use(k) = { \n   Both(f) = f, f.Helper \n   B = { public Helper = k * 0 + tick() \n          Mk(Helper).Algorithm } \n   Both(B) \n } \n Use(5), tick()
def case_cache_named_carrier_owner_read_member : Expr :=
  .algorithmExpr (alg [] [] [privateProp "Capture" (algWithParameters [{ name := "c", kind := .metaRef }] [] [] [.param "c"]), privateProp "Only" (algWithParameters [{ name := "xs", kind := .collecting }] [] [] [(.binary .mul (.call (.resolve "tick") []) (.num 100))]), privateProp "Mk" (alg ["n"] [] [] [(.call (.resolve "if") [(.comparison (.param "n") [{ op := .gt, operand := (.num 0) }]), (.call (.resolve "Capture") [(.call (.resolve "Only") [.param "n"])]), .num 0])]), privateProp "Use" (alg ["k"] [] [{ (privateLocalProp "B" (.localCapturedAncestorParams ["k"]) (.alias none [] [{ (publicLocalProp "Helper" (.localCapturedAncestorParams ["k"]) (alg [] [] [] [(.binary .add (.binary .mul (.param "k") (.num 0)) (.call (.resolve "tick") []))])) with requiredOwnerDepths := some [("k", some 1)] }] ((.dotCall (.call (.resolve "Mk") [.resolve "Helper"]) "Algorithm" none)) none false)) with requiredOwnerDepths := some [("k", some 0)] }, privateProp "Both" (alg ["f"] [] [] [.param "f", (.dotCall (.param "f") "Helper" none)])] [(.call (.resolve "Both") [.resolve "B"])])] [(.call (.resolve "Use") [.num 5]), (.call (.resolve "tick") [])])
#guard obs case_cache_named_carrier_owner_read_member == "ok raw=S[S[200, 1], 3] n=2"

-- cache-named-carrier-owner-call-member [access-boundaries]: Capture(meta c) = c \n Only(*xs) = tick() * 100 \n Mk(n) = if(n > 0, Capture(Only(n)), 0) \n Use(k) = { \n   Both(f) = f(), f.Helper \n   B = { public Helper = k * 0 + tick() \n          Mk(Helper).Algorithm } \n   Both(B) \n } \n Use(5), tick()
def case_cache_named_carrier_owner_call_member : Expr :=
  .algorithmExpr (alg [] [] [privateProp "Capture" (algWithParameters [{ name := "c", kind := .metaRef }] [] [] [.param "c"]), privateProp "Only" (algWithParameters [{ name := "xs", kind := .collecting }] [] [] [(.binary .mul (.call (.resolve "tick") []) (.num 100))]), privateProp "Mk" (alg ["n"] [] [] [(.call (.resolve "if") [(.comparison (.param "n") [{ op := .gt, operand := (.num 0) }]), (.call (.resolve "Capture") [(.call (.resolve "Only") [.param "n"])]), .num 0])]), privateProp "Use" (alg ["k"] [] [{ (privateLocalProp "B" (.localCapturedAncestorParams ["k"]) (.alias none [] [{ (publicLocalProp "Helper" (.localCapturedAncestorParams ["k"]) (alg [] [] [] [(.binary .add (.binary .mul (.param "k") (.num 0)) (.call (.resolve "tick") []))])) with requiredOwnerDepths := some [("k", some 1)] }] ((.dotCall (.call (.resolve "Mk") [.resolve "Helper"]) "Algorithm" none)) none false)) with requiredOwnerDepths := some [("k", some 0)] }, privateProp "Both" (alg ["f"] [] [] [(.call (.param "f") []), (.dotCall (.param "f") "Helper" none)])] [(.call (.resolve "Both") [.resolve "B"])])] [(.call (.resolve "Use") [.num 5]), (.call (.resolve "tick") [])])
#guard obs case_cache_named_carrier_owner_call_member == "ok raw=S[S[200, 1], 3] n=2"

-- cache-named-carrier-owner-member-read [access-boundaries]: Capture(meta c) = c \n Only(*xs) = tick() * 100 \n Mk(n) = if(n > 0, Capture(Only(n)), 0) \n Use(k) = { \n   Both(f) = f.Helper, f \n   B = { public Helper = k * 0 + tick() \n          Mk(Helper).Algorithm } \n   Both(B) \n } \n Use(5), tick()
def case_cache_named_carrier_owner_member_read : Expr :=
  .algorithmExpr (alg [] [] [privateProp "Capture" (algWithParameters [{ name := "c", kind := .metaRef }] [] [] [.param "c"]), privateProp "Only" (algWithParameters [{ name := "xs", kind := .collecting }] [] [] [(.binary .mul (.call (.resolve "tick") []) (.num 100))]), privateProp "Mk" (alg ["n"] [] [] [(.call (.resolve "if") [(.comparison (.param "n") [{ op := .gt, operand := (.num 0) }]), (.call (.resolve "Capture") [(.call (.resolve "Only") [.param "n"])]), .num 0])]), privateProp "Use" (alg ["k"] [] [{ (privateLocalProp "B" (.localCapturedAncestorParams ["k"]) (.alias none [] [{ (publicLocalProp "Helper" (.localCapturedAncestorParams ["k"]) (alg [] [] [] [(.binary .add (.binary .mul (.param "k") (.num 0)) (.call (.resolve "tick") []))])) with requiredOwnerDepths := some [("k", some 1)] }] ((.dotCall (.call (.resolve "Mk") [.resolve "Helper"]) "Algorithm" none)) none false)) with requiredOwnerDepths := some [("k", some 0)] }, privateProp "Both" (alg ["f"] [] [] [(.dotCall (.param "f") "Helper" none), .param "f"])] [(.call (.resolve "Both") [.resolve "B"])])] [(.call (.resolve "Use") [.num 5]), (.call (.resolve "tick") [])])
#guard obs case_cache_named_carrier_owner_member_read == "ok raw=S[S[1, 200], 3] n=2"

-- cache-named-carrier-owner-member-call [access-boundaries]: Capture(meta c) = c \n Only(*xs) = tick() * 100 \n Mk(n) = if(n > 0, Capture(Only(n)), 0) \n Use(k) = { \n   Both(f) = f.Helper, f() \n   B = { public Helper = k * 0 + tick() \n          Mk(Helper).Algorithm } \n   Both(B) \n } \n Use(5), tick()
def case_cache_named_carrier_owner_member_call : Expr :=
  .algorithmExpr (alg [] [] [privateProp "Capture" (algWithParameters [{ name := "c", kind := .metaRef }] [] [] [.param "c"]), privateProp "Only" (algWithParameters [{ name := "xs", kind := .collecting }] [] [] [(.binary .mul (.call (.resolve "tick") []) (.num 100))]), privateProp "Mk" (alg ["n"] [] [] [(.call (.resolve "if") [(.comparison (.param "n") [{ op := .gt, operand := (.num 0) }]), (.call (.resolve "Capture") [(.call (.resolve "Only") [.param "n"])]), .num 0])]), privateProp "Use" (alg ["k"] [] [{ (privateLocalProp "B" (.localCapturedAncestorParams ["k"]) (.alias none [] [{ (publicLocalProp "Helper" (.localCapturedAncestorParams ["k"]) (alg [] [] [] [(.binary .add (.binary .mul (.param "k") (.num 0)) (.call (.resolve "tick") []))])) with requiredOwnerDepths := some [("k", some 1)] }] ((.dotCall (.call (.resolve "Mk") [.resolve "Helper"]) "Algorithm" none)) none false)) with requiredOwnerDepths := some [("k", some 0)] }, privateProp "Both" (alg ["f"] [] [] [(.dotCall (.param "f") "Helper" none), (.call (.param "f") [])])] [(.call (.resolve "Both") [.resolve "B"])])] [(.call (.resolve "Use") [.num 5]), (.call (.resolve "tick") [])])
#guard obs case_cache_named_carrier_owner_member_call == "ok raw=S[S[1, 200], 3] n=2"

-- cache-collecting-read-member [access-boundaries]: Coll(*xs) = { \n     V(f) = f, f.H \n     V({ \n         public H = count(xs) + tick() \n         H + 0 \n     }) \n } \n Coll, tick()
def case_cache_collecting_read_member : Expr :=
  .algorithmExpr (alg [] [] [privateProp "Coll" (algWithParameters [{ name := "xs", kind := .collecting }] [] [privateProp "V" (alg ["f"] [] [] [.param "f", (.dotCall (.param "f") "H" none)])] [(.call (.resolve "V") [(.algorithmExpr (alg [] [] [{ (publicLocalProp "H" (.localCapturedAncestorParams ["xs"]) (alg [] [] [] [(.binary .add (.call (.resolve "count") [.param "xs"]) (.call (.resolve "tick") []))])) with requiredOwnerDepths := some [("xs", some 1)] }] [(.binary .add (.resolve "H") (.num 0))]))])])] [.resolve "Coll", (.call (.resolve "tick") [])])
#guard obs case_cache_collecting_read_member == "ok raw=S[S[1, 1], 2] n=2"

#guard cacheEntries case_cache_collecting_read_member "Coll" == some 1
#guard cacheEntries case_cache_collecting_read_member "H" == some 1
#guard cacheTotal case_cache_collecting_read_member == some 2
-- cache-collecting-member-read [access-boundaries]: Coll(*xs) = { \n     V(f) = f.H, f \n     V({ \n         public H = count(xs) + tick() \n         H + 0 \n     }) \n } \n Coll, tick()
def case_cache_collecting_member_read : Expr :=
  .algorithmExpr (alg [] [] [privateProp "Coll" (algWithParameters [{ name := "xs", kind := .collecting }] [] [privateProp "V" (alg ["f"] [] [] [(.dotCall (.param "f") "H" none), .param "f"])] [(.call (.resolve "V") [(.algorithmExpr (alg [] [] [{ (publicLocalProp "H" (.localCapturedAncestorParams ["xs"]) (alg [] [] [] [(.binary .add (.call (.resolve "count") [.param "xs"]) (.call (.resolve "tick") []))])) with requiredOwnerDepths := some [("xs", some 1)] }] [(.binary .add (.resolve "H") (.num 0))]))])])] [.resolve "Coll", (.call (.resolve "tick") [])])
#guard obs case_cache_collecting_member_read == "ok raw=S[S[1, 1], 2] n=2"

#guard cacheEntries case_cache_collecting_member_read "Coll" == some 1
#guard cacheEntries case_cache_collecting_member_read "H" == some 1
#guard cacheTotal case_cache_collecting_member_read == some 2
-- cache-collecting-member-call [access-boundaries]: Coll(*xs) = { \n     V(f) = f, f.H(), f.H \n     V({ \n         public H = count(xs) + tick() \n         H + 0 \n     }) \n } \n Coll, tick()
def case_cache_collecting_member_call : Expr :=
  .algorithmExpr (alg [] [] [privateProp "Coll" (algWithParameters [{ name := "xs", kind := .collecting }] [] [privateProp "V" (alg ["f"] [] [] [.param "f", (.dotCall (.param "f") "H" (some [])), (.dotCall (.param "f") "H" none)])] [(.call (.resolve "V") [(.algorithmExpr (alg [] [] [{ (publicLocalProp "H" (.localCapturedAncestorParams ["xs"]) (alg [] [] [] [(.binary .add (.call (.resolve "count") [.param "xs"]) (.call (.resolve "tick") []))])) with requiredOwnerDepths := some [("xs", some 1)] }] [(.binary .add (.resolve "H") (.num 0))]))])])] [.resolve "Coll", (.call (.resolve "tick") [])])
#guard obs case_cache_collecting_member_call == "ok raw=S[S[1, 2, 1], 3] n=2"

-- cache-collecting-owner-reads [access-boundaries]: Coll(*xs) = { \n     V(f) = f, f.H \n     V({ \n         public H = count(xs) + tick() \n         H + 0 \n     }) \n } \n Coll, Coll, tick()
def case_cache_collecting_owner_reads : Expr :=
  .algorithmExpr (alg [] [] [privateProp "Coll" (algWithParameters [{ name := "xs", kind := .collecting }] [] [privateProp "V" (alg ["f"] [] [] [.param "f", (.dotCall (.param "f") "H" none)])] [(.call (.resolve "V") [(.algorithmExpr (alg [] [] [{ (publicLocalProp "H" (.localCapturedAncestorParams ["xs"]) (alg [] [] [] [(.binary .add (.call (.resolve "count") [.param "xs"]) (.call (.resolve "tick") []))])) with requiredOwnerDepths := some [("xs", some 1)] }] [(.binary .add (.resolve "H") (.num 0))]))])])] [.resolve "Coll", .resolve "Coll", (.call (.resolve "tick") [])])
#guard obs case_cache_collecting_owner_reads == "ok raw=S[S[1, 1], S[1, 1], 2] n=3"

-- cache-collecting-empty-calls [access-boundaries]: Coll(*xs) = { \n     V(f) = f, f.H \n     V({ \n         public H = count(xs) + tick() \n         H + 0 \n     }) \n } \n Coll(), Coll(), tick()
def case_cache_collecting_empty_calls : Expr :=
  .algorithmExpr (alg [] [] [privateProp "Coll" (algWithParameters [{ name := "xs", kind := .collecting }] [] [privateProp "V" (alg ["f"] [] [] [.param "f", (.dotCall (.param "f") "H" none)])] [(.call (.resolve "V") [(.algorithmExpr (alg [] [] [{ (publicLocalProp "H" (.localCapturedAncestorParams ["xs"]) (alg [] [] [] [(.binary .add (.call (.resolve "count") [.param "xs"]) (.call (.resolve "tick") []))])) with requiredOwnerDepths := some [("xs", some 1)] }] [(.binary .add (.resolve "H") (.num 0))]))])])] [(.call (.resolve "Coll") []), (.call (.resolve "Coll") []), (.call (.resolve "tick") [])])
#guard obs case_cache_collecting_empty_calls == "ok raw=S[S[1, 1], S[2, 2], 3] n=3"

-- cache-collecting-equal-calls [access-boundaries]: Coll(*xs) = { \n     V(f) = f, f.H \n     V({ \n         public H = count(xs) + tick() \n         H + 0 \n     }) \n } \n Coll(7, 8), Coll(7, 8), tick()
def case_cache_collecting_equal_calls : Expr :=
  .algorithmExpr (alg [] [] [privateProp "Coll" (algWithParameters [{ name := "xs", kind := .collecting }] [] [privateProp "V" (alg ["f"] [] [] [.param "f", (.dotCall (.param "f") "H" none)])] [(.call (.resolve "V") [(.algorithmExpr (alg [] [] [{ (publicLocalProp "H" (.localCapturedAncestorParams ["xs"]) (alg [] [] [] [(.binary .add (.call (.resolve "count") [.param "xs"]) (.call (.resolve "tick") []))])) with requiredOwnerDepths := some [("xs", some 1)] }] [(.binary .add (.resolve "H") (.num 0))]))])])] [(.call (.resolve "Coll") [.num 7, .num 8]), (.call (.resolve "Coll") [.num 7, .num 8]), (.call (.resolve "tick") [])])
#guard obs case_cache_collecting_equal_calls == "ok raw=S[S[3, 3], S[4, 4], 3] n=3"

-- cache-collecting-unused-block [access-boundaries]: Coll(*xs) = { \n     V(f) = if(false, f, 42) \n     V({ \n         public H = count(xs) + tick() \n         H + 0 \n     }) \n } \n Coll, tick()
def case_cache_collecting_unused_block : Expr :=
  .algorithmExpr (alg [] [] [privateProp "Coll" (algWithParameters [{ name := "xs", kind := .collecting }] [] [privateProp "V" (alg ["f"] [] [] [(.call (.resolve "if") [.boolLiteral false, .param "f", .num 42])])] [(.call (.resolve "V") [(.algorithmExpr (alg [] [] [{ (publicLocalProp "H" (.localCapturedAncestorParams ["xs"]) (alg [] [] [] [(.binary .add (.call (.resolve "count") [.param "xs"]) (.call (.resolve "tick") []))])) with requiredOwnerDepths := some [("xs", some 1)] }] [(.binary .add (.resolve "H") (.num 0))]))])])] [.resolve "Coll", (.call (.resolve "tick") [])])
#guard obs case_cache_collecting_unused_block == "ok raw=S[42, 1] n=2"

-- cache-collecting-computed-output [access-boundaries]: Coll(*xs) = { \n     V(f) = f.H, f \n     V({ \n         public H = count(xs) + tick() \n         H + 10 \n     }) \n } \n Coll, tick()
def case_cache_collecting_computed_output : Expr :=
  .algorithmExpr (alg [] [] [privateProp "Coll" (algWithParameters [{ name := "xs", kind := .collecting }] [] [privateProp "V" (alg ["f"] [] [] [(.dotCall (.param "f") "H" none), .param "f"])] [(.call (.resolve "V") [(.algorithmExpr (alg [] [] [{ (publicLocalProp "H" (.localCapturedAncestorParams ["xs"]) (alg [] [] [] [(.binary .add (.call (.resolve "count") [.param "xs"]) (.call (.resolve "tick") []))])) with requiredOwnerDepths := some [("xs", some 1)] }] [(.binary .add (.resolve "H") (.num 10))]))])])] [.resolve "Coll", (.call (.resolve "tick") [])])
#guard obs case_cache_collecting_computed_output == "ok raw=S[S[1, 11], 2] n=2"

-- cache-collecting-carrier-call-member [access-boundaries]: Capture(meta c) = c \n One() = 1 \n Two() = 2 \n Choose(n) = if(n == 1, Capture(One()), Capture(Two())) \n Coll(*xs) = { \n     Both(f) = f(), f.H \n     B = { \n         public H = count(xs) + tick() \n         Choose(H).Algorithm \n     } \n     Both(B) \n } \n Coll
def case_cache_collecting_carrier_call_member : Expr :=
  .algorithmExpr (alg [] [] [privateProp "Capture" (algWithParameters [{ name := "c", kind := .metaRef }] [] [] [.param "c"]), privateProp "One" (alg [] [] [] [.num 1]), privateProp "Two" (alg [] [] [] [.num 2]), privateProp "Choose" (alg ["n"] [] [] [(.call (.resolve "if") [(.comparison (.param "n") [{ op := .eq, operand := (.num 1) }]), (.call (.resolve "Capture") [(.call (.resolve "One") [])]), (.call (.resolve "Capture") [(.call (.resolve "Two") [])])])]), privateProp "Coll" (algWithParameters [{ name := "xs", kind := .collecting }] [] [{ (privateLocalProp "B" (.localCapturedAncestorParams ["xs"]) (.alias none [] [{ (publicLocalProp "H" (.localCapturedAncestorParams ["xs"]) (alg [] [] [] [(.binary .add (.call (.resolve "count") [.param "xs"]) (.call (.resolve "tick") []))])) with requiredOwnerDepths := some [("xs", some 1)] }] ((.dotCall (.call (.resolve "Choose") [.resolve "H"]) "Algorithm" none)) none false)) with requiredOwnerDepths := some [("xs", some 0)] }, privateProp "Both" (alg ["f"] [] [] [(.call (.param "f") []), (.dotCall (.param "f") "H" none)])] [(.call (.resolve "Both") [.resolve "B"])])] [.resolve "Coll"])
#guard obs case_cache_collecting_carrier_call_member == "ok raw=S[1, 1] n=1"

-- cache-collecting-carrier-member-call [access-boundaries]: Capture(meta c) = c \n One() = 1 \n Two() = 2 \n Choose(n) = if(n == 1, Capture(One()), Capture(Two())) \n Coll(*xs) = { \n     Both(f) = f.H, f() \n     B = { \n         public H = count(xs) + tick() \n         Choose(H).Algorithm \n     } \n     Both(B) \n } \n Coll
def case_cache_collecting_carrier_member_call : Expr :=
  .algorithmExpr (alg [] [] [privateProp "Capture" (algWithParameters [{ name := "c", kind := .metaRef }] [] [] [.param "c"]), privateProp "One" (alg [] [] [] [.num 1]), privateProp "Two" (alg [] [] [] [.num 2]), privateProp "Choose" (alg ["n"] [] [] [(.call (.resolve "if") [(.comparison (.param "n") [{ op := .eq, operand := (.num 1) }]), (.call (.resolve "Capture") [(.call (.resolve "One") [])]), (.call (.resolve "Capture") [(.call (.resolve "Two") [])])])]), privateProp "Coll" (algWithParameters [{ name := "xs", kind := .collecting }] [] [{ (privateLocalProp "B" (.localCapturedAncestorParams ["xs"]) (.alias none [] [{ (publicLocalProp "H" (.localCapturedAncestorParams ["xs"]) (alg [] [] [] [(.binary .add (.call (.resolve "count") [.param "xs"]) (.call (.resolve "tick") []))])) with requiredOwnerDepths := some [("xs", some 1)] }] ((.dotCall (.call (.resolve "Choose") [.resolve "H"]) "Algorithm" none)) none false)) with requiredOwnerDepths := some [("xs", some 0)] }, privateProp "Both" (alg ["f"] [] [] [(.dotCall (.param "f") "H" none), (.call (.param "f") [])])] [(.call (.resolve "Both") [.resolve "B"])])] [.resolve "Coll"])
#guard obs case_cache_collecting_carrier_member_call == "ok raw=S[1, 1] n=1"

-- cache-collecting-carrier-direct [access-boundaries]: Capture(meta c) = c \n One() = 1 \n Two() = 2 \n Choose(n) = if(n == 1, Capture(One()), Capture(Two())) \n Coll(*xs) = { \n     B = { \n         public H = count(xs) + tick() \n         Choose(H).Algorithm \n     } \n     B(), B.H \n } \n Coll
def case_cache_collecting_carrier_direct : Expr :=
  .algorithmExpr (alg [] [] [privateProp "Capture" (algWithParameters [{ name := "c", kind := .metaRef }] [] [] [.param "c"]), privateProp "One" (alg [] [] [] [.num 1]), privateProp "Two" (alg [] [] [] [.num 2]), privateProp "Choose" (alg ["n"] [] [] [(.call (.resolve "if") [(.comparison (.param "n") [{ op := .eq, operand := (.num 1) }]), (.call (.resolve "Capture") [(.call (.resolve "One") [])]), (.call (.resolve "Capture") [(.call (.resolve "Two") [])])])]), privateProp "Coll" (algWithParameters [{ name := "xs", kind := .collecting }] [] [{ (privateLocalProp "B" (.localCapturedAncestorParams ["xs"]) (.alias none [] [{ (publicLocalProp "H" (.localCapturedAncestorParams ["xs"]) (alg [] [] [] [(.binary .add (.call (.resolve "count") [.param "xs"]) (.call (.resolve "tick") []))])) with requiredOwnerDepths := some [("xs", some 1)] }] ((.dotCall (.call (.resolve "Choose") [.resolve "H"]) "Algorithm" none)) none false)) with requiredOwnerDepths := some [("xs", some 0)] }] [(.call (.resolve "B") []), (.dotCall (.resolve "B") "H" none)])] [.resolve "Coll"])
#guard obs case_cache_collecting_carrier_direct == "ok raw=S[1, 1] n=1"

-- cache-collecting-carrier-repeated [access-boundaries]: Capture(meta c) = c \n One() = 1 \n Two() = 2 \n Choose(n) = if(n == 1, Capture(One()), Capture(Two())) \n Coll(*xs) = { \n     Both(f) = f(), f.H, f(), f.H, tick() \n     B = { \n         public H = count(xs) + tick() \n         Choose(H).Algorithm \n     } \n     Both(B) \n } \n Coll
def case_cache_collecting_carrier_repeated : Expr :=
  .algorithmExpr (alg [] [] [privateProp "Capture" (algWithParameters [{ name := "c", kind := .metaRef }] [] [] [.param "c"]), privateProp "One" (alg [] [] [] [.num 1]), privateProp "Two" (alg [] [] [] [.num 2]), privateProp "Choose" (alg ["n"] [] [] [(.call (.resolve "if") [(.comparison (.param "n") [{ op := .eq, operand := (.num 1) }]), (.call (.resolve "Capture") [(.call (.resolve "One") [])]), (.call (.resolve "Capture") [(.call (.resolve "Two") [])])])]), privateProp "Coll" (algWithParameters [{ name := "xs", kind := .collecting }] [] [{ (privateLocalProp "B" (.localCapturedAncestorParams ["xs"]) (.alias none [] [{ (publicLocalProp "H" (.localCapturedAncestorParams ["xs"]) (alg [] [] [] [(.binary .add (.call (.resolve "count") [.param "xs"]) (.call (.resolve "tick") []))])) with requiredOwnerDepths := some [("xs", some 1)] }] ((.dotCall (.call (.resolve "Choose") [.resolve "H"]) "Algorithm" none)) none false)) with requiredOwnerDepths := some [("xs", some 0)] }, privateProp "Both" (alg ["f"] [] [] [(.call (.param "f") []), (.dotCall (.param "f") "H" none), (.call (.param "f") []), (.dotCall (.param "f") "H" none), (.call (.resolve "tick") [])])] [(.call (.resolve "Both") [.resolve "B"])])] [.resolve "Coll"])
#guard obs case_cache_collecting_carrier_repeated == "ok raw=S[1, 1, 1, 1, 2] n=1"

-- cache-collecting-carrier-effects [access-boundaries]: Capture(meta c) = c \n Only(*xs) = tick() * 100 \n Mk(n) = if(n > 0, Capture(Only(n)), 0) \n Coll(*xs) = { \n     Both(f) = f(), f.H \n     B = { \n         public H = count(xs) + tick() \n         Mk(H).Algorithm \n     } \n     Both(B) \n } \n Coll, tick()
def case_cache_collecting_carrier_effects : Expr :=
  .algorithmExpr (alg [] [] [privateProp "Capture" (algWithParameters [{ name := "c", kind := .metaRef }] [] [] [.param "c"]), privateProp "Only" (algWithParameters [{ name := "xs", kind := .collecting }] [] [] [(.binary .mul (.call (.resolve "tick") []) (.num 100))]), privateProp "Mk" (alg ["n"] [] [] [(.call (.resolve "if") [(.comparison (.param "n") [{ op := .gt, operand := (.num 0) }]), (.call (.resolve "Capture") [(.call (.resolve "Only") [.param "n"])]), .num 0])]), privateProp "Coll" (algWithParameters [{ name := "xs", kind := .collecting }] [] [{ (privateLocalProp "B" (.localCapturedAncestorParams ["xs"]) (.alias none [] [{ (publicLocalProp "H" (.localCapturedAncestorParams ["xs"]) (alg [] [] [] [(.binary .add (.call (.resolve "count") [.param "xs"]) (.call (.resolve "tick") []))])) with requiredOwnerDepths := some [("xs", some 1)] }] ((.dotCall (.call (.resolve "Mk") [.resolve "H"]) "Algorithm" none)) none false)) with requiredOwnerDepths := some [("xs", some 0)] }, privateProp "Both" (alg ["f"] [] [] [(.call (.param "f") []), (.dotCall (.param "f") "H" none)])] [(.call (.resolve "Both") [.resolve "B"])])] [.resolve "Coll", (.call (.resolve "tick") [])])
#guard obs case_cache_collecting_carrier_effects == "ok raw=S[S[200, 1], 3] n=2"

-- cache-collecting-carrier-inline [access-boundaries]: Capture(meta c) = c \n Only(*xs) = tick() * 100 \n Mk(n) = if(n > 0, Capture(Only(n)), 0) \n Coll(*xs) = { \n     Both(f) = f(), f.H \n     Both({ \n         public H = count(xs) + tick() \n         Mk(H).Algorithm \n     }) \n } \n Coll, tick()
def case_cache_collecting_carrier_inline : Expr :=
  .algorithmExpr (alg [] [] [privateProp "Capture" (algWithParameters [{ name := "c", kind := .metaRef }] [] [] [.param "c"]), privateProp "Only" (algWithParameters [{ name := "xs", kind := .collecting }] [] [] [(.binary .mul (.call (.resolve "tick") []) (.num 100))]), privateProp "Mk" (alg ["n"] [] [] [(.call (.resolve "if") [(.comparison (.param "n") [{ op := .gt, operand := (.num 0) }]), (.call (.resolve "Capture") [(.call (.resolve "Only") [.param "n"])]), .num 0])]), privateProp "Coll" (algWithParameters [{ name := "xs", kind := .collecting }] [] [privateProp "Both" (alg ["f"] [] [] [(.call (.param "f") []), (.dotCall (.param "f") "H" none)])] [(.call (.resolve "Both") [(.algorithmExpr (.alias none [] [{ (publicLocalProp "H" (.localCapturedAncestorParams ["xs"]) (alg [] [] [] [(.binary .add (.call (.resolve "count") [.param "xs"]) (.call (.resolve "tick") []))])) with requiredOwnerDepths := some [("xs", some 1)] }] ((.dotCall (.call (.resolve "Mk") [.resolve "H"]) "Algorithm" none)) none false))])])] [.resolve "Coll", (.call (.resolve "tick") [])])
#guard obs case_cache_collecting_carrier_inline == "ok raw=S[S[200, 1], 3] n=2"

-- cache-collecting-carrier-fresh-target [access-boundaries]: Capture(meta c) = c \n Only(*xs) = tick() * 100 \n Mk(n) = if(n > 0, Capture(Only(n)), 0) \n Coll(*xs) = { \n     Both(f) = f(), f.H, f(), f.H \n     B = { \n         public H = count(xs) + tick() \n         Mk(H).Algorithm \n     } \n     Both(B) \n } \n Coll, tick()
def case_cache_collecting_carrier_fresh_target : Expr :=
  .algorithmExpr (alg [] [] [privateProp "Capture" (algWithParameters [{ name := "c", kind := .metaRef }] [] [] [.param "c"]), privateProp "Only" (algWithParameters [{ name := "xs", kind := .collecting }] [] [] [(.binary .mul (.call (.resolve "tick") []) (.num 100))]), privateProp "Mk" (alg ["n"] [] [] [(.call (.resolve "if") [(.comparison (.param "n") [{ op := .gt, operand := (.num 0) }]), (.call (.resolve "Capture") [(.call (.resolve "Only") [.param "n"])]), .num 0])]), privateProp "Coll" (algWithParameters [{ name := "xs", kind := .collecting }] [] [{ (privateLocalProp "B" (.localCapturedAncestorParams ["xs"]) (.alias none [] [{ (publicLocalProp "H" (.localCapturedAncestorParams ["xs"]) (alg [] [] [] [(.binary .add (.call (.resolve "count") [.param "xs"]) (.call (.resolve "tick") []))])) with requiredOwnerDepths := some [("xs", some 1)] }] ((.dotCall (.call (.resolve "Mk") [.resolve "H"]) "Algorithm" none)) none false)) with requiredOwnerDepths := some [("xs", some 0)] }, privateProp "Both" (alg ["f"] [] [] [(.call (.param "f") []), (.dotCall (.param "f") "H" none), (.call (.param "f") []), (.dotCall (.param "f") "H" none)])] [(.call (.resolve "Both") [.resolve "B"])])] [.resolve "Coll", (.call (.resolve "tick") [])])
#guard obs case_cache_collecting_carrier_fresh_target == "ok raw=S[S[200, 1, 300, 1], 4] n=2"

-- hunt-need-spread-formed-before-ordinary-cells [variadic-calls]: F(*xs) = xs \n F(tick(), (tick(), tick())*)
def case_hunt_need_spread_formed_before_ordinary_cells : Expr :=
  .algorithmExpr (alg [] [] [privateProp "F" (algWithParameters [{ name := "xs", kind := .collecting }] [] [] [.param "xs"])] [(.call (.resolve "F") [(.call (.resolve "tick") []), (.sequenceSpread (.capture [(.call (.resolve "tick") []), (.call (.resolve "tick") [])]))])])
#guard obs case_hunt_need_spread_formed_before_ordinary_cells == "ok raw=L[3, 1, 2] n=1"

-- hunt-need-collector-selection-demands-one-cell-once [variadic-calls]: F(*xs) = xs[1], xs[1] \n F(tick(), tick())
def case_hunt_need_collector_selection_demands_one_cell_once : Expr :=
  .algorithmExpr (alg [] [] [privateProp "F" (algWithParameters [{ name := "xs", kind := .collecting }] [] [] [(.index (.param "xs") [.num 1]), (.index (.param "xs") [.num 1])])] [(.call (.resolve "F") [(.call (.resolve "tick") []), (.call (.resolve "tick") [])])])
#guard obs case_hunt_need_collector_selection_demands_one_cell_once == "ok raw=S[1, 1] n=1"

-- hunt-need-repeated-name-value-contribution-anchors [variadic-calls]: Same(x, x) = true \n Same(x, y) = false \n P = tick() * 0 + 5 \n Same(P, tick() + 4), tick()
def case_hunt_need_repeated_name_value_contribution_anchors : Expr :=
  .algorithmExpr (alg [] [] [privateProp "P" (alg [] [] [] [(.binary .add (.binary .mul (.call (.resolve "tick") []) (.num 0)) (.num 5))]), privateProp "Same" (.conditional none [] [⟨.sequenceValue [.bind "x", .bind "x"], (alg [] [] [] [.boolLiteral true])⟩, ⟨.sequenceValue [.bind "x", .bind "y"], (alg [] [] [] [.boolLiteral false])⟩])] [(.call (.resolve "Same") [.resolve "P", (.binary .add (.call (.resolve "tick") []) (.num 4))]), (.call (.resolve "tick") [])])
#guard obs case_hunt_need_repeated_name_value_contribution_anchors == "ok raw=S[false, 1] n=2"

-- hunt-need-family-shares-one-supply-across-clauses [variadic-calls]: K(0, y) = 100 \n K(x, y) = x + y \n K(tick() - 1, tick())
def case_hunt_need_family_shares_one_supply_across_clauses : Expr :=
  .algorithmExpr (alg [] [] [privateProp "K" (.conditional none [] [⟨.sequenceValue [.litInt 0, .bind "y"], (alg [] [] [] [.num 100])⟩, ⟨.sequenceValue [.bind "x", .bind "y"], (alg [] [] [] [(.binary .add (.param "x") (.param "y"))])⟩])] [(.call (.resolve "K") [(.binary .sub (.call (.resolve "tick") []) (.num 1)), (.call (.resolve "tick") [])])])
#guard obs case_hunt_need_family_shares_one_supply_across_clauses == "ok raw=100 n=1"

-- hunt-need-unused-fixed-argument-never-runs [variadic-calls]: F(x, *rest) = rest \n F(1 / 0, tick(), tick())
def case_hunt_need_unused_fixed_argument_never_runs : Expr :=
  .algorithmExpr (alg [] [] [privateProp "F" (algWithParameters [{ name := "x" }, { name := "rest", kind := .collecting }] [] [] [.param "rest"])] [(.call (.resolve "F") [(.binary .div (.num 1) (.num 0)), (.call (.resolve "tick") []), (.call (.resolve "tick") [])])])
#guard obs case_hunt_need_unused_fixed_argument_never_runs == "ok raw=L[1, 2] n=1"

-- hunt-need-callback-argument-evaluated-once [variadic-calls]: Apply(f, x) = f(x) + f(x) \n Inc(v) = v + 1 \n Apply(Inc, tick())
def case_hunt_need_callback_argument_evaluated_once : Expr :=
  .algorithmExpr (alg [] [] [privateProp "Apply" (alg ["f", "x"] [] [] [(.binary .add (.call (.param "f") [.param "x"]) (.call (.param "f") [.param "x"]))]), privateProp "Inc" (alg ["v"] [] [] [(.binary .add (.param "v") (.num 1))])] [(.call (.resolve "Apply") [.resolve "Inc", (.call (.resolve "tick") [])])])
#guard obs case_hunt_need_callback_argument_evaluated_once == "ok raw=4 n=1"

-- hunt-loop-while-false-round-forms-no-earlier-rows [conditionals]: Step(t, n) = tick(), n + 1, n < 2 \n Step(0, 0).while, tick()
def case_hunt_loop_while_false_round_forms_no_earlier_rows : Expr :=
  .algorithmExpr (alg [] [] [privateProp "Step" (alg ["t", "n"] [] [] [(.call (.resolve "tick") []), (.binary .add (.param "n") (.num 1)), (.comparison (.param "n") [{ op := .lt, operand := (.num 2) }])])] [(.dotCall (.call (.resolve "Step") [.num 0, .num 0]) "while" none), (.call (.resolve "tick") [])])
#guard obs case_hunt_loop_while_false_round_forms_no_earlier_rows == "ok raw=S[S[2, 2], 3] n=2"

-- hunt-loop-while-empty-trailing-spread-passed-over [conditionals]: Step(t, n) = tick(), n + 1, n < 2, ()* \n Step(0, 0).while, tick()
def case_hunt_loop_while_empty_trailing_spread_passed_over : Expr :=
  .algorithmExpr (alg [] [] [privateProp "Step" (alg ["t", "n"] [] [] [(.call (.resolve "tick") []), (.binary .add (.param "n") (.num 1)), (.comparison (.param "n") [{ op := .lt, operand := (.num 2) }]), (.sequenceSpread (.emptySequence))])] [(.dotCall (.call (.resolve "Step") [.num 0, .num 0]) "while" none), (.call (.resolve "tick") [])])
#guard obs case_hunt_loop_while_empty_trailing_spread_passed_over == "ok raw=S[S[2, 2], 3] n=2"

-- hunt-loop-while-single-item-state-and-flag [conditionals]: Step(b) = not b \n Step(true).while
def case_hunt_loop_while_single_item_state_and_flag : Expr :=
  .algorithmExpr (alg [] [] [privateProp "Step" (alg ["b"] [] [] [(.unary .not (.param "b"))])] [(.dotCall (.call (.resolve "Step") [.boolLiteral true]) "while" none)])
#guard obs case_hunt_loop_while_single_item_state_and_flag == "ok raw=true n=1"

-- hunt-loop-repeat-prepares-supply-before-count [conditionals]: S(*xs) = xs.sum * 10, 1 \n repeat(S((tick(), 10)*), tick())
def case_hunt_loop_repeat_prepares_supply_before_count : Expr :=
  .algorithmExpr (alg [] [] [privateProp "S" (algWithParameters [{ name := "xs", kind := .collecting }] [] [] [(.binary .mul (.dotCall (.param "xs") "sum" none) (.num 10)), .num 1])] [(.call (.resolve "repeat") [(.call (.resolve "S") [(.sequenceSpread (.capture [(.call (.resolve "tick") []), .num 10]))]), (.call (.resolve "tick") [])])])
#guard obs case_hunt_loop_repeat_prepares_supply_before_count == "ok raw=S[1110, 1] n=1"

-- hunt-loop-repeat-zero-never-projects-step [conditionals]: R(v) = repeat(v(1), 0) \n R(5)
def case_hunt_loop_repeat_zero_never_projects_step : Expr :=
  .algorithmExpr (alg [] [] [privateProp "R" (alg ["v"] [] [] [(.call (.resolve "repeat") [(.call (.param "v") [.num 1]), .num 0])])] [(.call (.resolve "R") [.num 5])])
#guard obs case_hunt_loop_repeat_zero_never_projects_step == "ok raw=1 n=1"

-- hunt-loop-repeat-step-without-callable [errors]: R(v) = repeat(v(1), 1) \n R(5)
def case_hunt_loop_repeat_step_without_callable : Expr :=
  .algorithmExpr (alg [] [] [privateProp "R" (alg ["v"] [] [] [(.call (.resolve "repeat") [(.call (.param "v") [.num 1]), .num 1])])] [(.call (.resolve "R") [.num 5])])
#guard obs case_hunt_loop_repeat_step_without_callable == "err notAnAlgorithm"

-- hunt-loop-builtin-step-result-is-one-row [conditionals]: count((1, 2, 3)).repeat(2)
def case_hunt_loop_builtin_step_result_is_one_row : Expr :=
  .algorithmExpr (alg [] [] [] [(.dotCall (.call (.resolve "count") [(.capture [.num 1, .num 2, .num 3])]) "repeat" (some [.num 2]))])
#guard obs case_hunt_loop_builtin_step_result_is_one_row == "ok raw=1 n=1"

-- hunt-loop-carrier-step-forwards [conditionals]: Inc(x) = x + 1 \n B = { Inc } \n B(5).repeat(3)
def case_hunt_loop_carrier_step_forwards : Expr :=
  .algorithmExpr (alg [] [] [privateProp "B" (.alias none [] [] (.resolve "Inc") none false), privateProp "Inc" (alg ["x"] [] [] [(.binary .add (.param "x") (.num 1))])] [(.dotCall (.call (.resolve "B") [.num 5]) "repeat" (some [.num 3]))])
#guard obs case_hunt_loop_carrier_step_forwards == "ok raw=8 n=1"

-- hunt-loop-nested-loop-is-one-slot [conditionals]: Inner(x) = x + 1 \n Outer(s, k) = Inner(s).repeat(k), k + 1 \n Outer(0, 1).repeat(3)
def case_hunt_loop_nested_loop_is_one_slot : Expr :=
  .algorithmExpr (alg [] [] [privateProp "Inner" (alg ["x"] [] [] [(.binary .add (.param "x") (.num 1))]), privateProp "Outer" (alg ["s", "k"] [] [] [(.dotCall (.call (.resolve "Inner") [.param "s"]) "repeat" (some [.param "k"])), (.binary .add (.param "k") (.num 1))])] [(.dotCall (.call (.resolve "Outer") [.num 0, .num 1]) "repeat" (some [.num 3]))])
#guard obs case_hunt_loop_nested_loop_is_one_slot == "ok raw=S[6, 4] n=1"

-- hunt-loop-meta-parameter-cannot-forward-step [errors]: W(meta step) = while(step) \n Step(n) = n + 1, n < 3 \n W(Step(0))
def case_hunt_loop_meta_parameter_cannot_forward_step : Expr :=
  .algorithmExpr (alg [] [] [privateProp "W" (algWithParameters [{ name := "step", kind := .metaRef }] [] [] [(.call (.resolve "while") [.param "step"])]), privateProp "Step" (alg ["n"] [] [] [(.binary .add (.param "n") (.num 1)), (.comparison (.param "n") [{ op := .lt, operand := (.num 3) }])])] [(.call (.resolve "W") [(.call (.resolve "Step") [.num 0])])])
#guard obs case_hunt_loop_meta_parameter_cannot_forward_step == "err notAnAlgorithm"

-- hunt-loop-bare-member-path-is-no-step [errors]: Box = { public S(n) = n + 1, n < 3 } \n Box.S.while
def case_hunt_loop_bare_member_path_is_no_step : Expr :=
  .algorithmExpr (alg [] [] [privateProp "Box" (alg [] [] [publicProp "S" (alg ["n"] [] [] [(.binary .add (.param "n") (.num 1)), (.comparison (.param "n") [{ op := .lt, operand := (.num 3) }])])] [])] [(.dotCall (.dotCall (.resolve "Box") "S" none) "while" none)])
#guard obs case_hunt_loop_bare_member_path_is_no_step == "err notAnAlgorithm"

-- hunt-loop-local-step-temporary-per-round [conditionals]: Step(n, acc) = { \n   K = tick() + n * 0 \n   n + 1, acc + K, n < 3 \n } \n Step(0, 0).while, tick()
def case_hunt_loop_local_step_temporary_per_round : Expr :=
  .algorithmExpr (alg [] [] [privateProp "Step" (alg ["n", "acc"] [] [{ (privateLocalProp "K" (.localCapturedAncestorParams ["n"]) (alg [] [] [] [(.binary .add (.call (.resolve "tick") []) (.binary .mul (.param "n") (.num 0)))])) with requiredOwnerDepths := some [("n", some 0)] }] [(.binary .add (.param "n") (.num 1)), (.binary .add (.param "acc") (.resolve "K")), (.comparison (.param "n") [{ op := .lt, operand := (.num 3) }])])] [(.dotCall (.call (.resolve "Step") [.num 0, .num 0]) "while" none), (.call (.resolve "tick") [])])
#guard obs case_hunt_loop_local_step_temporary_per_round == "ok raw=S[S[3, 6], 4] n=2"

-- hunt-loop-step-temporary-read-then-call [conditionals]: Step(n, acc) = { \n   K = tick() + n * 0 \n   n + 1, acc + K + K(), n < 3 \n } \n Step(0, 0).while, tick()
def case_hunt_loop_step_temporary_read_then_call : Expr :=
  .algorithmExpr (alg [] [] [privateProp "Step" (alg ["n", "acc"] [] [{ (privateLocalProp "K" (.localCapturedAncestorParams ["n"]) (alg [] [] [] [(.binary .add (.call (.resolve "tick") []) (.binary .mul (.param "n") (.num 0)))])) with requiredOwnerDepths := some [("n", some 0)] }] [(.binary .add (.param "n") (.num 1)), (.binary .add (.binary .add (.param "acc") (.resolve "K")) (.call (.resolve "K") [])), (.comparison (.param "n") [{ op := .lt, operand := (.num 3) }])])] [(.dotCall (.call (.resolve "Step") [.num 0, .num 0]) "while" none), (.call (.resolve "tick") [])])
#guard obs case_hunt_loop_step_temporary_read_then_call == "ok raw=S[S[3, 21], 7] n=2"

-- hunt-loop-exported-temporary-call-is-fresh [conditionals]: Step(n) = { \n   K = tick() \n   n + K() \n } \n Step(0).repeat(3), tick()
def case_hunt_loop_exported_temporary_call_is_fresh : Expr :=
  .algorithmExpr (alg [] [] [privateProp "Step" (alg ["n"] [] [privateProp "K" (alg [] [] [] [(.call (.resolve "tick") [])])] [(.binary .add (.param "n") (.call (.resolve "K") []))])] [(.dotCall (.call (.resolve "Step") [.num 0]) "repeat" (some [.num 3])), (.call (.resolve "tick") [])])
#guard obs case_hunt_loop_exported_temporary_call_is_fresh == "ok raw=S[6, 4] n=2"

-- hunt-loop-step-structural-head-binds-state [conditionals]: Step((a, b), n) = (b, a + b), n + 1 \n Step((0, 1), 0).repeat(5)
def case_hunt_loop_step_structural_head_binds_state : Expr :=
  .algorithmExpr (alg [] [] [privateProp "Step" (algWithParameterPatterns [.sequenceValue [.capture { name := "a" }, .capture { name := "b" }], .capture { name := "n" }] [] [] [(.capture [.param "b", (.binary .add (.param "a") (.param "b"))]), (.binary .add (.param "n") (.num 1))])] [(.dotCall (.call (.resolve "Step") [(.capture [.num 0, .num 1]), .num 0]) "repeat" (some [.num 5]))])
#guard obs case_hunt_loop_step_structural_head_binds_state == "ok raw=S[S[5, 8], 5] n=1"

-- hunt-loop-step-collecting-head-collects-state [conditionals]: Step(*xs) = xs.sum, xs.count \n Step(1, 2, 3).repeat(2)
def case_hunt_loop_step_collecting_head_collects_state : Expr :=
  .algorithmExpr (alg [] [] [privateProp "Step" (algWithParameters [{ name := "xs", kind := .collecting }] [] [] [(.dotCall (.param "xs") "sum" none), (.dotCall (.param "xs") "count" none)])] [(.dotCall (.call (.resolve "Step") [.num 1, .num 2, .num 3]) "repeat" (some [.num 2]))])
#guard obs case_hunt_loop_step_collecting_head_collects_state == "ok raw=S[9, 2] n=1"

-- hunt-loop-step-repeated-name-must-agree [errors]: Step(x, x) = x + 1, x + 2 \n Step(1, 1).repeat(2)
def case_hunt_loop_step_repeated_name_must_agree : Expr :=
  .algorithmExpr (alg [] [] [privateProp "Step" (alg ["x", "x"] [] [] [(.binary .add (.param "x") (.num 1)), (.binary .add (.param "x") (.num 2))])] [(.dotCall (.call (.resolve "Step") [.num 1, .num 1]) "repeat" (some [.num 2]))])
#guard obs case_hunt_loop_step_repeated_name_must_agree == "err arity"

-- hunt-selection-invalid-position-stops-before-later-selector [equality-and-indexing]: [10, 20][99, 1 / 0]
def case_hunt_selection_invalid_position_stops_before_later_selector : Expr :=
  .algorithmExpr (alg [] [] [] [(.index (.listLiteral [.num 10, .num 20]) [.num 99, (.binary .div (.num 1) (.num 0))])])
#guard obs case_hunt_selection_invalid_position_stops_before_later_selector == "err index"

-- hunt-selection-selectors-demanded-left-to-right [equality-and-indexing]: [10, 20, 30][tick(), tick()]
def case_hunt_selection_selectors_demanded_left_to_right : Expr :=
  .algorithmExpr (alg [] [] [] [(.index (.listLiteral [.num 10, .num 20, .num 30]) [(.call (.resolve "tick") []), (.call (.resolve "tick") [])])])
#guard obs case_hunt_selection_selectors_demanded_left_to_right == "ok raw=S[20, 30] n=1"

-- hunt-selection-negative-index-is-bad-index [equality-and-indexing]: [10, 20][-1]
def case_hunt_selection_negative_index_is_bad_index : Expr :=
  .algorithmExpr (alg [] [] [] [(.index (.listLiteral [.num 10, .num 20]) [(.unary .minus (.num 1))])])
#guard obs case_hunt_selection_negative_index_is_bad_index == "err index"

-- hunt-selection-boolean-selector-is-type [errors]: [10, 20][true]
def case_hunt_selection_boolean_selector_is_type : Expr :=
  .algorithmExpr (alg [] [] [] [(.index (.listLiteral [.num 10, .num 20]) [.boolLiteral true])])
#guard obs case_hunt_selection_boolean_selector_is_type == "err type"

-- hunt-selection-first-selector-failure-wins [equality-and-indexing]: [10, 20][1 / 0, 99]
def case_hunt_selection_first_selector_failure_wins : Expr :=
  .algorithmExpr (alg [] [] [] [(.index (.listLiteral [.num 10, .num 20]) [(.binary .div (.num 1) (.num 0)), .num 99])])
#guard obs case_hunt_selection_first_selector_failure_wins == "err div0"

-- hunt-selection-scalar-boolean-selects-itself [equality-and-indexing]: true[0]
def case_hunt_selection_scalar_boolean_selects_itself : Expr :=
  .algorithmExpr (alg [] [] [] [(.index (.boolLiteral true) [.num 0])])
#guard obs case_hunt_selection_scalar_boolean_selects_itself == "ok raw=true n=1"

-- hunt-meta-capture-is-inert [variadic-calls]: Cap(meta r) = 5 \n Cap(tick()), tick()
def case_hunt_meta_capture_is_inert : Expr :=
  .algorithmExpr (alg [] [] [privateProp "Cap" (algWithParameters [{ name := "r", kind := .metaRef }] [] [] [.num 5])] [(.call (.resolve "Cap") [(.call (.resolve "tick") [])]), (.call (.resolve "tick") [])])
#guard obs case_hunt_meta_capture_is_inert == "ok raw=S[5, 1] n=2"

-- hunt-meta-invoke-reuses-sticky-supply [variadic-calls]: Cap(meta r) = r \n Add(a, b) = a + b \n R = Cap(Add(tick(), 10)) \n R.Invoke(), R.Invoke()
def case_hunt_meta_invoke_reuses_sticky_supply : Expr :=
  .algorithmExpr (alg [] [] [privateProp "R" (alg [] [] [] [(.call (.resolve "Cap") [(.call (.resolve "Add") [(.call (.resolve "tick") []), .num 10])])]), privateProp "Cap" (algWithParameters [{ name := "r", kind := .metaRef }] [] [] [.param "r"]), privateProp "Add" (alg ["a", "b"] [] [] [(.binary .add (.param "a") (.param "b"))])] [(.dotCall (.resolve "R") "Invoke" (some [])), (.dotCall (.resolve "R") "Invoke" (some []))])
#guard obs case_hunt_meta_invoke_reuses_sticky_supply == "ok raw=S[11, 11] n=2"

-- hunt-meta-arguments-count-demands-nothing [variadic-calls]: Cap(meta r) = r \n Add(a, b) = a + b \n R = Cap(Add(1 / 0, 2)) \n R.Arguments.count
def case_hunt_meta_arguments_count_demands_nothing : Expr :=
  .algorithmExpr (alg [] [] [privateProp "R" (alg [] [] [] [(.call (.resolve "Cap") [(.call (.resolve "Add") [(.binary .div (.num 1) (.num 0)), .num 2])])]), privateProp "Cap" (algWithParameters [{ name := "r", kind := .metaRef }] [] [] [.param "r"]), privateProp "Add" (alg ["a", "b"] [] [] [(.binary .add (.param "a") (.param "b"))])] [(.dotCall (.dotCall (.resolve "R") "Arguments" none) "count" none)])
#guard obs case_hunt_meta_arguments_count_demands_nothing == "ok raw=2 n=1"

-- hunt-meta-arguments-selection-validates-before-reading [equality-and-indexing]: Cap(meta r) = r \n Add(a, b) = a + b \n R = Cap(Add(1 / 0, 2)) \n R.Arguments[5]
def case_hunt_meta_arguments_selection_validates_before_reading : Expr :=
  .algorithmExpr (alg [] [] [privateProp "R" (alg [] [] [] [(.call (.resolve "Cap") [(.call (.resolve "Add") [(.binary .div (.num 1) (.num 0)), .num 2])])]), privateProp "Cap" (algWithParameters [{ name := "r", kind := .metaRef }] [] [] [.param "r"]), privateProp "Add" (alg ["a", "b"] [] [] [(.binary .add (.param "a") (.param "b"))])] [(.index (.dotCall (.resolve "R") "Arguments" none) [.num 5])])
#guard obs case_hunt_meta_arguments_selection_validates_before_reading == "err index"

-- hunt-meta-extension-route-receiver-first [variadic-calls]: Cap(meta r) = r \n Add(a, b) = a + b \n R = Cap(5.Add(1)) \n R.Invoke(), R.Arguments.count, R.Arguments[0]
def case_hunt_meta_extension_route_receiver_first : Expr :=
  .algorithmExpr (alg [] [] [privateProp "R" (alg [] [] [] [(.call (.resolve "Cap") [(.dotCall (.num 5) "Add" (some [.num 1]))])]), privateProp "Cap" (algWithParameters [{ name := "r", kind := .metaRef }] [] [] [.param "r"]), privateProp "Add" (alg ["a", "b"] [] [] [(.binary .add (.param "a") (.param "b"))])] [(.dotCall (.resolve "R") "Invoke" (some [])), (.dotCall (.dotCall (.resolve "R") "Arguments" none) "count" none), (.index (.dotCall (.resolve "R") "Arguments" none) [.num 0])])
#guard obs case_hunt_meta_extension_route_receiver_first == "ok raw=S[6, 2, 5] n=3"

-- hunt-meta-intrinsic-route-refuses-invocation [errors]: Cap(meta r) = r \n R = Cap(5.string()) \n R.Invoke()
def case_hunt_meta_intrinsic_route_refuses_invocation : Expr :=
  .algorithmExpr (alg [] [] [privateProp "R" (alg [] [] [] [(.call (.resolve "Cap") [(.dotCall (.num 5) "string" (some []))])]), privateProp "Cap" (algWithParameters [{ name := "r", kind := .metaRef }] [] [] [.param "r"])] [(.dotCall (.resolve "R") "Invoke" (some []))])
#guard obs case_hunt_meta_intrinsic_route_refuses_invocation == "err notAnAlgorithm"

-- hunt-meta-arguments-and-invoke-share-cells [variadic-calls]: Cap(meta r) = r \n Add(a, b) = a + b \n R = Cap(Add(tick(), 100)) \n R.Arguments[0], R.Invoke()
def case_hunt_meta_arguments_and_invoke_share_cells : Expr :=
  .algorithmExpr (alg [] [] [privateProp "R" (alg [] [] [] [(.call (.resolve "Cap") [(.call (.resolve "Add") [(.call (.resolve "tick") []), .num 100])])]), privateProp "Cap" (algWithParameters [{ name := "r", kind := .metaRef }] [] [] [.param "r"]), privateProp "Add" (alg ["a", "b"] [] [] [(.binary .add (.param "a") (.param "b"))])] [(.index (.dotCall (.resolve "R") "Arguments" none) [.num 0]), (.dotCall (.resolve "R") "Invoke" (some []))])
#guard obs case_hunt_meta_arguments_and_invoke_share_cells == "ok raw=S[1, 101] n=2"

-- hunt-meta-member-route-invoke-is-fresh [variadic-calls]: Cap(meta r) = r \n Box = { public V = tick() } \n R = Cap(Box.V()) \n R.Invoke(), Box.V, R.Invoke()
def case_hunt_meta_member_route_invoke_is_fresh : Expr :=
  .algorithmExpr (alg [] [] [privateProp "Box" (alg [] [] [publicProp "V" (alg [] [] [] [(.call (.resolve "tick") [])])] []), privateProp "R" (alg [] [] [] [(.call (.resolve "Cap") [(.dotCall (.resolve "Box") "V" (some []))])]), privateProp "Cap" (algWithParameters [{ name := "r", kind := .metaRef }] [] [] [.param "r"])] [(.dotCall (.resolve "R") "Invoke" (some [])), (.dotCall (.resolve "Box") "V" none), (.dotCall (.resolve "R") "Invoke" (some []))])
#guard obs case_hunt_meta_member_route_invoke_is_fresh == "ok raw=S[1, 1, 2] n=3"

-- hunt-meta-sticky-supply-self-demand-cycle [errors]: Cap(meta r) = r \n F(x) = x + 1 \n R = Cap(F(R.Invoke())) \n R.Invoke()
def case_hunt_meta_sticky_supply_self_demand_cycle : Expr :=
  .algorithmExpr (alg [] [] [privateProp "R" (alg [] [] [] [(.call (.resolve "Cap") [(.call (.resolve "F") [(.dotCall (.resolve "R") "Invoke" (some []))])])]), privateProp "Cap" (algWithParameters [{ name := "r", kind := .metaRef }] [] [] [.param "r"]), privateProp "F" (alg ["x"] [] [] [(.binary .add (.param "x") (.num 1))])] [(.dotCall (.resolve "R") "Invoke" (some []))])
#guard obs case_hunt_meta_sticky_supply_self_demand_cycle == "err demandCycle"

-- hunt-meta-arguments-count-inside-own-argument [variadic-calls]: Cap(meta r) = r \n F(x) = x + 1 \n R = Cap(F(R.Arguments.count)) \n R.Invoke()
def case_hunt_meta_arguments_count_inside_own_argument : Expr :=
  .algorithmExpr (alg [] [] [privateProp "R" (alg [] [] [] [(.call (.resolve "Cap") [(.call (.resolve "F") [(.dotCall (.dotCall (.resolve "R") "Arguments" none) "count" none)])])]), privateProp "Cap" (algWithParameters [{ name := "r", kind := .metaRef }] [] [] [.param "r"]), privateProp "F" (alg ["x"] [] [] [(.binary .add (.param "x") (.num 1))])] [(.dotCall (.resolve "R") "Invoke" (some []))])
#guard obs case_hunt_meta_arguments_count_inside_own_argument == "ok raw=2 n=1"

-- hunt-meta-invoke-body-fresh-arguments-sticky [variadic-calls]: Cap(meta r) = r \n F(x) = x + tick() * 100 \n R = Cap(F(tick())) \n R.Invoke(), R.Invoke(), R.Arguments[0]
def case_hunt_meta_invoke_body_fresh_arguments_sticky : Expr :=
  .algorithmExpr (alg [] [] [privateProp "R" (alg [] [] [] [(.call (.resolve "Cap") [(.call (.resolve "F") [(.call (.resolve "tick") [])])])]), privateProp "Cap" (algWithParameters [{ name := "r", kind := .metaRef }] [] [] [.param "r"]), privateProp "F" (alg ["x"] [] [] [(.binary .add (.param "x") (.binary .mul (.call (.resolve "tick") []) (.num 100)))])] [(.dotCall (.resolve "R") "Invoke" (some [])), (.dotCall (.resolve "R") "Invoke" (some [])), (.index (.dotCall (.resolve "R") "Arguments" none) [.num 0])])
#guard obs case_hunt_meta_invoke_body_fresh_arguments_sticky == "ok raw=S[201, 301, 1] n=3"

-- hunt-meta-algorithm-call-takes-fresh-supply [variadic-calls]: Cap(meta r) = r \n F(x) = x + tick() * 100 \n R = Cap(F(tick())) \n R.Algorithm(tick()), R.Invoke()
def case_hunt_meta_algorithm_call_takes_fresh_supply : Expr :=
  .algorithmExpr (alg [] [] [privateProp "R" (alg [] [] [] [(.call (.resolve "Cap") [(.call (.resolve "F") [(.call (.resolve "tick") [])])])]), privateProp "Cap" (algWithParameters [{ name := "r", kind := .metaRef }] [] [] [.param "r"]), privateProp "F" (alg ["x"] [] [] [(.binary .add (.param "x") (.binary .mul (.call (.resolve "tick") []) (.num 100)))])] [(.dotCall (.resolve "R") "Algorithm" (some [(.call (.resolve "tick") [])])), (.dotCall (.resolve "R") "Invoke" (some []))])
#guard obs case_hunt_meta_algorithm_call_takes_fresh_supply == "ok raw=S[201, 403] n=2"

-- algorithm-route-argument-count-permits-binding-reuse [access-boundaries]: Cap(meta r) = r \n Hold(v) = { \n   G(x) = if(x == 0, [v], Cap(v).Arguments.count) \n   Cap(G(0)) \n } \n F(y) = { \n   Box = { public Algorithm(k) = if(true, k + 1, y + 0) } \n   P = A(0) \n   Q = P[0] \n   Sel(k) = if(k == 0, Hold((Box.Algorithm)(5)), if(k == 1, P, if(k == 2, Q, 7))) \n   Cap(Sel(0)) \n } \n B = F(1).Algorithm \n A = B(0).Algorithm \n B(7), A(0), A(1), B(1)
def case_algorithm_route_argument_count_permits_binding_reuse : Expr :=
  .algorithmExpr (alg [] [] [privateProp "B" (.alias none [] [] ((.dotCall (.call (.resolve "F") [.num 1]) "Algorithm" none))), privateProp "A" (.alias none [] [] ((.dotCall (.call (.resolve "B") [.num 0]) "Algorithm" none))), privateProp "Cap" (algWithParameters [{ name := "r", kind := .metaRef }] [] [] [.param "r"]), privateProp "Hold" (alg ["v"] [] [{ (privateLocalProp "G" (.localCapturedAncestorParams ["v"]) (alg ["x"] [] [] [(.call (.resolve "if") [(.comparison (.param "x") [{ op := .eq, operand := (.num 0) }]), (.listLiteral [.param "v"]), (.dotCall (.dotCall (.call (.resolve "Cap") [.param "v"]) "Arguments" none) "count" none)])])) with requiredOwnerDepths := some [("v", some 0)] }] [(.call (.resolve "Cap") [(.call (.resolve "G") [.num 0])])]), privateProp "F" (alg ["y"] [] [privateProp "Box" (alg [] [] [{ (publicLocalProp "Algorithm" (.localCapturedAncestorParams ["y"]) (alg ["k"] [] [] [(.call (.resolve "if") [.boolLiteral true, (.binary .add (.param "k") (.num 1)), (.binary .add (.param "y") (.num 0))])])) with requiredOwnerDepths := some [("y", some 1)] }] []), privateProp "P" (alg [] [] [] [(.call (.resolve "A") [.num 0])]), privateProp "Q" (alg [] [] [] [(.index (.resolve "P") [.num 0])]), { (privateLocalProp "Sel" (.localCapturedAncestorParams ["y"]) (alg ["k"] [] [] [(.call (.resolve "if") [(.comparison (.param "k") [{ op := .eq, operand := (.num 0) }]), (.call (.resolve "Hold") [(.call (.dotCall (.resolve "Box") "Algorithm" none) [.num 5])]), (.call (.resolve "if") [(.comparison (.param "k") [{ op := .eq, operand := (.num 1) }]), .resolve "P", (.call (.resolve "if") [(.comparison (.param "k") [{ op := .eq, operand := (.num 2) }]), .resolve "Q", .num 7])])])])) with requiredOwnerDepths := some [("y", some 0)] }] [(.call (.resolve "Cap") [(.call (.resolve "Sel") [.num 0])])])] [(.call (.resolve "B") [.num 7]), (.call (.resolve "A") [.num 0]), (.call (.resolve "A") [.num 1]), (.call (.resolve "B") [.num 1])])
#guard obs case_algorithm_route_argument_count_permits_binding_reuse == "ok raw=S[7, L[6], 1, L[6]] n=4"

#guard cacheEntries case_algorithm_route_argument_count_permits_binding_reuse "P" == some 1
#guard cacheEntries case_algorithm_route_argument_count_permits_binding_reuse "Q" == some 0
#guard cacheTotal case_algorithm_route_argument_count_permits_binding_reuse == some 1
-- algorithm-route-value-use-reuses-the-binding [access-boundaries]: Cap(meta r) = r \n Hold(v) = { \n   G(x) = if(x == 0, [v], v + 0) \n   Cap(G(0)) \n } \n F(y) = { \n   Box = { public Algorithm(k) = if(true, k + 1, y + 0) } \n   P = A(0) \n   Q = P[0] \n   Sel(k) = if(k == 0, Hold((Box.Algorithm)(5)), if(k == 1, P, if(k == 2, Q, 7))) \n   Cap(Sel(0)) \n } \n B = F(1).Algorithm \n A = B(0).Algorithm \n B(7), A(0), A(1), B(1)
def case_algorithm_route_value_use_reuses_the_binding : Expr :=
  .algorithmExpr (alg [] [] [privateProp "B" (.alias none [] [] ((.dotCall (.call (.resolve "F") [.num 1]) "Algorithm" none))), privateProp "A" (.alias none [] [] ((.dotCall (.call (.resolve "B") [.num 0]) "Algorithm" none))), privateProp "Cap" (algWithParameters [{ name := "r", kind := .metaRef }] [] [] [.param "r"]), privateProp "Hold" (alg ["v"] [] [{ (privateLocalProp "G" (.localCapturedAncestorParams ["v"]) (alg ["x"] [] [] [(.call (.resolve "if") [(.comparison (.param "x") [{ op := .eq, operand := (.num 0) }]), (.listLiteral [.param "v"]), (.binary .add (.param "v") (.num 0))])])) with requiredOwnerDepths := some [("v", some 0)] }] [(.call (.resolve "Cap") [(.call (.resolve "G") [.num 0])])]), privateProp "F" (alg ["y"] [] [privateProp "Box" (alg [] [] [{ (publicLocalProp "Algorithm" (.localCapturedAncestorParams ["y"]) (alg ["k"] [] [] [(.call (.resolve "if") [.boolLiteral true, (.binary .add (.param "k") (.num 1)), (.binary .add (.param "y") (.num 0))])])) with requiredOwnerDepths := some [("y", some 1)] }] []), privateProp "P" (alg [] [] [] [(.call (.resolve "A") [.num 0])]), privateProp "Q" (alg [] [] [] [(.index (.resolve "P") [.num 0])]), { (privateLocalProp "Sel" (.localCapturedAncestorParams ["y"]) (alg ["k"] [] [] [(.call (.resolve "if") [(.comparison (.param "k") [{ op := .eq, operand := (.num 0) }]), (.call (.resolve "Hold") [(.call (.dotCall (.resolve "Box") "Algorithm" none) [.num 5])]), (.call (.resolve "if") [(.comparison (.param "k") [{ op := .eq, operand := (.num 1) }]), .resolve "P", (.call (.resolve "if") [(.comparison (.param "k") [{ op := .eq, operand := (.num 2) }]), .resolve "Q", .num 7])])])])) with requiredOwnerDepths := some [("y", some 0)] }] [(.call (.resolve "Cap") [(.call (.resolve "Sel") [.num 0])])])] [(.call (.resolve "B") [.num 7]), (.call (.resolve "A") [.num 0]), (.call (.resolve "A") [.num 1]), (.call (.resolve "B") [.num 1])])
#guard obs case_algorithm_route_value_use_reuses_the_binding == "ok raw=S[7, L[6], 6, L[6]] n=4"

#guard cacheEntries case_algorithm_route_value_use_reuses_the_binding "P" == some 1
#guard cacheEntries case_algorithm_route_value_use_reuses_the_binding "Q" == some 0
#guard cacheTotal case_algorithm_route_value_use_reuses_the_binding == some 1
-- algorithm-route-dot-form-reuses-the-binding [access-boundaries]: Cap(meta r) = r \n Hold(v) = { \n   G(x) = if(x == 0, [v], Cap(v).Arguments.count) \n   Cap(G(0)) \n } \n F(y) = { \n   Box = { public Algorithm(k) = if(true, k + 1, y + 0) } \n   P = A(0) \n   Q = P[0] \n   Sel(k) = if(k == 0, Hold(Box.Algorithm(5)), if(k == 1, P, if(k == 2, Q, 7))) \n   Cap(Sel(0)) \n } \n B = F(1).Algorithm \n A = B(0).Algorithm \n B(7), A(0), A(1), B(1)
def case_algorithm_route_dot_form_reuses_the_binding : Expr :=
  .algorithmExpr (alg [] [] [privateProp "B" (.alias none [] [] ((.dotCall (.call (.resolve "F") [.num 1]) "Algorithm" none))), privateProp "A" (.alias none [] [] ((.dotCall (.call (.resolve "B") [.num 0]) "Algorithm" none))), privateProp "Cap" (algWithParameters [{ name := "r", kind := .metaRef }] [] [] [.param "r"]), privateProp "Hold" (alg ["v"] [] [{ (privateLocalProp "G" (.localCapturedAncestorParams ["v"]) (alg ["x"] [] [] [(.call (.resolve "if") [(.comparison (.param "x") [{ op := .eq, operand := (.num 0) }]), (.listLiteral [.param "v"]), (.dotCall (.dotCall (.call (.resolve "Cap") [.param "v"]) "Arguments" none) "count" none)])])) with requiredOwnerDepths := some [("v", some 0)] }] [(.call (.resolve "Cap") [(.call (.resolve "G") [.num 0])])]), privateProp "F" (alg ["y"] [] [privateProp "Box" (alg [] [] [{ (publicLocalProp "Algorithm" (.localCapturedAncestorParams ["y"]) (alg ["k"] [] [] [(.call (.resolve "if") [.boolLiteral true, (.binary .add (.param "k") (.num 1)), (.binary .add (.param "y") (.num 0))])])) with requiredOwnerDepths := some [("y", some 1)] }] []), privateProp "P" (alg [] [] [] [(.call (.resolve "A") [.num 0])]), privateProp "Q" (alg [] [] [] [(.index (.resolve "P") [.num 0])]), { (privateLocalProp "Sel" (.localCapturedAncestorParams ["y"]) (alg ["k"] [] [] [(.call (.resolve "if") [(.comparison (.param "k") [{ op := .eq, operand := (.num 0) }]), (.call (.resolve "Hold") [(.dotCall (.resolve "Box") "Algorithm" (some [.num 5]))]), (.call (.resolve "if") [(.comparison (.param "k") [{ op := .eq, operand := (.num 1) }]), .resolve "P", (.call (.resolve "if") [(.comparison (.param "k") [{ op := .eq, operand := (.num 2) }]), .resolve "Q", .num 7])])])])) with requiredOwnerDepths := some [("y", some 0)] }] [(.call (.resolve "Cap") [(.call (.resolve "Sel") [.num 0])])])] [(.call (.resolve "B") [.num 7]), (.call (.resolve "A") [.num 0]), (.call (.resolve "A") [.num 1]), (.call (.resolve "B") [.num 1])])
#guard obs case_algorithm_route_dot_form_reuses_the_binding == "ok raw=S[7, L[6], 1, L[6]] n=4"

#guard cacheEntries case_algorithm_route_dot_form_reuses_the_binding "P" == some 1
#guard cacheEntries case_algorithm_route_dot_form_reuses_the_binding "Q" == some 0
#guard cacheTotal case_algorithm_route_dot_form_reuses_the_binding == some 1
-- exported-property-reads-through-callable-of-its-own-call [access-boundaries]: Cap(meta r) = r \n  \n F(y) = { \n   G(k) = if(k == 0, y, P) \n   P = B(0) + 0 \n   Cap(G(0)) \n } \n  \n B = F(1).Algorithm \n B(1)
def case_exported_property_reads_through_callable_of_its_own_call : Expr :=
  .algorithmExpr (alg [] [] [privateProp "B" (.alias none [] [] ((.dotCall (.call (.resolve "F") [.num 1]) "Algorithm" none))), privateProp "Cap" (algWithParameters [{ name := "r", kind := .metaRef }] [] [] [.param "r"]), privateProp "F" (alg ["y"] [] [privateProp "P" (alg [] [] [] [(.binary .add (.call (.resolve "B") [.num 0]) (.num 0))]), { (privateLocalProp "G" (.localCapturedAncestorParams ["y"]) (alg ["k"] [] [] [(.call (.resolve "if") [(.comparison (.param "k") [{ op := .eq, operand := (.num 0) }]), .param "y", .resolve "P"])])) with requiredOwnerDepths := some [("y", some 0)] }] [(.call (.resolve "Cap") [(.call (.resolve "G") [.num 0])])])] [(.call (.resolve "B") [.num 1])])
#guard obs case_exported_property_reads_through_callable_of_its_own_call == "ok raw=1 n=1"

#guard cacheEntries case_exported_property_reads_through_callable_of_its_own_call "P" == some 1
#guard cacheTotal case_exported_property_reads_through_callable_of_its_own_call == some 1
-- argument-view-interleaves-selector-and-cell [variadic-calls]: Capture(meta op) = op \n Add(a, b) = a + b \n R = Capture(Add(tick(), tick())) \n R.Arguments[tick(), tick() - 2]
def case_argument_view_interleaves_selector_and_cell : Expr :=
  .algorithmExpr (alg [] [] [privateProp "R" (alg [] [] [] [(.call (.resolve "Capture") [(.call (.resolve "Add") [(.call (.resolve "tick") []), (.call (.resolve "tick") [])])])]), privateProp "Capture" (algWithParameters [{ name := "op", kind := .metaRef }] [] [] [.param "op"]), privateProp "Add" (alg ["a", "b"] [] [] [(.binary .add (.param "a") (.param "b"))])] [(.index (.dotCall (.resolve "R") "Arguments" none) [(.call (.resolve "tick") []), (.binary .sub (.call (.resolve "tick") []) (.num 2))])])
#guard obs case_argument_view_interleaves_selector_and_cell == "ok raw=S[2, 2] n=1"

-- hunt-lifting-cycle-settles-as-one-signature [name-resolution]: C = B + z \n A = { \n   H = B + 0 \n   x + 1 \n } \n B = y + A \n C(1, 2, 3)
def case_hunt_lifting_cycle_settles_as_one_signature : Expr :=
  .algorithmExpr (alg [] [] [privateProp "C" (alg ["z", "y", "x"] [] [] [(.binary .add (.call (.resolve "B") [.param "y", .param "x"]) (.param "z"))]), privateProp "A" (alg ["x"] [] [{ (privateLocalProp "H" (.localCapturedAncestorParams ["x"]) (alg ["y"] [] [] [(.binary .add (.call (.resolve "B") [.param "y", .param "x"]) (.num 0))])) with requiredOwnerDepths := some [("x", some 0)] }] [(.binary .add (.param "x") (.num 1))]), privateProp "B" (alg ["y", "x"] [] [] [(.binary .add (.param "y") (.call (.resolve "A") [.param "x"]))])] [(.call (.resolve "C") [.num 1, .num 2, .num 3])])
#guard obs case_hunt_lifting_cycle_settles_as_one_signature == "ok raw=7 n=1"

-- hunt-lifting-cycle-declaration-order-unobservable [name-resolution]: B = y + A \n A = { \n   H = B + 0 \n   x + 1 \n } \n C = B + z \n C(1, 2, 3)
def case_hunt_lifting_cycle_declaration_order_unobservable : Expr :=
  .algorithmExpr (alg [] [] [privateProp "B" (alg ["y", "x"] [] [] [(.binary .add (.param "y") (.call (.resolve "A") [.param "x"]))]), privateProp "A" (alg ["x"] [] [{ (privateLocalProp "H" (.localCapturedAncestorParams ["x"]) (alg ["y"] [] [] [(.binary .add (.call (.resolve "B") [.param "y", .param "x"]) (.num 0))])) with requiredOwnerDepths := some [("x", some 0)] }] [(.binary .add (.param "x") (.num 1))]), privateProp "C" (alg ["z", "y", "x"] [] [] [(.binary .add (.call (.resolve "B") [.param "y", .param "x"]) (.param "z"))])] [(.call (.resolve "C") [.num 1, .num 2, .num 3])])
#guard obs case_hunt_lifting_cycle_declaration_order_unobservable == "ok raw=7 n=1"

-- hunt-lifting-mutual-recursion-settles [name-resolution]: A = if(tick() > 3, x + y, B + 1) \n B = A + z \n A(1, 2, 3)
def case_hunt_lifting_mutual_recursion_settles : Expr :=
  .algorithmExpr (alg [] [] [privateProp "A" (alg ["x", "y", "z"] [] [] [(.call (.resolve "if") [(.comparison (.call (.resolve "tick") []) [{ op := .gt, operand := (.num 3) }]), (.binary .add (.param "x") (.param "y")), (.binary .add (.call (.resolve "B") [.param "z", .param "x", .param "y"]) (.num 1))])]), privateProp "B" (alg ["z", "x", "y"] [] [] [(.binary .add (.call (.resolve "A") [.param "x", .param "y", .param "z"]) (.param "z"))])] [(.call (.resolve "A") [.num 1, .num 2, .num 3])])
#guard obs case_hunt_lifting_mutual_recursion_settles == "ok raw=15 n=1"

-- hunt-lifting-recursive-formula-settles [name-resolution]: F = if(tick() > 3, x, F + 1) \n F(10)
def case_hunt_lifting_recursive_formula_settles : Expr :=
  .algorithmExpr (alg [] [] [privateProp "F" (alg ["x"] [] [] [(.call (.resolve "if") [(.comparison (.call (.resolve "tick") []) [{ op := .gt, operand := (.num 3) }]), .param "x", (.binary .add (.call (.resolve "F") [.param "x"]) (.num 1))])])] [(.call (.resolve "F") [.num 10])])
#guard obs case_hunt_lifting_recursive_formula_settles == "ok raw=13 n=1"

-- hunt-grace-postfix-moves-ysx [name-resolution]: Z = s~ * 100 + x~ * 10 + y \n Z(1, 2, 3)
def case_hunt_grace_postfix_moves_ysx : Expr :=
  .algorithmExpr (alg [] [] [privateProp "Z" (alg ["y", "s", "x"] [] [] [(.binary .add (.binary .add (.binary .mul (.param "s") (.num 100)) (.binary .mul (.param "x") (.num 10))) (.param "y"))])] [(.call (.resolve "Z") [.num 1, .num 2, .num 3])])
#guard obs case_hunt_grace_postfix_moves_ysx == "ok raw=231 n=1"

-- hunt-grace-three-postfix-markers [name-resolution]: K = a~ * 1000 + b~ * 100 + c~ * 10 + d \n K(1, 2, 3, 4)
def case_hunt_grace_three_postfix_markers : Expr :=
  .algorithmExpr (alg [] [] [privateProp "K" (alg ["d", "a", "b", "c"] [] [] [(.binary .add (.binary .add (.binary .add (.binary .mul (.param "a") (.num 1000)) (.binary .mul (.param "b") (.num 100))) (.binary .mul (.param "c") (.num 10))) (.param "d"))])] [(.call (.resolve "K") [.num 1, .num 2, .num 3, .num 4])])
#guard obs case_hunt_grace_three_postfix_markers == "ok raw=2341 n=1"

-- hunt-grace-three-prefix-markers [name-resolution]: K = a * 1000 + ~b * 100 + ~c * 10 + ~d \n K(1, 2, 3, 4)
def case_hunt_grace_three_prefix_markers : Expr :=
  .algorithmExpr (alg [] [] [privateProp "K" (alg ["b", "c", "d", "a"] [] [] [(.binary .add (.binary .add (.binary .add (.binary .mul (.param "a") (.num 1000)) (.binary .mul (.param "b") (.num 100))) (.binary .mul (.param "c") (.num 10))) (.param "d"))])] [(.call (.resolve "K") [.num 1, .num 2, .num 3, .num 4])])
#guard obs case_hunt_grace_three_prefix_markers == "ok raw=4123 n=1"

-- hunt-grace-mixed-markers [name-resolution]: K = a * 10000 + b~ * 1000 + c~ * 100 + d~ * 10 + ~e \n K(1, 2, 3, 4, 5)
def case_hunt_grace_mixed_markers : Expr :=
  .algorithmExpr (alg [] [] [privateProp "K" (alg ["e", "a", "b", "c", "d"] [] [] [(.binary .add (.binary .add (.binary .add (.binary .add (.binary .mul (.param "a") (.num 10000)) (.binary .mul (.param "b") (.num 1000))) (.binary .mul (.param "c") (.num 100))) (.binary .mul (.param "d") (.num 10))) (.param "e"))])] [(.call (.resolve "K") [.num 1, .num 2, .num 3, .num 4, .num 5])])
#guard obs case_hunt_grace_mixed_markers == "ok raw=23451 n=1"

-- hunt-lifting-group-pattern-first-occurrence [name-resolution]: P((x, a), x) = x * 10 + a \n D = P + 0 \n D((1, 2))
def case_hunt_lifting_group_pattern_first_occurrence : Expr :=
  .algorithmExpr (alg [] [] [privateProp "D" (algWithParameterPatterns [.sequenceValue [.capture { name := "x" }, .capture { name := "a" }]] [] [] [(.binary .add (.call (.resolve "P") [(.capture [.param "x", .param "a"]), .param "x"]) (.num 0))]), privateProp "P" (algWithParameterPatterns [.sequenceValue [.capture { name := "x" }, .capture { name := "a" }], .capture { name := "x" }] [] [] [(.binary .add (.binary .mul (.param "x") (.num 10)) (.param "a"))])] [(.call (.resolve "D") [(.capture [.num 1, .num 2])])])
#guard obs case_hunt_lifting_group_pattern_first_occurrence == "ok raw=12 n=1"

-- hunt-lifting-group-pattern-second-occurrence [name-resolution]: P(x, (x, a)) = x * 10 + a \n D = P + 0 \n D(1, 2)
def case_hunt_lifting_group_pattern_second_occurrence : Expr :=
  .algorithmExpr (alg [] [] [privateProp "D" (alg ["x", "a"] [] [] [(.binary .add (.call (.resolve "P") [.param "x", (.capture [.param "x", .param "a"])]) (.num 0))]), privateProp "P" (algWithParameterPatterns [.capture { name := "x" }, .sequenceValue [.capture { name := "x" }, .capture { name := "a" }]] [] [] [(.binary .add (.binary .mul (.param "x") (.num 10)) (.param "a"))])] [(.call (.resolve "D") [.num 1, .num 2])])
#guard obs case_hunt_lifting_group_pattern_second_occurrence == "ok raw=12 n=1"

-- hunt-lifting-group-of-one-binder-is-the-binder [name-resolution]: P((x, x)) = x \n D = P + 0 \n D(5)
def case_hunt_lifting_group_of_one_binder_is_the_binder : Expr :=
  .algorithmExpr (alg [] [] [privateProp "D" (alg ["x"] [] [] [(.binary .add (.call (.resolve "P") [(.capture [.param "x", .param "x"])]) (.num 0))]), privateProp "P" (algWithParameterPatterns [.sequenceValue [.capture { name := "x" }, .capture { name := "x" }]] [] [] [.param "x"])] [(.call (.resolve "D") [.num 5])])
#guard obs case_hunt_lifting_group_of_one_binder_is_the_binder == "ok raw=5 n=1"

-- hunt-lifting-list-group-keeps-kind [name-resolution]: P(x, [x, a]) = x * 10 + a \n D = P + 0 \n D(1, [2])
def case_hunt_lifting_list_group_keeps_kind : Expr :=
  .algorithmExpr (alg [] [] [privateProp "D" (algWithParameterPatterns [.capture { name := "x" }, .listValue [.capture { name := "a" }]] [] [] [(.binary .add (.call (.resolve "P") [.param "x", (.listLiteral [.param "x", .param "a"])]) (.num 0))]), privateProp "P" (algWithParameterPatterns [.capture { name := "x" }, .listValue [.capture { name := "x" }, .capture { name := "a" }]] [] [] [(.binary .add (.binary .mul (.param "x") (.num 10)) (.param "a"))])] [(.call (.resolve "D") [.num 1, (.listLiteral [.num 2])])])
#guard obs case_hunt_lifting_list_group_keeps_kind == "ok raw=12 n=1"

-- hunt-lifting-shared-collector-name-is-one-binding [name-resolution]: C(n, *xs) = n + xs.count \n K = C + C \n K(1, 2, 3)
def case_hunt_lifting_shared_collector_name_is_one_binding : Expr :=
  .algorithmExpr (alg [] [] [privateProp "K" (algWithParameters [{ name := "n" }, { name := "xs", kind := .collecting }] [] [] [(.binary .add (.call (.resolve "C") [.param "n", (.sequenceSpread (.param "xs"))]) (.call (.resolve "C") [.param "n", (.sequenceSpread (.param "xs"))]))]), privateProp "C" (algWithParameters [{ name := "n" }, { name := "xs", kind := .collecting }] [] [] [(.binary .add (.param "n") (.dotCall (.param "xs") "count" none))])] [(.call (.resolve "K") [.num 1, .num 2, .num 3])])
#guard obs case_hunt_lifting_shared_collector_name_is_one_binding == "ok raw=6 n=1"

-- hunt-forwarding-new-parameter-beside-property-read [name-resolution]: v = 99 \n Need(v) = v \n Outer = { \n   Inner = v \n   Inner + Need \n } \n Outer(7)
def case_hunt_forwarding_new_parameter_beside_property_read : Expr :=
  .algorithmExpr (alg [] [] [privateProp "v" (alg [] [] [] [.num 99]), privateProp "Outer" (alg ["v"] [] [privateProp "Inner" (.alias none [] [] (.resolve "v"))] [(.binary .add (.resolve "Inner") (.call (.resolve "Need") [.param "v"]))]), privateProp "Need" (alg ["v"] [] [] [.param "v"])] [(.call (.resolve "Outer") [.num 7])])
#guard obs case_hunt_forwarding_new_parameter_beside_property_read == "ok raw=106 n=1"

-- hunt-lifting-dot-call-order-receiver-member-arguments [name-resolution]: K = a.t(b) \n T(p, q) = p * 10 + q \n K(5, T, 3)
def case_hunt_lifting_dot_call_order_receiver_member_arguments : Expr :=
  .algorithmExpr (alg [] [] [privateProp "K" (alg ["a", "t", "b"] [] [] [(.dotMember (.param "a") "t" (.param "t") (some [.param "b"]))]), privateProp "T" (alg ["p", "q"] [] [] [(.binary .add (.binary .mul (.param "p") (.num 10)) (.param "q"))])] [(.call (.resolve "K") [.num 5, .resolve "T", .num 3])])
#guard obs case_hunt_lifting_dot_call_order_receiver_member_arguments == "ok raw=53 n=1"

-- hunt-grace-on-dot-receiver [name-resolution]: K = a~.t(b) \n T(p, q) = p * 10 + q \n K(T, 5, 3)
def case_hunt_grace_on_dot_receiver : Expr :=
  .algorithmExpr (alg [] [] [privateProp "K" (alg ["t", "a", "b"] [] [] [(.dotMember (.param "a") "t" (.param "t") (some [.param "b"]))]), privateProp "T" (alg ["p", "q"] [] [] [(.binary .add (.binary .mul (.param "p") (.num 10)) (.param "q"))])] [(.call (.resolve "K") [.resolve "T", .num 5, .num 3])])
#guard obs case_hunt_grace_on_dot_receiver == "ok raw=53 n=1"

-- hunt-lifting-clause-family-plain-binder-slot [name-resolution]: Fam(0) = 100 \n Fam(n) = n * 2 \n D = Fam + 1 \n D(0), D(5)
def case_hunt_lifting_clause_family_plain_binder_slot : Expr :=
  .algorithmExpr (alg [] [] [privateProp "D" (alg ["n"] [] [] [(.binary .add (.call (.resolve "Fam") [.param "n"]) (.num 1))]), privateProp "Fam" (.conditional none [] [⟨.litInt 0, (alg [] [] [] [.num 100])⟩, ⟨.bind "n", (alg [] [] [] [(.binary .mul (.param "n") (.num 2))])⟩])] [(.call (.resolve "D") [.num 0]), (.call (.resolve "D") [.num 5])])
#guard obs case_hunt_lifting_clause_family_plain_binder_slot == "ok raw=S[101, 11] n=2"

-- hunt-lifting-through-alias-chain [name-resolution]: Mul(p, q) = p * q \n A = Mul \n B = A \n D = B + 1 \n D(3, 4)
def case_hunt_lifting_through_alias_chain : Expr :=
  .algorithmExpr (alg [] [] [privateProp "A" (.alias none [] [] (.resolve "Mul")), privateProp "B" (.alias none [] [] (.resolve "A")), privateProp "D" (alg ["p", "q"] [] [] [(.binary .add (.call (.resolve "B") [.param "p", .param "q"]) (.num 1))]), privateProp "Mul" (alg ["p", "q"] [] [] [(.binary .mul (.param "p") (.param "q"))])] [(.call (.resolve "D") [.num 3, .num 4])])
#guard obs case_hunt_lifting_through_alias_chain == "ok raw=13 n=1"

-- hunt-lifting-if-branch-lifts-whether-selected [name-resolution]: Need(v) = v * 10 \n F = if(c, 1, Need) \n F(true, 5), F(false, 5)
def case_hunt_lifting_if_branch_lifts_whether_selected : Expr :=
  .algorithmExpr (alg [] [] [privateProp "F" (alg ["c", "v"] [] [] [(.call (.resolve "if") [.param "c", .num 1, (.call (.resolve "Need") [.param "v"])])]), privateProp "Need" (alg ["v"] [] [] [(.binary .mul (.param "v") (.num 10))])] [(.call (.resolve "F") [.boolLiteral true, .num 5]), (.call (.resolve "F") [.boolLiteral false, .num 5])])
#guard obs case_hunt_lifting_if_branch_lifts_whether_selected == "ok raw=S[1, 50] n=2"

-- hunt-lifting-list-element-value-role [name-resolution]: Sq(v) = v * v \n L = [Sq, 1] \n L(3)
def case_hunt_lifting_list_element_value_role : Expr :=
  .algorithmExpr (alg [] [] [privateProp "L" (alg ["v"] [] [] [(.listLiteral [(.call (.resolve "Sq") [.param "v"]), .num 1])]), privateProp "Sq" (alg ["v"] [] [] [(.binary .mul (.param "v") (.param "v"))])] [(.call (.resolve "L") [.num 3])])
#guard obs case_hunt_lifting_list_element_value_role == "ok raw=L[9, 1] n=1"

-- hunt-output-spread-marked-family [item-supply-vs-value]: M(0)* = 1, 2 \n M(n)* = n, n \n G(a, b) = a * 10 + b \n G(M(0)), G(M(5))
def case_hunt_output_spread_marked_family : Expr :=
  .algorithmExpr (alg [] [] [privateProp "M" (.conditional none [] [⟨.litInt 0, (alg [] [] [] [.num 1, .num 2])⟩, ⟨.bind "n", (alg [] [] [] [.param "n", .param "n"])⟩]), privateProp "G" (alg ["a", "b"] [] [] [(.binary .add (.binary .mul (.param "a") (.num 10)) (.param "b"))])] [(.call (.resolve "G") [(.sequenceSpread (.call (.resolve "M") [.num 0]))]), (.call (.resolve "G") [(.sequenceSpread (.call (.resolve "M") [.num 5]))])])
#guard obs case_hunt_output_spread_marked_family == "ok raw=S[12, 55] n=2"

-- hunt-output-spread-bare-read-is-one-value [item-supply-vs-value]: P* = 1, 2 \n G(a, b) = a * 10 + b \n G(P)
def case_hunt_output_spread_bare_read_is_one_value : Expr :=
  .algorithmExpr (alg [] [] [privateProp "P" (alg [] [] [] [.num 1, .num 2]), privateProp "G" (alg ["a", "b"] [] [] [(.binary .add (.binary .mul (.param "a") (.num 10)) (.param "b"))])] [(.call (.resolve "G") [.resolve "P"])])
#guard obs case_hunt_output_spread_bare_read_is_one_value == "err arity"

-- hunt-output-spread-zero-supply-call-spreads [item-supply-vs-value]: P* = 1, 2 \n G(a, b) = a * 10 + b \n G(P())
def case_hunt_output_spread_zero_supply_call_spreads : Expr :=
  .algorithmExpr (alg [] [] [privateProp "P" (alg [] [] [] [.num 1, .num 2]), privateProp "G" (alg ["a", "b"] [] [] [(.binary .add (.binary .mul (.param "a") (.num 10)) (.param "b"))])] [(.call (.resolve "G") [(.sequenceSpread (.call (.resolve "P") []))])])
#guard obs case_hunt_output_spread_zero_supply_call_spreads == "ok raw=12 n=1"

-- hunt-output-spread-if-slot-no-exemption [item-supply-vs-value]: A(x, y)* = x, y \n if(true, A(1, 2), 0)
def case_hunt_output_spread_if_slot_no_exemption : Expr :=
  .algorithmExpr (alg [] [] [privateProp "A" (alg ["x", "y"] [] [] [.param "x", .param "y"])] [(.call (.resolve "if") [.boolLiteral true, (.sequenceSpread (.call (.resolve "A") [.num 1, .num 2])), .num 0])])
#guard obs case_hunt_output_spread_if_slot_no_exemption == "err arity"

-- hunt-output-spread-selector-slot [item-supply-vs-value]: A(x, y)* = x, y \n [10, 20, 30][A(0, 2)]
def case_hunt_output_spread_selector_slot : Expr :=
  .algorithmExpr (alg [] [] [privateProp "A" (alg ["x", "y"] [] [] [.param "x", .param "y"])] [(.index (.listLiteral [.num 10, .num 20, .num 30]) [(.sequenceSpread (.call (.resolve "A") [.num 0, .num 2]))])])
#guard obs case_hunt_output_spread_selector_slot == "ok raw=S[10, 30] n=1"

-- hunt-output-spread-step-row-spreads [item-supply-vs-value]: A(x, y)* = x, y \n S(n) = A(n + 1, n < 2) \n S(0).while
def case_hunt_output_spread_step_row_spreads : Expr :=
  .algorithmExpr (alg [] [] [privateProp "A" (alg ["x", "y"] [] [] [.param "x", .param "y"]), privateProp "S" (alg ["n"] [] [] [(.sequenceSpread (.call (.resolve "A") [(.binary .add (.param "n") (.num 1)), (.comparison (.param "n") [{ op := .lt, operand := (.num 2) }])]))])] [(.dotCall (.call (.resolve "S") [.num 0]) "while" none)])
#guard obs case_hunt_output_spread_step_row_spreads == "ok raw=2 n=1"

-- hunt-output-spread-unmarked-step-row-is-one-slot [errors]: A(x, y) = x, y \n S(n) = A(n + 1, n < 2) \n S(0).while
def case_hunt_output_spread_unmarked_step_row_is_one_slot : Expr :=
  .algorithmExpr (alg [] [] [privateProp "A" (alg ["x", "y"] [] [] [.param "x", .param "y"]), privateProp "S" (alg ["n"] [] [] [(.call (.resolve "A") [(.binary .add (.param "n") (.num 1)), (.comparison (.param "n") [{ op := .lt, operand := (.num 2) }])])])] [(.dotCall (.call (.resolve "S") [.num 0]) "while" none)])
#guard obs case_hunt_output_spread_unmarked_step_row_is_one_slot == "err type"

-- hunt-output-spread-marked-step-call-is-two-arguments [errors]: M(n)* = n + 1, n < 2 \n M(0).while
def case_hunt_output_spread_marked_step_call_is_two_arguments : Expr :=
  .algorithmExpr (alg [] [] [privateProp "M" (alg ["n"] [] [] [(.binary .add (.param "n") (.num 1)), (.comparison (.param "n") [{ op := .lt, operand := (.num 2) }])])] [(.call (.resolve "while") [(.sequenceSpread (.call (.resolve "M") [.num 0]))])])
#guard obs case_hunt_output_spread_marked_step_call_is_two_arguments == "err arity"

-- hunt-output-spread-through-transparent-alias [item-supply-vs-value]: A(x, y)* = x, y \n B = A \n G(a, b, c) = a * 100 + b * 10 + c \n G(B(1, 2), 3)
def case_hunt_output_spread_through_transparent_alias : Expr :=
  .algorithmExpr (alg [] [] [privateProp "B" (.alias none [] [] (.resolve "A")), privateProp "A" (alg ["x", "y"] [] [] [.param "x", .param "y"]), privateProp "G" (alg ["a", "b", "c"] [] [] [(.binary .add (.binary .add (.binary .mul (.param "a") (.num 100)) (.binary .mul (.param "b") (.num 10))) (.param "c"))])] [(.call (.resolve "G") [(.sequenceSpread (.call (.resolve "B") [.num 1, .num 2])), .num 3])])
#guard obs case_hunt_output_spread_through_transparent_alias == "ok raw=123 n=1"

-- hunt-output-spread-not-through-carrier [errors]: A(x, y)* = x, y \n B = { A } \n G(a, b, c) = a * 100 + b * 10 + c \n G(B(1, 2), 3)
def case_hunt_output_spread_not_through_carrier : Expr :=
  .algorithmExpr (alg [] [] [privateProp "B" (.alias none [] [] (.resolve "A") none false), privateProp "A" (alg ["x", "y"] [] [] [.param "x", .param "y"]), privateProp "G" (alg ["a", "b", "c"] [] [] [(.binary .add (.binary .add (.binary .mul (.param "a") (.num 100)) (.binary .mul (.param "b") (.num 10))) (.param "c"))])] [(.call (.resolve "G") [(.call (.resolve "B") [.num 1, .num 2]), .num 3])])
#guard obs case_hunt_output_spread_not_through_carrier == "err arity"

-- hunt-output-spread-member-path-call [item-supply-vs-value]: Lib = { public A(x, y)* = x, y } \n G(a, b, c) = a * 100 + b * 10 + c \n G(Lib.A(1, 2), 3)
def case_hunt_output_spread_member_path_call : Expr :=
  .algorithmExpr (alg [] [] [privateProp "Lib" (alg [] [] [publicProp "A" (alg ["x", "y"] [] [] [.param "x", .param "y"])] []), privateProp "G" (alg ["a", "b", "c"] [] [] [(.binary .add (.binary .add (.binary .mul (.param "a") (.num 100)) (.binary .mul (.param "b") (.num 10))) (.param "c"))])] [(.call (.resolve "G") [(.sequenceSpread (.dotCall (.resolve "Lib") "A" (some [.num 1, .num 2]))), .num 3])])
#guard obs case_hunt_output_spread_member_path_call == "ok raw=123 n=1"

-- hunt-output-spread-empty-rows-supply-nothing [item-supply-vs-value]: E* = () \n G(*xs) = xs.count \n G(E(), 5), G(E, 5)
def case_hunt_output_spread_empty_rows_supply_nothing : Expr :=
  .algorithmExpr (alg [] [] [privateProp "E" (alg [] [] [] [.emptySequence]), privateProp "G" (algWithParameters [{ name := "xs", kind := .collecting }] [] [] [(.dotCall (.param "xs") "count" none)])] [(.call (.resolve "G") [(.sequenceSpread (.call (.resolve "E") [])), .num 5]), (.call (.resolve "G") [.resolve "E", .num 5])])
#guard obs case_hunt_output_spread_empty_rows_supply_nothing == "ok raw=S[1, 2] n=2"

-- hunt-output-spread-nested-marked-calls [item-supply-vs-value]: A(x, y)* = x, y \n B(p, q, r)* = p, q + r \n G(a, b) = a * 10 + b \n G(B(A(1, 2), 3))
def case_hunt_output_spread_nested_marked_calls : Expr :=
  .algorithmExpr (alg [] [] [privateProp "A" (alg ["x", "y"] [] [] [.param "x", .param "y"]), privateProp "B" (alg ["p", "q", "r"] [] [] [.param "p", (.binary .add (.param "q") (.param "r"))]), privateProp "G" (alg ["a", "b"] [] [] [(.binary .add (.binary .mul (.param "a") (.num 10)) (.param "b"))])] [(.call (.resolve "G") [(.sequenceSpread (.call (.resolve "B") [(.sequenceSpread (.call (.resolve "A") [.num 1, .num 2])), .num 3]))])])
#guard obs case_hunt_output_spread_nested_marked_calls == "ok raw=15 n=1"

-- hunt-output-spread-repeat-count-slot [errors]: A(x, y)* = x, y \n Inc(v) = v + 1 \n repeat(Inc(0), A(2, 3))
def case_hunt_output_spread_repeat_count_slot : Expr :=
  .algorithmExpr (alg [] [] [privateProp "A" (alg ["x", "y"] [] [] [.param "x", .param "y"]), privateProp "Inc" (alg ["v"] [] [] [(.binary .add (.param "v") (.num 1))])] [(.call (.resolve "repeat") [(.call (.resolve "Inc") [.num 0]), (.sequenceSpread (.call (.resolve "A") [.num 2, .num 3]))])])
#guard obs case_hunt_output_spread_repeat_count_slot == "err arity"

-- hunt-output-spread-extension-receiver [item-supply-vs-value]: A(x, y)* = x, y \n Add(a, b) = a + b \n A(3, 4).Add
def case_hunt_output_spread_extension_receiver : Expr :=
  .algorithmExpr (alg [] [] [privateProp "A" (alg ["x", "y"] [] [] [.param "x", .param "y"]), privateProp "Add" (alg ["a", "b"] [] [] [(.binary .add (.param "a") (.param "b"))])] [(.call (.resolve "Add") [(.sequenceSpread (.call (.resolve "A") [.num 3, .num 4]))])])
#guard obs case_hunt_output_spread_extension_receiver == "ok raw=7 n=1"

-- hunt-anchoring-carried-container-reads-the-current-call [access-boundaries]: F(b, y) = { \n   p = { \n     Q = y \n     1 \n   } \n   b.Q \n } \n F(F.p, 5), F(F.p, 9)
def case_hunt_anchoring_carried_container_reads_the_current_call : Expr :=
  .algorithmExpr (alg [] [] [privateProp "F" (alg ["b", "y"] [] [privateProp "p" (alg [] [] [{ (privateLocalProp "Q" (.localCapturedAncestorParams ["y"]) (.alias none [] [] (.param "y"))) with requiredOwnerDepths := some [("y", some 1)] }] [.num 1])] [(.dotCall (.param "b") "Q" none)])] [(.call (.resolve "F") [(.dotCall (.resolve "F") "p" none), .num 5]), (.call (.resolve "F") [(.dotCall (.resolve "F") "p" none), .num 9])])
#guard obs case_hunt_anchoring_carried_container_reads_the_current_call == "ok raw=S[5, 9] n=2"

-- hunt-anchoring-static-owner-above-activation-refused [access-boundaries]: F(b, y) = { \n   p(k) = { \n     c = { \n       Q = y \n       1 \n     } \n     F(c, 5) \n   } \n   b.Q \n } \n F.p(0)
def case_hunt_anchoring_static_owner_above_activation_refused : Expr :=
  .algorithmExpr (alg [] [] [privateProp "F" (alg ["b", "y"] [] [privateProp "p" (alg ["k"] [] [privateProp "c" (alg [] [] [{ (privateLocalProp "Q" (.localCapturedAncestorParams ["y"]) (.alias none [] [] (.param "y"))) with requiredOwnerDepths := some [("y", some 2)] }] [.num 1])] [(.call (.resolve "F") [.resolve "c", .num 5])])] [(.dotCall (.param "b") "Q" none)])] [(.dotCall (.resolve "F") "p" (some [.num 0]))])
#guard obs case_hunt_anchoring_static_owner_above_activation_refused == "err localOnlyProperty"

-- hunt-anchoring-container-written-in-other-call-refused [access-boundaries]: H(f, n) = if(n != 0, H({ X = n }, 0), f.X) \n H(0, 5)
def case_hunt_anchoring_container_written_in_other_call_refused : Expr :=
  .algorithmExpr (alg [] [] [privateProp "H" (alg ["f", "n"] [] [] [(.call (.resolve "if") [(.comparison (.param "n") [{ op := .ne, operand := (.num 0) }]), (.call (.resolve "H") [(.algorithmExpr (alg [] [] [{ (privateLocalProp "X" (.localCapturedAncestorParams ["n"]) (.alias none [] [] (.param "n"))) with requiredOwnerDepths := some [("n", some 1)] }] [])), .num 0]), (.dotCall (.param "f") "X" none)])])] [(.call (.resolve "H") [.num 0, .num 5])])
#guard obs case_hunt_anchoring_container_written_in_other_call_refused == "err localOnlyProperty"

-- hunt-anchoring-root-alias-of-container [access-boundaries]: F(b, y) = { \n   p = { \n     Q = y * 10 \n     1 \n   } \n   b.Q \n } \n C = F.p \n F(C, 4), F(C, 6)
def case_hunt_anchoring_root_alias_of_container : Expr :=
  .algorithmExpr (alg [] [] [privateProp "C" (.alias none [] [] ((.dotCall (.resolve "F") "p" none))), privateProp "F" (alg ["b", "y"] [] [privateProp "p" (alg [] [] [{ (privateLocalProp "Q" (.localCapturedAncestorParams ["y"]) (alg [] [] [] [(.binary .mul (.param "y") (.num 10))])) with requiredOwnerDepths := some [("y", some 1)] }] [.num 1])] [(.dotCall (.param "b") "Q" none)])] [(.call (.resolve "F") [.resolve "C", .num 4]), (.call (.resolve "F") [.resolve "C", .num 6])])
#guard obs case_hunt_anchoring_root_alias_of_container == "ok raw=S[40, 60] n=2"

-- hunt-anchoring-container-through-call-reference [access-boundaries]: Cap(meta r) = r \n F(b, y) = { \n   p = { \n     Q = y * 3 \n     1 \n   } \n   b.Q \n } \n R = Cap(F(F.p, 2)) \n R.Invoke(), R.Algorithm(F.p, 5)
def case_hunt_anchoring_container_through_call_reference : Expr :=
  .algorithmExpr (alg [] [] [privateProp "R" (alg [] [] [] [(.call (.resolve "Cap") [(.call (.resolve "F") [(.dotCall (.resolve "F") "p" none), .num 2])])]), privateProp "Cap" (algWithParameters [{ name := "r", kind := .metaRef }] [] [] [.param "r"]), privateProp "F" (alg ["b", "y"] [] [privateProp "p" (alg [] [] [{ (privateLocalProp "Q" (.localCapturedAncestorParams ["y"]) (alg [] [] [] [(.binary .mul (.param "y") (.num 3))])) with requiredOwnerDepths := some [("y", some 1)] }] [.num 1])] [(.dotCall (.param "b") "Q" none)])] [(.dotCall (.resolve "R") "Invoke" (some [])), (.dotCall (.resolve "R") "Algorithm" (some [(.dotCall (.resolve "F") "p" none), .num 5]))])
#guard obs case_hunt_anchoring_container_through_call_reference == "ok raw=S[6, 15] n=2"

-- hunt-anchoring-open-member-and-carried-container [access-boundaries]: F(b, y) = { \n   p = { \n     public Q = y + 1 \n     1 \n   } \n   G = { \n     open p \n     Q \n   } \n   G + b.Q \n } \n F(F.p, 1)
def case_hunt_anchoring_open_member_and_carried_container : Expr :=
  .algorithmExpr (alg [] [] [privateProp "F" (alg ["b", "y"] [] [privateProp "p" (alg [] [] [{ (publicLocalProp "Q" (.localCapturedAncestorParams ["y"]) (alg [] [] [] [(.binary .add (.param "y") (.num 1))])) with requiredOwnerDepths := some [("y", some 1)] }] [.num 1]), { (privateLocalProp "G" (.localCapturedAncestorParams ["y"]) (.alias none [.resolve "p"] [] (.resolve "Q") none false)) with requiredOwnerDepths := some [("y", some 0)] }] [(.binary .add (.resolve "G") (.dotCall (.param "b") "Q" none))])] [(.call (.resolve "F") [(.dotCall (.resolve "F") "p" none), .num 1])])
#guard obs case_hunt_anchoring_open_member_and_carried_container == "ok raw=4 n=1"

-- hunt-anchoring-recursive-owner-innermost-call [access-boundaries]: F(b, y) = { \n   p = { \n     Q = y \n     1 \n   } \n   if(y > 0, F(b, y - 1) + b.Q, b.Q) \n } \n F(F.p, 3)
def case_hunt_anchoring_recursive_owner_innermost_call : Expr :=
  .algorithmExpr (alg [] [] [privateProp "F" (alg ["b", "y"] [] [privateProp "p" (alg [] [] [{ (privateLocalProp "Q" (.localCapturedAncestorParams ["y"]) (.alias none [] [] (.param "y"))) with requiredOwnerDepths := some [("y", some 1)] }] [.num 1])] [(.call (.resolve "if") [(.comparison (.param "y") [{ op := .gt, operand := (.num 0) }]), (.binary .add (.call (.resolve "F") [.param "b", (.binary .sub (.param "y") (.num 1))]) (.dotCall (.param "b") "Q" none)), (.dotCall (.param "b") "Q" none)])])] [(.call (.resolve "F") [(.dotCall (.resolve "F") "p" none), .num 3])])
#guard obs case_hunt_anchoring_recursive_owner_innermost_call == "ok raw=6 n=1"

-- hunt-open-owner-walk-before-opens [name-resolution]: X = 9 \n F = { \n   open M \n   M = { public X = 1 } \n   X \n } \n F
def case_hunt_open_owner_walk_before_opens : Expr :=
  .algorithmExpr (alg [] [] [privateProp "X" (alg [] [] [] [.num 9]), privateProp "F" (.alias none [.resolve "M"] [privateProp "M" (alg [] [] [publicProp "X" (alg [] [] [] [.num 1])] [])] (.resolve "X") none false)] [.resolve "F"])
#guard obs case_hunt_open_owner_walk_before_opens == "ok raw=9 n=1"

-- hunt-open-prelude-before-opens [errors]: open M \n M = { public count = 7 } \n count
def case_hunt_open_prelude_before_opens : Expr :=
  .algorithmExpr (alg [] [.resolve "M"] [privateProp "M" (alg [] [] [publicProp "count" (alg [] [] [] [.num 7])] [])] [.resolve "count"])
#guard obs case_hunt_open_prelude_before_opens == "err arity"

-- hunt-open-nested-levels-inner-first [name-resolution]: open A \n A = { public X = 1 } \n F = { \n   open B \n   B = { public X = 2 } \n   X \n } \n F, X
def case_hunt_open_nested_levels_inner_first : Expr :=
  .algorithmExpr (alg [] [.resolve "A"] [privateProp "A" (alg [] [] [publicProp "X" (alg [] [] [] [.num 1])] []), privateProp "F" (.alias none [.resolve "B"] [privateProp "B" (alg [] [] [publicProp "X" (alg [] [] [] [.num 2])] [])] (.resolve "X") none false)] [.resolve "F", .resolve "X"])
#guard obs case_hunt_open_nested_levels_inner_first == "ok raw=S[2, 1] n=2"

-- hunt-open-overlap-without-use-is-legal [name-resolution]: open A, B \n A = { public X = 1 } \n B = { public X = 2 } \n 5
def case_hunt_open_overlap_without_use_is_legal : Expr :=
  .algorithmExpr (alg [] [.resolve "A", .resolve "B"] [privateProp "A" (alg [] [] [publicProp "X" (alg [] [] [] [.num 1])] []), privateProp "B" (alg [] [] [publicProp "X" (alg [] [] [] [.num 2])] [])] [.num 5])
#guard obs case_hunt_open_overlap_without_use_is_legal == "ok raw=5 n=1"

-- hunt-builtin-reduce-demands-initial-on-empty [collection-builtins]: Add(a, b) = a + b \n reduce([], Add, 1 / 0)
def case_hunt_builtin_reduce_demands_initial_on_empty : Expr :=
  .algorithmExpr (alg [] [] [privateProp "Add" (alg ["a", "b"] [] [] [(.binary .add (.param "a") (.param "b"))])] [(.call (.resolve "reduce") [(.listLiteral []), .resolve "Add", (.binary .div (.num 1) (.num 0))])])
#guard obs case_hunt_builtin_reduce_demands_initial_on_empty == "err div0"

-- hunt-builtin-filter-count-predicate-per-item [collection-builtins]: filter([1, 2, 3], { x + tick() * 0 > 1 }).count, tick()
def case_hunt_builtin_filter_count_predicate_per_item : Expr :=
  .algorithmExpr (alg [] [] [] [(.dotCall (.call (.resolve "filter") [(.listLiteral [.num 1, .num 2, .num 3]), (.algorithmExpr (alg ["x"] [] [] [(.comparison (.binary .add (.param "x") (.binary .mul (.call (.resolve "tick") []) (.num 0))) [{ op := .gt, operand := (.num 1) }])]))]) "count" none), (.call (.resolve "tick") [])])
#guard obs case_hunt_builtin_filter_count_predicate_per_item == "ok raw=S[2, 4] n=2"

-- hunt-meta-family-redispatch-on-new-supply [variadic-calls]: Cap(meta r) = r \n K(0) = 100 \n K(n) = n * 2 \n R = Cap(K(0)) \n R.Invoke(), R.Algorithm(5), R.Algorithm(0)
def case_hunt_meta_family_redispatch_on_new_supply : Expr :=
  .algorithmExpr (alg [] [] [privateProp "R" (alg [] [] [] [(.call (.resolve "Cap") [(.call (.resolve "K") [.num 0])])]), privateProp "Cap" (algWithParameters [{ name := "r", kind := .metaRef }] [] [] [.param "r"]), privateProp "K" (.conditional none [] [⟨.litInt 0, (alg [] [] [] [.num 100])⟩, ⟨.bind "n", (alg [] [] [] [(.binary .mul (.param "n") (.num 2))])⟩])] [(.dotCall (.resolve "R") "Invoke" (some [])), (.dotCall (.resolve "R") "Algorithm" (some [.num 5])), (.dotCall (.resolve "R") "Algorithm" (some [.num 0]))])
#guard obs case_hunt_meta_family_redispatch_on_new_supply == "ok raw=S[100, 10, 100] n=3"

-- hunt-family-repeated-name-identity-nonmatch [conditionals]: F(x, x) = 'same' \n F(x, y) = 'diff' \n A = 1 \n B = 1 \n F(A, B), F(A, A)
def case_hunt_family_repeated_name_identity_nonmatch : Expr :=
  .algorithmExpr (alg [] [] [privateProp "A" (alg [] [] [] [.num 1]), privateProp "B" (alg [] [] [] [.num 1]), privateProp "F" (.conditional none [] [⟨.sequenceValue [.bind "x", .bind "x"], (alg [] [] [] [.stringLiteral "same"])⟩, ⟨.sequenceValue [.bind "x", .bind "y"], (alg [] [] [] [.stringLiteral "diff"])⟩])] [(.call (.resolve "F") [.resolve "A", .resolve "B"]), (.call (.resolve "F") [.resolve "A", .resolve "A"])])
#guard obs case_hunt_family_repeated_name_identity_nonmatch == "ok raw=S['diff', 'same'] n=2"

-- hunt-family-empty-and-pair-sequence-patterns [conditionals]: F(()) = 'empty' \n F((a, b)) = 'pair' \n F((1, 2)), F(())
def case_hunt_family_empty_and_pair_sequence_patterns : Expr :=
  .algorithmExpr (alg [] [] [privateProp "F" (.conditional none [] [⟨.sequenceValue [.sequenceValue []], (alg [] [] [] [.stringLiteral "empty"])⟩, ⟨.sequenceValue [.sequenceValue [.bind "a", .bind "b"]], (alg [] [] [] [.stringLiteral "pair"])⟩])] [(.call (.resolve "F") [(.capture [.num 1, .num 2])]), (.call (.resolve "F") [.emptySequence])])
#guard obs case_hunt_family_empty_and_pair_sequence_patterns == "ok raw=S['pair', 'empty'] n=2"

-- hunt-comparison-chain-operands-once [equality-and-indexing]: A = (tick() < tick() < tick() < tick()) \n A, tick()
def case_hunt_comparison_chain_operands_once : Expr :=
  .algorithmExpr (alg [] [] [privateProp "A" (alg [] [] [] [(.comparison (.call (.resolve "tick") []) [{ op := .lt, operand := (.call (.resolve "tick") []) }, { op := .lt, operand := (.call (.resolve "tick") []) }, { op := .lt, operand := (.call (.resolve "tick") []) }])])] [.resolve "A", (.call (.resolve "tick") [])])
#guard obs case_hunt_comparison_chain_operands_once == "ok raw=S[true, 5] n=2"

-- hunt-logical-xor-operands-both-evaluated [equality-and-indexing]: true xor tick() == 1, tick()
def case_hunt_logical_xor_operands_both_evaluated : Expr :=
  .algorithmExpr (alg [] [] [] [(.binary .xor (.boolLiteral true) (.comparison (.call (.resolve "tick") []) [{ op := .eq, operand := (.num 1) }])), (.call (.resolve "tick") [])])
#guard obs case_hunt_logical_xor_operands_both_evaluated == "ok raw=S[false, 2] n=2"

-- hunt-builtin-map-callbacks-run-in-collection-order [collection-builtins]: Only(*xs) = tick() + xs.count \n map([1, 2], Only), Only
def case_hunt_builtin_map_callbacks_run_in_collection_order : Expr :=
  .algorithmExpr (alg [] [] [privateProp "Only" (algWithParameters [{ name := "xs", kind := .collecting }] [] [] [(.binary .add (.call (.resolve "tick") []) (.dotCall (.param "xs") "count" none))])] [(.call (.resolve "map") [(.listLiteral [.num 1, .num 2]), .resolve "Only"]), .resolve "Only"])
#guard obs case_hunt_builtin_map_callbacks_run_in_collection_order == "ok raw=S[L[3, 4], 1] n=2"

-- hunt-forwarding-closed-bare-row-uses-enclosing-parameter [name-resolution]: A = y + 1 \n F(y) = { \n   H(q) = A \n   H(0) \n } \n F(5)
def case_hunt_forwarding_closed_bare_row_uses_enclosing_parameter : Expr :=
  .algorithmExpr (alg [] [] [privateProp "A" (alg ["y"] [] [] [(.binary .add (.param "y") (.num 1))]), privateProp "F" (alg ["y"] [] [{ (privateLocalProp "H" (.localCapturedAncestorParams ["y"]) (alg ["q"] [] [] [(.call (.resolve "A") [.param "y"])])) with requiredOwnerDepths := some [("y", some 0)] }] [(.call (.resolve "H") [.num 0])])] [(.call (.resolve "F") [.num 5])])
#guard obs case_hunt_forwarding_closed_bare_row_uses_enclosing_parameter == "ok raw=6 n=1"

-- hunt-forwarding-closed-bare-row-uses-own-parameter [name-resolution]: A = y + 1 \n F(y) = { \n   H(y) = A \n   H(0) \n } \n F(5)
def case_hunt_forwarding_closed_bare_row_uses_own_parameter : Expr :=
  .algorithmExpr (alg [] [] [privateProp "A" (alg ["y"] [] [] [(.binary .add (.param "y") (.num 1))]), privateProp "F" (alg ["y"] [] [privateProp "H" (alg ["y"] [] [] [(.call (.resolve "A") [.param "y"])])] [(.call (.resolve "H") [.num 0])])] [(.call (.resolve "F") [.num 5])])
#guard obs case_hunt_forwarding_closed_bare_row_uses_own_parameter == "ok raw=1 n=1"

-- hunt-forwarding-closed-formula-reuses-enclosing-parameter [name-resolution]: A = y + 1 \n F(y) = { \n   H(q) = A + 0 \n   H(0) \n } \n F(5)
def case_hunt_forwarding_closed_formula_reuses_enclosing_parameter : Expr :=
  .algorithmExpr (alg [] [] [privateProp "A" (alg ["y"] [] [] [(.binary .add (.param "y") (.num 1))]), privateProp "F" (alg ["y"] [] [{ (privateLocalProp "H" (.localCapturedAncestorParams ["y"]) (alg ["q"] [] [] [(.binary .add (.call (.resolve "A") [.param "y"]) (.num 0))])) with requiredOwnerDepths := some [("y", some 0)] }] [(.call (.resolve "H") [.num 0])])] [(.call (.resolve "F") [.num 5])])
#guard obs case_hunt_forwarding_closed_formula_reuses_enclosing_parameter == "ok raw=6 n=1"

-- hunt-forwarding-branch-formula-reuses-enclosing-parameter [name-resolution]: A = y + 1 \n F(y) = { \n   K(0) = A + 0 \n   K(n) = n \n   K(0) \n } \n F(5)
def case_hunt_forwarding_branch_formula_reuses_enclosing_parameter : Expr :=
  .algorithmExpr (alg [] [] [privateProp "A" (alg ["y"] [] [] [(.binary .add (.param "y") (.num 1))]), privateProp "F" (alg ["y"] [] [{ (privateLocalProp "K" (.localCapturedAncestorParams ["y"]) (.conditional none [] [⟨.litInt 0, (alg [] [] [] [(.binary .add (.call (.resolve "A") [.param "y"]) (.num 0))])⟩, ⟨.bind "n", (alg [] [] [] [.param "n"])⟩])) with requiredOwnerDepths := some [("y", some 0)] }] [(.call (.resolve "K") [.num 0])])] [(.call (.resolve "F") [.num 5])])
#guard obs case_hunt_forwarding_branch_formula_reuses_enclosing_parameter == "ok raw=6 n=1"

-- hunt-forwarding-closed-list-without-source-is-a-demand [errors]: A = y + 1 \n H(q) = A + 0 \n H(0)
def case_hunt_forwarding_closed_list_without_source_is_a_demand : Expr :=
  .algorithmExpr (alg [] [] [privateProp "A" (alg ["y"] [] [] [(.binary .add (.param "y") (.num 1))]), privateProp "H" (alg ["q"] [] [] [(.binary .add (.resolve "A") (.num 0))])] [(.call (.resolve "H") [.num 0])])
#guard obs case_hunt_forwarding_closed_list_without_source_is_a_demand == "err arity"

-- hunt-forwarding-collector-to-collector-respreads [name-resolution]: Coll(*xs) = xs.count \n A(p, *xs) = Coll \n A(1, 2, 3)
def case_hunt_forwarding_collector_to_collector_respreads : Expr :=
  .algorithmExpr (alg [] [] [privateProp "Coll" (algWithParameters [{ name := "xs", kind := .collecting }] [] [] [(.dotCall (.param "xs") "count" none)]), privateProp "A" (algWithParameters [{ name := "p" }, { name := "xs", kind := .collecting }] [] [] [(.call (.resolve "Coll") [(.sequenceSpread (.param "xs"))])])] [(.call (.resolve "A") [.num 1, .num 2, .num 3])])
#guard obs case_hunt_forwarding_collector_to_collector_respreads == "ok raw=2 n=1"

-- hunt-forwarding-fixed-binding-passed-whole [name-resolution]: Coll(*xs) = xs \n A(xs) = Coll \n A((1, 2))
def case_hunt_forwarding_fixed_binding_passed_whole : Expr :=
  .algorithmExpr (alg [] [] [privateProp "Coll" (algWithParameters [{ name := "xs", kind := .collecting }] [] [] [.param "xs"]), privateProp "A" (alg ["xs"] [] [] [(.call (.resolve "Coll") [.param "xs"])])] [(.call (.resolve "A") [(.capture [.num 1, .num 2])])])
#guard obs case_hunt_forwarding_fixed_binding_passed_whole == "ok raw=L[S[1, 2]] n=1"

-- hunt-forwarding-collecting-only-callee-is-read [name-resolution]: Cnt(*xs) = xs.count \n F(*xs) = { \n   G = Cnt + 0 \n   G \n } \n F(1, 2, 3)
def case_hunt_forwarding_collecting_only_callee_is_read : Expr :=
  .algorithmExpr (alg [] [] [privateProp "Cnt" (algWithParameters [{ name := "xs", kind := .collecting }] [] [] [(.dotCall (.param "xs") "count" none)]), privateProp "F" (algWithParameters [{ name := "xs", kind := .collecting }] [] [privateProp "G" (alg [] [] [] [(.binary .add (.resolve "Cnt") (.num 0))])] [.resolve "G"])] [(.call (.resolve "F") [.num 1, .num 2, .num 3])])
#guard obs case_hunt_forwarding_collecting_only_callee_is_read == "ok raw=0 n=1"

-- hunt-grace-block-inside-closed-branch [name-resolution]: Apply(f) = f(1, 10) \n F(0) = Apply({ y - ~x }) \n F(n) = n \n F(0)
def case_hunt_grace_block_inside_closed_branch : Expr :=
  .algorithmExpr (alg [] [] [privateProp "Apply" (alg ["f"] [] [] [(.call (.param "f") [.num 1, .num 10])]), privateProp "F" (.conditional none [] [⟨.litInt 0, (alg [] [] [] [(.call (.resolve "Apply") [(.algorithmExpr (alg ["x", "y"] [] [] [(.binary .sub (.param "y") (.param "x"))]))])])⟩, ⟨.bind "n", (alg [] [] [] [.param "n"])⟩])] [(.call (.resolve "F") [.num 0])])
#guard obs case_hunt_grace_block_inside_closed_branch == "ok raw=9 n=1"

-- hunt-forwarding-builtin-parameter-by-name [name-resolution]: C(collection) = count \n C([1, 2, 3])
def case_hunt_forwarding_builtin_parameter_by_name : Expr :=
  .algorithmExpr (alg [] [] [privateProp "C" (alg ["collection"] [] [] [(.call (.resolve "count") [.param "collection"])])] [(.call (.resolve "C") [(.listLiteral [.num 1, .num 2, .num 3])])])
#guard obs case_hunt_forwarding_builtin_parameter_by_name == "ok raw=3 n=1"

-- hunt-forwarding-enclosing-bindings-at-two-levels [name-resolution]: A = y * 10 + z \n F(y) = { \n   G(z) = { \n     H(q) = A + q \n     H(1) \n   } \n   G(2) \n } \n F(3)
def case_hunt_forwarding_enclosing_bindings_at_two_levels : Expr :=
  .algorithmExpr (alg [] [] [privateProp "A" (alg ["y", "z"] [] [] [(.binary .add (.binary .mul (.param "y") (.num 10)) (.param "z"))]), privateProp "F" (alg ["y"] [] [{ (privateLocalProp "G" (.localCapturedAncestorParams ["y"]) (alg ["z"] [] [{ (privateLocalProp "H" (.localCapturedAncestorParams ["y", "z"]) (alg ["q"] [] [] [(.binary .add (.call (.resolve "A") [.param "y", .param "z"]) (.param "q"))])) with requiredOwnerDepths := some [("y", some 1), ("z", some 0)] }] [(.call (.resolve "H") [.num 1])])) with requiredOwnerDepths := some [("y", some 0)] }] [(.call (.resolve "G") [.num 2])])] [(.call (.resolve "F") [.num 3])])
#guard obs case_hunt_forwarding_enclosing_bindings_at_two_levels == "ok raw=33 n=1"

-- hunt-forwarding-nearest-parameter-binding-wins [name-resolution]: A = y * 10 \n F(y) = { \n   G(y) = A + 0 \n   G(7) \n } \n F(3)
def case_hunt_forwarding_nearest_parameter_binding_wins : Expr :=
  .algorithmExpr (alg [] [] [privateProp "A" (alg ["y"] [] [] [(.binary .mul (.param "y") (.num 10))]), privateProp "F" (alg ["y"] [] [privateProp "G" (alg ["y"] [] [] [(.binary .add (.call (.resolve "A") [.param "y"]) (.num 0))])] [(.call (.resolve "G") [.num 7])])] [(.call (.resolve "F") [.num 3])])
#guard obs case_hunt_forwarding_nearest_parameter_binding_wins == "ok raw=70 n=1"

-- hunt-forwarding-property-is-never-a-source [name-resolution]: A = y * 10 \n F = { \n   y = 4 \n   G = A + 0 \n   G \n } \n F(2)
def case_hunt_forwarding_property_is_never_a_source : Expr :=
  .algorithmExpr (alg [] [] [privateProp "A" (alg ["y"] [] [] [(.binary .mul (.param "y") (.num 10))]), privateProp "F" (.alias none [] [privateProp "y" (alg [] [] [] [.num 4]), privateProp "G" (alg ["y"] [] [] [(.binary .add (.call (.resolve "A") [.param "y"]) (.num 0))])] (.resolve "G") none false)] [(.call (.resolve "F") [.num 2])])
#guard obs case_hunt_forwarding_property_is_never_a_source == "ok raw=20 n=1"

-- bare-forwarding-enclosing-collector-through-inner-call [name-resolution]: Cnt(*xs) = xs.count \n F(*xs) = { \n     G(q) = Cnt \n     G(0) \n } \n F(1, 2, 3)
def case_bare_forwarding_enclosing_collector_through_inner_call : Expr :=
  .algorithmExpr (alg [] [] [privateProp "Cnt" (algWithParameters [{ name := "xs", kind := .collecting }] [] [] [(.dotCall (.param "xs") "count" none)]), privateProp "F" (algWithParameters [{ name := "xs", kind := .collecting }] [] [{ (privateLocalProp "G" (.localCapturedAncestorParams ["xs"]) (alg ["q"] [] [] [(.call (.resolve "Cnt") [(.sequenceSpread (.param "xs"))])])) with requiredOwnerDepths := some [("xs", some 0)] }] [(.call (.resolve "G") [.num 0])])] [(.call (.resolve "F") [.num 1, .num 2, .num 3])])
#guard obs case_bare_forwarding_enclosing_collector_through_inner_call == "ok raw=3 n=1"

-- selective-collector-take-zero-demands-no-element [variadic-calls]: Prefix(*xs) = xs.take(0) \n Prefix(1 / 0)
def case_selective_collector_take_zero_demands_no_element : Expr :=
  .algorithmExpr (alg [] [] [privateProp "Prefix" (algWithParameters [{ name := "xs", kind := .collecting }] [] [] [(.dotCall (.param "xs") "take" (some [.num 0]))])] [(.call (.resolve "Prefix") [(.binary .div (.num 1) (.num 0))])])
#guard obs case_selective_collector_take_zero_demands_no_element == "ok raw=L[] n=1"

-- selective-collector-take-count-error-precedes-elements [errors]: Prefix(*xs) = xs.take('a' + 1) \n Prefix(1 / 0)
def case_selective_collector_take_count_error_precedes_elements : Expr :=
  .algorithmExpr (alg [] [] [privateProp "Prefix" (algWithParameters [{ name := "xs", kind := .collecting }] [] [] [(.dotCall (.param "xs") "take" (some [(.binary .add (.stringLiteral "a") (.num 1))]))])] [(.call (.resolve "Prefix") [(.binary .div (.num 1) (.num 0))])])
#guard obs case_selective_collector_take_count_error_precedes_elements == "err type"

-- decon-target-calls-reuse-the-shared-source [deconstruction]: a, b = tick(), 20 \n a(), a(), b
def case_decon_target_calls_reuse_the_shared_source : Expr :=
  .algorithmExpr (alg [] [] [privateProp "$deconstruct$0" (alg [] [] [] [(.call (.resolve "tick") []), .num 20]), privateProp "a" (alg [] [] [] [(.call (.algorithmExpr (algWithParameterPatterns [.unpacking [.capture { name := "a" }, .capture { name := "b" }]] [] [] [.param "a"])) [.resolve "$deconstruct$0"])]), privateProp "b" (alg [] [] [] [(.call (.algorithmExpr (algWithParameterPatterns [.unpacking [.capture { name := "a" }, .capture { name := "b" }]] [] [] [.param "b"])) [.resolve "$deconstruct$0"])])] [(.call (.resolve "a") []), (.call (.resolve "a") []), .resolve "b"])
#guard obs case_decon_target_calls_reuse_the_shared_source == "ok raw=S[1, 1, 20] n=3"

-- empty-parameter-list-declares-zero-parameters [name-resolution]: BasePrice = 100 \n UnitPrice() = BasePrice + 5 \n PairPrice = UnitPrice + UnitPrice \n PairPrice
def case_empty_parameter_list_declares_zero_parameters : Expr :=
  .algorithmExpr (alg [] [] [privateProp "BasePrice" (alg [] [] [] [.num 100]), privateProp "PairPrice" (alg [] [] [] [(.binary .add (.resolve "UnitPrice") (.resolve "UnitPrice"))]), privateProp "UnitPrice" (alg [] [] [] [(.binary .add (.resolve "BasePrice") (.num 5))])] [.resolve "PairPrice"])
#guard obs case_empty_parameter_list_declares_zero_parameters == "ok raw=210 n=1"

-- inferred-definition-turns-a-misspelled-name-into-a-parameter [name-resolution]: BasePrice = 100 \n UnitPrice = BasePrce + 5 \n PairPrice = UnitPrice + UnitPrice \n PairPrice(1)
def case_inferred_definition_turns_a_misspelled_name_into_a_parameter : Expr :=
  .algorithmExpr (alg [] [] [privateProp "BasePrice" (alg [] [] [] [.num 100]), privateProp "UnitPrice" (alg ["BasePrce"] [] [] [(.binary .add (.param "BasePrce") (.num 5))]), privateProp "PairPrice" (alg ["BasePrce"] [] [] [(.binary .add (.call (.resolve "UnitPrice") [.param "BasePrce"]) (.call (.resolve "UnitPrice") [.param "BasePrce"]))])] [(.call (.resolve "PairPrice") [.num 1])])
#guard obs case_inferred_definition_turns_a_misspelled_name_into_a_parameter == "ok raw=12 n=1"

-- empty-parameter-list-reads-an-enclosing-parameter [name-resolution]: Invoice(amount) = { \n     Total() = amount \n     Total() \n } \n Invoice(7)
def case_empty_parameter_list_reads_an_enclosing_parameter : Expr :=
  .algorithmExpr (alg [] [] [privateProp "Invoice" (alg ["amount"] [] [{ (privateLocalProp "Total" (.localCapturedAncestorParams ["amount"]) (alg [] [] [] [.param "amount"])) with requiredOwnerDepths := some [("amount", some 0)] }] [(.call (.resolve "Total") [])])] [(.call (.resolve "Invoice") [.num 7])])
#guard obs case_empty_parameter_list_reads_an_enclosing_parameter == "ok raw=7 n=1"

-- empty-parameter-list-read-is-cached-and-call-is-fresh [arithmetic]: Next() = tick() \n Next, Next, Next()
def case_empty_parameter_list_read_is_cached_and_call_is_fresh : Expr :=
  .algorithmExpr (alg [] [] [privateProp "Next" (alg [] [] [] [(.call (.resolve "tick") [])])] [.resolve "Next", .resolve "Next", (.call (.resolve "Next") [])])
#guard obs case_empty_parameter_list_read_is_cached_and_call_is_fresh == "ok raw=S[1, 1, 2] n=3"

-- empty-parameter-list-accepts-no-argument [errors]: Next() = tick() \n Next(1 / 0)
def case_empty_parameter_list_accepts_no_argument : Expr :=
  .algorithmExpr (alg [] [] [privateProp "Next" (alg [] [] [] [(.call (.resolve "tick") [])])] [(.call (.resolve "Next") [(.binary .div (.num 1) (.num 0))])])
#guard obs case_empty_parameter_list_accepts_no_argument == "err arity"

#guard errorObs case_empty_parameter_list_accepts_no_argument == .matched (some { kind := "arity", names := [], counts := [0, 1] })
-- empty-parameter-list-never-gains-a-lifted-parameter [name-resolution]: Inc(x) = x + 1 \n K() = Inc + 1 \n K
def case_empty_parameter_list_never_gains_a_lifted_parameter : Expr :=
  .algorithmExpr (alg [] [] [privateProp "Inc" (alg ["x"] [] [] [(.binary .add (.param "x") (.num 1))]), privateProp "K" (alg [] [] [] [(.binary .add (.resolve "Inc") (.num 1))])] [.resolve "K"])
#guard obs case_empty_parameter_list_never_gains_a_lifted_parameter == "err arity"

#guard errorObs case_empty_parameter_list_never_gains_a_lifted_parameter == .matched (some { kind := "arity", names := [], counts := [1, 0] })
-- empty-parameter-list-is-not-an-empty-pattern [empty-and-singleton]: S(()) = 'sequence' \n L([]) = 'list' \n Z() = 'none' \n S(()), L([]), Z()
def case_empty_parameter_list_is_not_an_empty_pattern : Expr :=
  .algorithmExpr (alg [] [] [privateProp "S" (algWithParameterPatterns [.sequenceValue []] [] [] [.stringLiteral "sequence"]), privateProp "L" (algWithParameterPatterns [.listValue []] [] [] [.stringLiteral "list"]), privateProp "Z" (alg [] [] [] [.stringLiteral "none"])] [(.call (.resolve "S") [.emptySequence]), (.call (.resolve "L") [(.listLiteral [])]), (.call (.resolve "Z") [])])
#guard obs case_empty_parameter_list_is_not_an_empty_pattern == "ok raw=S['sequence', 'list', 'none'] n=3"

-- empty-parameter-list-composes-with-public-and-output-spreading [access-boundaries]: open Lib \n Lib = { \n     public Pair()* = 1, 2 \n } \n Add(a, b) = a + b \n Add(Pair())
def case_empty_parameter_list_composes_with_public_and_output_spreading : Expr :=
  .algorithmExpr (alg [] [.resolve "Lib"] [privateProp "Lib" (alg [] [] [publicProp "Pair" (alg [] [] [] [.num 1, .num 2])] []), privateProp "Add" (alg ["a", "b"] [] [] [(.binary .add (.param "a") (.param "b"))])] [(.call (.resolve "Add") [(.sequenceSpread (.call (.resolve "Pair") []))])])
#guard obs case_empty_parameter_list_composes_with_public_and_output_spreading == "ok raw=3 n=1"

-- decon-argument-view-binds-its-argument-positions [deconstruction]: Capture(meta op) = op \n F(a, b) = 0 \n R = Capture(F(10, 1 / 0)) \n  \n V = R.Arguments \n firstArg, *others = V \n firstArg
def case_decon_argument_view_binds_its_argument_positions : Expr :=
  .algorithmExpr (alg [] [] [privateProp "R" (alg [] [] [] [(.call (.resolve "Capture") [(.call (.resolve "F") [.num 10, (.binary .div (.num 1) (.num 0))])])]), privateProp "V" (alg [] [] [] [(.dotCall (.resolve "R") "Arguments" none)]), privateProp "$deconstruct$0" (alg [] [] [] [.resolve "V"]), privateProp "firstArg" (alg [] [] [] [(.call (.algorithmExpr (algWithParameterPatterns [.unpacking [.capture { name := "firstArg" }, .capture { name := "others", kind := .collecting }]] [] [] [.param "firstArg"])) [.resolve "$deconstruct$0"])]), privateProp "others" (alg [] [] [] [(.call (.algorithmExpr (algWithParameterPatterns [.unpacking [.capture { name := "firstArg" }, .capture { name := "others", kind := .collecting }]] [] [] [.param "others"])) [.resolve "$deconstruct$0"])]), privateProp "Capture" (algWithParameters [{ name := "op", kind := .metaRef }] [] [] [.param "op"]), privateProp "F" (alg ["a", "b"] [] [] [.num 0])] [.resolve "firstArg"])
#guard obs case_decon_argument_view_binds_its_argument_positions == "ok raw=10 n=1"

-- decon-argument-view-collected-position-fails-as-its-argument [errors]: Capture(meta op) = op \n F(a, b) = 0 \n R = Capture(F(10, 1 / 0)) \n  \n V = R.Arguments \n firstArg, *others = V \n others[0]
def case_decon_argument_view_collected_position_fails_as_its_argument : Expr :=
  .algorithmExpr (alg [] [] [privateProp "R" (alg [] [] [] [(.call (.resolve "Capture") [(.call (.resolve "F") [.num 10, (.binary .div (.num 1) (.num 0))])])]), privateProp "V" (alg [] [] [] [(.dotCall (.resolve "R") "Arguments" none)]), privateProp "$deconstruct$0" (alg [] [] [] [.resolve "V"]), privateProp "firstArg" (alg [] [] [] [(.call (.algorithmExpr (algWithParameterPatterns [.unpacking [.capture { name := "firstArg" }, .capture { name := "others", kind := .collecting }]] [] [] [.param "firstArg"])) [.resolve "$deconstruct$0"])]), privateProp "others" (alg [] [] [] [(.call (.algorithmExpr (algWithParameterPatterns [.unpacking [.capture { name := "firstArg" }, .capture { name := "others", kind := .collecting }]] [] [] [.param "others"])) [.resolve "$deconstruct$0"])]), privateProp "Capture" (algWithParameters [{ name := "op", kind := .metaRef }] [] [] [.param "op"]), privateProp "F" (alg ["a", "b"] [] [] [.num 0])] [(.index (.resolve "others") [.num 0])])
#guard obs case_decon_argument_view_collected_position_fails_as_its_argument == "err div0"

-- decon-argument-view-binds-each-fixed-target [deconstruction]: Add(x, y) = x + y \n Capture(meta op) = op \n R = Capture(Add(10, 20)) \n  \n V = R.Arguments \n a, b = V \n a, b, R.Invoke()
def case_decon_argument_view_binds_each_fixed_target : Expr :=
  .algorithmExpr (alg [] [] [privateProp "R" (alg [] [] [] [(.call (.resolve "Capture") [(.call (.resolve "Add") [.num 10, .num 20])])]), privateProp "V" (alg [] [] [] [(.dotCall (.resolve "R") "Arguments" none)]), privateProp "$deconstruct$0" (alg [] [] [] [.resolve "V"]), privateProp "a" (alg [] [] [] [(.call (.algorithmExpr (algWithParameterPatterns [.unpacking [.capture { name := "a" }, .capture { name := "b" }]] [] [] [.param "a"])) [.resolve "$deconstruct$0"])]), privateProp "b" (alg [] [] [] [(.call (.algorithmExpr (algWithParameterPatterns [.unpacking [.capture { name := "a" }, .capture { name := "b" }]] [] [] [.param "b"])) [.resolve "$deconstruct$0"])]), privateProp "Add" (alg ["x", "y"] [] [] [(.binary .add (.param "x") (.param "y"))]), privateProp "Capture" (algWithParameters [{ name := "op", kind := .metaRef }] [] [] [.param "op"])] [.resolve "a", .resolve "b", (.dotCall (.resolve "R") "Invoke" (some []))])
#guard obs case_decon_argument_view_binds_each_fixed_target == "ok raw=S[10, 20, 30] n=3"

-- decon-argument-view-lone-collector-lists-every-position [deconstruction]: Add(x, y) = x + y \n Capture(meta op) = op \n R = Capture(Add(10, 20)) \n  \n V = R.Arguments \n *all = V \n all, count(all)
def case_decon_argument_view_lone_collector_lists_every_position : Expr :=
  .algorithmExpr (alg [] [] [privateProp "R" (alg [] [] [] [(.call (.resolve "Capture") [(.call (.resolve "Add") [.num 10, .num 20])])]), privateProp "V" (alg [] [] [] [(.dotCall (.resolve "R") "Arguments" none)]), privateProp "$deconstruct$0" (alg [] [] [] [.resolve "V"]), privateProp "all" (alg [] [] [] [(.call (.algorithmExpr (algWithParameterPatterns [.unpacking [.capture { name := "all", kind := .collecting }]] [] [] [.param "all"])) [.resolve "$deconstruct$0"])]), privateProp "Add" (alg ["x", "y"] [] [] [(.binary .add (.param "x") (.param "y"))]), privateProp "Capture" (algWithParameters [{ name := "op", kind := .metaRef }] [] [] [.param "op"])] [.resolve "all", (.call (.resolve "count") [.resolve "all"])])
#guard obs case_decon_argument_view_lone_collector_lists_every_position == "ok raw=S[L[10, 20], 2] n=2"

-- decon-argument-view-empty-view [empty-and-singleton]: Capture(meta op) = op \n Zero() = 7 \n R = Capture(Zero()) \n  \n *all = R.Arguments \n all, count(all), R.Invoke()
def case_decon_argument_view_empty_view : Expr :=
  .algorithmExpr (alg [] [] [privateProp "R" (alg [] [] [] [(.call (.resolve "Capture") [(.call (.resolve "Zero") [])])]), privateProp "$deconstruct$0" (alg [] [] [] [(.dotCall (.resolve "R") "Arguments" none)]), privateProp "all" (alg [] [] [] [(.call (.algorithmExpr (algWithParameterPatterns [.unpacking [.capture { name := "all", kind := .collecting }]] [] [] [.param "all"])) [.resolve "$deconstruct$0"])]), privateProp "Capture" (algWithParameters [{ name := "op", kind := .metaRef }] [] [] [.param "op"]), privateProp "Zero" (alg [] [] [] [.num 7])] [.resolve "all", (.call (.resolve "count") [.resolve "all"]), (.dotCall (.resolve "R") "Invoke" (some []))])
#guard obs case_decon_argument_view_empty_view == "ok raw=S[L[], 0, 7] n=3"

-- decon-argument-view-prefix-collector-suffix [deconstruction]: Capture(meta op) = op \n Pack(*items) = 0 \n R = Capture(Pack(1, 2, 3, 4, 5, 6)) \n  \n a, b, *middle, y, z = R.Arguments \n a, b, middle, y, z
def case_decon_argument_view_prefix_collector_suffix : Expr :=
  .algorithmExpr (alg [] [] [privateProp "R" (alg [] [] [] [(.call (.resolve "Capture") [(.call (.resolve "Pack") [.num 1, .num 2, .num 3, .num 4, .num 5, .num 6])])]), privateProp "$deconstruct$0" (alg [] [] [] [(.dotCall (.resolve "R") "Arguments" none)]), privateProp "a" (alg [] [] [] [(.call (.algorithmExpr (algWithParameterPatterns [.unpacking [.capture { name := "a" }, .capture { name := "b" }, .capture { name := "middle", kind := .collecting }, .capture { name := "y" }, .capture { name := "z" }]] [] [] [.param "a"])) [.resolve "$deconstruct$0"])]), privateProp "b" (alg [] [] [] [(.call (.algorithmExpr (algWithParameterPatterns [.unpacking [.capture { name := "a" }, .capture { name := "b" }, .capture { name := "middle", kind := .collecting }, .capture { name := "y" }, .capture { name := "z" }]] [] [] [.param "b"])) [.resolve "$deconstruct$0"])]), privateProp "middle" (alg [] [] [] [(.call (.algorithmExpr (algWithParameterPatterns [.unpacking [.capture { name := "a" }, .capture { name := "b" }, .capture { name := "middle", kind := .collecting }, .capture { name := "y" }, .capture { name := "z" }]] [] [] [.param "middle"])) [.resolve "$deconstruct$0"])]), privateProp "y" (alg [] [] [] [(.call (.algorithmExpr (algWithParameterPatterns [.unpacking [.capture { name := "a" }, .capture { name := "b" }, .capture { name := "middle", kind := .collecting }, .capture { name := "y" }, .capture { name := "z" }]] [] [] [.param "y"])) [.resolve "$deconstruct$0"])]), privateProp "z" (alg [] [] [] [(.call (.algorithmExpr (algWithParameterPatterns [.unpacking [.capture { name := "a" }, .capture { name := "b" }, .capture { name := "middle", kind := .collecting }, .capture { name := "y" }, .capture { name := "z" }]] [] [] [.param "z"])) [.resolve "$deconstruct$0"])]), privateProp "Capture" (algWithParameters [{ name := "op", kind := .metaRef }] [] [] [.param "op"]), privateProp "Pack" (algWithParameters [{ name := "items", kind := .collecting }] [] [] [.num 0])] [.resolve "a", .resolve "b", .resolve "middle", .resolve "y", .resolve "z"])
#guard obs case_decon_argument_view_prefix_collector_suffix == "ok raw=S[1, 2, L[3, 4], 5, 6] n=5"

-- decon-argument-view-keeps-a-structured-argument-whole [item-supply-vs-value]: Capture(meta op) = op \n Pack(*items) = 0 \n R = Capture(Pack(1, (2, 3), [4, 5], 6)) \n  \n a, b, *rest = R.Arguments \n a, b, rest
def case_decon_argument_view_keeps_a_structured_argument_whole : Expr :=
  .algorithmExpr (alg [] [] [privateProp "R" (alg [] [] [] [(.call (.resolve "Capture") [(.call (.resolve "Pack") [.num 1, (.capture [.num 2, .num 3]), (.listLiteral [.num 4, .num 5]), .num 6])])]), privateProp "$deconstruct$0" (alg [] [] [] [(.dotCall (.resolve "R") "Arguments" none)]), privateProp "a" (alg [] [] [] [(.call (.algorithmExpr (algWithParameterPatterns [.unpacking [.capture { name := "a" }, .capture { name := "b" }, .capture { name := "rest", kind := .collecting }]] [] [] [.param "a"])) [.resolve "$deconstruct$0"])]), privateProp "b" (alg [] [] [] [(.call (.algorithmExpr (algWithParameterPatterns [.unpacking [.capture { name := "a" }, .capture { name := "b" }, .capture { name := "rest", kind := .collecting }]] [] [] [.param "b"])) [.resolve "$deconstruct$0"])]), privateProp "rest" (alg [] [] [] [(.call (.algorithmExpr (algWithParameterPatterns [.unpacking [.capture { name := "a" }, .capture { name := "b" }, .capture { name := "rest", kind := .collecting }]] [] [] [.param "rest"])) [.resolve "$deconstruct$0"])]), privateProp "Capture" (algWithParameters [{ name := "op", kind := .metaRef }] [] [] [.param "op"]), privateProp "Pack" (algWithParameters [{ name := "items", kind := .collecting }] [] [] [.num 0])] [.resolve "a", .resolve "b", .resolve "rest"])
#guard obs case_decon_argument_view_keeps_a_structured_argument_whole == "ok raw=S[1, S[2, 3], L[L[4, 5], 6]] n=3"

-- decon-argument-view-wrong-count-precedes-arguments [errors]: Capture(meta op) = op \n F(a, b, c) = 0 \n R = Capture(F(1 / 0, 2, 3)) \n  \n a, b = R.Arguments \n a
def case_decon_argument_view_wrong_count_precedes_arguments : Expr :=
  .algorithmExpr (alg [] [] [privateProp "R" (alg [] [] [] [(.call (.resolve "Capture") [(.call (.resolve "F") [(.binary .div (.num 1) (.num 0)), .num 2, .num 3])])]), privateProp "$deconstruct$0" (alg [] [] [] [(.dotCall (.resolve "R") "Arguments" none)]), privateProp "a" (alg [] [] [] [(.call (.algorithmExpr (algWithParameterPatterns [.unpacking [.capture { name := "a" }, .capture { name := "b" }]] [] [] [.param "a"])) [.resolve "$deconstruct$0"])]), privateProp "b" (alg [] [] [] [(.call (.algorithmExpr (algWithParameterPatterns [.unpacking [.capture { name := "a" }, .capture { name := "b" }]] [] [] [.param "b"])) [.resolve "$deconstruct$0"])]), privateProp "Capture" (algWithParameters [{ name := "op", kind := .metaRef }] [] [] [.param "op"]), privateProp "F" (alg ["a", "b", "c"] [] [] [.num 0])] [.resolve "a"])
#guard obs case_decon_argument_view_wrong_count_precedes_arguments == "err arity"

#guard errorObs case_decon_argument_view_wrong_count_precedes_arguments == .matched (some { kind := "arity", names := [], counts := [2, 3] })
-- decon-argument-view-target-shares-the-arguments-one-evaluation [arithmetic]: Capture(meta op) = op \n F(a, b) = 0 \n R = Capture(F(tick(), 5)) \n  \n V = R.Arguments \n a, b = V \n a, V[0], a, tick()
def case_decon_argument_view_target_shares_the_arguments_one_evaluation : Expr :=
  .algorithmExpr (alg [] [] [privateProp "R" (alg [] [] [] [(.call (.resolve "Capture") [(.call (.resolve "F") [(.call (.resolve "tick") []), .num 5])])]), privateProp "V" (alg [] [] [] [(.dotCall (.resolve "R") "Arguments" none)]), privateProp "$deconstruct$0" (alg [] [] [] [.resolve "V"]), privateProp "a" (alg [] [] [] [(.call (.algorithmExpr (algWithParameterPatterns [.unpacking [.capture { name := "a" }, .capture { name := "b" }]] [] [] [.param "a"])) [.resolve "$deconstruct$0"])]), privateProp "b" (alg [] [] [] [(.call (.algorithmExpr (algWithParameterPatterns [.unpacking [.capture { name := "a" }, .capture { name := "b" }]] [] [] [.param "b"])) [.resolve "$deconstruct$0"])]), privateProp "Capture" (algWithParameters [{ name := "op", kind := .metaRef }] [] [] [.param "op"]), privateProp "F" (alg ["a", "b"] [] [] [.num 0])] [.resolve "a", (.index (.resolve "V") [.num 0]), .resolve "a", (.call (.resolve "tick") [])])
#guard obs case_decon_argument_view_target_shares_the_arguments_one_evaluation == "ok raw=S[1, 1, 1, 2] n=4"

-- decon-argument-view-collector-leaves-other-positions-suspended [deconstruction]: Capture(meta op) = op \n F(a, b, c) = 0 \n R = Capture(F(10, 1 / 0, 30)) \n  \n first, *others = R.Arguments \n others[1], count(others), first
def case_decon_argument_view_collector_leaves_other_positions_suspended : Expr :=
  .algorithmExpr (alg [] [] [privateProp "R" (alg [] [] [] [(.call (.resolve "Capture") [(.call (.resolve "F") [.num 10, (.binary .div (.num 1) (.num 0)), .num 30])])]), privateProp "$deconstruct$0" (alg [] [] [] [(.dotCall (.resolve "R") "Arguments" none)]), privateProp "first" (alg [] [] [] [(.call (.algorithmExpr (algWithParameterPatterns [.unpacking [.capture { name := "first" }, .capture { name := "others", kind := .collecting }]] [] [] [.param "first"])) [.resolve "$deconstruct$0"])]), privateProp "others" (alg [] [] [] [(.call (.algorithmExpr (algWithParameterPatterns [.unpacking [.capture { name := "first" }, .capture { name := "others", kind := .collecting }]] [] [] [.param "others"])) [.resolve "$deconstruct$0"])]), privateProp "Capture" (algWithParameters [{ name := "op", kind := .metaRef }] [] [] [.param "op"]), privateProp "F" (alg ["a", "b", "c"] [] [] [.num 0])] [(.index (.resolve "others") [.num 1]), (.call (.resolve "count") [.resolve "others"]), .resolve "first"])
#guard obs case_decon_argument_view_collector_leaves_other_positions_suspended == "ok raw=S[30, 2, 10] n=3"

-- decon-argument-view-unused-leaves-the-supply-unprepared [empty-visible-vs-spread]: Capture(meta op) = op \n Pack(*items) = 0 \n R = Capture(Pack(1, (1 / 0)*)) \n  \n x, y = R.Arguments \n 7
def case_decon_argument_view_unused_leaves_the_supply_unprepared : Expr :=
  .algorithmExpr (alg [] [] [privateProp "R" (alg [] [] [] [(.call (.resolve "Capture") [(.call (.resolve "Pack") [.num 1, (.sequenceSpread (.binary .div (.num 1) (.num 0)))])])]), privateProp "$deconstruct$0" (alg [] [] [] [(.dotCall (.resolve "R") "Arguments" none)]), privateProp "x" (alg [] [] [] [(.call (.algorithmExpr (algWithParameterPatterns [.unpacking [.capture { name := "x" }, .capture { name := "y" }]] [] [] [.param "x"])) [.resolve "$deconstruct$0"])]), privateProp "y" (alg [] [] [] [(.call (.algorithmExpr (algWithParameterPatterns [.unpacking [.capture { name := "x" }, .capture { name := "y" }]] [] [] [.param "y"])) [.resolve "$deconstruct$0"])]), privateProp "Capture" (algWithParameters [{ name := "op", kind := .metaRef }] [] [] [.param "op"]), privateProp "Pack" (algWithParameters [{ name := "items", kind := .collecting }] [] [] [.num 0])] [.num 7])
#guard obs case_decon_argument_view_unused_leaves_the_supply_unprepared == "ok raw=7 n=1"

-- decon-argument-view-leaves-spread-and-plain-uses-unchanged [item-supply-vs-value]: Capture(meta op) = op \n Inc(z) = z + 1 \n F(a, f) = 0 \n Use(x, f) = f(1) + x \n R = Capture(F(5, Inc)) \n  \n V = R.Arguments \n a, f = V \n Use(V*), a
def case_decon_argument_view_leaves_spread_and_plain_uses_unchanged : Expr :=
  .algorithmExpr (alg [] [] [privateProp "R" (alg [] [] [] [(.call (.resolve "Capture") [(.call (.resolve "F") [.num 5, .resolve "Inc"])])]), privateProp "V" (alg [] [] [] [(.dotCall (.resolve "R") "Arguments" none)]), privateProp "$deconstruct$0" (alg [] [] [] [.resolve "V"]), privateProp "a" (alg [] [] [] [(.call (.algorithmExpr (algWithParameterPatterns [.unpacking [.capture { name := "a" }, .capture { name := "f" }]] [] [] [.param "a"])) [.resolve "$deconstruct$0"])]), privateProp "f" (alg [] [] [] [(.call (.algorithmExpr (algWithParameterPatterns [.unpacking [.capture { name := "a" }, .capture { name := "f" }]] [] [] [.param "f"])) [.resolve "$deconstruct$0"])]), privateProp "Capture" (algWithParameters [{ name := "op", kind := .metaRef }] [] [] [.param "op"]), privateProp "Inc" (alg ["z"] [] [] [(.binary .add (.param "z") (.num 1))]), privateProp "F" (alg ["a", "f"] [] [] [.num 0]), privateProp "Use" (alg ["x", "f"] [] [] [(.binary .add (.call (.param "f") [.num 1]) (.param "x"))])] [(.call (.resolve "Use") [(.sequenceSpread (.resolve "V"))]), .resolve "a"])
#guard obs case_decon_argument_view_leaves_spread_and_plain_uses_unchanged == "ok raw=S[7, 5] n=2"

-- decon-argument-view-stored-in-a-member [access-boundaries]: Capture(meta op) = op \n F(a, b) = tick() \n Box = { public Saved = Capture(F(tick(), 2)).Arguments } \n  \n a, b = Box.Saved \n a, b, tick()
def case_decon_argument_view_stored_in_a_member : Expr :=
  .algorithmExpr (alg [] [] [privateProp "Box" (alg [] [] [publicProp "Saved" (alg [] [] [] [(.dotCall (.call (.resolve "Capture") [(.call (.resolve "F") [(.call (.resolve "tick") []), .num 2])]) "Arguments" none)])] []), privateProp "$deconstruct$0" (alg [] [] [] [(.dotCall (.resolve "Box") "Saved" none)]), privateProp "a" (alg [] [] [] [(.call (.algorithmExpr (algWithParameterPatterns [.unpacking [.capture { name := "a" }, .capture { name := "b" }]] [] [] [.param "a"])) [.resolve "$deconstruct$0"])]), privateProp "b" (alg [] [] [] [(.call (.algorithmExpr (algWithParameterPatterns [.unpacking [.capture { name := "a" }, .capture { name := "b" }]] [] [] [.param "b"])) [.resolve "$deconstruct$0"])]), privateProp "Capture" (algWithParameters [{ name := "op", kind := .metaRef }] [] [] [.param "op"]), privateProp "F" (alg ["a", "b"] [] [] [(.call (.resolve "tick") [])])] [.resolve "a", .resolve "b", (.call (.resolve "tick") [])])
#guard obs case_decon_argument_view_stored_in_a_member == "ok raw=S[1, 2, 2] n=3"

-- root-input-earlier-failing-row-wins [errors]: A = x + 1 \n 1 / 0 \n A + 0
def case_root_input_earlier_failing_row_wins : Expr :=
  .algorithmExpr (alg ["x"] [] [privateProp "A" (alg ["x"] [] [] [(.binary .add (.param "x") (.num 1))])] [(.binary .div (.num 1) (.num 0)), (.binary .add (.call (.resolve "A") [.param "x"]) (.num 0))])
#guard obs (withRootRows case_root_input_earlier_failing_row_wins [[], ["x"]]) == "err div0"

#guard errorObs (withRootRows case_root_input_earlier_failing_row_wins [[], ["x"]]) == .matched (some { kind := "div0", names := [], counts := [] })
-- root-input-stops-at-the-requiring-row [errors]: A = x + 1 \n A + 0 \n 1 / 0
def case_root_input_stops_at_the_requiring_row : Expr :=
  .algorithmExpr (alg ["x"] [] [privateProp "A" (alg ["x"] [] [] [(.binary .add (.param "x") (.num 1))])] [(.binary .add (.call (.resolve "A") [.param "x"]) (.num 0)), (.binary .div (.num 1) (.num 0))])
#guard obs (withRootRows case_root_input_stops_at_the_requiring_row [["x"], []]) == "err unresolvedImplicitParams"

#guard errorObs (withRootRows case_root_input_stops_at_the_requiring_row [["x"], []]) == .matched (some { kind := "unresolvedImplicitParams", names := ["x"], counts := [] })
-- root-input-rows-report-their-own-inputs [errors]: x + 1 \n y + 2
def case_root_input_rows_report_their_own_inputs : Expr :=
  .algorithmExpr (alg ["x", "y"] [] [] [(.binary .add (.param "x") (.num 1)), (.binary .add (.param "y") (.num 2))])
#guard obs (withRootRows case_root_input_rows_report_their_own_inputs [["x"], ["y"]]) == "err unresolvedImplicitParams"

#guard errorObs (withRootRows case_root_input_rows_report_their_own_inputs [["x"], ["y"]]) == .matched (some { kind := "unresolvedImplicitParams", names := ["x"], counts := [] })
-- root-input-lifted-rows-report-their-own-inputs [errors]: A = x + 1 \n B = y + 2 \n B + 0 \n A + 0
def case_root_input_lifted_rows_report_their_own_inputs : Expr :=
  .algorithmExpr (alg ["y", "x"] [] [privateProp "A" (alg ["x"] [] [] [(.binary .add (.param "x") (.num 1))]), privateProp "B" (alg ["y"] [] [] [(.binary .add (.param "y") (.num 2))])] [(.binary .add (.call (.resolve "B") [.param "y"]) (.num 0)), (.binary .add (.call (.resolve "A") [.param "x"]) (.num 0))])
#guard obs (withRootRows case_root_input_lifted_rows_report_their_own_inputs [["y"], ["x"]]) == "err unresolvedImplicitParams"

#guard errorObs (withRootRows case_root_input_lifted_rows_report_their_own_inputs [["y"], ["x"]]) == .matched (some { kind := "unresolvedImplicitParams", names := ["y"], counts := [] })
-- root-input-row-names-every-input-it-requires [errors]: K = a - b \n 1 + 1 \n K + 0
def case_root_input_row_names_every_input_it_requires : Expr :=
  .algorithmExpr (alg ["a", "b"] [] [privateProp "K" (alg ["a", "b"] [] [] [(.binary .sub (.param "a") (.param "b"))])] [(.binary .add (.num 1) (.num 1)), (.binary .add (.call (.resolve "K") [.param "a", .param "b"]) (.num 0))])
#guard obs (withRootRows case_root_input_row_names_every_input_it_requires [[], ["a", "b"]]) == "err unresolvedImplicitParams"

#guard errorObs (withRootRows case_root_input_row_names_every_input_it_requires [[], ["a", "b"]]) == .matched (some { kind := "unresolvedImplicitParams", names := ["a", "b"], counts := [] })
-- root-input-row-is-refused-on-entry [errors]: (1 / 0) + x
def case_root_input_row_is_refused_on_entry : Expr :=
  .algorithmExpr (alg ["x"] [] [] [(.binary .add (.binary .div (.num 1) (.num 0)) (.param "x"))])
#guard obs (withRootRows case_root_input_row_is_refused_on_entry [["x"]]) == "err unresolvedImplicitParams"

#guard errorObs (withRootRows case_root_input_row_is_refused_on_entry [["x"]]) == .matched (some { kind := "unresolvedImplicitParams", names := ["x"], counts := [] })
-- root-input-bare-callable-row-keeps-its-arity-error [errors]: A = x + 1 \n 1 + 1 \n A
def case_root_input_bare_callable_row_keeps_its_arity_error : Expr :=
  .algorithmExpr (alg [] [] [privateProp "A" (alg ["x"] [] [] [(.binary .add (.param "x") (.num 1))])] [(.binary .add (.num 1) (.num 1)), .resolve "A"])
#guard obs case_root_input_bare_callable_row_keeps_its_arity_error == "err arity"

#guard errorObs case_root_input_bare_callable_row_keeps_its_arity_error == .matched (some { kind := "arity", names := [], counts := [1, 0] })
-- root-input-formula-lifting-still-supplies-inputs [name-resolution]: A = x + 1 \n B = A + 0 \n B(4)
def case_root_input_formula_lifting_still_supplies_inputs : Expr :=
  .algorithmExpr (alg [] [] [privateProp "A" (alg ["x"] [] [] [(.binary .add (.param "x") (.num 1))]), privateProp "B" (alg ["x"] [] [] [(.binary .add (.call (.resolve "A") [.param "x"]) (.num 0))])] [(.call (.resolve "B") [.num 4])])
#guard obs case_root_input_formula_lifting_still_supplies_inputs == "ok raw=5 n=1"

-- root-input-captured-by-a-declaration-is-required-by-its-reader [errors]: A = x + 1 \n A \n 1 / 0 \n x
def case_root_input_captured_by_a_declaration_is_required_by_its_reader : Expr :=
  .algorithmExpr (alg ["x"] [] [{ (privateLocalProp "A" (.localCapturedAncestorParams ["x"]) (alg [] [] [] [(.binary .add (.param "x") (.num 1))])) with requiredOwnerDepths := some [("x", some 0)] }] [.resolve "A", (.binary .div (.num 1) (.num 0)), .param "x"])
#guard obs (withRootRows case_root_input_captured_by_a_declaration_is_required_by_its_reader [["x"], [], ["x"]]) == "err unresolvedImplicitParams"

#guard errorObs (withRootRows case_root_input_captured_by_a_declaration_is_required_by_its_reader [["x"], [], ["x"]]) == .matched (some { kind := "unresolvedImplicitParams", names := ["x"], counts := [] })
-- root-input-deconstruction-target-requires-its-source-inputs [deconstruction]: left, right = x \n left \n 1 / 0
def case_root_input_deconstruction_target_requires_its_source_inputs : Expr :=
  .algorithmExpr (alg ["x"] [] [{ (privateLocalProp "$deconstruct$0" (.localCapturedAncestorParams ["x"]) (alg [] [] [] [.param "x"])) with requiredOwnerDepths := some [("x", some 0)] }, { (privateLocalProp "left" (.localCapturedAncestorParams ["x"]) (alg [] [] [] [(.call (.algorithmExpr (algWithParameterPatterns [.unpacking [.capture { name := "left" }, .capture { name := "right" }]] [] [] [.param "left"])) [.resolve "$deconstruct$0"])])) with requiredOwnerDepths := some [("x", some 0)] }, { (privateLocalProp "right" (.localCapturedAncestorParams ["x"]) (alg [] [] [] [(.call (.algorithmExpr (algWithParameterPatterns [.unpacking [.capture { name := "left" }, .capture { name := "right" }]] [] [] [.param "right"])) [.resolve "$deconstruct$0"])])) with requiredOwnerDepths := some [("x", some 0)] }] [.resolve "left", (.binary .div (.num 1) (.num 0))])
#guard obs (withRootRows case_root_input_deconstruction_target_requires_its_source_inputs [["x"], []]) == "err unresolvedImplicitParams"

#guard errorObs (withRootRows case_root_input_deconstruction_target_requires_its_source_inputs [["x"], []]) == .matched (some { kind := "unresolvedImplicitParams", names := ["x"], counts := [] })
-- root-input-nested-parameter-is-not-a-root-input [name-resolution]: F(x) = x + 1 \n G = { y + 1 } \n F(2), G(3) \n 1 / 0 \n x
def case_root_input_nested_parameter_is_not_a_root_input : Expr :=
  .algorithmExpr (alg ["x"] [] [privateProp "G" (alg ["y"] [] [] [(.binary .add (.param "y") (.num 1))]), privateProp "F" (alg ["x"] [] [] [(.binary .add (.param "x") (.num 1))])] [(.call (.resolve "F") [.num 2]), (.call (.resolve "G") [.num 3]), (.binary .div (.num 1) (.num 0)), .param "x"])
#guard obs (withRootRows case_root_input_nested_parameter_is_not_a_root_input [[], [], [], ["x"]]) == "err div0"

#guard errorObs (withRootRows case_root_input_nested_parameter_is_not_a_root_input [[], [], [], ["x"]]) == .matched (some { kind := "div0", names := [], counts := [] })
-- root-input-spread-rows-are-ordered-like-other-rows [empty-visible-vs-spread]: Pair = 1, 2 \n Empty = () \n Empty* \n Pair* \n x
def case_root_input_spread_rows_are_ordered_like_other_rows : Expr :=
  .algorithmExpr (alg ["x"] [] [privateProp "Pair" (alg [] [] [] [.num 1, .num 2]), privateProp "Empty" (alg [] [] [] [.emptySequence])] [(.sequenceSpread (.resolve "Empty")), (.sequenceSpread (.resolve "Pair")), .param "x"])
#guard obs (withRootRows case_root_input_spread_rows_are_ordered_like_other_rows [[], [], ["x"]]) == "err unresolvedImplicitParams"

#guard errorObs (withRootRows case_root_input_spread_rows_are_ordered_like_other_rows [[], [], ["x"]]) == .matched (some { kind := "unresolvedImplicitParams", names := ["x"], counts := [] })
-- root-input-no-output-row-requires-is-reported-first [deconstruction]: left, right = x \n 1 / 0
def case_root_input_no_output_row_requires_is_reported_first : Expr :=
  .algorithmExpr (alg ["x"] [] [{ (privateLocalProp "$deconstruct$0" (.localCapturedAncestorParams ["x"]) (alg [] [] [] [.param "x"])) with requiredOwnerDepths := some [("x", some 0)] }, { (privateLocalProp "left" (.localCapturedAncestorParams ["x"]) (alg [] [] [] [(.call (.algorithmExpr (algWithParameterPatterns [.unpacking [.capture { name := "left" }, .capture { name := "right" }]] [] [] [.param "left"])) [.resolve "$deconstruct$0"])])) with requiredOwnerDepths := some [("x", some 0)] }, { (privateLocalProp "right" (.localCapturedAncestorParams ["x"]) (alg [] [] [] [(.call (.algorithmExpr (algWithParameterPatterns [.unpacking [.capture { name := "left" }, .capture { name := "right" }]] [] [] [.param "right"])) [.resolve "$deconstruct$0"])])) with requiredOwnerDepths := some [("x", some 0)] }] [(.binary .div (.num 1) (.num 0))])
#guard obs case_root_input_no_output_row_requires_is_reported_first == "err unresolvedImplicitParams"

#guard errorObs case_root_input_no_output_row_requires_is_reported_first == .matched (some { kind := "unresolvedImplicitParams", names := ["x"], counts := [] })
-- capitalized-load-is-an-ordinary-name [name-resolution]: Load(x) = x + 1 \n Load(2)
def case_capitalized_load_is_an_ordinary_name : Expr :=
  .algorithmExpr (alg [] [] [privateProp "Load" (alg ["x"] [] [] [(.binary .add (.param "x") (.num 1))])] [(.call (.resolve "Load") [.num 2])])
#guard obs case_capitalized_load_is_an_ordinary_name == "ok raw=3 n=1"

-- never-passing-read-control-member-without-parameter [access-boundaries]: H(x) = { \n     public K(z) = z * 2 \n     0 \n } \n H.K(3)
def case_never_passing_read_control_member_without_parameter : Expr :=
  .algorithmExpr (alg [] [] [privateProp "H" (alg ["x"] [] [publicProp "K" (alg ["z"] [] [] [(.binary .mul (.param "z") (.num 2))])] [.num 0])] [(.dotCall (.resolve "H") "K" (some [.num 3]))])
#guard obs case_never_passing_read_control_member_without_parameter == "ok raw=6 n=1"

-- never-passing-read-control-read-inside-owner [access-boundaries]: G(x) = { \n     public F(z) = z + x \n     G.F(1) \n } \n G(5)
def case_never_passing_read_control_read_inside_owner : Expr :=
  .algorithmExpr (alg [] [] [privateProp "G" (alg ["x"] [] [{ (publicLocalProp "F" (.localCapturedAncestorParams ["x"]) (alg ["z"] [] [] [(.binary .add (.param "z") (.param "x"))])) with requiredOwnerDepths := some [("x", some 0)] }] [(.dotCall (.resolve "G") "F" (some [.num 1]))])] [(.call (.resolve "G") [.num 5])])
#guard obs case_never_passing_read_control_read_inside_owner == "ok raw=6 n=1"

-- never-passing-read-control-runtime-receiver [access-boundaries]: G(x) = { \n     public F(z) = z + x \n     0 \n } \n Use(y) = y.F(1) \n Use(G)
def case_never_passing_read_control_runtime_receiver : Expr :=
  .algorithmExpr (alg [] [] [privateProp "G" (alg ["x"] [] [{ (publicLocalProp "F" (.localCapturedAncestorParams ["x"]) (alg ["z"] [] [] [(.binary .add (.param "z") (.param "x"))])) with requiredOwnerDepths := some [("x", some 0)] }] [.num 0]), privateProp "Use" (alg ["y"] [] [] [(.dotCall (.param "y") "F" (some [.num 1]))])] [(.call (.resolve "Use") [.resolve "G"])])
#guard obs case_never_passing_read_control_runtime_receiver == "err localOnlyProperty"

-- never-passing-read-open-target-step-inside-owner [access-boundaries]: G(x) = { \n     public Sub = { \n         public Q = 1 \n         x \n     } \n     B = { \n         open G.Sub \n         Q \n     } \n     B \n } \n G(5)
def case_never_passing_read_open_target_step_inside_owner : Expr :=
  .algorithmExpr (alg [] [] [privateProp "G" (alg ["x"] [] [{ (publicLocalProp "Sub" (.localCapturedAncestorParams ["x"]) (.alias none [] [publicProp "Q" (alg [] [] [] [.num 1])] (.param "x") none false)) with requiredOwnerDepths := some [("x", some 0)] }, { (privateLocalProp "B" (.localCapturedAncestorParams ["x"]) (.alias none [(.dotCall (.resolve "G") "Sub" none)] [] (.resolve "Q") none false)) with requiredOwnerDepths := some [("x", some 0)] }] [.resolve "B"])] [(.call (.resolve "G") [.num 5])])
#guard obs case_never_passing_read_open_target_step_inside_owner == "ok raw=1 n=1"

-- never-passing-read-opened-name-inside-owner [access-boundaries]: open F.Box \n F(y) = { \n     public Box = { \n         public R = y \n         0 \n     } \n     R + 1 \n } \n F(4)
def case_never_passing_read_opened_name_inside_owner : Expr :=
  .algorithmExpr (alg [] [(.dotCall (.resolve "F") "Box" none)] [privateProp "F" (alg ["y"] [] [publicProp "Box" (alg [] [] [{ (publicLocalProp "R" (.localCapturedAncestorParams ["y"]) (.alias none [] [] (.param "y"))) with requiredOwnerDepths := some [("y", some 1)] }] [.num 0])] [(.binary .add (.resolve "R") (.num 1))])] [(.call (.resolve "F") [.num 4])])
#guard obs case_never_passing_read_opened_name_inside_owner == "ok raw=5 n=1"

-- never-passing-read-in-deconstruction-source-inside-owner [access-boundaries]: G(x) = { \n     public F(z) = z + x \n     a, b = G.F(1), 2 \n     a \n } \n G(5)
def case_never_passing_read_in_deconstruction_source_inside_owner : Expr :=
  .algorithmExpr (alg [] [] [privateProp "G" (alg ["x"] [] [{ (privateLocalProp "$deconstruct$0" (.localCapturedAncestorParams ["x"]) (alg [] [] [] [(.dotCall (.resolve "G") "F" (some [.num 1])), .num 2])) with requiredOwnerDepths := some [("x", some 0)] }, { (privateLocalProp "a" (.localCapturedAncestorParams ["x"]) (alg [] [] [] [(.call (.algorithmExpr (algWithParameterPatterns [.unpacking [.capture { name := "a" }, .capture { name := "b" }]] [] [] [.param "a"])) [.resolve "$deconstruct$0"])])) with requiredOwnerDepths := some [("x", some 0)] }, { (privateLocalProp "b" (.localCapturedAncestorParams ["x"]) (alg [] [] [] [(.call (.algorithmExpr (algWithParameterPatterns [.unpacking [.capture { name := "a" }, .capture { name := "b" }]] [] [] [.param "b"])) [.resolve "$deconstruct$0"])])) with requiredOwnerDepths := some [("x", some 0)] }, { (publicLocalProp "F" (.localCapturedAncestorParams ["x"]) (alg ["z"] [] [] [(.binary .add (.param "z") (.param "x"))])) with requiredOwnerDepths := some [("x", some 0)] }] [.resolve "a"])] [(.call (.resolve "G") [.num 5])])
#guard obs case_never_passing_read_in_deconstruction_source_inside_owner == "ok raw=6 n=1"

-- never-passing-read-in-member-body-inside-owner [access-boundaries]: G(x) = { \n     public F(z) = z + x \n     public Box = { \n         public R = G.F(1) \n     } \n     Box.R \n } \n G(5)
def case_never_passing_read_in_member_body_inside_owner : Expr :=
  .algorithmExpr (alg [] [] [privateProp "G" (alg ["x"] [] [publicProp "Box" (alg [] [] [{ (publicLocalProp "R" (.localCapturedAncestorParams ["x"]) (alg [] [] [] [(.dotCall (.resolve "G") "F" (some [.num 1]))])) with requiredOwnerDepths := some [("x", some 1)] }] []), { (publicLocalProp "F" (.localCapturedAncestorParams ["x"]) (alg ["z"] [] [] [(.binary .add (.param "z") (.param "x"))])) with requiredOwnerDepths := some [("x", some 0)] }] [(.dotCall (.resolve "Box") "R" none)])] [(.call (.resolve "G") [.num 5])])
#guard obs case_never_passing_read_in_member_body_inside_owner == "ok raw=6 n=1"

-- 834 canonical Lean-guarded specification cases.

/--
Machine-checked Lean-guarded partition count: the id list is built by the
same loop that emits the guards above, while the expected total is computed
independently from the corpus partition, so a generation bug fails `lake build`.
-/
def specCaseIds : List String := [
  "need-selected-signature-payload",
  "need-variadic-minimum-payload",
  "need-closed-core-demand-is-runtime",
  "need-unused-ordinary-argument",
  "need-unused-collector-slice",
  "need-forwarding-preserves-unused-cell",
  "need-collector-forwarding-preserves-unused-slice",
  "need-ordinary-conditional-selects-one-cell",
  "need-family-shares-failed-attempt-value",
  "need-first-loop-step-can-ignore-initial",
  "need-closed-demand-can-remain-unused",
  "need-wrong-arity-precedes-cell-demand",
  "need-explicit-spread-precedes-arity",
  "need-collector-demand-materializes-whole-slice",
  "need-callable-projection-does-not-force-value",
  "need-demand-order-decides-the-first-failure",
  "need-wrapper-keeps-builtin-if-selection",
  "need-container-call-checks-cardinality-first",
  "need-collection-builtin-demands-its-collection-first",
  "need-dot-receiver-is-a-supplied-computation",
  "need-dot-receiver-follows-callee-demand-order",
  "need-family-binder-keeps-the-callable",
  "need-deconstruction-runs-on-first-target-demand",
  "collector-alias-keeps-known-slice",
  "collector-alias-keeps-callable-elements",
  "collector-alias-demand-raises-the-element-failure",
  "collector-carrier-spread-is-arbitrary",
  "collector-reference-argument-keeps-known-slice",
  "collector-reference-argument-is-one-argument",
  "collector-reference-argument-keeps-callable-elements",
  "collector-reference-argument-arity-precedes-elements",
  "collector-reference-argument-carrier-stays-arbitrary",
  "selective-collector-count-reads-positions",
  "selective-collector-selection-demands-selected-positions",
  "selective-collector-first-selects-one-element",
  "selective-collector-take-demands-its-prefix",
  "selective-collector-take-needs-the-prefix-element",
  "selective-collector-effects-follow-first-demand",
  "selective-collector-reads-through-a-transparent-reference",
  "selective-collector-whole-value-stays-eager",
  "selective-collector-written-list-stays-eager",
  "selective-collector-carrier-stays-eager",
  "collector-member-path-keeps-known-slice",
  "collector-member-path-keeps-callable-elements",
  "collector-member-path-demand-raises-the-element-failure",
  "collector-member-nontransparent-spread-is-arbitrary",
  "collected-callable-survives-explicit-respread",
  "first-program",
  "boolean-values-and-equality",
  "boolean-predicates-and-patterns",
  "boolean-loop-state-transition",
  "boolean-predicate-rejects-visible-empty",
  "logical-and-or-short-circuit",
  "logical-short-circuit-skips-effects",
  "logical-left-operand-is-judged-first",
  "xor-binds-between-or-and-and",
  "power-unary-precedence",
  "not-binds-below-comparisons",
  "comparison-chains-compare-adjacent-pairs",
  "comparison-chain-boolean-and-arithmetic-operands",
  "comparison-chain-is-eager-after-false",
  "integer-division-truncates",
  "integer-division-exact-quotient",
  "property-access-and-call",
  "output-is-ordinary-property",
  "empty-literal",
  "empty-wrapped",
  "empty-wrapped-twice",
  "singleton-paren",
  "singleton-paren-deep",
  "empty-eq-family",
  "empty-capture",
  "supply-three-rows",
  "value-three-items",
  "capture-supply",
  "capture-supply-spread",
  "call-reentry-identity",
  "call-value-boundary",
  "loop-result-is-one-value",
  "loop-step-patterns-only-bind",
  "loop-nested-step-row-is-one-slot",
  "loop-step-clause-family",
  "loop-step-family-while",
  "loop-while-condition-first-skips-transition",
  "loop-while-condition-first-trailing-empty-spread",
  "loop-while-condition-first-row-granular",
  "loop-step-family-multi-slot",
  "loop-step-builtin-is-one-row-wrapper",
  "loop-step-builtin-empty-result-is-one-slot",
  "loop-step-alias-follows-target",
  "loop-step-value-is-rejected",
  "loop-step-zero-iterations-never-projects",
  "loop-step-runtime-alias-callee-setup-projects-nothing",
  "loop-step-runtime-alias-member-route-setup-projects-nothing",
  "loop-step-runtime-alias-callee-projects-when-the-step-runs",
  "loop-step-extension-runtime-alias-projects-when-the-step-runs",
  "loop-step-inline-algorithm-setup-projects-nothing",
  "loop-step-inline-algorithm-projects-when-the-step-runs",
  "loop-step-inline-algorithm-failing-receiver-fails-at-the-first-iteration",
  "loop-step-member-check-runtime-receiver-dotted-zero-iterations",
  "loop-step-member-check-runtime-receiver-grouped-zero-iterations",
  "loop-step-member-check-runtime-receiver-dotted-one-iteration",
  "loop-step-member-check-runtime-receiver-grouped-one-iteration",
  "loop-step-member-check-runtime-receiver-dotted-counted",
  "loop-step-member-check-runtime-receiver-grouped-counted",
  "loop-step-algorithm-member-check-runtime-receiver-dotted-zero-iterations",
  "loop-step-algorithm-member-check-runtime-receiver-grouped-zero-iterations",
  "loop-step-algorithm-member-check-runtime-receiver-dotted-one-iteration",
  "loop-step-algorithm-member-check-runtime-receiver-grouped-one-iteration",
  "loop-step-algorithm-member-check-runtime-receiver-dotted-counted",
  "loop-step-algorithm-member-check-runtime-receiver-grouped-counted",
  "loop-step-algorithm-member-admission-waits-for-the-first-iteration",
  "loop-step-member-selection-reads-a-runtime-receiver-at-the-setup",
  "loop-step-grouped-member-step-reads-its-receiver-at-the-first-iteration",
  "loop-step-grouped-algorithm-step-reads-its-receiver-at-the-first-iteration",
  "loop-step-member-access-is-checked-at-the-first-iteration-zero-iterations",
  "loop-step-member-access-is-checked-at-the-first-iteration-one-iteration",
  "loop-step-member-access-is-checked-at-the-first-iteration-counted",
  "loop-step-extension-route-starts-from-the-receiver-zero-iterations",
  "loop-step-extension-route-starts-from-the-receiver-two-iterations",
  "loop-step-runtime-receiver-extension-zero-iterations",
  "loop-step-runtime-receiver-extension-one-iteration",
  "loop-step-runtime-receiver-grouped-extension-zero-iterations",
  "loop-step-runtime-receiver-unknown-name-zero-iterations",
  "loop-step-runtime-receiver-unknown-name-one-iteration",
  "loop-step-alias-of-runtime-alias-selects-the-declared-member",
  "loop-step-alias-of-runtime-alias-calls-the-declared-member",
  "loop-step-family-no-match-is-ordinary",
  "loop-step-lazy-builtin-roles",
  "loop-step-builtin-argument-blame",
  "loop-meta-plain-and-dot",
  "loop-meta-no-implicit-provenance",
  "loop-meta-zero-state",
  "loop-meta-spread-before-count",
  "loop-meta-qualified-step",
  "loop-meta-exact-arity",
  "loop-meta-forwarding",
  "property-value-boundary",
  "spread-capture-count",
  "repeated-spread-fixed-point",
  "repeated-spread-singleton-opens",
  "scalar-spread-neutral",
  "select-spread-vs-capture-select",
  "fixed-call-preserves-boundaries",
  "spread-fills-remaining-slots",
  "empty-count-one-arg",
  "empty-count-two-args",
  "fixed-empty-arg-visible",
  "fixed-empty-spread-zero-items",
  "variadic-empty-arg-vs-spread",
  "spread-empty-in-sequence",
  "empty-visible-in-sequence",
  "empty-visible-at-root",
  "spread-pair-collector-binder-and-pattern",
  "decon-pair",
  "decon-rhs-implicit-parameter",
  "decon-rhs-brace-scope",
  "decon-rhs-lifted-parameter-order",
  "decon-collecting-tail",
  "decon-collecting-head",
  "decon-collecting-middle",
  "decon-empty-collecting",
  "decon-arity-under",
  "decon-arity-over",
  "decon-unpacks-stored-value",
  "decon-named-spread-intermediate-binds-its-element",
  "decon-list-spread-binds-each-whole-item",
  "decon-tutorial-full",
  "decon-lone-collecting",
  "variadic-grouped-and-spread",
  "variadic-siblings-preserved",
  "variadic-capture-collects-list",
  "variadic-forwarding-list-spread",
  "implicit-forwarding-source-kind",
  "variadic-receiver-distinction",
  "dot-receiver-passes-a-value",
  "values-stay-values",
  "callback-element-is-one-argument",
  "parentheses-group-syntax",
  "mixed-collecting-parameter",
  "mixed-front-back-family",
  "collecting-minimum-arity",
  "variadic-grouped-vs-spread",
  "variadic-nested-not-flattened",
  "supply-vs-value-patterns",
  "list-patterns-cover-every-cardinality",
  "nested-structural-patterns-keep-their-kind",
  "structural-patterns-open-only-their-own-kind",
  "binding-failure-outranks-repeated-name-conflict",
  "repeated-name-binding-is-order-independent",
  "repeated-name-is-a-constraint-not-a-merge",
  "repeated-equal-values-require-one-callable-identity",
  "empty-list-pattern-counts-all-filter-matches",
  "forwarding-single-collector-by-shape",
  "forwarding-grouped-collector-by-the-same-name",
  "forwarding-grouped-collector-by-an-explicit-call",
  "forwarding-grouped-collector-from-an-enclosing-binding",
  "forwarding-grouped-collector-takes-a-fixed-binding-whole",
  "forwarding-grouped-collector-own-binding-is-nearest",
  "forwarding-grouped-collector-property-is-never-a-source",
  "forwarding-grouped-collector-into-an-inferring-body",
  "implicit-forwarding-is-by-binding-name",
  "formula-lifting-is-one-law-for-every-callable",
  "formula-lifting-follows-the-consumers-role",
  "root-row-block-head-is-elaborated",
  "repeated-name-wrapper-keeps-independent-arguments",
  "implicit-forwarding-preserves-structural-kind",
  "alias-forwarding-and-explicit-call",
  "alias-structural-forwarding-and-written-call",
  "alias-preserves-the-callee-signature",
  "inline-alias-value-demand-is-the-target-contract",
  "inline-formula-block-keeps-unresolved-implicit-params",
  "alias-of-a-builtin-is-the-builtin",
  "alias-of-a-clause-family-dispatches-as-the-family",
  "alias-arguments-take-the-targets-roles",
  "alias-is-the-targets-callable",
  "reference-members-are-the-targets-carrier-members-its-own",
  "reference-and-carrier-transport-the-whole-definition",
  "repeated-name-matches-definitions-by-identity",
  "open-through-a-reference-opens-the-target",
  "member-path-alias-is-a-member-reference",
  "bare-forwarding-keeps-each-parameter-kind",
  "written-call-infers-its-written-names",
  "repeated-callable-success-preserves-both-channels",
  "repeated-genuine-aliases-preserve-complete-binding",
  "repeated-callable-identity-includes-captured-activation",
  "repeated-dot-results-have-distinct-wrapper-identities",
  "repeated-forwarded-dot-wrapper-keeps-identity",
  "collecting-pattern-list-merges-after-the-collector",
  "redundant-call-parens-canonical",
  "call-spread-into-conditional-clauses",
  "patterned-user-call-is-one-value-boundary",
  "conditional-one-element-list-pattern",
  "conditional-sequence-pattern-matches-sequence-values-only",
  "empty-structural-patterns-are-distinct-heads",
  "conditional-clause-pair-is-one-output-row",
  "conditional-clause-head-rejects-extra-arguments",
  "call-spread-dispatches-before-clause-selection",
  "call-spread-into-patterned-callee",
  "family-list-pattern-collects-tail",
  "literal-clause-sequence-pattern-collects-between-fixed-positions",
  "family-collecting-heads-fixed-and-collecting-are-distinct",
  "family-nested-collector-fallback-and-demand",
  "family-nested-collector-forwards-the-whole-slot",
  "wrapped-pair-collapses",
  "pair-of-pairs-preserved",
  "pair-then-empty-preserved",
  "spread-splices-into-sequence",
  "spread-empty-between-siblings",
  "root-spread-beside-slot",
  "root-spread-then-value-slot",
  "spread-slots-capture",
  "spread-one-level-only",
  "captured-supply-of-one-item-is-that-item",
  "collecting-parameter-receives-a-list-at-every-length",
  "one-row-capture-is-the-row-and-a-list-keeps-it",
  "dot-access-value-boundary",
  "open-local-only-through-capture-row",
  "open-self-contained-beside-same-named-sibling",
  "zero-param-block-higher-order",
  "dot-member-higher-order-parameter",
  "dot-member-fallback-implicit-signature",
  "grace-dot-higher-order-implicit",
  "grace-dot-keeps-structural-precedence",
  "dot-member-fallback-in-closed-parameter-list",
  "dot-fallback-on-known-receiver-stays-valid",
  "dot-string-declared-member-wins",
  "dot-string-intrinsic-on-structural-miss",
  "grouped-structural-callee-is-the-member",
  "grouped-zero-arg-member-call-is-fresh",
  "computed-dot-callee-is-not-callable",
  "closed-list-may-fallback-name-is-runtime",
  "dot-algorithm-selects-the-declared-member",
  "dot-algorithm-miss-takes-the-callee-of-a-call-reference",
  "dot-algorithm-miss-on-a-value-is-not-the-extension",
  "dot-algorithm-callee-then-extension",
  "dot-ordinary-name-miss-takes-the-extension",
  "open-local-only-member-inside-owner",
  "open-local-only-member-read-by-inferring-sibling",
  "open-block-headed-reference-keeps-requirement",
  "dot-exported-inline-block-head-member",
  "dot-exported-value-only-reference",
  "open-exported-runtime-reference",
  "dot-path-fallback-edges-charge-their-callee",
  "dot-path-fallback-edges-inline-block-head",
  "deconstruction-source-inline-block-member",
  "open-two-spellings-one-provider",
  "ambiguous-open-unused-overlap-is-valid",
  "dot-chain-structural-member-beats-extension",
  "dot-chain-extension-fallback-composes",
  "dot-chain-nested-structural-members",
  "capture-suppresses-higher-order-identity",
  "capture-suppresses-structural-members",
  "output-dotted-access-ordinary",
  "dot-call-structural-member-is-not-a-lexical-rewrite",
  "visibility-private-member-is-structural-not-exported",
  "property-call-boundary",
  "builtin-result-reentry",
  "zero-arg-access-of-parametrized",
  "unused-open-reference-keeps-member-exported",
  "take-prefix",
  "take-single-survivor",
  "take-zero-empty",
  "skip-prefix",
  "filter-keeps-matching",
  "filter-single-survivor",
  "filter-none-empty",
  "map-transforms-items",
  "map-single-item",
  "map-pair-callback",
  "clause-family-multirow-callback-is-one-value",
  "clause-family-multirow-reduce-step-is-one-value",
  "clause-family-callback-single-value-accepted",
  "callback-result-is-the-ordinary-call-result",
  "lazy-list-selection-reads-only-the-selected-position",
  "lazy-map-runs-its-mapper-only-for-the-positions-read",
  "lazy-filter-discovers-only-the-matches-it-needs",
  "lazy-list-positions-are-shared-and-follow-demand-order",
  "lazy-list-run-output-is-read-after-it-is-assembled",
  "lazy-take-validates-its-count-before-any-position",
  "lazy-list-pattern-checks-cardinality-before-its-fields",
  "lazy-list-equality-reads-both-operands-whole",
  "lazy-list-holding-itself-is-a-demand-cycle-when-read-whole",
  "reduce-accumulators-are-evaluated-on-demand",
  "reduce-demands-only-the-steps-it-needs",
  "reduce-effects-follow-accumulator-demand",
  "reduce-empty-collection-demands-initial-once",
  "map-reads-each-source-position-before-its-transform",
  "expanded-map-calls-may-skip-indexed-arguments",
  "map-identity-preserves-empty-elements",
  "reduce-accumulator-may-be-empty",
  "callback-variadic-collects",
  "callback-mixed-variadic-rows",
  "callback-nested-pattern-binds-like-call",
  "forwarded-callable-keeps-its-algorithm-channel",
  "builtin-call-assembly-respects-argument-roles",
  "distinct-preserves-first",
  "distinct-structural-pairs",
  "take-family-tutorial",
  "distinct-family-tutorial",
  "spread-one-level-family",
  "distinct-empties-collapse",
  "order-sorts-atoms",
  "range-inclusive",
  "range-single-value",
  "spread-arguments-keep-written-order",
  "atoms-recursive-flatten",
  "atoms-exact-list-result",
  "atoms-list-traversal",
  "atoms-mixed-traversal",
  "atoms-list-composition",
  "atoms-no-truthiness",
  "sum-of-range-collection",
  "count-family",
  "count-scalar-and-string",
  "count-dotcount-agree",
  "if-value-boundary",
  "builtin-fixed-collection-arity",
  "reduce-accumulates-value",
  "reduce-empty-initial-is-one-value",
  "contains-reads-nested-elements-before-item",
  "contains-nested-element-error-before-item",
  "contains-empty-still-reads-item",
  "distinct-count-reads-single-element-whole",
  "eq-structural-nested",
  "index-selects-atom",
  "index-selects-one-value",
  "selection-forms-agree",
  "index-nested-stays-intact",
  "index-empty-item-visible",
  "index-out-of-range",
  "variadic-selection-several-values",
  "variadic-selection-keeps-empty-values",
  "variadic-selection-spread-forms-before-selection",
  "variadic-selection-shares-the-positional-view",
  "variadic-selection-bracket-on-a-later-line-is-a-list",
  "variadic-selection-has-no-callable-identity",
  "negative-index-selects-no-position",
  "index-captured-requality",
  "output-rows-interleave-definitions",
  "trailing-comma-continues-line",
  "star-before-operand-row-is-multiplication",
  "star-before-declaration-or-boundary-is-spread",
  "line-final-star-in-definition-continues",
  "grace-in-branch-nested-block-belongs-to-the-block",
  "grace-saturation-is-valid",
  "grace-weights-accumulate",
  "grace-front-first-movement",
  "grace-prefix-marker-led-row",
  "adjacency-call-across-space",
  "multiline-call-open-delimiter",
  "newline-grammar-priority-continuation",
  "line-final-star-attached-at-eof-is-spread",
  "newline-ends-property-body",
  "comment-does-not-change-parse",
  "spread-binds-before-list",
  "dot-chain-continuation",
  "arity-too-many-arguments",
  "missing-output-not-a-value",
  "spread-preserves-nested-missing-output",
  "missing-output-as-builtin-arg",
  "output-less-argument-is-not-an-omitted-argument",
  "argument-value-outcome-is-final",
  "scalar-op-rejects-sequence",
  "empty-sequence-is-not-an-operator-identity",
  "order-rejects-non-numeric",
  "division-by-zero",
  "invoking-slot-without-callable-is-not-an-algorithm",
  "zero-parameter-callable-in-invoking-slot-is-arity",
  "kind-errors-are-type-mismatch",
  "first-last-empty-is-bad-index",
  "aggregate-empty-is-domain-error",
  "spread-arguments-fail-left-to-right",
  "unresolved-implicit-parameter",
  "string-equality-exact",
  "string-displays-unquoted",
  "list-literal",
  "list-exactness",
  "list-vs-sequence-kind",
  "list-index-selects-element",
  "list-index-nested-element-stays-exact",
  "list-index-out-of-range",
  "list-index-builtin-results",
  "list-redundant-parens-canonicalize",
  "list-spread-capture",
  "list-spread-edges",
  "list-literal-spread-elements",
  "list-elements-preserve-boundaries",
  "list-written-slot-reifies-selection",
  "list-empty-spread-neutral",
  "list-call-boundary",
  "list-lone-deconstruction",
  "list-deconstruction-not-recursive",
  "collecting-binding-exact-list",
  "list-lone-collecting-assignment",
  "list-builtin-collection",
  "callable-argument-parameter-shadowing",
  "value-argument-parameter-shadowing",
  "value-parameter-shadowing-through-nested-scope",
  "value-binder-parameter-shadowing",
  "ancestor-callable-visible-without-same-named-parameter",
  "forwarded-parameter-leaves-an-opened-reference",
  "forwarding-reuses-a-captured-ancestor-parameter",
  "forwarding-never-supplies-a-property-an-open-or-a-builtin",
  "forwarding-reused-binding-kind-preserves-values",
  "ownership-captured-parameter-beats-outer-property",
  "ownership-nearest-enclosing-parameter-wins",
  "ownership-nearest-property-declaration-wins",
  "ownership-parameter-beats-prelude-alias",
  "ownership-parameter-beats-opened-name",
  "clause-family-nested-in-branch-body-binds-its-own-binders",
  "conditional-branch-pattern-is-a-closed-input-specification",
  "conditional-branch-inline-open-exposes-members-to-the-branch",
  "conditional-branch-inline-open-does-not-shadow-an-enclosing-open-in-sibling-branches",
  "conditional-branch-local-library-is-openable-within-the-branch",
  "builtin-callable-is-an-ordinary-prelude-binding",
  "no-arity-based-callable-selection",
  "if-composition-forms-agree",
  "if-arity-is-uniform-across-spellings",
  "if-laziness-follows-the-resolved-identity",
  "lazy-slot-demand-is-the-ordinary-zero-argument-demand",
  "lazy-slot-demand-covers-every-builtin-value-slot",
  "dot-string-receiver-is-a-zero-argument-value-demand",
  "dot-string-parameter-receiver-reports-the-written-argument",
  "zero-argument-demand-follows-actual-call-arity",
  "zero-argument-callable-name-is-read-not-lifted",
  "same-arity-user-if-keeps-user-identity",
  "parameter-named-if-carries-the-supplied-callable",
  "if-spread-builds-values-before-branch-selection",
  "dot-string-intrinsic-rejects-arguments",
  "grace-in-redundant-group-is-grace-on-the-name",
  "string-single-quoted-text-is-raw",
  "string-literal-pattern-selects-a-clause",
  "string-and-number-stay-separate-items",
  "meta-capture-invokes-the-original-call",
  "meta-capture-sees-through-forwarding-and-value",
  "meta-refuses-anything-but-a-written-call",
  "invoke-needs-its-argument-list",
  "invoke-is-not-an-extension-call",
  "call-reference-never-leaves-its-run",
  "call-reference-arguments-view",
  "arguments-spread-forwards-the-original-arguments",
  "arguments-view-is-not-a-collection",
  "arguments-is-not-an-extension-call",
  "call-reference-algorithm-projection",
  "call-reference-algorithm-loops",
  "algorithm-is-not-an-extension-call",
  "algorithm-projection-cycle",
  "runtime-alias-of-a-parameter",
  "runtime-alias-of-a-projection",
  "runtime-alias-of-a-parameter-member",
  "runtime-alias-transport-reads-the-target-members",
  "runtime-alias-namespace-of-its-own-declarations",
  "runtime-alias-failure-is-not-absence",
  "runtime-alias-cycle",
  "runtime-alias-cell-read-and-path-share-one-call",
  "runtime-alias-cell-explicit-call-is-fresh",
  "runtime-alias-cell-fresh-in-every-call",
  "runtime-alias-cell-unused-sibling-changes-nothing",
  "runtime-alias-cell-read-from-outside-after-a-call",
  "runtime-alias-map-callback-projects-when-applied",
  "runtime-alias-forwarded-callable-projects-when-called",
  "runtime-alias-algorithm-member-grouped-on-a-parameter",
  "runtime-alias-algorithm-member-alias-of-a-parameter",
  "runtime-alias-algorithm-member-grouped-through-a-runtime-alias",
  "runtime-alias-algorithm-member-dotted-through-a-runtime-alias",
  "runtime-alias-algorithm-member-alias-of-a-static-path",
  "runtime-alias-algorithm-member-alias-of-a-runtime-alias",
  "runtime-alias-member-dotted-through-a-runtime-alias",
  "runtime-alias-member-algorithm-alias-of-a-runtime-alias",
  "runtime-alias-member-alias-of-a-runtime-alias",
  "runtime-alias-member-algorithm-alias-of-a-parameter",
  "runtime-alias-member-alias-of-a-parameter",
  "runtime-alias-member-value-alias-of-a-runtime-alias",
  "runtime-alias-member-path-infers-no-parameter",
  "runtime-alias-declared-member-is-the-captured-callee",
  "runtime-alias-declared-member-after-a-projection-and-an-unused-loop",
  "inner-property-lifetime-every-call-is-fresh",
  "inner-property-lifetime-inside-and-outside-a-call",
  "inner-property-lifetime-explicit-call-from-outside",
  "inner-property-lifetime-alias-in-every-call",
  "runtime-alias-self-link-is-a-demand-cycle",
  "reference-head-resolves-in-its-own-scope",
  "reference-receiver-is-its-target-structure",
  "block-headed-reference-navigates-its-block",
  "reference-behind-a-carrier-that-reads-it-back",
  "reference-through-a-carrier-reads-the-carriers-member",
  "same-shape-references-are-distinct-bindings",
  "algorithm-member-of-a-reference-behind-a-carrier",
  "carrier-of-a-parameter-in-every-activation",
  "reference-cycle-through-an-open-is-no-alias",
  "sibling-cycle-member-path-is-read-statically",
  "open-block-member-reference-opens-its-target",
  "block-receiver-reference-member",
  "reference-cycle-only-the-final-providers-close-is-no-alias",
  "member-path-through-a-lower-cyclic-receiver-is-no-alias",
  "reference-head-is-the-parameter-its-own-scope-binds",
  "tick-counts-executions-in-the-run",
  "tick-property-is-cached-call-is-fresh",
  "tick-argument-is-one-lazy-computation",
  "tick-callable-reference-is-not-an-execution",
  "tick-meta-replay-is-fresh",
  "tick-bare-value-requires-invocation",
  "tick-argument-is-an-arity-error",
  "tick-is-an-ordinary-shadowable-binding",
  "grouped-runtime-member-value-call",
  "grouped-runtime-member-value-arity",
  "open-reference-private-member-provides-public-names",
  "open-runtime-link-provides-its-own-namespace",
  "open-of-a-link-over-a-cyclic-head-compiles-in-every-order",
  "receiver-expansion-return-through-a-reference",
  "receiver-expansion-return-through-a-reference-link",
  "receiver-expansion-return-through-a-self-member",
  "receiver-expansion-consumed-members-are-no-return",
  "open-nested-member-receivers-reach-the-written-depth",
  "dot-nested-member-receivers-reach-the-written-depth",
  "output-spread-marked-call-spreads-its-rows",
  "output-spread-argument-and-element-slots",
  "output-spread-alias-inherits-the-marker",
  "output-spread-value-positions-keep-one-value",
  "output-spread-builtin-argument-is-spread-too",
  "output-spread-not-through-a-parameter",
  "output-spread-lifted-call-spreads",
  "output-spread-loop-step-through-a-wrapper",
  "output-spread-marked-call-as-loop-receiver",
  "output-spread-zero-parameter-only-explicit-calls",
  "output-spread-argument-runs-at-formation",
  "output-spread-opens-one-level",
  "output-spread-receiver-edge-is-the-lowered-call",
  "output-spread-lifted-call-ends-known-positions",
  "output-spread-reference-certainly-read",
  "output-spread-property-captures-range-items",
  "exposure-shape-member-dot-path-row-capture-inside",
  "exposure-shape-member-dot-path-member-capture-inside",
  "exposure-shape-member-dotted-open-row-capture-inside",
  "exposure-shape-member-dotted-open-member-capture-inside",
  "exposure-shape-member-open-of-reference-row-capture-inside",
  "exposure-shape-member-open-of-reference-member-capture-inside",
  "exposure-shape-member-enclosing-open-row-capture-inside",
  "exposure-shape-member-enclosing-open-member-capture-inside",
  "exposure-shape-reference-dot-path-row-capture-inside",
  "exposure-shape-reference-dot-path-member-capture-inside",
  "exposure-shape-reference-dotted-open-row-capture-inside",
  "exposure-shape-reference-dotted-open-member-capture-inside",
  "exposure-shape-reference-open-of-reference-row-capture-inside",
  "exposure-shape-reference-open-of-reference-member-capture-inside",
  "exposure-shape-reference-enclosing-open-row-capture-inside",
  "exposure-shape-reference-enclosing-open-member-capture-inside",
  "exposure-shape-carrier-dot-path-row-capture-inside",
  "exposure-shape-carrier-dot-path-member-capture-inside",
  "exposure-shape-carrier-dotted-open-row-capture-inside",
  "exposure-shape-carrier-dotted-open-member-capture-inside",
  "exposure-shape-carrier-open-of-reference-row-capture-inside",
  "exposure-shape-carrier-open-of-reference-member-capture-inside",
  "exposure-shape-carrier-enclosing-open-row-capture-inside",
  "exposure-shape-carrier-enclosing-open-member-capture-inside",
  "exposure-shape-inline-head-dot-path-row-capture-inside",
  "exposure-shape-inline-head-dot-path-member-capture-inside",
  "exposure-shape-inline-head-dotted-open-member-capture-inside",
  "exposure-shape-inline-head-open-of-reference-row-capture-inside",
  "exposure-shape-inline-head-open-of-reference-member-capture-inside",
  "exposure-shape-inline-head-enclosing-open-member-capture-inside",
  "hunt-exposure-inline-block-head-per-call",
  "hunt-exposure-opened-member-read-per-call",
  "hunt-exposure-carrier-of-dependent-property-per-call",
  "hunt-exposure-deconstruction-target-per-call",
  "hunt-exposure-lifted-formula-uses-enclosing-parameter",
  "hunt-exposure-bare-forwarding-clause-uses-enclosing-parameter",
  "hunt-exposure-inline-open-target-lifted-with-enclosing-parameter",
  "hunt-exposure-self-contained-property-fresh-in-every-call",
  "hunt-exposure-dependent-property-evaluated-per-call",
  "hunt-exposure-call-reference-property-per-call",
  "hunt-exposure-member-mixes-exported-and-dependent",
  "hunt-cache-carrier-call-fresh-bare-read-target",
  "hunt-cache-deconstruction-call-establishes-target-entry",
  "hunt-cache-collecting-only-owner-read-and-calls",
  "hunt-cache-collecting-only-owner-exported-member",
  "hunt-cache-declared-algorithm-member-grouped-call",
  "hunt-cache-alias-of-member-path-shares-member-entry",
  "hunt-cache-carrier-own-member-and-forwarded-read",
  "hunt-cache-explicit-call-establishes-inner-reads-cached",
  "hunt-cache-reentrant-explicit-call-inside-owner",
  "hunt-cache-carrier-call-uses-declaring-activation",
  "hunt-cache-explicit-owner-call-binds-fresh-activation",
  "cache-member-first-explicit-owner-call-keeps-its-locals",
  "hunt-cache-explicit-call-owns-empty-key",
  "hunt-cache-deconstruction-in-loop-step-per-round",
  "hunt-cache-alias-of-collecting-owner",
  "hunt-cache-carrier-forwards-supplied-calls-fresh",
  "hunt-runtime-alias-cell-lifetime-exported",
  "hunt-runtime-alias-cell-lifetime-local",
  "hunt-runtime-alias-cell-lifetime-per-loop-round",
  "callback-invocation-establishes-no-cache-entry",
  "cache-inline-carrier-call-establishes-target-entry",
  "cache-named-carrier-call-establishes-target-entry",
  "cache-inline-carrier-second-call-is-fresh",
  "cache-anonymous-calculation-block-has-no-publication-binding",
  "cache-inline-carrier-call-never-replaces-established-entry",
  "cache-inline-carrier-forwarded-local-target-keeps-its-call",
  "cache-named-carrier-forwarded-local-target-keeps-its-call",
  "cache-inline-carrier-supplied-call-establishes-nothing",
  "cache-inline-carrier-of-parameter-establishes-supplied-target",
  "cache-inline-carrier-of-captured-callee-establishes-its-entry",
  "cache-inline-carrier-of-computed-reference-evaluates-it-once",
  "cache-inline-carrier-call-then-read-shares-one-receiver",
  "cache-inline-carrier-read-then-call-shares-one-receiver",
  "cache-inline-carrier-called-from-two-contexts-shares-one-receiver",
  "cache-inline-carrier-in-a-property-that-is-read-shares-one-receiver",
  "cache-inline-carrier-with-a-helper-shares-one-receiver",
  "cache-inline-carrier-each-occurrence-has-its-own-receiver",
  "cache-inline-carrier-in-a-parameterized-body-belongs-to-the-call",
  "cache-inline-carrier-in-a-called-property-belongs-to-the-call",
  "cache-inline-carrier-owner-read-member",
  "cache-inline-carrier-owner-call-member",
  "cache-inline-carrier-owner-member-read",
  "cache-inline-carrier-owner-member-call",
  "cache-named-carrier-owner-read-member",
  "cache-named-carrier-owner-call-member",
  "cache-named-carrier-owner-member-read",
  "cache-named-carrier-owner-member-call",
  "cache-collecting-read-member",
  "cache-collecting-member-read",
  "cache-collecting-member-call",
  "cache-collecting-owner-reads",
  "cache-collecting-empty-calls",
  "cache-collecting-equal-calls",
  "cache-collecting-unused-block",
  "cache-collecting-computed-output",
  "cache-collecting-carrier-call-member",
  "cache-collecting-carrier-member-call",
  "cache-collecting-carrier-direct",
  "cache-collecting-carrier-repeated",
  "cache-collecting-carrier-effects",
  "cache-collecting-carrier-inline",
  "cache-collecting-carrier-fresh-target",
  "hunt-need-spread-formed-before-ordinary-cells",
  "hunt-need-collector-selection-demands-one-cell-once",
  "hunt-need-repeated-name-value-contribution-anchors",
  "hunt-need-family-shares-one-supply-across-clauses",
  "hunt-need-unused-fixed-argument-never-runs",
  "hunt-need-callback-argument-evaluated-once",
  "hunt-loop-while-false-round-forms-no-earlier-rows",
  "hunt-loop-while-empty-trailing-spread-passed-over",
  "hunt-loop-while-single-item-state-and-flag",
  "hunt-loop-repeat-prepares-supply-before-count",
  "hunt-loop-repeat-zero-never-projects-step",
  "hunt-loop-repeat-step-without-callable",
  "hunt-loop-builtin-step-result-is-one-row",
  "hunt-loop-carrier-step-forwards",
  "hunt-loop-nested-loop-is-one-slot",
  "hunt-loop-meta-parameter-cannot-forward-step",
  "hunt-loop-bare-member-path-is-no-step",
  "hunt-loop-local-step-temporary-per-round",
  "hunt-loop-step-temporary-read-then-call",
  "hunt-loop-exported-temporary-call-is-fresh",
  "hunt-loop-step-structural-head-binds-state",
  "hunt-loop-step-collecting-head-collects-state",
  "hunt-loop-step-repeated-name-must-agree",
  "hunt-selection-invalid-position-stops-before-later-selector",
  "hunt-selection-selectors-demanded-left-to-right",
  "hunt-selection-negative-index-is-bad-index",
  "hunt-selection-boolean-selector-is-type",
  "hunt-selection-first-selector-failure-wins",
  "hunt-selection-scalar-boolean-selects-itself",
  "hunt-meta-capture-is-inert",
  "hunt-meta-invoke-reuses-sticky-supply",
  "hunt-meta-arguments-count-demands-nothing",
  "hunt-meta-arguments-selection-validates-before-reading",
  "hunt-meta-extension-route-receiver-first",
  "hunt-meta-intrinsic-route-refuses-invocation",
  "hunt-meta-arguments-and-invoke-share-cells",
  "hunt-meta-member-route-invoke-is-fresh",
  "hunt-meta-sticky-supply-self-demand-cycle",
  "hunt-meta-arguments-count-inside-own-argument",
  "hunt-meta-invoke-body-fresh-arguments-sticky",
  "hunt-meta-algorithm-call-takes-fresh-supply",
  "algorithm-route-argument-count-permits-binding-reuse",
  "algorithm-route-value-use-reuses-the-binding",
  "algorithm-route-dot-form-reuses-the-binding",
  "exported-property-reads-through-callable-of-its-own-call",
  "argument-view-interleaves-selector-and-cell",
  "hunt-lifting-cycle-settles-as-one-signature",
  "hunt-lifting-cycle-declaration-order-unobservable",
  "hunt-lifting-mutual-recursion-settles",
  "hunt-lifting-recursive-formula-settles",
  "hunt-grace-postfix-moves-ysx",
  "hunt-grace-three-postfix-markers",
  "hunt-grace-three-prefix-markers",
  "hunt-grace-mixed-markers",
  "hunt-lifting-group-pattern-first-occurrence",
  "hunt-lifting-group-pattern-second-occurrence",
  "hunt-lifting-group-of-one-binder-is-the-binder",
  "hunt-lifting-list-group-keeps-kind",
  "hunt-lifting-shared-collector-name-is-one-binding",
  "hunt-forwarding-new-parameter-beside-property-read",
  "hunt-lifting-dot-call-order-receiver-member-arguments",
  "hunt-grace-on-dot-receiver",
  "hunt-lifting-clause-family-plain-binder-slot",
  "hunt-lifting-through-alias-chain",
  "hunt-lifting-if-branch-lifts-whether-selected",
  "hunt-lifting-list-element-value-role",
  "hunt-output-spread-marked-family",
  "hunt-output-spread-bare-read-is-one-value",
  "hunt-output-spread-zero-supply-call-spreads",
  "hunt-output-spread-if-slot-no-exemption",
  "hunt-output-spread-selector-slot",
  "hunt-output-spread-step-row-spreads",
  "hunt-output-spread-unmarked-step-row-is-one-slot",
  "hunt-output-spread-marked-step-call-is-two-arguments",
  "hunt-output-spread-through-transparent-alias",
  "hunt-output-spread-not-through-carrier",
  "hunt-output-spread-member-path-call",
  "hunt-output-spread-empty-rows-supply-nothing",
  "hunt-output-spread-nested-marked-calls",
  "hunt-output-spread-repeat-count-slot",
  "hunt-output-spread-extension-receiver",
  "hunt-anchoring-carried-container-reads-the-current-call",
  "hunt-anchoring-static-owner-above-activation-refused",
  "hunt-anchoring-container-written-in-other-call-refused",
  "hunt-anchoring-root-alias-of-container",
  "hunt-anchoring-container-through-call-reference",
  "hunt-anchoring-open-member-and-carried-container",
  "hunt-anchoring-recursive-owner-innermost-call",
  "hunt-open-owner-walk-before-opens",
  "hunt-open-prelude-before-opens",
  "hunt-open-nested-levels-inner-first",
  "hunt-open-overlap-without-use-is-legal",
  "hunt-builtin-reduce-demands-initial-on-empty",
  "hunt-builtin-filter-count-predicate-per-item",
  "hunt-meta-family-redispatch-on-new-supply",
  "hunt-family-repeated-name-identity-nonmatch",
  "hunt-family-empty-and-pair-sequence-patterns",
  "hunt-comparison-chain-operands-once",
  "hunt-logical-xor-operands-both-evaluated",
  "hunt-builtin-map-callbacks-run-in-collection-order",
  "hunt-forwarding-closed-bare-row-uses-enclosing-parameter",
  "hunt-forwarding-closed-bare-row-uses-own-parameter",
  "hunt-forwarding-closed-formula-reuses-enclosing-parameter",
  "hunt-forwarding-branch-formula-reuses-enclosing-parameter",
  "hunt-forwarding-closed-list-without-source-is-a-demand",
  "hunt-forwarding-collector-to-collector-respreads",
  "hunt-forwarding-fixed-binding-passed-whole",
  "hunt-forwarding-collecting-only-callee-is-read",
  "hunt-grace-block-inside-closed-branch",
  "hunt-forwarding-builtin-parameter-by-name",
  "hunt-forwarding-enclosing-bindings-at-two-levels",
  "hunt-forwarding-nearest-parameter-binding-wins",
  "hunt-forwarding-property-is-never-a-source",
  "bare-forwarding-enclosing-collector-through-inner-call",
  "selective-collector-take-zero-demands-no-element",
  "selective-collector-take-count-error-precedes-elements",
  "decon-target-calls-reuse-the-shared-source",
  "empty-parameter-list-declares-zero-parameters",
  "inferred-definition-turns-a-misspelled-name-into-a-parameter",
  "empty-parameter-list-reads-an-enclosing-parameter",
  "empty-parameter-list-read-is-cached-and-call-is-fresh",
  "empty-parameter-list-accepts-no-argument",
  "empty-parameter-list-never-gains-a-lifted-parameter",
  "empty-parameter-list-is-not-an-empty-pattern",
  "empty-parameter-list-composes-with-public-and-output-spreading",
  "decon-argument-view-binds-its-argument-positions",
  "decon-argument-view-collected-position-fails-as-its-argument",
  "decon-argument-view-binds-each-fixed-target",
  "decon-argument-view-lone-collector-lists-every-position",
  "decon-argument-view-empty-view",
  "decon-argument-view-prefix-collector-suffix",
  "decon-argument-view-keeps-a-structured-argument-whole",
  "decon-argument-view-wrong-count-precedes-arguments",
  "decon-argument-view-target-shares-the-arguments-one-evaluation",
  "decon-argument-view-collector-leaves-other-positions-suspended",
  "decon-argument-view-unused-leaves-the-supply-unprepared",
  "decon-argument-view-leaves-spread-and-plain-uses-unchanged",
  "decon-argument-view-stored-in-a-member",
  "root-input-earlier-failing-row-wins",
  "root-input-stops-at-the-requiring-row",
  "root-input-rows-report-their-own-inputs",
  "root-input-lifted-rows-report-their-own-inputs",
  "root-input-row-names-every-input-it-requires",
  "root-input-row-is-refused-on-entry",
  "root-input-bare-callable-row-keeps-its-arity-error",
  "root-input-formula-lifting-still-supplies-inputs",
  "root-input-captured-by-a-declaration-is-required-by-its-reader",
  "root-input-deconstruction-target-requires-its-source-inputs",
  "root-input-nested-parameter-is-not-a-root-input",
  "root-input-spread-rows-are-ordered-like-other-rows",
  "root-input-no-output-row-requires-is-reported-first",
  "capitalized-load-is-an-ordinary-name",
  "never-passing-read-control-member-without-parameter",
  "never-passing-read-control-read-inside-owner",
  "never-passing-read-control-runtime-receiver",
  "never-passing-read-open-target-step-inside-owner",
  "never-passing-read-opened-name-inside-owner",
  "never-passing-read-in-deconstruction-source-inside-owner",
  "never-passing-read-in-member-body-inside-owner"
]
#guard specCaseIds.length == 834

/--
Machine-checked KL-06 cache-publication pilot count: one id per case whose cache guards
the loop above emitted; the expected total is the number of Lean-guarded cases that carry
a hand-written cache expectation, computed independently from the corpus.
-/
def cachePilotCaseIds : List String := [
  "loop-step-extension-runtime-alias-projects-when-the-step-runs",
  "loop-step-inline-algorithm-setup-projects-nothing",
  "loop-step-inline-algorithm-projects-when-the-step-runs",
  "property-value-boundary",
  "expanded-map-calls-may-skip-indexed-arguments",
  "index-out-of-range",
  "if-spread-builds-values-before-branch-selection",
  "runtime-alias-map-callback-projects-when-applied",
  "runtime-alias-forwarded-callable-projects-when-called",
  "cache-collecting-read-member",
  "cache-collecting-member-read",
  "algorithm-route-argument-count-permits-binding-reuse",
  "algorithm-route-value-use-reuses-the-binding",
  "algorithm-route-dot-form-reuses-the-binding",
  "exported-property-reads-through-callable-of-its-own-call"
]
#guard cachePilotCaseIds.length == 15

end LanguageSpecCases
