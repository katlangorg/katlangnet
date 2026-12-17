import KatLangArityLaws.DuplicateNameAdmission
import KatLangArityLaws.BreakpointReplay

open KatLang KatLang.ValidationFrame

/-!
# E-6 Tier 2 guards: the total validation on host-built trees

The host-built fixtures cover each `AdmissionViolation` case and so each `ValidatorError`
constructor. The guards exercise the typed pure check `checkProgramAdmission` (its violation), the
`validateExplicitParamOutputInvariantExpr` wrapper from two entry states (the translated error,
`AdmissionViolation.toError`), and `runResult` on selected trees. Wrapper guards also check that each
state is returned unchanged. The fixtures draw on `CoreTests/ParentScopeValidation.lean`,
`CoreTests/HostScopeIdentity.lean` and `KatLangArityLaws/CallReferenceGuards.lean`.

The translation guards pin each violation's error, literal messages included. The
diagnostic-precedence guards check which violation is reported first for competing clause arities,
host tokens, the one declaration rule (FWD-03, owner decision of 2026-12-10, option B-2: two aliases
of one declaration with different targets, kinds, own `open` targets or own declarations, and one
declaration with two lists of own declarations, two lists of own `open` targets or two bodies; in one
declaring level and across two, with fresh-identity and equal-copy controls), the internal pipeline
operations and the duplicate name rule, and a declaration conflict beside each other violation and
beside a walk violation.
The materializer, the map element step, the filter verdict step and the take verdict step are each
refused wherever a tree holds one, with its own violation, by the program check, its entry, the public
run, the algorithm-level check and its entry: bound to a name and never called, called directly,
nested in a property, in a clause-family branch, in a host-built parent scope's member or branch, as an
alias target, in an `open` target and among a member call's arguments. Mixed-violation controls pin the
order: the host token check and the one declaration rule outrank the internal operation rule, the rule
outranks every walk violation, and it reads the materializer first, then the map element, filter
verdict and take verdict steps. Ordinary declarations named `M`, `map`, `mapped`, `kept`, `taken` or
`materialized` are admitted, and so are the public `map`, `filter` and `take` calls, whose runs still
allocate and apply all four steps. Literal expectations pin the arity payload, the host-token
messages, the messages of the one declaration rule (the alias target message, the messages of an
alias's other parts and of an algorithm's parts and own lists), the four internal operation messages
and the duplicate name error.

The incoming-check guards (owner decision of 2026-12-07, option 2) pin the regression
`hostWithActivation` — a block whose body is `1` under the host level of token `4` carrying the
activation `3`, refused by the raw check and by the public run with the misplaced-token error and its
entry state, although its identified tree is admitted — beside its controls (the host level without
its activation, an untagged level with an activation and an ordinary program, all evaluated), deeper
activated host levels, and mixed-defect fixtures whose identified tree has another violation, which the
misplaced token outranks. The prefix guards pass every fixture to `withAdmittedProgram` with a run that
marks its entry state. A refused fixture yields the public run's error with or without root-row facts.
An admitted fixture starts the run on the identified program from the entry state.
-/

namespace KatLang.ValidationFrameGuards

def cap (name : String) : ParameterPattern := .capture { name := name }
def coll (name : String) : ParameterPattern := .capture { name := name, kind := .collecting }
def metaParam (name : Ident) : CallableParameter := { name := name, kind := .metaRef }

/-- A program root holding the private member `bad` and returning `7`. -/
def holding (bad : List PropDef) : Expr := .algorithmExpr (alg [] [] bad [num 7])

/-- An ownerless host level with the host-scope token `token`. -/
def hostAt (token : Nat) (props : List PropDef := []) (parent : Option ScopeCtx := none) : ScopeCtx :=
  .mk parent [] [] props [] [] none (some (.host token))

def pShared : PropDef :=
  { privateProp "P" ((alg [] [] [] [.param "x"]).withDeclarationId (some (.shared 887))) with
    identity := some (.shared 888) }
def gReader : PropDef := publicProp "G" (alg ["x"] [] [] [.resolve "P"])

/-- Two opened blocks under the host levels `a` and `b`. -/
def twoOpened (a b : ScopeCtx) : Expr :=
  .algorithmExpr (alg []
    [.algorithmExpr (.mk (some a) [] [] [publicProp "RunA" (alg [] [] [] [.call (.resolve "G") [.num 1]]), gReader] []),
     .algorithmExpr (.mk (some b) [] [] [publicProp "RunB" (alg [] [] [] [.call (.resolve "G") [.num 2]]), gReader] [])]
    [] [.resolve "RunA", .resolve "RunB"])

/-- A second entry state, distinct from the empty one. -/
def busy : EvalState := { tickCounter := 5 }

/-- The validator refuses `e` with `expected` from both entry states and returns each unchanged. -/
def refuses (e : Expr) (expected : Error) : Bool :=
  let v := validateExplicitParamOutputInvariantExpr e
  let r₀ := v.runState EvalState.empty
  let r₁ := v.runState busy
  (match r₀.1, r₁.1 with
   | .error a, .error b => reprStr a == reprStr expected && reprStr b == reprStr expected
   | _, _ => false) &&
  reprStr r₀.2 == reprStr EvalState.empty && reprStr r₁.2 == reprStr busy

/-- The validator accepts `e` from both entry states and returns each unchanged. -/
def accepts (e : Expr) : Bool :=
  let v := validateExplicitParamOutputInvariantExpr e
  let r₀ := v.runState EvalState.empty
  let r₁ := v.runState busy
  (match r₀.1, r₁.1 with
   | .ok _, .ok _ => true
   | _, _ => false) &&
  reprStr r₀.2 == reprStr EvalState.empty && reprStr r₁.2 == reprStr busy

/-- The translation of `v` is exactly `expected`. -/
def translates (v : AdmissionViolation) (expected : Error) : Bool :=
  reprStr v.toError == reprStr expected

/-! ## The translation, one violation at a time -/

#guard translates .hostMisplaced
  (.illegalInEval "a host scope identity may only mark an ownerless host-built parent scope level")
#guard translates (.hostIncoherent 23) (.illegalInEval "host scope identity 23 marks two different scope levels")
#guard translates (.declarationConflict (.aliasTarget "R.m" "C")) (.illegalInEval
  ("callable aliases with targets R.m and C share one declaration identity; " ++
   "give the changed copy a fresh declaration identity (construct a new alias instead of copying one and changing its target)"))
#guard translates .singletonSequencePattern (.illegalInEval
  ("A sequence pattern with exactly one non-collecting item is invalid: KatLang has no one-item sequence value. " ++
   "Bind the whole value with a plain name, or use the list pattern `[x]` for a one-element list."))
#guard translates .multipleCollectingCaptures (.illegalInEval "Only one collecting binding is allowed per pattern level.")
#guard translates .repeatedNameIncludesCollecting (.illegalInEval "Repeated parameter names cannot include collecting bindings.")
#guard translates .invalidMetaParameter (.illegalInEval
  "`meta` may modify only a plain, fixed parameter name written once at the top level of an ordinary parameter list.")
#guard translates .explicitParamsRequireOutput .explicitParamsRequireOutput
#guard translates .familyDirectCollector (.illegalInEval
  ("A clause family has one fixed call arity, so a collecting binding cannot stand directly among its call arguments. " ++
   "Collect inside a list pattern `[head, *rest]` or a sequence pattern `(head, *rest)`, " ++
   "or gather the arguments in an ordinary single-clause definition."))
#guard translates (.branchArity "conditional" 1 2) (.branchArityMismatch "conditional" 1 2)
#guard translates (.branchOutputArity "Bad" 1 2) (.branchOutputArityMismatch "Bad" 1 2)
#guard translates (.aliasTargetNotStaticPath "(num)")
  (.illegalInEval "callable alias target (num) is not a name or a declared member path")
#guard translates .aliasCycle (.illegalInEval "callable alias cycle: an alias target leads back to an alias already on its chain")
#guard translates (.internalOperation .materializer) (.illegalInEval
  "a program may not hold the internal list materializer: only the evaluator applies it, when it reads a lazy list whole")
#guard translates (.declarationConflict (.aliasKind "G" true)) (.illegalInEval
  ("callable aliases with target G share one declaration identity but differ in " ++
   "kind (the first is a transparent reference, the other a structural forwarding carrier); " ++
   "give the changed copy a fresh declaration identity (construct a new alias instead of copying one and changing its kind)"))
#guard translates (.declarationConflict (.aliasKind "R.m" false)) (.illegalInEval
  ("callable aliases with target R.m share one declaration identity but differ in " ++
   "kind (the first is a structural forwarding carrier, the other a transparent reference); " ++
   "give the changed copy a fresh declaration identity (construct a new alias instead of copying one and changing its kind)"))
#guard translates (.declarationConflict (.aliasOpens "G")) (.illegalInEval
  ("callable aliases with target G share one declaration identity but differ in " ++
   "their open targets; " ++
   "give the changed copy a fresh declaration identity (construct a new alias instead of copying one and changing its open targets)"))
#guard translates (.declarationConflict (.aliasDeclarations "G")) (.illegalInEval
  ("callable aliases with target G share one declaration identity but differ in " ++
   "their own declarations; " ++
   "give the changed copy a fresh declaration identity (construct a new alias instead of copying one and changing its declarations)"))
#guard translates (.declarationConflict .declarations) (.illegalInEval
  ("algorithms that share one declaration identity differ in their own declarations; one algorithm declaration " ++
   "must denote one written body: give the changed copy a fresh declaration identity (construct a new " ++
   "algorithm instead of copying one and changing its declarations)"))
#guard translates (.internalOperation .mapElement) (.illegalInEval
  ("a program may not hold the internal map element step: only the evaluator applies it, " ++
   "when it computes one position of a lazy map result"))
#guard translates (.internalOperation .filterVerdict) (.illegalInEval
  ("a program may not hold the internal filter verdict step: only the evaluator applies it, " ++
   "when it decides whether a lazy filter result keeps one candidate"))
#guard translates (.internalOperation .takeVerdict) (.illegalInEval
  ("a program may not hold the internal take verdict step: only the evaluator applies it, " ++
   "when it decides whether a lazy take result keeps one candidate"))
#guard translates (.declarationConflict .opens) (.illegalInEval
  ("algorithms that share one declaration identity differ in their open targets; one algorithm declaration " ++
   "must denote one written body: give the changed copy a fresh declaration identity (construct a new " ++
   "algorithm instead of copying one and changing its open targets)"))
#guard translates (.declarationConflict .output) (.illegalInEval
  ("algorithms that share one declaration identity differ in their output rows; one algorithm declaration " ++
   "must denote one written body: give the changed copy a fresh declaration identity (construct a new " ++
   "algorithm instead of copying one and changing its output rows)"))
#guard translates (.declarationConflict .parameters) (.illegalInEval
  ("algorithms that share one declaration identity differ in their parameters; one algorithm declaration " ++
   "must denote one written body: give the changed copy a fresh declaration identity (construct a new " ++
   "algorithm instead of copying one and changing its parameters)"))
#guard translates (.declarationConflict .branches) (.illegalInEval
  ("algorithms that share one declaration identity differ in their branches; one algorithm declaration " ++
   "must denote one written body: give the changed copy a fresh declaration identity (construct a new " ++
   "algorithm instead of copying one and changing its branches)"))
#guard translates (.declarationConflict (.kind .algorithm .family)) (.illegalInEval
  ("algorithms that share one declaration identity differ in kind (the first is an algorithm with output " ++
   "rows, the other a clause family); one algorithm declaration must denote one written body: give the " ++
   "changed copy a fresh declaration identity (construct a new algorithm instead of copying one and " ++
   "changing its kind)"))
#guard translates (.declarationConflict (.kind .family .algorithm)) (.illegalInEval
  ("algorithms that share one declaration identity differ in kind (the first is a clause family, the other " ++
   "an algorithm with output rows); one algorithm declaration must denote one written body: give the " ++
   "changed copy a fresh declaration identity (construct a new algorithm instead of copying one and " ++
   "changing its kind)"))
-- The translation adds no context. That none is the incomplete outcome is its type: an `Error`.
#guard [AdmissionViolation.hostMisplaced, .hostIncoherent 0, .declarationConflict (.aliasTarget "F" "G"),
    .declarationConflict (.aliasKind "G" true), .declarationConflict (.aliasOpens "G"),
    .declarationConflict (.aliasDeclarations "G"),
    .declarationConflict .declarations, .declarationConflict .opens, .declarationConflict (.kind .algorithm .family),
    .declarationConflict (.kind .family .algorithm), .declarationConflict .parameters, .declarationConflict .output,
    .declarationConflict .branches, (.internalOperation .materializer), (.internalOperation .mapElement), (.internalOperation .filterVerdict),
    (.internalOperation .takeVerdict),
    .singletonSequencePattern, .multipleCollectingCaptures, .repeatedNameIncludesCollecting,
    .invalidMetaParameter, .explicitParamsRequireOutput, .familyDirectCollector, .branchArity "F" 1 2,
    .branchOutputArity "F" 1 2, .aliasTargetNotStaticPath "(num)", .aliasCycle].all fun v =>
  match v.toError with
  | .withContext _ _ => false
  | _ => true

/-! ## One fixture per violation -/

-- hostMisplaced
def hostOnAlgorithm : Expr := .algorithmExpr ((alg [] [] [] [.num 1]).withDeclarationId (some (.host 0)))
#guard refuses hostOnAlgorithm (.illegalInEval hostIdentityMisplacedMessage)
-- hostIncoherent
def hostReused : Expr := twoOpened (hostAt 0 [pShared]) (hostAt 0)
#guard refuses hostReused (.illegalInEval (hostProvenanceIncoherentMessage 0))
-- declarationConflict (FWD-03): one alias declaration with two written targets
def aliasCopied : Expr :=
  holding [privateProp "F" (alg [] [] [] [num 1]), privateProp "G" (alg [] [] [] [num 2]),
    privateProp "A" (.alias none [] [] (resolve "F") (some (.shared 900))),
    privateProp "B" (.alias none [] [] (resolve "G") (some (.shared 900)))]
#guard refuses aliasCopied (.illegalInEval (aliasDeclarationConflictMessage "F" "G"))
-- internalMaterializer (option 2): the builtin itself, wherever the
-- program holds it — bound to a name and never called, called directly, or in a host-built parent scope.
def materializerHeld : Expr := holding [privateProp "M" (.builtin .materializedBuiltin)]
#guard refuses materializerHeld (.illegalInEval internalMaterializerMessage)
def materializerCalled : Expr :=
  .algorithmExpr (alg [] [] [] [.call (.algorithmExpr (.builtin .materializedBuiltin))
    [.listLiteral [num 1], .listLiteral [num 0]]])
#guard refuses materializerCalled (.illegalInEval internalMaterializerMessage)
def materializerInHostScope : Expr :=
  .algorithmExpr (alg [] [.algorithmExpr (.mk (some (hostAt 31 [privateProp "M" (.builtin .materializedBuiltin)]))
    [] [] [] [num 1])] [] [num 7])
#guard refuses materializerInHostScope (.illegalInEval internalMaterializerMessage)
-- Admitted: an ordinary declaration NAMED `M`.
def ownM : Expr := holding [privateProp "M" (alg ["a", "b"] [] [] [param "a"])]
#guard accepts ownM
-- The other internal pipeline steps (owner decision of 2026-12-08, option 4), never called: refused like
-- the materializer, each with its own violation (§ The internal pipeline steps). The rule reads the steps
-- in a fixed order, so the map element step is reported although `P` is declared last.
def otherInternalSteps : Expr := holding [privateProp "K" (.builtin .keptBuiltin),
  privateProp "T" (.builtin .takenBuiltin), privateProp "P" (.builtin .mappedBuiltin)]
#guard refuses otherInternalSteps (.illegalInEval internalMapElementMessage)
-- the six fixed messages
def singletonPattern : Expr :=
  holding [privateProp "Bad" (algWithParameterPatterns [.sequenceValue [cap "x"]] [] [] [param "x"])]
#guard refuses singletonPattern (.illegalInEval singletonSequencePatternMessage)
def twoCollectors : Expr :=
  holding [privateProp "Bad" (algWithParameterPatterns [coll "a", coll "b"] [] [] [param "a"])]
#guard refuses twoCollectors (.illegalInEval multipleCollectingBindingsPerLevelMessage)
def repeatedCollector : Expr :=
  holding [privateProp "Bad" (algWithParameterPatterns [cap "x", coll "x"] [] [] [param "x"])]
#guard refuses repeatedCollector (.illegalInEval repeatedNameIncludesCollectingMessage)
def nestedMeta : Expr :=
  holding [privateProp "Bad" (algWithParameterPatterns [.listValue [.capture (metaParam "x")]] [] [] [.num 1])]
#guard refuses nestedMeta (.illegalInEval invalidMetaParameterMessage)
def aliasLoop : Expr :=
  holding [privateProp "X" (.alias none [] [] (resolve "Y")), privateProp "Y" (.alias none [] [] (resolve "X"))]
#guard refuses aliasLoop (.illegalInEval aliasCycleMessage)
-- A clause family (Q-47): a collector directly among its call arguments, in a single
-- literal-bearing clause and in a family of several; nested, the two collector rules of every signature.
def familyDirectCollector : Expr := holding [privateProp "Bad" (.conditional none [] [
  ⟨ .sequenceValue [.litInt 0, .bind "rest" true], alg [] [] [] [num 1] ⟩])]
#guard refuses familyDirectCollector (.illegalInEval familyDirectCollectorMessage)
def familyLoneCollector : Expr := holding [privateProp "Bad" (.conditional none [] [
  ⟨ .litInt 0, alg [] [] [] [num 1] ⟩,
  ⟨ .bind "xs" true, alg [] [] [] [num 2] ⟩])]
#guard refuses familyLoneCollector (.illegalInEval familyDirectCollectorMessage)
def familyTwoNestedCollectors : Expr := holding [privateProp "Bad" (.conditional none [] [
  ⟨ .sequenceValue [.listValue []], alg [] [] [] [num 1] ⟩,
  ⟨ .sequenceValue [.listValue [.bind "a" true, .bind "b" true]], alg [] [] [] [num 2] ⟩])]
#guard refuses familyTwoNestedCollectors (.illegalInEval multipleCollectingBindingsPerLevelMessage)
def familyRepeatedCollector : Expr := holding [privateProp "Bad" (.conditional none [] [
  ⟨ .sequenceValue [.listValue []], alg [] [] [] [num 1] ⟩,
  ⟨ .sequenceValue [.listValue [.bind "x", .bind "x" true]], alg [] [] [] [num 2] ⟩])]
#guard refuses familyRepeatedCollector (.illegalInEval repeatedNameIncludesCollectingMessage)
-- One collector per level comes first: two direct collectors report the level rule.
def familyTwoDirectCollectors : Expr := holding [privateProp "Bad" (.conditional none [] [
  ⟨ .sequenceValue [.bind "a" true, .bind "b" true], alg [] [] [] [num 1] ⟩])]
#guard refuses familyTwoDirectCollectors (.illegalInEval multipleCollectingBindingsPerLevelMessage)
-- A collector inside a list or sequence pattern of an argument is admitted.
def familyNestedCollector : Expr := holding [privateProp "Tail" (.conditional none [] [
  ⟨ .sequenceValue [.listValue []], alg [] [] [] [.listLiteral []] ⟩,
  ⟨ .sequenceValue [.listValue [.bind "head", .bind "rest" true]], alg [] [] [] [param "rest"] ⟩])]
#guard accepts familyNestedCollector
-- aliasTargetNotStaticPath
def numberAlias : Expr := holding [privateProp "Bad" (.alias none [] [] (num 1))]
#guard refuses numberAlias (.illegalInEval (aliasTargetNotStaticPathMessage "(num)"))
-- explicitParamsRequireOutput
def noOutput : Expr := holding [privateProp "Bad" (alg ["x"] [] [] [])]
#guard refuses noOutput .explicitParamsRequireOutput
-- branchArity
def unevenHeads : Expr := holding [privateProp "Bad" (.conditional none [] [
  ⟨ .litInt 0, alg [] [] [] [num 1] ⟩,
  ⟨ .sequenceValue [.bind "x", .bind "y"], alg [] [] [] [param "x"] ⟩])]
#guard refuses unevenHeads (.branchArityMismatch "Bad" 1 2)
-- branchOutputArity
def unevenOutputs : Expr := holding [privateProp "Bad" (.conditional none [] [
  ⟨ .litInt 0, alg [] [] [] [num 1] ⟩,
  ⟨ .bind "x", alg [] [] [] [param "x", param "x"] ⟩])]
#guard refuses unevenOutputs (.branchOutputArityMismatch "Bad" 1 2)

/-! ## The first error is the first in traversal order, and valid trees pass -/

-- The host check runs first: a host-marked algorithm that ALSO lacks output.
#guard refuses (.algorithmExpr ((alg ["x"] [] [] []).withDeclarationId (some (.host 0))))
  (.illegalInEval hostIdentityMisplacedMessage)
-- Left to right: the earlier property's violation is reported.
#guard refuses (holding [privateProp "A" (alg ["x"] [] [] []),
    privateProp "B" (algWithParameterPatterns [coll "a", coll "b"] [] [] [param "a"])])
  .explicitParamsRequireOutput
#guard refuses (holding [privateProp "B" (algWithParameterPatterns [coll "a", coll "b"] [] [] [param "a"]),
    privateProp "A" (alg ["x"] [] [] [])])
  (.illegalInEval multipleCollectingBindingsPerLevelMessage)
-- Within one algorithm the singleton check precedes the collector check.
#guard refuses (holding [privateProp "Bad"
    (algWithParameterPatterns [.sequenceValue [cap "x"], coll "a", coll "b"] [] [] [param "x"])])
  (.illegalInEval singletonSequencePatternMessage)
-- Within one algorithm the singleton check precedes the explicit-parameter check.
#guard refuses (holding [privateProp "Bad" (algWithParameterPatterns [.sequenceValue [cap "x"]] [] [] [])])
  (.illegalInEval singletonSequencePatternMessage)
#guard accepts (holding [privateProp "F" (alg ["x"] [] [] [param "x"]),
  privateProp "A" (.alias none [] [] (resolve "F"))])
#guard accepts (twoOpened (hostAt 0 [pShared]) (hostAt 0 [pShared]))

/-! ## The public run returns the exact admission error for each fixture -/

def runRefuses (e : Expr) (expected : Error) : Bool :=
  match runResult e with
  | .error err => reprStr err == reprStr expected
  | _ => false

#guard runRefuses hostOnAlgorithm (.illegalInEval hostIdentityMisplacedMessage)
#guard runRefuses hostReused (.illegalInEval (hostProvenanceIncoherentMessage 0))
#guard runRefuses aliasCopied (.illegalInEval (aliasDeclarationConflictMessage "F" "G"))
#guard runRefuses materializerHeld (.illegalInEval internalMaterializerMessage)
#guard runRefuses materializerCalled (.illegalInEval internalMaterializerMessage)
#guard runRefuses materializerInHostScope (.illegalInEval internalMaterializerMessage)
#guard runRefuses otherInternalSteps (.illegalInEval internalMapElementMessage)
#guard runRefuses singletonPattern (.illegalInEval singletonSequencePatternMessage)
#guard runRefuses twoCollectors (.illegalInEval multipleCollectingBindingsPerLevelMessage)
#guard runRefuses repeatedCollector (.illegalInEval repeatedNameIncludesCollectingMessage)
#guard runRefuses nestedMeta (.illegalInEval invalidMetaParameterMessage)
#guard runRefuses aliasLoop (.illegalInEval aliasCycleMessage)
#guard runRefuses familyDirectCollector (.illegalInEval familyDirectCollectorMessage)
#guard runRefuses numberAlias (.illegalInEval (aliasTargetNotStaticPathMessage "(num)"))
#guard runRefuses noOutput .explicitParamsRequireOutput
#guard runRefuses unevenHeads (.branchArityMismatch "Bad" 1 2)
#guard runRefuses unevenOutputs (.branchOutputArityMismatch "Bad" 1 2)

/-! ## The pure check refuses each fixture with its violation -/

/-- The typed public admission check refuses `e` with exactly the violation `expected`. -/
def checkRefuses (e : Expr) (expected : AdmissionViolation) : Bool :=
  match checkProgramAdmission e with
  | .error v => v == expected
  | _ => false

/-- The typed public admission check accepts `e`. -/
def checkAccepts (e : Expr) : Bool :=
  match checkProgramAdmission e with
  | .ok _ => true
  | _ => false

#guard checkRefuses hostOnAlgorithm .hostMisplaced
#guard checkRefuses hostReused (.hostIncoherent 0)
#guard checkRefuses aliasCopied (.declarationConflict (.aliasTarget "F" "G"))
#guard checkRefuses materializerHeld (.internalOperation .materializer)
#guard checkRefuses materializerCalled (.internalOperation .materializer)
#guard checkRefuses materializerInHostScope (.internalOperation .materializer)
#guard checkAccepts ownM && checkRefuses otherInternalSteps (.internalOperation .mapElement)
#guard checkRefuses singletonPattern .singletonSequencePattern
#guard checkRefuses twoCollectors .multipleCollectingCaptures
#guard checkRefuses repeatedCollector .repeatedNameIncludesCollecting
#guard checkRefuses nestedMeta .invalidMetaParameter
#guard checkRefuses aliasLoop .aliasCycle
#guard checkRefuses familyDirectCollector .familyDirectCollector
#guard checkRefuses familyLoneCollector .familyDirectCollector
#guard checkRefuses familyTwoNestedCollectors .multipleCollectingCaptures
#guard checkRefuses familyRepeatedCollector .repeatedNameIncludesCollecting
#guard checkRefuses familyTwoDirectCollectors .multipleCollectingCaptures
#guard checkAccepts familyNestedCollector
#guard checkRefuses numberAlias (.aliasTargetNotStaticPath "(num)")
#guard checkRefuses noOutput .explicitParamsRequireOutput
#guard checkRefuses unevenHeads (.branchArity "Bad" 1 2)
#guard checkRefuses unevenOutputs (.branchOutputArity "Bad" 1 2)
#guard checkAccepts (twoOpened (hostAt 0 [pShared]) (hostAt 0 [pShared]))

/-! ## Diagnostic precedence -/

/-- An ANONYMOUS clause family, a block literal, so its arity diagnostics carry the placeholder
    label `conditional`. Its second branch differs from the first in OUTPUT count, its third in
    INPUT count. The input arity is compared over every branch before any output arity, so the
    third branch's input mismatch is the error, although the second branch comes first. -/
def competingArities : Expr := .algorithmExpr (.conditional none [] [
  ⟨ .litInt 0, alg [] [] [] [num 1] ⟩,
  ⟨ .litInt 1, alg [] [] [] [num 1, num 2] ⟩,
  ⟨ .sequenceValue [.bind "a", .bind "b"], alg [] [] [] [num 3] ⟩])
#guard (match checkProgramAdmission competingArities with
  | .error (.branchArity "conditional" 1 2) => true
  | _ => false)
#guard refuses competingArities (.branchArityMismatch "conditional" 1 2)
#guard runRefuses competingArities (.branchArityMismatch "conditional" 1 2)

/-- The same family without its third branch: the output mismatch of the second branch is then
    the error. -/
def outputOnlyArities : Expr := .algorithmExpr (.conditional none [] [
  ⟨ .litInt 0, alg [] [] [] [num 1] ⟩,
  ⟨ .litInt 1, alg [] [] [] [num 1, num 2] ⟩])
#guard checkRefuses outputOnlyArities (.branchOutputArity "conditional" 1 2)
#guard refuses outputOnlyArities (.branchOutputArityMismatch "conditional" 1 2)
#guard runRefuses outputOnlyArities (.branchOutputArityMismatch "conditional" 1 2)

-- Held as the property `F`, the family's diagnostics carry the property's name; the
-- algorithm-level check carries the label it is given, and so does its `EvalM` entry, from both
-- entry states, each returned unchanged.
#guard checkRefuses (holding [privateProp "F" (.conditional none [] [
    ⟨ .litInt 0, alg [] [] [] [num 1] ⟩,
    ⟨ .litInt 1, alg [] [] [] [num 1, num 2] ⟩,
    ⟨ .sequenceValue [.bind "a", .bind "b"], alg [] [] [] [num 3] ⟩])])
  (.branchArity "F" 1 2)
def competingFamily : Algorithm := .conditional none [] [
  ⟨ .litInt 0, alg [] [] [] [num 1] ⟩,
  ⟨ .litInt 1, alg [] [] [] [num 1, num 2] ⟩,
  ⟨ .sequenceValue [.bind "a", .bind "b"], alg [] [] [] [num 3] ⟩]
#guard (match checkAlgorithmAdmission competingFamily "G" with
  | .error v => v == .branchArity "G" 1 2
  | _ => false)
#guard (let v := validateExplicitParamOutputInvariant competingFamily "G"
  let expected := reprStr (Error.branchArityMismatch "G" 1 2)
  match v.runState EvalState.empty, v.runState busy with
  | (.error a, t₀), (.error b, t₁) =>
      reprStr a == expected && reprStr b == expected &&
        reprStr t₀ == reprStr EvalState.empty && reprStr t₁ == reprStr busy
  | _, _ => false)

/-- A host token on a property's identity is misplaced, like one on an algorithm. -/
def hostOnProperty : Expr := holding [{ privateProp "P" (alg [] [] [] [num 1]) with identity := some (.host 5) }]
#guard checkRefuses hostOnProperty .hostMisplaced
#guard refuses hostOnProperty
  (.illegalInEval "a host scope identity may only mark an ownerless host-built parent scope level")
#guard runRefuses hostOnProperty (.illegalInEval hostIdentityMisplacedMessage)

/-- A host level that carries an activation is misplaced: the block whose body is `1` under the host
    level of token `4` that carries the activation `3`. -/
def hostWithActivation : Expr :=
  .algorithmExpr (.mk (some (.mk none [] [] [] [] [] (some 3) (some (.host 4)))) [] [] [] [num 1])
#guard checkRefuses hostWithActivation .hostMisplaced
#guard refuses hostWithActivation (.illegalInEval hostIdentityMisplacedMessage)
#guard refuses hostWithActivation
  (.illegalInEval "a host scope identity may only mark an ownerless host-built parent scope level")

/-! ### An activated host level as received (owner decision of 2026-12-07, option 2)

Identification gives every scope level no activation, so the public admission check of the
identified tree accepts `hostWithActivation`. The public run therefore first checks the program AS
RECEIVED (`checkIncomingProgram`) and refuses a host level that carries an activation with the
misplaced-token error, the one the raw check reports. A host level with no activation and an untagged
level with an activation are admitted, raw and public. -/

/-- Keep the final state of the public run from the supplied entry state. -/
def runFrom (e : Expr) (s : EvalState) : EvalOutcome Result × EvalState := (runResultM e).runState s

/-- The public run returns `expected`. -/
def runYields (e : Expr) (expected : Result) : Bool :=
  reprStr (runResult e) == reprStr (EvalOutcome.ok expected : EvalOutcome Result)

#guard hostWithActivation.holdsActivatedHostLevel
#guard !((identifyPropertyExpr hostWithActivation).run' 0).holdsActivatedHostLevel
#guard checkAccepts ((identifyPropertyExpr hostWithActivation).run' 0)
-- The exact error and payload of the public run, from two entry states, each returned unchanged.
#guard runRefuses hostWithActivation
  (.illegalInEval "a host scope identity may only mark an ownerless host-built parent scope level")
#guard reprStr (runFrom hostWithActivation EvalState.empty) ==
  reprStr ((EvalOutcome.error (.illegalInEval hostIdentityMisplacedMessage) : EvalOutcome Result), EvalState.empty)
#guard reprStr (runFrom hostWithActivation busy) ==
  reprStr ((EvalOutcome.error (.illegalInEval hostIdentityMisplacedMessage) : EvalOutcome Result), busy)
-- The incoming check's own violation and its translation.
#guard reprStr (checkIncomingProgram hostWithActivation) ==
  reprStr (Except.error .hostMisplaced : Except AdmissionViolation Unit)
#guard reprStr ((validateIncomingProgram hostWithActivation).runState busy) ==
  reprStr ((EvalOutcome.error (.illegalInEval hostIdentityMisplacedMessage) : EvalOutcome Unit), busy)

/-- The same block under the host level of token `4` with no activation. -/
def hostTokenOnly : Expr :=
  .algorithmExpr (.mk (some (.mk none [] [] [] [] [] none (some (.host 4)))) [] [] [] [num 1])
#guard !hostTokenOnly.holdsActivatedHostLevel && checkAccepts hostTokenOnly && accepts hostTokenOnly
#guard reprStr (checkIncomingProgram hostTokenOnly) == reprStr (Except.ok () : Except AdmissionViolation Unit)
#guard runYields hostTokenOnly (.atom 1)

-- A stop on the very first evaluator entry can fire only for the admitted control.
#guard (BreakpointReplay.openRunStops hostWithActivation (fun _ _ => true)).isNone
#guard BreakpointReplay.openRunStops hostTokenOnly (fun _ _ => true) == some true

/-- The same block under an untagged level that carries the activation `3`: no host token, so no host
    object, and the incoming check does not apply. -/
def untaggedActivated : Expr :=
  .algorithmExpr (.mk (some (.mk none [] [] [] [] [] (some 3) none)) [] [] [] [num 1])
#guard !untaggedActivated.holdsActivatedHostLevel && checkAccepts untaggedActivated
#guard runYields untaggedActivated (.atom 1)

/-- An ordinary program as elaboration writes it, with no host level: `A = 2` and the row `A + 1`. -/
def ordinarySource : Expr :=
  .algorithmExpr ((alg [] [] [{ privateProp "A" ((alg [] [] [] [num 2]).withDeclarationId (some (.syntax 1))) with
      identity := some (.syntax 2) }] [.binary .add (.resolve "A") (num 1)]).withDeclarationId (some (.syntax 0)))
#guard !ordinarySource.holdsActivatedHostLevel && checkAccepts ordinarySource
#guard runYields ordinarySource (.atom 3)

/-- The activated host level deeper in the tree: as the grandparent of a host level, as the parent of
    a property's algorithm, and in an `open` target. -/
def activatedGrandparent : Expr :=
  .algorithmExpr (.mk (some (.mk (some (.mk none [] [] [] [] [] (some 3) (some (.host 4)))) [] [] [] [] [] none
    (some (.host 5)))) [] [] [] [num 1])
def activatedInProperty : Expr :=
  holding [privateProp "P" (.mk (some (.mk none [] [] [] [] [] (some 3) (some (.host 4)))) [] [] [] [num 1])]
def activatedInOpen : Expr := .algorithmExpr (alg [] [hostWithActivation] [] [num 7])
#guard [activatedGrandparent, activatedInProperty, activatedInOpen].all fun e =>
  e.holdsActivatedHostLevel && checkRefuses e .hostMisplaced &&
    runRefuses e (.illegalInEval hostIdentityMisplacedMessage)

/-- One token on two different host levels is incoherent, reported with ITS token. -/
def hostReused17 : Expr := twoOpened (hostAt 17 [pShared]) (hostAt 17)
#guard checkRefuses hostReused17 (.hostIncoherent 17)
#guard refuses hostReused17 (.illegalInEval (hostProvenanceIncoherentMessage 17))
#guard runRefuses hostReused17 (.illegalInEval (hostProvenanceIncoherentMessage 17))

/-- A block opened under the scope `scope`. -/
def blockUnder (scope : ScopeCtx) : Expr := .algorithmExpr (.mk (some scope) [] [] [] [num 1])

/-- Two incoherent tokens, `first` met first in the scan: each level is met twice, with and
    without a member. -/
def twoConflicts (first second : Nat) : Expr := .algorithmExpr (alg []
  [blockUnder (hostAt first [pShared]), blockUnder (hostAt second [pShared]),
   blockUnder (hostAt first), blockUnder (hostAt second)] [] [num 7])
-- The first conflict in scan order is reported, with its own token.
#guard checkRefuses (twoConflicts 17 23) (.hostIncoherent 17)
#guard checkRefuses (twoConflicts 23 17) (.hostIncoherent 23)
#guard refuses (twoConflicts 17 23) (.illegalInEval "host scope identity 17 marks two different scope levels")
#guard runRefuses (twoConflicts 23 17) (.illegalInEval (hostProvenanceIncoherentMessage 23))
-- A misplaced token outranks an incoherent one, wherever each occurs.
#guard checkRefuses (.listLiteral [hostReused17, hostOnAlgorithm]) .hostMisplaced
#guard checkRefuses (.listLiteral [hostOnAlgorithm, hostReused17]) .hostMisplaced
-- The host check runs before the walk: an incoherent token outranks an earlier walk violation.
#guard checkRefuses (.listLiteral [noOutput, hostReused17]) (.hostIncoherent 17)
#guard refuses (.listLiteral [noOutput, hostReused17]) (.illegalInEval (hostProvenanceIncoherentMessage 17))

/-- Two copies of one host level whose property carries no shared identity. The raw tree is
    coherent. The public run checks the IDENTIFIED tree, where identification gives the two
    copies' properties different identities, so the token becomes incoherent. -/
def anonymousCopies : Expr :=
  let p := privateProp "P" (alg [] [] [] [num 1])
  twoOpened (hostAt 17 [p]) (hostAt 17 [p])
#guard checkAccepts anonymousCopies
#guard checkRefuses ((identifyPropertyExpr anonymousCopies).run' 0) (.hostIncoherent 17)
#guard runRefuses anonymousCopies (.illegalInEval (hostProvenanceIncoherentMessage 17))

/-! ## The alias declaration rule (FWD-03) -/

-- A host-token violation outranks an alias declaration conflict, in either order.
#guard checkRefuses (.listLiteral [aliasCopied, hostReused17]) (.hostIncoherent 17)
#guard checkRefuses (.listLiteral [aliasCopied, hostOnAlgorithm]) .hostMisplaced
-- An alias declaration conflict outranks every walk violation, even an earlier one.
#guard checkRefuses (.listLiteral [noOutput, aliasCopied]) (.declarationConflict (.aliasTarget "F" "G"))
#guard refuses (.listLiteral [aliasLoop, aliasCopied]) (.illegalInEval (aliasDeclarationConflictMessage "F" "G"))
#guard runRefuses (.listLiteral [numberAlias, aliasCopied]) (.illegalInEval (aliasDeclarationConflictMessage "F" "G"))

/-- `aliasCopied` with the targets `first` and `second`. -/
def aliasCopiedTo (first second : Ident) : Expr :=
  holding [privateProp "A" (.alias none [] [] (resolve first) (some (.shared 900))),
    privateProp "B" (.alias none [] [] (resolve second) (some (.shared 900)))]
-- The first conflicting occurrence in traversal order is reported, with the first target recorded
-- for the declaration and the first one that disagrees with it.
#guard checkRefuses (.listLiteral [aliasCopiedTo "F" "G", aliasCopiedTo "H" "K"])
  (.declarationConflict (.aliasTarget "F" "G"))
#guard checkRefuses (.listLiteral [aliasCopiedTo "H" "K", aliasCopiedTo "F" "G"])
  (.declarationConflict (.aliasTarget "H" "K"))
#guard checkRefuses (holding [privateProp "A" (.alias none [] [] (resolve "F") (some (.shared 900))),
    privateProp "B" (.alias none [] [] (resolve "F") (some (.shared 900))),
    privateProp "C" (.alias none [] [] (resolve "G") (some (.shared 900))),
    privateProp "D" (.alias none [] [] (resolve "H") (some (.shared 900)))])
  (.declarationConflict (.aliasTarget "F" "G"))
-- One target per declaration, wherever it is declared: one declaration with different targets in two
-- levels is refused; one target repeated in one level and in two, and two declarations with one
-- spelling, are admitted.
#guard checkAccepts (.listLiteral [aliasCopiedTo "F" "F", holding [privateProp "F" (alg [] [] [] [num 1]),
  privateProp "A" (.alias none [] [] (resolve "F") (some (.shared 900)))]])
/-- One alias declaration with the target `F` at the root and the target `G` in the nested level `L`. -/
def aliasTwoLevels : Expr :=
  holding [privateProp "F" (alg [] [] [] [num 1]), privateProp "G" (alg [] [] [] [num 2]),
    privateProp "A" (.alias none [] [] (resolve "F") (some (.shared 900))),
    privateProp "L" (alg [] [] [privateProp "A" (.alias none [] [] (resolve "G") (some (.shared 900)))] [resolve "A"])]
#guard checkRefuses aliasTwoLevels (.declarationConflict (.aliasTarget "F" "G"))
#guard checkAccepts (holding [privateProp "F" (alg [] [] [] [num 1]), privateProp "G" (alg [] [] [] [num 2]),
  privateProp "A" (.alias none [] [] (resolve "F") (some (.shared 901))),
  privateProp "B" (.alias none [] [] (resolve "G") (some (.shared 902)))])

/-! ## The internal materializer: after the host token check and the one declaration rule, before the walk -/

-- A host-token violation and an alias declaration conflict outrank it, in either order.
#guard checkRefuses (.listLiteral [materializerHeld, hostReused17]) (.hostIncoherent 17)
#guard checkRefuses (.listLiteral [hostOnAlgorithm, materializerCalled]) .hostMisplaced
#guard checkRefuses (.listLiteral [materializerHeld, aliasCopied]) (.declarationConflict (.aliasTarget "F" "G"))
-- It outranks every walk violation, even an earlier one.
#guard checkRefuses (.listLiteral [noOutput, materializerHeld]) (.internalOperation .materializer)
#guard refuses (.listLiteral [unevenHeads, materializerCalled]) (.illegalInEval internalMaterializerMessage)
#guard runRefuses (.listLiteral [aliasLoop, materializerInHostScope]) (.illegalInEval internalMaterializerMessage)

/-! ## An alias's other parts (FWD-03): its kind, own `open` targets and own declarations

Two aliases of one declaration with the one written target `G` also agree on their kind, their own
`open` targets and their own declarations, wherever they are declared. -/

/-- The shared target `G`, whose public member is `X = 1`. -/
def gShared : PropDef := privateProp "G" (alg [] [] [publicProp "X" (alg [] [] [] [num 1])] [num 0])

/-- An alias of the declaration `id` with the written target `G`. -/
def gAlias (id : Nat) (reference : Bool := true) (opens : List Expr := []) (props : List PropDef := []) : Algorithm :=
  .alias none opens props (resolve "G") (some (.shared id)) reference

/-- An own member `X = 2` whose algorithm is the declaration `algId`. -/
def ownX (algId : Nat) (isPublic : Bool := true) : PropDef :=
  { name := "X", alg := (alg [] [] [] [num 2]).withDeclarationId (some (.shared algId)), isPublic := isPublic }

/-- One level holding `G`, the open targets `L1` and `L2`, and the aliases `A` and `B`. -/
def fieldLevel (a b : Algorithm) : Expr :=
  holding [gShared, privateProp "L1" (alg [] [] [] [num 1]), privateProp "L2" (alg [] [] [] [num 2]),
    privateProp "A" a, privateProp "B" b]

def kindCopied : Expr := fieldLevel (gAlias 930) (gAlias 930 false)
def kindCopiedCarrierFirst : Expr := fieldLevel (gAlias 930 false) (gAlias 930)
def opensCopied : Expr := fieldLevel (gAlias 931 true [resolve "L1"]) (gAlias 931 true [resolve "L2"])
def declarationsCopied : Expr := fieldLevel (gAlias 932 false [] [ownX 940]) (gAlias 932 false [] [ownX 941])
#guard checkRefuses kindCopied (.declarationConflict (.aliasKind "G" true))
#guard checkRefuses kindCopiedCarrierFirst (.declarationConflict (.aliasKind "G" false))
#guard checkRefuses opensCopied (.declarationConflict (.aliasOpens "G"))
#guard checkRefuses declarationsCopied (.declarationConflict (.aliasDeclarations "G"))
#guard refuses kindCopied (.illegalInEval (declarationConflictMessage (.aliasKind "G" true)))
#guard refuses opensCopied (.illegalInEval (declarationConflictMessage (.aliasOpens "G")))
#guard runRefuses kindCopiedCarrierFirst (.illegalInEval (declarationConflictMessage (.aliasKind "G" false)))
#guard runRefuses declarationsCopied (.illegalInEval (declarationConflictMessage (.aliasDeclarations "G")))
-- A declaration differs in its visibility, its name, an added member or the order of two opens.
#guard checkRefuses (fieldLevel (gAlias 932 false [] [ownX 940]) (gAlias 932 false [] [ownX 940 false]))
  (.declarationConflict (.aliasDeclarations "G"))
#guard checkRefuses (fieldLevel (gAlias 932 false [] [ownX 940]) (gAlias 932 false [] [{ ownX 940 with name := "Y" }]))
  (.declarationConflict (.aliasDeclarations "G"))
#guard checkRefuses (fieldLevel (gAlias 932 false [] []) (gAlias 932 false [] [ownX 940]))
  (.declarationConflict (.aliasDeclarations "G"))
#guard checkRefuses (fieldLevel (gAlias 931 true [resolve "L1", resolve "L2"]) (gAlias 931 true [resolve "L2", resolve "L1"]))
  (.declarationConflict (.aliasOpens "G"))
-- The fields are compared in order: the kind, then the opens, then the declarations.
#guard checkRefuses (fieldLevel (gAlias 933 true [resolve "L1"] [ownX 940]) (gAlias 933 false [resolve "L2"] [ownX 941]))
  (.declarationConflict (.aliasKind "G" true))
#guard checkRefuses (fieldLevel (gAlias 933 true [resolve "L1"] [ownX 940]) (gAlias 933 true [resolve "L2"] [ownX 941]))
  (.declarationConflict (.aliasOpens "G"))
-- Controls: a fresh identity and an equal copy are admitted.
#guard checkAccepts (fieldLevel (gAlias 930) (gAlias 934 false))
#guard checkAccepts (fieldLevel (gAlias 932 false [resolve "L1"] [ownX 940]) (gAlias 932 false [resolve "L1"] [ownX 940]))
#guard accepts (fieldLevel (gAlias 930) (gAlias 934 false))
/-- One alias declaration that is a transparent reference at the root and a structural forwarding
    carrier in the nested level `L`. -/
def kindTwoLevels : Expr :=
  holding [gShared, privateProp "A" (gAlias 930),
    privateProp "L" (alg [] [] [gShared, privateProp "B" (gAlias 930 false)] [num 0])]
-- The rule holds across declaring levels.
#guard checkRefuses kindTwoLevels (.declarationConflict (.aliasKind "G" true))
/-- Two copies of one alias declaration in one level whose own member `X` is the same written
    declaration, the second under a property identity of its own. -/
def memberSlot : Expr :=
  fieldLevel (gAlias 932 false [] [ownX 940]) (gAlias 932 false [] [{ ownX 940 with identity := some (.shared 950) }])
-- A property identity of its own is no difference between the written members
-- (`declarationMemberListsAgree`).
#guard checkAccepts memberSlot && accepts memberSlot
-- A host-token violation and a written-target conflict outrank it, in either order.
#guard checkRefuses (.listLiteral [kindCopied, hostReused17]) (.hostIncoherent 17)
#guard checkRefuses (.listLiteral [kindCopied, aliasCopied]) (.declarationConflict (.aliasTarget "F" "G"))
#guard checkRefuses (fieldLevel (gAlias 935) (.alias none [] [] (resolve "L1") (some (.shared 935)) false))
  (.declarationConflict (.aliasTarget "G" "L1"))
-- It outranks the materializer and every walk violation, even earlier ones.
#guard checkRefuses (.listLiteral [materializerHeld, kindCopied]) (.declarationConflict (.aliasKind "G" true))
#guard checkRefuses (.listLiteral [noOutput, kindCopied]) (.declarationConflict (.aliasKind "G" true))
#guard runRefuses (.listLiteral [aliasLoop, opensCopied]) (.illegalInEval (declarationConflictMessage (.aliasOpens "G")))
-- The first field conflict in traversal order is reported.
#guard checkRefuses (.listLiteral [opensCopied, kindCopied]) (.declarationConflict (.aliasOpens "G"))
#guard checkRefuses (.listLiteral [kindCopied, opensCopied]) (.declarationConflict (.aliasKind "G" true))

/-! ## The own declarations of one declaration

Every occurrence of one declaration presents one list of own declarations
(`DeclarationField.declarations`), compared as written. -/

/-- An algorithm `{ value }` of the declaration `n`. -/
def declared (n : Nat) (value : Int) : Algorithm := (alg [] [] [] [num value]).withDeclarationId (some (.shared n))

/-- `P = x` at the root and `Q = { P = y; 0 }`, both `P` carrying the property identity 970. -/
def propertyLevel (x y : Algorithm) : Expr :=
  holding [{ privateProp "P" x with identity := some (.shared 970) },
    privateProp "Q" (alg [] [] [{ privateProp "P" y with identity := some (.shared 970) }] [num 0])]

/-- An occurrence of the declaration 980 holding `props`. -/
def occurrence (props : List PropDef) : Algorithm := (alg [] [] props [num 0]).withDeclarationId (some (.shared 980))

/-- The member `X = 1` of declaration 981 under its own property identity. -/
def memberX : PropDef := { privateProp "X" (declared 981 1) with identity := some (.shared 983) }

/-- The member `Y = 2` of declaration 982 under its own property identity. -/
def memberY : PropDef := { privateProp "Y" (declared 982 2) with identity := some (.shared 984) }

/-- The own member `X = 2` of declaration 940 under the explicit property identity 960: the same
    property wherever it is declared. -/
def sharedX : PropDef := { ownX 940 with identity := some (.shared 960) }

/-- Two occurrences of the declaration 980 in one level, `{ X }` and `{ X; Y }`. -/
def listsCopied : Expr :=
  holding [privateProp "U" (occurrence [memberX]), privateProp "V" (occurrence [memberX, memberY])]

/-- Two occurrences of the declaration 980 in one level with the one list `{ X }`. -/
def oneList : Expr := holding [privateProp "U" (occurrence [memberX]), privateProp "V" (occurrence [memberX])]

#guard checkRefuses listsCopied (.declarationConflict .declarations)
#guard refuses listsCopied (.illegalInEval (declarationConflictMessage .declarations))
#guard runRefuses listsCopied (.illegalInEval (declarationConflictMessage .declarations))
-- Controls: one declaration written in two levels, and one list of one declaration twice.
#guard checkAccepts (propertyLevel (declared 971 1) (declared 971 1)) && accepts (propertyLevel (declared 971 1) (declared 971 1))
#guard checkAccepts oneList && accepts oneList
-- A host-token violation, a written-target conflict and a field conflict outrank it.
#guard checkRefuses (.listLiteral [listsCopied, hostReused17]) (.hostIncoherent 17)
#guard checkRefuses (.listLiteral [listsCopied, aliasCopied]) (.declarationConflict (.aliasTarget "F" "G"))
#guard checkRefuses (.listLiteral [listsCopied, kindCopied]) (.declarationConflict (.aliasKind "G" true))
-- It outranks the materializer and every walk violation, even earlier ones.
#guard checkRefuses (.listLiteral [materializerHeld, listsCopied]) (.declarationConflict .declarations)
#guard checkRefuses (.listLiteral [noOutput, listsCopied]) (.declarationConflict .declarations)
#guard runRefuses (.listLiteral [aliasLoop, listsCopied]) (.illegalInEval (declarationConflictMessage .declarations))
-- The algorithm-level check applies it in the same place.
#guard match listsCopied with
  | .algorithmExpr a => match checkAlgorithmAdmission a with
      | .error v => v == .declarationConflict .declarations
      | .ok () => false
  | _ => false

/-! ## The internal pipeline operations: after the one declaration rule

Both admission checks refuse a tree that holds, anywhere and whether called or not, a builtin the
evaluator allocates for a lazy stage (`internalOperationViolation?`): the materializer first, then the map
element step, the filter verdict step and the take verdict step, each scanned over the whole tree. The
scan matches the builtin, never a name. The evaluator still allocates and applies all four after
admission. -/

/-- The internal step `b` as the private member `S`, never called. -/
def stepHeld (b : Builtin) : Expr := holding [privateProp "S" (.builtin b)]
/-- The internal step `b` called directly, with one list per parameter of its fixed supply. -/
def stepCalled (b : Builtin) : Expr :=
  .algorithmExpr (alg [] [] [] [.call (.algorithmExpr (.builtin b)) ((builtinSignature b).map fun _ => .listLiteral [num 0])])
/-- The internal step `b` as a member of a member. -/
def stepNested (b : Builtin) : Expr := holding [privateProp "P" (alg [] [] [privateProp "S" (.builtin b)] [num 1])]
/-- The internal step `b` in a clause-family branch body. -/
def stepInBranch (b : Builtin) : Expr := holding [privateProp "F" (.conditional none [] [
  ⟨ .litInt 0, alg [] [] [privateProp "S" (.builtin b)] [num 1] ⟩,
  ⟨ .bind "x", alg [] [] [] [param "x"] ⟩])]
/-- The internal step `b` as a member of a host-built parent scope. -/
def stepInHostScope (b : Builtin) : Expr :=
  .algorithmExpr (alg [] [.algorithmExpr (.mk (some (hostAt 31 [privateProp "S" (.builtin b)])) [] [] [] [num 1])] [] [num 7])
/-- The internal step `b` as a member of the outer level of a host-built parent chain. -/
def stepInOuterHostScope (b : Builtin) : Expr :=
  .algorithmExpr (.mk (some (hostAt 34 [] (some (hostAt 35 [privateProp "S" (.builtin b)])))) [] [] [] [num 1])
/-- The internal step `b` as an `open` target of a host-built parent scope. -/
def stepInHostOpen (b : Builtin) : Expr :=
  .algorithmExpr (.mk (some (.mk none [] [.algorithmExpr (.builtin b)] [] [] [] none (some (.host 36)))) [] [] [] [num 1])
/-- The internal step `b` as the branch body of a host-built parent scope (an untagged level: a host
    token on a level with branches or output rows is misplaced). -/
def stepInParentBranch (b : Builtin) : Expr :=
  .algorithmExpr (.mk (some (.mk none [] [] [] [] [⟨ .litInt 0, .builtin b ⟩] none none)) [] [] [] [num 1])
/-- The internal step `b` as an output row of a host-built parent scope. -/
def stepInParentRow (b : Builtin) : Expr :=
  .algorithmExpr (.mk (some (.mk none [] [] [] [.algorithmExpr (.builtin b)] [] none none)) [] [] [] [num 1])
/-- The internal step `b` as an `open` target. -/
def stepInOpen (b : Builtin) : Expr := .algorithmExpr (alg [] [.algorithmExpr (.builtin b)] [] [num 7])
/-- The internal step `b` as the argument of the member call `R.F(b)`. -/
def stepInDotArgs (b : Builtin) : Expr :=
  .algorithmExpr (alg [] [] [privateProp "R" (alg [] [] [publicProp "F" (alg ["a"] [] [] [param "a"])] [num 0])]
    [.dotCall (resolve "R") "F" (some [.algorithmExpr (.builtin b)])])
/-- The internal step `b` as an alias target, which the walk refuses as no static path. -/
def stepAliasTarget (b : Builtin) : Expr := holding [privateProp "A" (.alias none [] [] (.algorithmExpr (.builtin b)))]

/-- The placements of the internal step `b` that every other check admits: held, called, nested in a
    member, in a clause-family branch, in host-built parent scopes (a member, an outer level, an `open`
    target, a branch and an output row), in an `open` target and among a member call's arguments. -/
def stepPlacementsClean (b : Builtin) : List Expr :=
  [stepHeld b, stepCalled b, stepNested b, stepInBranch b, stepInHostScope b, stepInOuterHostScope b,
   stepInHostOpen b, stepInParentBranch b, stepInParentRow b, stepInOpen b, stepInDotArgs b]

/-- Every placement of the internal step `b` the guards check. -/
def stepPlacements (b : Builtin) : List Expr := stepPlacementsClean b ++ [stepAliasTarget b]

/-- The algorithm-level check refuses the root algorithm of `e` with `v`, and its entry refuses it with
    `v`'s error from both entry states, returning each unchanged. -/
def algorithmRefuses (e : Expr) (v : AdmissionViolation) : Bool :=
  match e with
  | .algorithmExpr a =>
    (match checkAlgorithmAdmission a with
     | .error w => w == v
     | _ => false) &&
    (let entry := validateExplicitParamOutputInvariant a
     match entry.runState EvalState.empty, entry.runState busy with
     | (.error x, t₀), (.error y, t₁) =>
         reprStr x == reprStr v.toError && reprStr y == reprStr v.toError &&
           reprStr t₀ == reprStr EvalState.empty && reprStr t₁ == reprStr busy
     | _, _ => false)
  | _ => false

/-- The algorithm-level check accepts the root algorithm of `e`. -/
def algorithmAccepts (e : Expr) : Bool :=
  match e with
  | .algorithmExpr a => (checkAlgorithmAdmission a).toBool
  | _ => false

/-- Both admission checks refuse `e` with `v`: the program check, its entry from both entry states, the
    public run, and the algorithm-level check of its root with its entry from both entry states. -/
def bothRefuse (e : Expr) (v : AdmissionViolation) : Bool :=
  checkRefuses e v && refuses e v.toError && runRefuses e v.toError && algorithmRefuses e v

-- Each operation on its own, at every placement, through both checks, with its own diagnostic.
#guard (stepPlacements .mappedBuiltin).all fun e => bothRefuse e (.internalOperation .mapElement)
#guard (stepPlacements .keptBuiltin).all fun e => bothRefuse e (.internalOperation .filterVerdict)
#guard (stepPlacements .takenBuiltin).all fun e => bothRefuse e (.internalOperation .takeVerdict)
#guard (stepPlacements .materializedBuiltin).all fun e => bothRefuse e (.internalOperation .materializer)
-- The exact messages, through the public run.
#guard runRefuses (stepHeld .mappedBuiltin) (.illegalInEval
  "a program may not hold the internal map element step: only the evaluator applies it, when it computes one position of a lazy map result")
#guard runRefuses (stepHeld .keptBuiltin) (.illegalInEval
  "a program may not hold the internal filter verdict step: only the evaluator applies it, when it decides whether a lazy filter result keeps one candidate")
#guard runRefuses (stepHeld .takenBuiltin) (.illegalInEval
  "a program may not hold the internal take verdict step: only the evaluator applies it, when it decides whether a lazy take result keeps one candidate")
#guard runRefuses (stepHeld .materializedBuiltin) (.illegalInEval
  "a program may not hold the internal list materializer: only the evaluator applies it, when it reads a lazy list whole")
-- The order of the steps: the materializer first, then the map element, filter verdict and take verdict
-- steps, wherever each occurs.
#guard checkRefuses (.listLiteral [stepHeld .takenBuiltin, stepHeld .keptBuiltin]) (.internalOperation .filterVerdict)
#guard checkRefuses (.listLiteral [stepHeld .takenBuiltin, stepInBranch .mappedBuiltin]) (.internalOperation .mapElement)
#guard checkRefuses (.listLiteral [stepHeld .mappedBuiltin, materializerHeld]) (.internalOperation .materializer)
#guard checkRefuses (.listLiteral [materializerCalled, stepInHostScope .keptBuiltin]) (.internalOperation .materializer)
#guard bothRefuse (holding [privateProp "T" (.builtin .takenBuiltin), privateProp "K" (.builtin .keptBuiltin)])
  (.internalOperation .filterVerdict)
#guard bothRefuse (holding [privateProp "P" (.builtin .mappedBuiltin), privateProp "M" (.builtin .materializedBuiltin)])
  (.internalOperation .materializer)
#guard bothRefuse otherInternalSteps (.internalOperation .mapElement)
-- The host token check and the one declaration rule outrank it, in either order.
#guard checkRefuses (.listLiteral [stepHeld .keptBuiltin, hostReused17]) (.hostIncoherent 17)
#guard checkRefuses (.listLiteral [hostOnAlgorithm, stepCalled .takenBuiltin]) .hostMisplaced
#guard checkRefuses (.listLiteral [stepHeld .mappedBuiltin, aliasCopied]) (.declarationConflict (.aliasTarget "F" "G"))
#guard checkRefuses (.listLiteral [stepHeld .takenBuiltin, kindCopied]) (.declarationConflict (.aliasKind "G" true))
#guard checkRefuses (.listLiteral [stepHeld .keptBuiltin, listsCopied]) (.declarationConflict .declarations)
#guard checkRefuses (.listLiteral [listsCopied, stepHeld .mappedBuiltin]) (.declarationConflict .declarations)
-- The same at the algorithm level: a host token on the root, one declaration with two lists of own
-- declarations.
#guard bothRefuse (.algorithmExpr ((alg [] [] [privateProp "S" (.builtin .takenBuiltin)] [num 1]).withDeclarationId
  (some (.host 0)))) .hostMisplaced
#guard bothRefuse (holding [privateProp "U" (occurrence [memberX]), privateProp "V" (occurrence [memberX, memberY]),
    privateProp "S" (.builtin .keptBuiltin)])
  (.declarationConflict .declarations)
-- It outranks every walk violation, even an earlier one.
#guard checkRefuses (.listLiteral [noOutput, stepHeld .keptBuiltin]) (.internalOperation .filterVerdict)
#guard refuses (.listLiteral [unevenHeads, stepCalled .takenBuiltin]) (.illegalInEval internalTakeVerdictMessage)
#guard runRefuses (.listLiteral [aliasLoop, stepInOpen .mappedBuiltin]) (.illegalInEval internalMapElementMessage)
#guard bothRefuse (holding [privateProp "Bad" (alg ["x"] [] [] []), privateProp "K" (.builtin .keptBuiltin)])
  (.internalOperation .filterVerdict)
-- A non-static alias target that IS an internal step reports the step, not the walk's alias violation.
#guard checkRefuses (stepAliasTarget .takenBuiltin) (.internalOperation .takeVerdict)
#guard checkRefuses (holding [privateProp "A" (.alias none [] [] (num 1))]) (.aliasTargetNotStaticPath "(num)")
-- An activated host level outranks it on the public run, as received.
#guard checkRefuses (.listLiteral [stepHeld .keptBuiltin, hostWithActivation]) .hostMisplaced
#guard runRefuses (.listLiteral [stepHeld .keptBuiltin, hostWithActivation]) (.illegalInEval hostIdentityMisplacedMessage)

/-- Ordinary declarations named like the steps, the public builtins or the materializer `M`, each read
    once: the scan matches builtins, never names. -/
def similarNames : Expr :=
  .algorithmExpr (alg [] [] [privateProp "map" (alg ["a", "b"] [] [] [param "a"]),
    privateProp "mapped" (alg ["a", "b"] [] [] [param "b"]), privateProp "kept" (alg ["a"] [] [] [param "a"]),
    privateProp "taken" (alg [] [] [] [num 2]), privateProp "materialized" (alg [] [] [] [num 3]),
    privateProp "M" (alg ["a", "b"] [] [] [param "a"])]
    [.call (resolve "map") [num 1, num 2], .call (resolve "mapped") [num 1, num 2], .call (resolve "kept") [num 4],
     resolve "taken", resolve "materialized", .call (resolve "M") [num 5, num 6]])
#guard checkAccepts similarNames && accepts similarNames && algorithmAccepts similarNames
#guard runYields similarNames (.sequenceValue [.atom 1, .atom 2, .atom 4, .atom 2, .atom 3, .atom 5])

/-- `Increment(x) = x + 1`. -/
def increment : PropDef := privateProp "Increment" (alg ["x"] [] [] [.binary .add (param "x") (num 1)])
/-- `Big(x) = x > 2`. -/
def big : PropDef := privateProp "Big" (alg ["x"] [] [] [.comparison (param "x") [{ op := .gt, operand := num 2 }]])
/-- The worksheet `Increment(x) = x + 1`, then `map([1, 2], Increment)`. -/
def incrementWorksheet : Expr :=
  .algorithmExpr (alg [] [] [increment] [.call (resolve "map") [.listLiteral [num 1, num 2], resolve "Increment"]])
/-- `take(filter(map([1, 2, 3], Increment), Big), 1)`: a lazy map, a filter over it and a take over the
    filter's pending list, materialized whole by the run. -/
def publicPipeline : Expr :=
  .algorithmExpr (alg [] [] [increment, big] [.call (resolve "take")
    [.call (resolve "filter") [.call (resolve "map") [.listLiteral [num 1, num 2, num 3], resolve "Increment"],
      resolve "Big"], num 1]])

/-- The builtins of the deferred applications a heap holds. -/
def appliedBuiltins (s : EvalState) : List Builtin :=
  s.needs.toList.filterMap fun c => match c.suspension with
    | .applied (.builtin b) _ _ _ _ => some b
    | _ => none

-- The public operations through the normal runner: both checks admit them, the worksheet returns
-- `[2, 3]`, and the pipeline `[3]`.
#guard [incrementWorksheet, publicPipeline].all fun e => checkAccepts e && accepts e && algorithmAccepts e
#guard runYields incrementWorksheet (.listValue [.atom 2, .atom 3])
#guard runYields publicPipeline (.listValue [.atom 3])
-- After admission the evaluator still allocates and applies every internal step: the pipeline's final
-- heap holds three map element, three filter verdict and three take verdict applications and the run
-- result's materializer application; the worksheet's holds two map element applications and one
-- materializer application.
#guard match runResultWithState publicPipeline with
  | .ok (_, s) =>
    let held := appliedBuiltins s
    held.count .mappedBuiltin == 3 && held.count .keptBuiltin == 3 && held.count .takenBuiltin == 3 &&
      held.count .materializedBuiltin == 1
  | _ => false
#guard match runResultWithState incrementWorksheet with
  | .ok (_, s) => appliedBuiltins s == [.mappedBuiltin, .mappedBuiltin, .materializedBuiltin]
  | _ => false
-- Ordinary lazy-list materialization through the run: a nested lazy value read whole, and evaluator
-- equality of a lazy map result with its concrete list.
#guard runYields (.algorithmExpr (alg [] [] [increment] [.listLiteral
    [.call (resolve "map") [.listLiteral [num 1], resolve "Increment"], .listLiteral [num 5]]]))
  (.listValue [.listValue [.atom 2], .listValue [.atom 5]])
#guard runYields (.algorithmExpr (alg [] [] [increment] [.comparison
    (.call (resolve "map") [.listLiteral [num 1, num 2], resolve "Increment"])
    [{ op := .eq, operand := .listLiteral [num 2, num 3] }]]))
  (.bool true)

/-! ## An activated host level outranks every violation of the identified tree

The incoming check runs before identification, so the public run reports an activated host level
before every violation the public admission check finds in the identified tree: an incoherent token
that only identification creates, an alias declaration conflict, a field conflict, the internal
materializer and a walk violation, wherever each occurs. The raw check, given the tree as received,
reports the misplaced token too. -/

/-- Mixed-defect fixtures: an activated host level beside another defect, before or after it, with the
    error of the public admission check on the identified tree. -/
def mixedDefects : List (Expr × Error) :=
  [(.listLiteral [anonymousCopies, hostWithActivation], .illegalInEval (hostProvenanceIncoherentMessage 17)),
   (.listLiteral [hostWithActivation, anonymousCopies], .illegalInEval (hostProvenanceIncoherentMessage 17)),
   (.listLiteral [aliasCopied, hostWithActivation], .illegalInEval (aliasDeclarationConflictMessage "F" "G")),
   (.listLiteral [hostWithActivation, kindCopied],
     .illegalInEval (declarationConflictMessage (.aliasKind "G" true))),
   (.listLiteral [materializerHeld, hostWithActivation], .illegalInEval internalMaterializerMessage),
   (.listLiteral [noOutput, hostWithActivation], .explicitParamsRequireOutput)]

-- The check of the identified tree reports the other defect; the public run and the raw check report
-- the misplaced token.
#guard mixedDefects.all fun (e, identifiedError) =>
  refuses ((identifyPropertyExpr e).run' 0) identifiedError &&
    runRefuses e (.illegalInEval hostIdentityMisplacedMessage) && checkRefuses e .hostMisplaced
-- The pinned precedence fixture: the token that only identification makes incoherent.
#guard refuses ((identifyPropertyExpr (.listLiteral [anonymousCopies, hostWithActivation])).run' 0)
  (.illegalInEval "host scope identity 17 marks two different scope levels")
#guard runRefuses (.listLiteral [anonymousCopies, hostWithActivation])
  (.illegalInEval "a host scope identity may only mark an ownerless host-built parent scope level")
-- Without the activated level each defect keeps its own diagnostic and order.
#guard runRefuses anonymousCopies (.illegalInEval (hostProvenanceIncoherentMessage 17))
#guard runRefuses (.listLiteral [noOutput, hostTokenOnly]) .explicitParamsRequireOutput
#guard runRefuses (.listLiteral [anonymousCopies, hostTokenOnly]) (.illegalInEval (hostProvenanceIncoherentMessage 17))

/-! ## The fixture lists -/

/-- Every fixture above, refused or admitted. -/
def fixtures : List Expr :=
  [hostOnAlgorithm, hostReused, aliasCopied, singletonPattern, twoCollectors, repeatedCollector, nestedMeta,
   aliasLoop, familyDirectCollector, familyLoneCollector, familyTwoNestedCollectors, familyRepeatedCollector,
   familyTwoDirectCollectors, familyNestedCollector, numberAlias, noOutput, unevenHeads, unevenOutputs,
   competingArities, outputOnlyArities, .algorithmExpr competingFamily, hostOnProperty, hostWithActivation,
   hostReused17, twoConflicts 17 23, twoConflicts 23 17, anonymousCopies,
   twoOpened (hostAt 0 [pShared]) (hostAt 0 [pShared]),
   .listLiteral [noOutput, hostReused17], .listLiteral [aliasLoop, aliasCopied],
   .listLiteral [aliasCopiedTo "H" "K", aliasCopiedTo "F" "G"],
   materializerHeld, materializerCalled, materializerInHostScope, ownM, otherInternalSteps,
   .listLiteral [materializerHeld, hostReused17], .listLiteral [noOutput, materializerHeld],
   kindCopied, kindCopiedCarrierFirst, opensCopied, declarationsCopied,
   fieldLevel (gAlias 930) (gAlias 934 false),
   fieldLevel (gAlias 932 false [resolve "L1"] [ownX 940]) (gAlias 932 false [resolve "L1"] [ownX 940]),
   .listLiteral [kindCopied, hostReused17], .listLiteral [kindCopied, aliasCopied],
   .listLiteral [materializerHeld, kindCopied], .listLiteral [noOutput, kindCopied],
   fieldLevel (gAlias 932 false [resolve "L1"] [sharedX]) (gAlias 932 false [resolve "L1"] [sharedX]),
   listsCopied, propertyLevel (declared 971 1) (declared 971 1), .listLiteral [listsCopied, kindCopied],
   .listLiteral [noOutput, listsCopied]]

/-- The fixtures of the internal step rule (owner decision of 2026-12-08, option 4): every placement of
    each of the four steps, order and precedence controls, and the admitted controls. -/
def stepFixtures : List Expr :=
  [Builtin.mappedBuiltin, .keptBuiltin, .takenBuiltin, .materializedBuiltin].flatMap stepPlacements ++
  [.listLiteral [stepHeld .takenBuiltin, stepHeld .keptBuiltin], .listLiteral [stepHeld .mappedBuiltin, materializerHeld],
   holding [privateProp "T" (.builtin .takenBuiltin), privateProp "K" (.builtin .keptBuiltin)],
   .listLiteral [stepHeld .keptBuiltin, hostReused17], .listLiteral [stepHeld .mappedBuiltin, aliasCopied],
   .listLiteral [stepHeld .takenBuiltin, kindCopied], .listLiteral [stepHeld .keptBuiltin, listsCopied],
   .listLiteral [noOutput, stepHeld .keptBuiltin],
   holding [privateProp "Bad" (alg ["x"] [] [] []), privateProp "K" (.builtin .keptBuiltin)],
   similarNames, incrementWorksheet, publicPipeline]

/-! ## One declaration, one list of `open` targets and one body

The fixtures are two algorithms of one declaration that read `X` through different opened blocks and two
algorithms of one declaration with different rows, under declaration identities no other fixture uses,
their controls, and one body conflict beside each other violation and beside a walk violation, each
with its verdict. -/

/-- The algorithms `G` and `H`, of the declarations `first` and `second`, that read `X` through the opened
    blocks `L` (10) and `R` (20). -/
def opensFixture (first second : PropertyIdentity) : Expr :=
  .algorithmExpr (alg [] []
    [publicProp "L" (alg [] [] [publicProp "X" (alg [] [] [] [num 10])] []),
     publicProp "R" (alg [] [] [publicProp "X" (alg [] [] [] [num 20])] []),
     publicProp "G" ((alg [] [resolve "L"] [] [resolve "X"]).withDeclarationId (some first)),
     publicProp "H" ((alg [] [resolve "R"] [] [resolve "X"]).withDeclarationId (some second))]
    [resolve "G", resolve "H"])

/-- The algorithms `A` and `B`, returning `first` and `second`, of the declarations `a` and `b`. -/
def bodyFixture (first second : Int) (a b : PropertyIdentity) : Expr :=
  .algorithmExpr (alg [] []
    [publicProp "A" ((alg [] [] [] [num first]).withDeclarationId (some a)),
     publicProp "B" ((alg [] [] [] [num second]).withDeclarationId (some b))]
    [resolve "A", resolve "B"])

/-- One declaration for the two open lists. -/
def opensShared : Expr := opensFixture (.shared 990) (.shared 990)

/-- One declaration for the bodies returning 10 and 20. -/
def bodyCopied : Expr := bodyFixture 10 20 (.shared 991) (.shared 991)

/-- The fixtures, with the violation each is refused with, if any. The host token check, the earlier
    parts of the one declaration rule (an alias's parts, the own declarations) and the internal
    operation rule outrank a different list of own `open` targets and a body difference; a different
    `open` list outranks a body difference, wherever each is written; and the rule outranks every walk
    violation. -/
def structureCases : List (Expr × Option AdmissionViolation) :=
  [(opensShared, some (.declarationConflict .opens)),
   (bodyCopied, some (.declarationConflict .output)),
   (bodyFixture 10 20 (.shared 991) (.shared 992), none),
   (bodyFixture 10 10 (.shared 991) (.shared 991), none),
   (.listLiteral [opensShared, bodyCopied], some (.declarationConflict .opens)),
   (.listLiteral [hostReused17, bodyCopied], some (.hostIncoherent 17)),
   (.listLiteral [aliasCopied, bodyCopied], some (.declarationConflict (.aliasTarget "F" "G"))),
   (.listLiteral [kindCopied, bodyCopied], some (.declarationConflict (.aliasKind "G" true))),
   (.listLiteral [listsCopied, bodyCopied], some (.declarationConflict .declarations)),
   (.listLiteral [stepHeld .keptBuiltin, bodyCopied], some (.internalOperation .filterVerdict)),
   (.listLiteral [noOutput, bodyCopied], some (.declarationConflict .output)),
   (.listLiteral [bodyCopied, noOutput], some (.declarationConflict .output))]

def structureFixtures : List Expr := structureCases.map Prod.fst

-- Raw and identified, every fixture: the check refuses with exactly its violation or admits it, and so
-- do the entry from two entry states and the public run.
#guard structureCases.all fun (e, expected) =>
  [e, (identifyPropertyExpr e).run' 0].all fun t =>
    match expected with
    | some v => checkRefuses t v && refuses t v.toError
    | none => checkAccepts t && accepts t
#guard structureCases.all fun (e, expected) =>
  match expected with
  | some v => runRefuses e v.toError
  | none => true

/-! ## The duplicate name rule

The owner decision of 2026-12-10 (option A-1): a tree in which any declaration level declares a name more
than once is refused before evaluation (`duplicateNameViolation?`). The fixtures are the witnesses of
`DuplicateNameAdmission`, their controls, and one unread duplicate beside each earlier violation and
beside a walk violation. -/

open KatLang.DuplicateNameAdmission.Witness in
/-- The fixtures of the duplicate name rule, with the violation each is refused with, if any. Every
    earlier rule outranks it, and it outranks every walk violation, wherever it is written. -/
def duplicateCases : List (Expr × Option AdmissionViolation) :=
  [(unread true true, some (.duplicateProperty "D")),
   (unread true false, some (.duplicateProperty "D")),
   (unread false true, some (.duplicateProperty "D")),
   (unread false false, some (.duplicateProperty "D")),
   (failingRowFirst, some (.duplicateProperty "D")),
   (hostLevel, some (.duplicateProperty "W")),
   (shadowedHostLevel, some (.duplicateProperty "V")),
   (family 0, some (.duplicateProperty "D")),
   (family 7, some (.duplicateProperty "D")),
   (aliasOwn true, some (.duplicateProperty "X")),
   (aliasOwn false, some (.duplicateProperty "X")),
   (openedProvider [decl "D" 1, decl "D" 2], some (.duplicateProperty "D")),
   (openedProvider [decl "D" 1 false, decl "D" 2], some (.duplicateProperty "D")),
   (firstRepeated, some (.duplicateProperty "B")),
   (firstLevel, some (.duplicateProperty "X")),
   (declaredBeforeParent, some (.duplicateProperty "D")),
   (oneNameTwoLevels, none),
   (clauseGroup 0, none),
   (openedProvider [decl "D" 1], none),
   (.listLiteral [hostReused17, unread true true], some (.hostIncoherent 17)),
   (.listLiteral [aliasCopied, unread true true], some (.declarationConflict (.aliasTarget "F" "G"))),
   (.listLiteral [kindCopied, unread true true], some (.declarationConflict (.aliasKind "G" true))),
   (.listLiteral [listsCopied, unread true true], some (.declarationConflict .declarations)),
   (.listLiteral [stepHeld .keptBuiltin, unread true true], some (.internalOperation .filterVerdict)),
   (.listLiteral [bodyCopied, unread true true], some (.declarationConflict .output)),
   (.listLiteral [unread true true, bodyCopied], some (.declarationConflict .output)),
   (.listLiteral [noOutput, unread true true], some (.duplicateProperty "D")),
   (.listLiteral [unread true true, noOutput], some (.duplicateProperty "D"))]

def duplicateFixtures : List Expr := duplicateCases.map Prod.fst

-- Raw and identified, every fixture: the check refuses with exactly its violation or admits it, and so
-- do the entry from two entry states and the public run.
#guard duplicateCases.all fun (e, expected) =>
  [e, (identifyPropertyExpr e).run' 0].all fun t =>
    match expected with
    | some v => checkRefuses t v && refuses t v.toError
    | none => checkAccepts t && accepts t
#guard duplicateCases.all fun (e, expected) =>
  match expected with
  | some v => runRefuses e v.toError
  | none => true

/-! ## The one declaration rule

The owner decision of 2026-12-10 (option B-2): one declaration identity is one written declaration, in
one declaring level and across two (`declarationViolation?`). The cases are one alias declaration in two
declaring levels with two targets or two kinds, one declaration with two lists of own declarations, and
two controls: one list twice, and one written member under two property identities. -/

/-- The cases of the one declaration rule, with the violation each is refused with, if any. -/
def declarationCases : List (Expr × Option AdmissionViolation) :=
  [(aliasTwoLevels, some (.declarationConflict (.aliasTarget "F" "G"))),
   (kindTwoLevels, some (.declarationConflict (.aliasKind "G" true))),
   (listsCopied, some (.declarationConflict .declarations)),
   (oneList, none),
   (memberSlot, none)]

/-- The fixtures of the one declaration rule that no other fixture list holds. -/
def declarationFixtures : List Expr := [aliasTwoLevels, kindTwoLevels, oneList, memberSlot]

-- Raw and identified, every case: the check refuses with exactly its violation or admits it, and so do
-- the entry from two entry states and the public run.
#guard declarationCases.all fun (e, expected) =>
  [e, (identifyPropertyExpr e).run' 0].all fun t =>
    match expected with
    | some v => checkRefuses t v && refuses t v.toError
    | none => checkAccepts t && accepts t
#guard declarationCases.all fun (e, expected) =>
  match expected with
  | some v => runRefuses e v.toError
  | none => true

/-! ## Admission in `runResultM` and the corpus `runCountedM` definitions

`runResultM` and the counted runners of the test corpora admit their program through ONE prefix
(`withAdmittedProgram_runState`). Its run here, `probeRun`, marks the state it starts in, so a guard
sees whether the prefix started it and from which state. -/

/-- A run that adds 100 to the tick counter of the state it starts in and returns 42. -/
def probeRun (_ : Expr) : EvalM Nat := do
  modify fun s => { s with tickCounter := s.tickCounter + 100 }
  pure 42

/-- Root-row facts that describe no root of the fixtures: more rows than any of them writes, and a
    requiring input at each. -/
def strayRows : RootRowInputs := [["x"], ["y"], ["z"]]

/-- The prefix refuses `e` from both entry states with exactly the error of the public run, with or
    without root-row facts, returns each entry state unchanged and never starts its run. -/
def prefixRefuses (e : Expr) : Bool :=
  let p := withAdmittedProgram e probeRun
  match p.runState EvalState.empty, p.runState busy, runResult e, runResult e strayRows with
  | (.error a, t₀), (.error b, t₁), .error expected, .error withFacts =>
      reprStr a == reprStr expected && reprStr b == reprStr expected &&
        reprStr withFacts == reprStr expected &&
        reprStr t₀ == reprStr EvalState.empty && reprStr t₁ == reprStr busy
  | _, _, _, _ => false

/-- The prefix admits `e` from both entry states and starts its run from each ENTRY state. -/
def prefixAdmits (e : Expr) : Bool :=
  let p := withAdmittedProgram e probeRun
  match p.runState EvalState.empty, p.runState busy with
  | (.ok 42, t₀), (.ok 42, t₁) => t₀.tickCounter == 100 && t₁.tickCounter == 105
  | _, _ => false

/-- The run the prefix starts receives the IDENTIFIED program. -/
def prefixRunsIdentified (e : Expr) : Bool :=
  match (withAdmittedProgram e fun program => pure (reprStr program)).run EvalState.empty with
  | .ok (text, _) => text == reprStr ((identifyPropertyExpr e).run' 0)
  | _ => false

/-- Whether the public admission check accepts the identified `e`. -/
def admitsIdentified (e : Expr) : Bool := checkAccepts ((identifyPropertyExpr e).run' 0)

/-- Whether the public run admits the received `e` (`AdmittedSet.AdmittedReceived`): it holds no
    activated host level, and the public admission check accepts its identified tree. -/
def admitsReceived (e : Expr) : Bool := !e.holdsActivatedHostLevel && admitsIdentified e

/-- The fixtures of the incoming check: the host level without its activation, the untagged activated
    level, an ordinary program, the activated host level deeper in the tree, and the mixed defects. -/
def incomingFixtures : List Expr :=
  [hostTokenOnly, untaggedActivated, ordinarySource, activatedGrandparent, activatedInProperty, activatedInOpen] ++
    mixedDefects.map Prod.fst

/-- Every fixture of this module. -/
def allFixtures : List Expr :=
  fixtures ++ stepFixtures ++ structureFixtures ++ duplicateFixtures ++ incomingFixtures ++ declarationFixtures

-- Every fixture, malformed host-built trees included: the prefix decides it as the pure admission of
-- the RECEIVED program decides it (the incoming check, then the check of the identified tree),
-- refusing with the public run's error before its run starts.
#guard allFixtures.all fun e => if admitsReceived e then prefixAdmits e && prefixRunsIdentified e else prefixRefuses e
-- Both outcomes occur: twenty fixtures are admitted (a clause family with a nested collector, two
-- copies of one host level, `ownM`, the three controls of an alias's other parts: a fresh identity and an
-- unchanged copy whose own member carries one property identity or none, one property identity on one
-- definition, the internal operation rule's three controls: `similarNames`, `incrementWorksheet` and
-- `publicPipeline`, fresh declarations for two bodies and one body repeated under one declaration, the
-- duplicate name rule's three controls: one name in two levels, a clause group and a provider that
-- declares the opened name once, the incoming check's three controls, one list of own declarations twice
-- and one written member under two property identities); ten hold an activated host level, and of those
-- the four without another defect have an identified tree the public admission check accepts, so only
-- the incoming check refuses them.
#guard (allFixtures.filter admitsReceived).length == 20
#guard (allFixtures.filter (·.holdsActivatedHostLevel)).length == 10
#guard (allFixtures.filter fun e => e.holdsActivatedHostLevel && admitsIdentified e).map reprStr ==
  [hostWithActivation, activatedGrandparent, activatedInProperty, activatedInOpen].map reprStr
#guard admitsIdentified (fieldLevel (gAlias 930) (gAlias 934 false)) &&
  admitsIdentified (fieldLevel (gAlias 932 false [resolve "L1"] [sharedX]) (gAlias 932 false [resolve "L1"] [sharedX]))
-- The unchanged list whose member carries no property identity is admitted both before and after
-- identification.
#guard checkAccepts (fieldLevel (gAlias 932 false [resolve "L1"] [ownX 940]) (gAlias 932 false [resolve "L1"] [ownX 940])) &&
  admitsIdentified (fieldLevel (gAlias 932 false [resolve "L1"] [ownX 940]) (gAlias 932 false [resolve "L1"] [ownX 940]))
#guard prefixAdmits ownM && prefixRefuses otherInternalSteps && prefixRefuses materializerHeld
  && prefixRefuses materializerCalled && prefixRefuses materializerInHostScope
#guard [Builtin.mappedBuiltin, .keptBuiltin, .takenBuiltin, .materializedBuiltin].all fun b =>
  (stepPlacements b).all prefixRefuses
#guard prefixAdmits similarNames && prefixRunsIdentified similarNames && prefixAdmits incrementWorksheet &&
  prefixAdmits publicPipeline
#guard prefixAdmits familyNestedCollector && prefixRunsIdentified familyNestedCollector
-- Identification changes the tree, so the run is seen to receive the identified one.
#guard reprStr ((identifyPropertyExpr familyNestedCollector).run' 0) != reprStr familyNestedCollector
-- Coherent as written, incoherent once identified: the prefix refuses it with its token.
#guard checkAccepts anonymousCopies && prefixRefuses anonymousCopies
-- Misplaced as written, admitted once identified: identification gives every scope level no
-- activation (`identifyPropertyScope`), so the prefix checks the tree as received first and refuses it
-- with the misplaced-token error and the entry state, before its run starts (owner decision of
-- 2026-12-07, option 2).
#guard checkRefuses hostWithActivation .hostMisplaced && admitsIdentified hostWithActivation
  && prefixRefuses hostWithActivation
#guard prefixAdmits hostTokenOnly && prefixRunsIdentified hostTokenOnly && prefixAdmits untaggedActivated
  && prefixAdmits ordinarySource
#guard prefixRefuses hostOnAlgorithm && prefixRefuses aliasCopied && prefixRefuses competingArities

open KatLang.DuplicateNameAdmission.Witness in
-- A declaration conflict and a level that declares a name twice, read or not, are refused before the
-- run starts.
#guard [listsCopied, opensShared, bodyCopied, aliasTwoLevels, kindTwoLevels, unread true true, unread true false,
    failingRowFirst, hostLevel, shadowedHostLevel, family 0, aliasOwn true,
    openedProvider [decl "D" 1, decl "D" 2], firstRepeated].all prefixRefuses

/-! ## Axioms of the pure-run theorems -/

/-- info: 'KatLang.ValidationFrame.runResultWith_split_pure' depends on axioms: [propext, Quot.sound] -/
#guard_msgs (whitespace := lax) in
#print axioms runResultWith_split_pure

/-- info: 'KatLang.ValidationFrame.withAdmittedProgram_runState' depends on axioms: [propext, Quot.sound] -/
#guard_msgs (whitespace := lax) in
#print axioms withAdmittedProgram_runState

/-! ## The public split, the validation frame and the admitted set -/

open KatLang.AdmittedSet KatLang.EvaluatorCore KatLang.PublicRunBridge

-- The public run of a program that holds no activated host level: the check of the identified tree from
-- the entry state, then the root run.
example (e : Expr) (rootRows : RootRowInputs) (s : EvalState) (incoming : e.holdsActivatedHostLevel = false) :
    (runResultM e rootRows).runState s =
      match (validateExplicitParamOutputInvariantExpr (identified e)).runState s with
      | (.ok _, t) => (rootRun evalUnbounded (identified e) rootRows).runState t
      | (.error err, t) => (.error err, t)
      | (.incomplete, t) => (.incomplete, t) := by
  rw [public_split_clean e rootRows s incoming, validate_runState]
  cases checkProgramAdmission (identified e) <;> rfl

-- The admission of a received program is the incoming check and the admitted set of its identified tree.
example (e : Expr) : admitReceived e = .ok () ↔ (e.holdsActivatedHostLevel = false ∧ Admitted (identified e)) :=
  admitReceived_ok_iff_admitted e

example (e : Expr) : Frame (validateExplicitParamOutputInvariantExpr e) :=
  ⟨fun s => (validate_frame e s).1, validate_state_independent e, validate_never_incomplete e,
   fun s => (validate_frame e s).2⟩

example (a : Algorithm) (name : Ident) : Frame (validateExplicitParamOutputInvariant a name) :=
  ⟨fun s => by rw [validateAlgorithm_runState],
   fun s s' => by rw [validateAlgorithm_runState, validateAlgorithm_runState],
   fun s => by rw [validateAlgorithm_runState]; exact EvalOutcome.ofExcept_ne_incomplete _,
   fun s err he => checkAlgorithmAdmission_range a name err
     (by rw [validateAlgorithm_runState] at he; exact EvalOutcome.ofExcept_eq_error.1 he)⟩

example (e : Expr) : Passes (validateExplicitParamOutputInvariantExpr e) ↔ Admitted e :=
  ⟨fun h => (validate_ok_iff e EvalState.empty).1 (h _), fun h s => (validate_ok_iff e s).2 h⟩

-- The admitted set requires clean host tokens, one written declaration for every declaration
-- identity (owner decision of 2026-12-10, option B-2), the absence of every internal pipeline operation,
-- declaration levels that each declare a name once (owner decision of 2026-12-10, option A-1) and the
-- walk.
example (e : Expr) :
    (hostTokenViolation? e = none ∧ declarationViolation? e = none ∧ internalOperationViolation? e = none ∧
      duplicateNameViolation? e = none ∧ AdmittedExpr e [] e.aliasCount) ↔ Admitted e := Iff.rfl

private theorem frameOfRange {α : Type} {x : Except Error α} (h : ValidatorRange x) :
    Frame (monadLift x : EvalM α) :=
  ⟨fun s => by rw [lift_runState], fun s s' => by rw [lift_runState, lift_runState],
   fun s => by rw [lift_runState]; exact EvalOutcome.ofExcept_ne_incomplete _,
   fun s err he => h err (by rw [lift_runState] at he; exact EvalOutcome.ofExcept_eq_error.1 he)⟩

example {α : Type} (x : Except Error α) : Frame (monadLift x : EvalM α) ↔ ValidatorRange x :=
  ⟨fun h err he => h.errors EvalState.empty err (by rw [lift_runState, he]; rfl), frameOfRange⟩

example (x : Except Error PUnit) : Passes (monadLift x : EvalM PUnit) ↔ x = .ok () :=
  ⟨fun h => by have := h EvalState.empty; rw [lift_runState] at this; exact EvalOutcome.ofExcept_eq_ok.1 this,
   fun h s => by rw [lift_runState, h]; rfl⟩

end KatLang.ValidationFrameGuards
