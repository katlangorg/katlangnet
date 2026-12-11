import KatLangArityLaws.TypedAdmission
import KatLangArityLaws.AdmittedSet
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
of one declaration with different targets, kinds, own `open` targets or own declarations; one property
identity for two definitions; one declaration with two lists of own declarations, two lists of own
`open` targets or two bodies; one member under two property slots; each in one declaring level and
across two, with fresh-identity and equal-copy controls, and one declaration under two view tokens read
as one declaration), the internal pipeline operations and the
duplicate name rule, and a declaration conflict beside each other violation and beside a walk
violation.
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
alias's other parts, of an algorithm's parts and own lists, of a property identity and of the two
owner parts kept for the frozen layers), the four internal operation messages and the duplicate name error.
The differential guards compare the former `Except Error Unit` check (`TypedAdmission`) with the typed
check before the materializer refusal (`MaterializerAdmission`), that check with the check before the
field rule (`AliasFieldAdmission`), that check with the check before the declaration identity rules
(`IdentityCoherenceAdmission`), that check with the check before the internal step rule
(`InternalStepAdmission`), that check with the check before the declaration structure rules
(`DeclarationStructureAdmission`), that check with the check before the duplicate name rule
(`DuplicateNameAdmission`), that check with the check before the one declaration rule
(`FormerDeclarationRules`), and that check with the current one, on every fixture, raw and identified,
and the wrappers from two entry states. The last comparison is exact: the current check differs from
the one before the one declaration rule on the fixtures `declarationCases` lists with two different
verdicts, and on no other. The incoming-check guards (owner decision of 2026-12-07,
option 2) pin the regression `hostWithActivation` — a block whose body is `1` under the host level of
token `4` carrying the activation `3`, refused by the raw check and, since this decision, by the
public run with the misplaced-token error and its entry state although its identified tree is
admitted — beside its controls (the host level without its activation, an untagged level with an
activation and an ordinary program, all evaluated), deeper activated host levels, and mixed-defect
fixtures whose other violation the former public run reported first. The prefix guards pass every
fixture to `withAdmittedProgram` with a run that marks its entry state. A refused fixture yields the
public run's error with or without root-row facts. An admitted fixture starts the run on the
identified program from the entry state. They compare the prefix before the declaration identity rules with the one
before the incoming check (`HostActivationAdmission`), the prefix before the internal step rule with the
one before the declaration identity rules (`IdentityCoherenceAdmission`), the prefix before the
declaration structure rules with the one before the internal step rule (`InternalStepAdmission`), the
prefix before the duplicate name rule with the one before the declaration structure rules
(`DeclarationStructureAdmission`), the prefix before the one declaration rule with the one before the
duplicate name rule (`DuplicateNameAdmission`), and the current prefix with the one before the one
declaration rule (`FormerDeclarationRules`), on every fixture.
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
#guard translates (.declarationConflict (.property 970 "P" "Q")) (.illegalInEval
  ("property identity 970 is given to two different property definitions (P and Q); " ++
   "one property identity must denote one definition: give the changed property a fresh identity"))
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
-- The parts kept for the frozen layers translate to the errors of the former owner view rules, with the
-- owner's label.
#guard translates (.declarationConflict (.ownerView "shared 980")) (.illegalInEval
  ("owner declaration shared 980 presents two different property lists without distinct view tokens; " ++
   "give each distinct view of the owner its own view token, or present one property list"))
#guard translates (.declarationConflict (.ownerOpens "sharedView 990 1")) (.illegalInEval
  ("owner declaration sharedView 990 1 presents two different open lists without distinct view tokens; " ++
   "give each distinct view of the owner its own view token, or present one open list"))
-- The translation adds no context, and none is the incomplete outcome.
#guard [AdmissionViolation.hostMisplaced, .hostIncoherent 0, .declarationConflict (.aliasTarget "F" "G"),
    .declarationConflict (.ownerView "shared 980"), .declarationConflict (.ownerOpens "shared 990"),
    .declarationConflict (.aliasKind "G" true), .declarationConflict (.aliasOpens "G"),
    .declarationConflict (.aliasDeclarations "G"), .declarationConflict (.property 970 "P" "Q"),
    .declarationConflict .declarations, .declarationConflict .opens, .declarationConflict (.kind .algorithm .family),
    .declarationConflict (.kind .family .algorithm), .declarationConflict .parameters, .declarationConflict .output,
    .declarationConflict .branches, (.internalOperation .materializer), (.internalOperation .mapElement), (.internalOperation .filterVerdict),
    (.internalOperation .takeVerdict),
    .singletonSequencePattern, .multipleCollectingCaptures, .repeatedNameIncludesCollecting,
    .invalidMetaParameter, .explicitParamsRequireOutput, .familyDirectCollector, .branchArity "F" 1 2,
    .branchOutputArity "F" 1 2, .aliasTargetNotStaticPath "(num)", .aliasCycle].all fun v =>
  match v.toError with
  | .withContext _ _ => false
  | .fuelExhausted => false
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
  | .ok _ => false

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
  | .ok _ => false

/-- The typed public admission check accepts `e`. -/
def checkAccepts (e : Expr) : Bool :=
  match checkProgramAdmission e with
  | .ok _ => true
  | .error _ => false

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
  | .ok _ => false)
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
def runFrom (e : Expr) (s : EvalState) : Except Error Result × EvalState := (runResultM e).runState s

/-- The public run returns `expected`. -/
def runYields (e : Expr) (expected : Result) : Bool :=
  reprStr (runResult e) == reprStr (Except.ok expected : Except Error Result)

#guard hostWithActivation.holdsActivatedHostLevel
#guard !((identifyPropertyExpr hostWithActivation).run' 0).holdsActivatedHostLevel
#guard checkAccepts ((identifyPropertyExpr hostWithActivation).run' 0)
-- The exact error and payload of the public run, from two entry states, each returned unchanged.
#guard runRefuses hostWithActivation
  (.illegalInEval "a host scope identity may only mark an ownerless host-built parent scope level")
#guard reprStr (runFrom hostWithActivation EvalState.empty) ==
  reprStr ((Except.error (.illegalInEval hostIdentityMisplacedMessage) : Except Error Result), EvalState.empty)
#guard reprStr (runFrom hostWithActivation busy) ==
  reprStr ((Except.error (.illegalInEval hostIdentityMisplacedMessage) : Except Error Result), busy)
-- The incoming check's own violation and its translation.
#guard reprStr (checkIncomingProgram hostWithActivation) ==
  reprStr (Except.error .hostMisplaced : Except AdmissionViolation Unit)
#guard reprStr ((validateIncomingProgram hostWithActivation).runState busy) ==
  reprStr ((Except.error (.illegalInEval hostIdentityMisplacedMessage) : Except Error Unit), busy)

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
open KatLang.MaterializerAdmission in
#guard [materializerHeld, materializerCalled, materializerInHostScope].all fun e =>
  (historicalCheckProgramAdmission e).toBool
open KatLang.MaterializerAdmission in
#guard reprStr (historicalCheckProgramAdmission (.listLiteral [noOutput, materializerHeld])) ==
  reprStr (Except.error .explicitParamsRequireOutput : Except AdmissionViolation Unit)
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
-- A property identity of its own is no difference between the written members (`aliasMemberListsAgree`),
-- but it writes one member under two property slots in one enclosing scope (`memberSlotsDiffer`,
-- Lean-only): a difference in the own declarations, with the rank of a standalone algorithm's.
#guard checkRefuses memberSlot (.declarationConflict .declarations)
#guard refuses memberSlot (.illegalInEval (declarationConflictMessage .declarations))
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

/-! ## The property identities and the own declarations of one declaration

One shared property identity denotes one property definition (`DeclarationField.property`), and every
occurrence of one declaration presents one list of own declarations (`DeclarationField.declarations`),
whatever view token it carries. A property identity conflict is reported before a different list. Both
compare declaration data. -/

/-- An algorithm `{ value }` of the declaration `n`. -/
def declared (n : Nat) (value : Int) : Algorithm := (alg [] [] [] [num value]).withDeclarationId (some (.shared n))

/-- `P = x` at the root and `Q = { P = y; 0 }`, both `P` carrying the property identity 970. -/
def propertyLevel (x y : Algorithm) : Expr :=
  holding [{ privateProp "P" x with identity := some (.shared 970) },
    privateProp "Q" (alg [] [] [{ privateProp "P" y with identity := some (.shared 970) }] [num 0])]

/-- One property identity for two declarations that compute the same value. -/
def identityReused : Expr := propertyLevel (declared 971 1) (declared 972 1)

/-- An occurrence of the declaration 980 holding `props`, under the view token `token` if any. -/
def ownerView (props : List PropDef) (token : Option Nat) : Algorithm :=
  (alg [] [] props [num 0]).withDeclarationId (some (match token with
    | none => .shared 980
    | some view => .sharedView 980 view))

/-- The own member `X = 2` of declaration 940 under the explicit property identity 960: the same
    property wherever it is declared. -/
def sharedX : PropDef := { ownX 940 with identity := some (.shared 960) }

/-- Two occurrences of the declaration 980 in one level, `{ X }` and `{ X; Y }`, under the view tokens
    `first` and `second`. -/
def twoViews (first second : Option Nat) : Expr :=
  holding [privateProp "U" (ownerView [{ privateProp "X" (declared 981 1) with identity := some (.shared 983) }] first),
    privateProp "V" (ownerView [{ privateProp "X" (declared 981 1) with identity := some (.shared 983) },
      { privateProp "Y" (declared 982 2) with identity := some (.shared 984) }] second)]

def viewsUnmarked : Expr := twoViews none none

#guard checkRefuses identityReused (.declarationConflict (.property 970 "P" "P"))
#guard refuses identityReused (.illegalInEval (propertyIdentityConflictMessage 970 "P" "P"))
#guard runRefuses identityReused (.illegalInEval (propertyIdentityConflictMessage 970 "P" "P"))
#guard checkRefuses viewsUnmarked (.declarationConflict .declarations)
#guard refuses viewsUnmarked (.illegalInEval (declarationConflictMessage .declarations))
#guard runRefuses viewsUnmarked (.illegalInEval (declarationConflictMessage .declarations))
-- Control: the same declaration under one property identity.
#guard checkAccepts (propertyLevel (declared 971 1) (declared 971 1)) && accepts (propertyLevel (declared 971 1) (declared 971 1))
-- A view token separates nothing: two different lists of one declaration are refused under two tokens
-- and under one.
#guard checkRefuses (twoViews (some 1) (some 2)) (.declarationConflict .declarations)
#guard checkRefuses (twoViews (some 1) (some 1)) (.declarationConflict .declarations)
/-- Two occurrences of the declaration 980 in one level with the one list `{ X }`, under the view
    tokens `first` and `second`. -/
def oneList (first second : Option Nat) : Expr :=
  holding [privateProp "U" (ownerView [{ privateProp "X" (declared 981 1) with identity := some (.shared 983) }] first),
    privateProp "V" (ownerView [{ privateProp "X" (declared 981 1) with identity := some (.shared 983) }] second)]
-- One list is one declaration under one view token, under two and under a token and none.
#guard checkAccepts (oneList (some 1) (some 2)) && accepts (oneList (some 1) (some 2))
#guard checkAccepts (oneList none (some 2)) && accepts (oneList none (some 2))
#guard checkAccepts (oneList (some 1) (some 1)) && accepts (oneList (some 1) (some 1)) && checkAccepts (oneList none none)
-- Both rules broken: the property identity conflict is reported, in either order.
#guard checkRefuses (.listLiteral [viewsUnmarked, identityReused]) (.declarationConflict (.property 970 "P" "P"))
#guard checkRefuses (.listLiteral [identityReused, viewsUnmarked]) (.declarationConflict (.property 970 "P" "P"))
-- A host-token violation, a written-target conflict and a field conflict outrank them.
#guard checkRefuses (.listLiteral [identityReused, hostReused17]) (.hostIncoherent 17)
#guard checkRefuses (.listLiteral [viewsUnmarked, aliasCopied]) (.declarationConflict (.aliasTarget "F" "G"))
#guard checkRefuses (.listLiteral [identityReused, kindCopied]) (.declarationConflict (.aliasKind "G" true))
-- They outrank the materializer and every walk violation, even earlier ones.
#guard checkRefuses (.listLiteral [materializerHeld, viewsUnmarked]) (.declarationConflict .declarations)
#guard checkRefuses (.listLiteral [noOutput, identityReused]) (.declarationConflict (.property 970 "P" "P"))
#guard runRefuses (.listLiteral [aliasLoop, viewsUnmarked]) (.illegalInEval (declarationConflictMessage .declarations))
-- The algorithm-level check applies them in the same place.
#guard match identityReused with
  | .algorithmExpr a => match checkAlgorithmAdmission a with
      | .error v => v == .declarationConflict (.property 970 "P" "P")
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
     | .ok _ => false) &&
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
-- Before the rule, the algorithm-level check refused none of the four and the program check only the
-- materializer: both admitted every clean placement of the other three, and the algorithm-level check
-- every clean placement of the materializer. Both reported the alias target's walk violation.
open KatLang.InternalStepAdmission in
#guard [Builtin.mappedBuiltin, .keptBuiltin, .takenBuiltin, .materializedBuiltin].all fun b =>
  (stepPlacementsClean b).all fun e => match e with
    | .algorithmExpr a =>
      (stepAdmittingCheckAlgorithmAdmission a).toBool &&
        (stepAdmittingCheckProgramAdmission e).toBool == (b != .materializedBuiltin)
    | _ => false
open KatLang.InternalStepAdmission in
#guard [Builtin.mappedBuiltin, .keptBuiltin, .takenBuiltin].all fun b =>
  match stepAliasTarget b with
  | .algorithmExpr a =>
    reprStr (stepAdmittingCheckAlgorithmAdmission a) == reprStr (stepAdmittingCheckProgramAdmission (stepAliasTarget b)) &&
      reprStr (stepAdmittingCheckProgramAdmission (stepAliasTarget b)) ==
        reprStr (Except.error (.aliasTargetNotStaticPath "(inline library)") : Except AdmissionViolation Unit)
  | _ => false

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
#guard checkRefuses (.listLiteral [stepHeld .keptBuiltin, identityReused]) (.declarationConflict (.property 970 "P" "P"))
#guard checkRefuses (.listLiteral [viewsUnmarked, stepHeld .mappedBuiltin]) (.declarationConflict .declarations)
-- The same at the algorithm level: a host token on the root, two property definitions of one identity.
#guard bothRefuse (.algorithmExpr ((alg [] [] [privateProp "S" (.builtin .takenBuiltin)] [num 1]).withDeclarationId
  (some (.host 0)))) .hostMisplaced
#guard bothRefuse (holding [{ privateProp "P" (declared 971 1) with identity := some (.shared 970) },
    privateProp "Q" (alg [] [] [{ privateProp "P" (declared 972 1) with identity := some (.shared 970) }] [num 0]),
    privateProp "S" (.builtin .keptBuiltin)])
  (.declarationConflict (.property 970 "P" "P"))
-- It outranks every walk violation, even an earlier one; the former checks reported the walk violation.
#guard checkRefuses (.listLiteral [noOutput, stepHeld .keptBuiltin]) (.internalOperation .filterVerdict)
#guard refuses (.listLiteral [unevenHeads, stepCalled .takenBuiltin]) (.illegalInEval internalTakeVerdictMessage)
#guard runRefuses (.listLiteral [aliasLoop, stepInOpen .mappedBuiltin]) (.illegalInEval internalMapElementMessage)
#guard bothRefuse (holding [privateProp "Bad" (alg ["x"] [] [] []), privateProp "K" (.builtin .keptBuiltin)])
  (.internalOperation .filterVerdict)
open KatLang.InternalStepAdmission in
#guard reprStr (stepAdmittingCheckProgramAdmission (.listLiteral [noOutput, stepHeld .keptBuiltin])) ==
  reprStr (Except.error .explicitParamsRequireOutput : Except AdmissionViolation Unit)
open KatLang.InternalStepAdmission in
#guard match holding [privateProp "Bad" (alg ["x"] [] [] []), privateProp "K" (.builtin .keptBuiltin)] with
  | .algorithmExpr a => reprStr (stepAdmittingCheckAlgorithmAdmission a) ==
      reprStr (Except.error .explicitParamsRequireOutput : Except AdmissionViolation Unit)
  | _ => false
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
  | .error _ => false
#guard match runResultWithState incrementWorksheet with
  | .ok (_, s) => appliedBuiltins s == [.mappedBuiltin, .mappedBuiltin, .materializedBuiltin]
  | .error _ => false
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
materializer and a walk violation, wherever each occurs. The former public run
(`HostActivationAdmission.identifiedOnlyRunResultM`) reported that violation instead; the raw check,
given the tree as received, already reported the misplaced token. -/

open KatLang.HostActivationAdmission in
/-- The former public run refused `e` with `expected`. -/
def formerRunRefuses (e : Expr) (expected : Error) : Bool :=
  match (identifiedOnlyRunResultM e).run EvalState.empty with
  | .error err => reprStr err == reprStr expected
  | .ok _ => false

/-- Mixed-defect fixtures: an activated host level beside another defect, before or after it, with the
    former public run's error. -/
def mixedDefects : List (Expr × Error) :=
  [(.listLiteral [anonymousCopies, hostWithActivation], .illegalInEval (hostProvenanceIncoherentMessage 17)),
   (.listLiteral [hostWithActivation, anonymousCopies], .illegalInEval (hostProvenanceIncoherentMessage 17)),
   (.listLiteral [aliasCopied, hostWithActivation], .illegalInEval (aliasDeclarationConflictMessage "F" "G")),
   (.listLiteral [hostWithActivation, kindCopied],
     .illegalInEval (declarationConflictMessage (.aliasKind "G" true))),
   (.listLiteral [materializerHeld, hostWithActivation], .illegalInEval internalMaterializerMessage),
   (.listLiteral [noOutput, hostWithActivation], .explicitParamsRequireOutput)]

-- The former public run reported the identified tree's violation; the current one reports the
-- misplaced token, which the raw check reports too.
#guard mixedDefects.all fun (e, former) =>
  formerRunRefuses e former && runRefuses e (.illegalInEval hostIdentityMisplacedMessage) &&
    checkRefuses e .hostMisplaced && checkRefuses ((identifyPropertyExpr e).run' 0) .hostMisplaced == false
-- The pinned precedence fixture: the token that only identification makes incoherent.
#guard formerRunRefuses (.listLiteral [anonymousCopies, hostWithActivation])
  (.illegalInEval "host scope identity 17 marks two different scope levels")
#guard runRefuses (.listLiteral [anonymousCopies, hostWithActivation])
  (.illegalInEval "a host scope identity may only mark an ownerless host-built parent scope level")
-- Without the activated level each defect keeps its own diagnostic and order.
#guard runRefuses anonymousCopies (.illegalInEval (hostProvenanceIncoherentMessage 17))
#guard runRefuses (.listLiteral [noOutput, hostTokenOnly]) .explicitParamsRequireOutput
#guard runRefuses (.listLiteral [anonymousCopies, hostTokenOnly]) (.illegalInEval (hostProvenanceIncoherentMessage 17))

/-! ## The translated check is the former check (`TypedAdmission`) -/

open KatLang.TypedAdmission KatLang.MaterializerAdmission in
/-- On `e`, the former `Except Error Unit` check and the typed check translated by
    `AdmissionViolation.toError` give the same outcome, and so do the former and the typed
    `EvalM` entries from two entry states, each returning its entry state. The typed check and entry
    are those before the refusal of the internal materializer (`MaterializerAdmission`). -/
def agreesWithFormer (e : Expr) : Bool :=
  let old := untypedValidateExplicitParamOutputInvariantExpr e
  let new := historicalValidateExplicitParamOutputInvariantExpr e
  reprStr (untypedCheckProgramAdmission e) ==
      reprStr ((historicalCheckProgramAdmission e).mapError AdmissionViolation.toError) &&
    reprStr (old.runState EvalState.empty) == reprStr (new.runState EvalState.empty) &&
    reprStr (old.runState busy) == reprStr (new.runState busy)

open KatLang.MaterializerAdmission KatLang.AliasFieldAdmission in
/-- Compare the check before the field rule (`AliasFieldAdmission`) with the check before the
    materializer refusal: the outcome and the two stateful entries. When the materializer diagnostic
    applies, the former check could either admit the tree or return a semantic walk violation. -/
def materializerOverFormer (e : Expr) : Bool :=
  let old := historicalValidateExplicitParamOutputInvariantExpr e
  let new := targetOnlyValidateExplicitParamOutputInvariantExpr e
  if newlyRefused e then
    reprStr (targetOnlyCheckProgramAdmission e) ==
        reprStr (Except.error (.internalOperation .materializer) : Except AdmissionViolation Unit) &&
      reprStr (new.runState EvalState.empty) ==
        reprStr ((Except.error (.illegalInEval internalMaterializerMessage) : Except Error Unit), EvalState.empty) &&
      reprStr (new.runState busy) ==
        reprStr ((Except.error (.illegalInEval internalMaterializerMessage) : Except Error Unit), busy) &&
      reprStr (historicalCheckProgramAdmission e) != reprStr (targetOnlyCheckProgramAdmission e)
  else
    reprStr (historicalCheckProgramAdmission e) == reprStr (targetOnlyCheckProgramAdmission e) &&
      reprStr (old.runState EvalState.empty) == reprStr (new.runState EvalState.empty) &&
      reprStr (old.runState busy) == reprStr (new.runState busy)

open KatLang.AliasFieldAdmission KatLang.IdentityCoherenceAdmission in
/-- Compare the check after the field rule and before the declaration identity rules
    (`IdentityCoherenceAdmission`) with the one before the field rule: the outcome and the two stateful
    entries. When the field rule's diagnostic applies, the former check could admit the tree or refuse
    it for a later violation (the materializer, the walk). -/
def currentOverTargetOnly (e : Expr) : Bool :=
  let old := targetOnlyValidateExplicitParamOutputInvariantExpr e
  let new := identityTrustingValidateExplicitParamOutputInvariantExpr e
  match fieldRefusal? e with
  | some v =>
    reprStr (identityTrustingCheckProgramAdmission e) ==
        reprStr (Except.error v : Except AdmissionViolation Unit) &&
      reprStr (new.runState EvalState.empty) ==
        reprStr ((Except.error v.toError : Except Error Unit), EvalState.empty) &&
      reprStr (new.runState busy) == reprStr ((Except.error v.toError : Except Error Unit), busy) &&
      reprStr (targetOnlyCheckProgramAdmission e) != reprStr (identityTrustingCheckProgramAdmission e)
  | none =>
    reprStr (targetOnlyCheckProgramAdmission e) == reprStr (identityTrustingCheckProgramAdmission e) &&
      reprStr (old.runState EvalState.empty) == reprStr (new.runState EvalState.empty) &&
      reprStr (old.runState busy) == reprStr (new.runState busy)

open KatLang.IdentityCoherenceAdmission KatLang.InternalStepAdmission in
/-- Compare the check after the declaration identity rules and before the internal step rule
    (`InternalStepAdmission`) with the one before the declaration identity rules: the outcome and the
    two stateful entries. When the new diagnostic applies (`identityRefusal?`), the former check could
    admit the tree or refuse it for a later violation (the materializer, the walk). -/
def stepAdmittingOverIdentityTrusting (e : Expr) : Bool :=
  let old := identityTrustingValidateExplicitParamOutputInvariantExpr e
  let new := stepAdmittingValidateExplicitParamOutputInvariantExpr e
  match identityRefusal? e with
  | some v =>
    reprStr (stepAdmittingCheckProgramAdmission e) == reprStr (Except.error v : Except AdmissionViolation Unit) &&
      reprStr (new.runState EvalState.empty) ==
        reprStr ((Except.error v.toError : Except Error Unit), EvalState.empty) &&
      reprStr (new.runState busy) == reprStr ((Except.error v.toError : Except Error Unit), busy) &&
      reprStr (identityTrustingCheckProgramAdmission e) != reprStr (stepAdmittingCheckProgramAdmission e)
  | none =>
    reprStr (identityTrustingCheckProgramAdmission e) == reprStr (stepAdmittingCheckProgramAdmission e) &&
      reprStr (old.runState EvalState.empty) == reprStr (new.runState EvalState.empty) &&
      reprStr (old.runState busy) == reprStr (new.runState busy)

open KatLang.InternalStepAdmission KatLang.DeclarationStructureAdmission in
/-- Compare the check after the internal step rule and before the declaration structure rules
    (`DeclarationStructureAdmission`) with the one before the internal step rule: the outcome and the two
    stateful entries, from two entry states. When the new diagnostic applies (`stepRefusal?`), the later
    check and entry refuse with it; the former check refused with it too exactly when it is the
    materializer, and otherwise admitted the tree or refused it for a walk violation. -/
def structureTrustingOverStepAdmitting (e : Expr) : Bool :=
  let old := stepAdmittingValidateExplicitParamOutputInvariantExpr e
  let new := structureTrustingValidateExplicitParamOutputInvariantExpr e
  match stepRefusal? e with
  | some v =>
    reprStr (structureTrustingCheckProgramAdmission e) == reprStr (Except.error v : Except AdmissionViolation Unit) &&
      reprStr (new.runState EvalState.empty) ==
        reprStr ((Except.error v.toError : Except Error Unit), EvalState.empty) &&
      reprStr (new.runState busy) == reprStr ((Except.error v.toError : Except Error Unit), busy) &&
      (reprStr (stepAdmittingCheckProgramAdmission e) == reprStr (structureTrustingCheckProgramAdmission e)) ==
        (v == (.internalOperation .materializer))
  | none =>
    reprStr (stepAdmittingCheckProgramAdmission e) == reprStr (structureTrustingCheckProgramAdmission e) &&
      reprStr (old.runState EvalState.empty) == reprStr (new.runState EvalState.empty) &&
      reprStr (old.runState busy) == reprStr (new.runState busy)

open KatLang.InternalStepAdmission KatLang.DeclarationStructureAdmission in
/-- The same comparison for the algorithm-level check of a root algorithm, under the label `G`, and its
    entry from two entry states. The former check refused no internal step, so where the new diagnostic
    applies the two outcomes differ. -/
def structureTrustingAlgorithmOverStepAdmitting (e : Expr) : Bool :=
  match e with
  | .algorithmExpr a =>
    let old := stepAdmittingValidateAlgorithm a "G"
    let new := structureTrustingValidateAlgorithm a "G"
    match stepRefusal? e with
    | some v =>
      (match structureTrustingCheckAlgorithmAdmission a "G" with
       | .error w => w == v
       | .ok _ => false) &&
        reprStr (new.runState busy) == reprStr ((Except.error v.toError : Except Error Unit), busy) &&
        reprStr (stepAdmittingCheckAlgorithmAdmission a "G") != reprStr (structureTrustingCheckAlgorithmAdmission a "G")
    | none =>
      reprStr (stepAdmittingCheckAlgorithmAdmission a "G") == reprStr (structureTrustingCheckAlgorithmAdmission a "G") &&
        reprStr (old.runState EvalState.empty) == reprStr (new.runState EvalState.empty) &&
        reprStr (old.runState busy) == reprStr (new.runState busy)
  | _ => true

open KatLang.DeclarationStructureAdmission KatLang.DuplicateNameAdmission in
/-- Compare the check after the declaration structure rules and before the duplicate name rule
    (`DuplicateNameAdmission`) with the one before the declaration structure rules (the owner decision of
    2026-12-08 on declaration structure, option 4): the outcome and the two stateful entries. When the
    new diagnostic applies (`structureRefusal?`), the later check and entry refuse with it, and the
    former check admitted the tree or refused it for a walk violation. -/
def duplicateAdmittingOverStructureTrusting (e : Expr) : Bool :=
  let old := structureTrustingValidateExplicitParamOutputInvariantExpr e
  let new := duplicateAdmittingValidateExplicitParamOutputInvariantExpr e
  match structureRefusal? e with
  | some v =>
    reprStr (duplicateAdmittingCheckProgramAdmission e) == reprStr (Except.error v : Except AdmissionViolation Unit) &&
      reprStr (new.runState EvalState.empty) ==
        reprStr ((Except.error v.toError : Except Error Unit), EvalState.empty) &&
      reprStr (new.runState busy) == reprStr ((Except.error v.toError : Except Error Unit), busy) &&
      reprStr (structureTrustingCheckProgramAdmission e) != reprStr (duplicateAdmittingCheckProgramAdmission e)
  | none =>
    reprStr (structureTrustingCheckProgramAdmission e) == reprStr (duplicateAdmittingCheckProgramAdmission e) &&
      reprStr (old.runState EvalState.empty) == reprStr (new.runState EvalState.empty) &&
      reprStr (old.runState busy) == reprStr (new.runState busy)

open KatLang.DeclarationStructureAdmission KatLang.DuplicateNameAdmission in
/-- The same comparison for the algorithm-level check of a root algorithm, under the label `G`, and its
    entry from two entry states. The former check refused no declaration structure, so where the new
    diagnostic applies the two outcomes differ. -/
def duplicateAdmittingAlgorithmOverStructureTrusting (e : Expr) : Bool :=
  match e with
  | .algorithmExpr a =>
    let old := structureTrustingValidateAlgorithm a "G"
    let new := duplicateAdmittingValidateAlgorithm a "G"
    match structureRefusal? e with
    | some v =>
      (match duplicateAdmittingCheckAlgorithmAdmission a "G" with
       | .error w => w == v
       | .ok _ => false) &&
        reprStr (new.runState busy) == reprStr ((Except.error v.toError : Except Error Unit), busy) &&
        reprStr (structureTrustingCheckAlgorithmAdmission a "G") !=
          reprStr (duplicateAdmittingCheckAlgorithmAdmission a "G")
    | none =>
      reprStr (structureTrustingCheckAlgorithmAdmission a "G") ==
          reprStr (duplicateAdmittingCheckAlgorithmAdmission a "G") &&
        reprStr (old.runState EvalState.empty) == reprStr (new.runState EvalState.empty) &&
        reprStr (old.runState busy) == reprStr (new.runState busy)
  | _ => true

open KatLang.DuplicateNameAdmission KatLang.FormerDeclarationRules in
/-- Compare the check after the duplicate name rule (owner decision of 2026-12-10, option A-1) and before
    the one declaration rule (`FormerDeclarationRules`) with the one before the duplicate name rule: the
    outcome and the two stateful entries. When the new diagnostic applies (`duplicateRefusal?`), the later
    check and entry refuse with it, and the former check admitted the tree or refused it for a walk
    violation. -/
def viewAdmittingOverDuplicateAdmitting (e : Expr) : Bool :=
  let old := duplicateAdmittingValidateExplicitParamOutputInvariantExpr e
  let new := viewAdmittingValidateExplicitParamOutputInvariantExpr e
  match duplicateRefusal? e with
  | some v =>
    reprStr (viewAdmittingCheckProgramAdmission e) == reprStr (Except.error v : Except AdmissionViolation Unit) &&
      reprStr (new.runState EvalState.empty) ==
        reprStr ((Except.error v.toError : Except Error Unit), EvalState.empty) &&
      reprStr (new.runState busy) == reprStr ((Except.error v.toError : Except Error Unit), busy) &&
      reprStr (duplicateAdmittingCheckProgramAdmission e) != reprStr (viewAdmittingCheckProgramAdmission e)
  | none =>
    reprStr (duplicateAdmittingCheckProgramAdmission e) == reprStr (viewAdmittingCheckProgramAdmission e) &&
      reprStr (old.runState EvalState.empty) == reprStr (new.runState EvalState.empty) &&
      reprStr (old.runState busy) == reprStr (new.runState busy)

open KatLang.DuplicateNameAdmission KatLang.FormerDeclarationRules in
/-- The same comparison for the algorithm-level check of a root algorithm, under the label `G`, and its
    entry from two entry states. The former check refused no duplicate name, so where the new diagnostic
    applies the two outcomes differ. -/
def viewAdmittingAlgorithmOverDuplicateAdmitting (e : Expr) : Bool :=
  match e with
  | .algorithmExpr a =>
    let old := duplicateAdmittingValidateAlgorithm a "G"
    let new := viewAdmittingValidateExplicitParamOutputInvariant a "G"
    match duplicateRefusal? e with
    | some v =>
      (match viewAdmittingCheckAlgorithmAdmission a "G" with
       | .error w => w == v
       | .ok _ => false) &&
        reprStr (new.runState busy) == reprStr ((Except.error v.toError : Except Error Unit), busy) &&
        reprStr (duplicateAdmittingCheckAlgorithmAdmission a "G") != reprStr (viewAdmittingCheckAlgorithmAdmission a "G")
    | none =>
      reprStr (duplicateAdmittingCheckAlgorithmAdmission a "G") == reprStr (viewAdmittingCheckAlgorithmAdmission a "G") &&
        reprStr (old.runState EvalState.empty) == reprStr (new.runState EvalState.empty) &&
        reprStr (old.runState busy) == reprStr (new.runState busy)
  | _ => true

open KatLang.FormerDeclarationRules in
/-- The current check and the one before the one declaration rule (owner decision of 2026-12-10, option
    B-2; `FormerDeclarationRules`) give `e` the same outcome, and so do their entries from two entry
    states. -/
def currentOverViewAdmitting (e : Expr) : Bool :=
  let old := viewAdmittingValidateExplicitParamOutputInvariantExpr e
  let new := validateExplicitParamOutputInvariantExpr e
  reprStr (viewAdmittingCheckProgramAdmission e) == reprStr (checkProgramAdmission e) &&
    reprStr (old.runState EvalState.empty) == reprStr (new.runState EvalState.empty) &&
    reprStr (old.runState busy) == reprStr (new.runState busy)

open KatLang.FormerDeclarationRules in
/-- The same comparison for the algorithm-level check of a root algorithm, under the label `G`, and its
    entry from two entry states. -/
def currentAlgorithmOverViewAdmitting (e : Expr) : Bool :=
  match e with
  | .algorithmExpr a =>
    let old := viewAdmittingValidateExplicitParamOutputInvariant a "G"
    let new := validateExplicitParamOutputInvariant a "G"
    reprStr (viewAdmittingCheckAlgorithmAdmission a "G") == reprStr (checkAlgorithmAdmission a "G") &&
      reprStr (old.runState EvalState.empty) == reprStr (new.runState EvalState.empty) &&
      reprStr (old.runState busy) == reprStr (new.runState busy)
  | _ => true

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
   identityReused, viewsUnmarked, twoViews (some 1) (some 2), propertyLevel (declared 971 1) (declared 971 1),
   .listLiteral [identityReused, viewsUnmarked], .listLiteral [identityReused, kindCopied],
   .listLiteral [noOutput, identityReused]]

-- Raw and identified, every fixture: the same success or the same first error and payload.
#guard fixtures.all agreesWithFormer
#guard fixtures.all fun e => agreesWithFormer ((identifyPropertyExpr e).run' 0)
-- Raw and identified, every fixture: the materializer refusal is the only difference between the
-- checks before and after it, and it occurs exactly on the five fixtures that hold the materializer
-- with clean host provenance.
#guard fixtures.all materializerOverFormer
#guard fixtures.all fun e => materializerOverFormer ((identifyPropertyExpr e).run' 0)
open KatLang.MaterializerAdmission in
#guard (fixtures.filter newlyRefused).length == 5 &&
  (fixtures.filter fun e => newlyRefused ((identifyPropertyExpr e).run' 0)).length == 5
-- Raw and identified, every fixture: the field rule's refusal is the only difference from the check
-- before it, and it occurs exactly on the seven fixtures with a field conflict and clean host
-- provenance (a written-target conflict is part of the host provenance check).
#guard fixtures.all currentOverTargetOnly
#guard fixtures.all fun e => currentOverTargetOnly ((identifyPropertyExpr e).run' 0)
open KatLang.AliasFieldAdmission in
#guard (fixtures.filter fun e => (fieldRefusal? e).isSome).length == 7 &&
  (fixtures.filter fun e => (fieldRefusal? ((identifyPropertyExpr e).run' 0)).isSome).length == 7
-- Raw and identified, every fixture: the declaration identity refusal is the only difference from the
-- check before it (`IdentityCoherenceAdmission`), and it occurs exactly on the fixtures with incoherent
-- declaration identities and clean host and field checks. Identification preserves an identical list.
#guard fixtures.all stepAdmittingOverIdentityTrusting
#guard fixtures.all fun e => stepAdmittingOverIdentityTrusting ((identifyPropertyExpr e).run' 0)
open KatLang.IdentityCoherenceAdmission in
#guard (fixtures.filter fun e => (identityRefusal? e).isSome).map reprStr ==
    [identityReused, viewsUnmarked, .listLiteral [identityReused, viewsUnmarked],
      .listLiteral [noOutput, identityReused]].map reprStr &&
  (fixtures.filter fun e => (identityRefusal? ((identifyPropertyExpr e).run' 0)).isSome).map reprStr ==
    [identityReused, viewsUnmarked, .listLiteral [identityReused, viewsUnmarked],
      .listLiteral [noOutput, identityReused]].map reprStr
-- Raw and identified, every fixture: the internal step rule is the only difference from the check before
-- it (`InternalStepAdmission`). It applies exactly to the five fixtures that hold an internal step with
-- clean host, field and declaration identity checks; only on `otherInternalSteps` is it a new refusal,
-- the other four hold the materializer, which the former check refused the same way. The algorithm-level
-- check over every root algorithm, with its entry, has the same single difference.
#guard fixtures.all structureTrustingOverStepAdmitting
#guard fixtures.all fun e => structureTrustingOverStepAdmitting ((identifyPropertyExpr e).run' 0)
#guard fixtures.all structureTrustingAlgorithmOverStepAdmitting
#guard fixtures.all fun e => structureTrustingAlgorithmOverStepAdmitting ((identifyPropertyExpr e).run' 0)
-- Raw and identified, every fixture: the declaration structure rules (`DeclarationStructureAdmission`)
-- apply to none of them, so the checks and entries after those rules are the ones before them.
#guard fixtures.all fun e => duplicateAdmittingOverStructureTrusting e && duplicateAdmittingAlgorithmOverStructureTrusting e
#guard fixtures.all fun e =>
  let i := (identifyPropertyExpr e).run' 0
  duplicateAdmittingOverStructureTrusting i && duplicateAdmittingAlgorithmOverStructureTrusting i
open KatLang.DeclarationStructureAdmission in
#guard fixtures.all fun e => (structureRefusal? e).isNone && (structureRefusal? ((identifyPropertyExpr e).run' 0)).isNone
-- Raw and identified, every fixture: the duplicate name rule (`DuplicateNameAdmission`) applies to none
-- of them either, so the checks and entries after it (`FormerDeclarationRules`) are the ones before it.
#guard fixtures.all fun e => viewAdmittingOverDuplicateAdmitting e && viewAdmittingAlgorithmOverDuplicateAdmitting e
#guard fixtures.all fun e =>
  let i := (identifyPropertyExpr e).run' 0
  viewAdmittingOverDuplicateAdmitting i && viewAdmittingAlgorithmOverDuplicateAdmitting i
open KatLang.DuplicateNameAdmission in
#guard fixtures.all fun e => (duplicateRefusal? e).isNone && (duplicateRefusal? ((identifyPropertyExpr e).run' 0)).isNone
open KatLang.InternalStepAdmission in
#guard (fixtures.filter fun e => (stepRefusal? e).isSome).map reprStr ==
    [materializerHeld, materializerCalled, materializerInHostScope, otherInternalSteps,
      .listLiteral [noOutput, materializerHeld]].map reprStr &&
  (fixtures.filter fun e => (stepRefusal? ((identifyPropertyExpr e).run' 0)).isSome).length == 5
-- The algorithm-level checks agree too, under the fixture family's own label.
open KatLang.TypedAdmission in
#guard reprStr (untypedCheckAlgorithmAdmission competingFamily "G") ==
  reprStr ((checkAlgorithmAdmission competingFamily "G").mapError AdmissionViolation.toError)

/-- The fixtures of the internal step rule (owner decision of 2026-12-08, option 4): every placement of
    each of the four steps, order and precedence controls, and the admitted controls. -/
def stepFixtures : List Expr :=
  [Builtin.mappedBuiltin, .keptBuiltin, .takenBuiltin, .materializedBuiltin].flatMap stepPlacements ++
  [.listLiteral [stepHeld .takenBuiltin, stepHeld .keptBuiltin], .listLiteral [stepHeld .mappedBuiltin, materializerHeld],
   holding [privateProp "T" (.builtin .takenBuiltin), privateProp "K" (.builtin .keptBuiltin)],
   .listLiteral [stepHeld .keptBuiltin, hostReused17], .listLiteral [stepHeld .mappedBuiltin, aliasCopied],
   .listLiteral [stepHeld .takenBuiltin, kindCopied], .listLiteral [stepHeld .keptBuiltin, identityReused],
   .listLiteral [noOutput, stepHeld .keptBuiltin],
   holding [privateProp "Bad" (alg ["x"] [] [] []), privateProp "K" (.builtin .keptBuiltin)],
   similarNames, incrementWorksheet, publicPipeline]

-- Raw and identified, every step fixture: the earlier comparisons hold on them as well.
#guard stepFixtures.all fun e =>
  agreesWithFormer e && materializerOverFormer e && currentOverTargetOnly e && stepAdmittingOverIdentityTrusting e
#guard stepFixtures.all fun e =>
  let i := (identifyPropertyExpr e).run' 0
  agreesWithFormer i && materializerOverFormer i && currentOverTargetOnly i && stepAdmittingOverIdentityTrusting i
-- Raw and identified, every step fixture: the internal step rule is the only difference from the check
-- before it, for the program check and the algorithm-level check with their entries. It applies to the
-- 48 placements and the five controls with no earlier violation; it is a new program-level refusal on
-- the 36 placements of the map element, filter verdict and take verdict steps and the four of those
-- controls that hold no materializer. The earlier violations are reported on four other controls (a host
-- token, a written-target conflict, a field conflict and a property identity conflict), and the three
-- admitted controls hold no internal step.
#guard stepFixtures.all fun e => structureTrustingOverStepAdmitting e && structureTrustingAlgorithmOverStepAdmitting e
#guard stepFixtures.all fun e =>
  let i := (identifyPropertyExpr e).run' 0
  structureTrustingOverStepAdmitting i && structureTrustingAlgorithmOverStepAdmitting i
-- The declaration structure rules apply to no step fixture either, and neither does the duplicate name
-- rule.
#guard stepFixtures.all fun e => duplicateAdmittingOverStructureTrusting e && duplicateAdmittingAlgorithmOverStructureTrusting e
#guard stepFixtures.all fun e =>
  let i := (identifyPropertyExpr e).run' 0
  duplicateAdmittingOverStructureTrusting i && duplicateAdmittingAlgorithmOverStructureTrusting i
open KatLang.DeclarationStructureAdmission in
#guard stepFixtures.all fun e =>
  (structureRefusal? e).isNone && (structureRefusal? ((identifyPropertyExpr e).run' 0)).isNone
#guard stepFixtures.all fun e => viewAdmittingOverDuplicateAdmitting e && viewAdmittingAlgorithmOverDuplicateAdmitting e
#guard stepFixtures.all fun e =>
  let i := (identifyPropertyExpr e).run' 0
  viewAdmittingOverDuplicateAdmitting i && viewAdmittingAlgorithmOverDuplicateAdmitting i
open KatLang.DuplicateNameAdmission in
#guard stepFixtures.all fun e =>
  (duplicateRefusal? e).isNone && (duplicateRefusal? ((identifyPropertyExpr e).run' 0)).isNone
open KatLang.InternalStepAdmission in
#guard (stepFixtures.filter fun e => (stepRefusal? e).isSome).length == 53 &&
  (stepFixtures.filter fun e => (stepRefusal? ((identifyPropertyExpr e).run' 0)).isSome).length == 53 &&
  (stepFixtures.filter fun e => match stepRefusal? e with
    | some v => v != (.internalOperation .materializer)
    | none => false).length == 40

/-! ## One declaration, one list of `open` targets and one body

The fixtures are the witnesses of the frozen layer `DeclarationStructureAdmission` (the former
declaration structure rules) under declaration identities no other fixture uses, their controls, and
one body conflict beside each other violation and beside a walk violation, each with the verdict of
the current check. -/

open KatLang.DeclarationStructureAdmission.Witness in
/-- Two occurrences `G` and `H` of the declaration 990 that read `X` through the opened blocks `L` (10)
    and `R` (20), with the identities `first` and `second`. -/
def opensFixture (first second : PropertyIdentity) : Expr := opensProgram first second

open KatLang.DeclarationStructureAdmission.Witness in
/-- The algorithms `A` and `B`, returning `first` and `second`, of the declarations `a` and `b`. -/
def bodyFixture (first second : Int) (a b : PropertyIdentity) : Expr := bodyProgram first second a b

/-- One view token for the two open lists. -/
def opensShared : Expr := opensFixture (.sharedView 990 1) (.sharedView 990 1)

/-- One declaration for the bodies returning 10 and 20. -/
def bodyCopied : Expr := bodyFixture 10 20 (.shared 991) (.shared 991)

/-- The fixtures of the former declaration structure rules, with the violation the current check refuses
    each with, if any. A view token separates neither two `open` lists nor two bodies. The host token
    check and the earlier parts of the one declaration rule (an alias's parts, a property identity, the
    own declarations) outrank a different list of own `open` targets and a body difference; the internal
    operation rule outranks both; a different `open` list outranks a body difference, wherever each is
    written; and the rule outranks every walk violation. -/
def structureCases : List (Expr × Option AdmissionViolation) :=
  [(opensFixture (.sharedView 990 1) (.sharedView 990 2), some (.declarationConflict .opens)),
   (opensShared, some (.declarationConflict .opens)),
   (opensFixture (.shared 990) (.shared 990), some (.declarationConflict .opens)),
   (opensFixture (.sharedView 990 1) (.shared 990), some (.declarationConflict .opens)),
   (bodyCopied, some (.declarationConflict .output)),
   (bodyFixture 10 20 (.shared 991) (.shared 992), none),
   (bodyFixture 10 10 (.shared 991) (.shared 991), none),
   (bodyFixture 10 20 (.sharedView 991 1) (.sharedView 991 2), some (.declarationConflict .output)),
   (.listLiteral [opensShared, bodyCopied], some (.declarationConflict .opens)),
   (.listLiteral [hostReused17, bodyCopied], some (.hostIncoherent 17)),
   (.listLiteral [aliasCopied, bodyCopied], some (.declarationConflict (.aliasTarget "F" "G"))),
   (.listLiteral [kindCopied, bodyCopied], some (.declarationConflict (.aliasKind "G" true))),
   (.listLiteral [identityReused, bodyCopied], some (.declarationConflict (.property 970 "P" "P"))),
   (.listLiteral [stepHeld .keptBuiltin, bodyCopied], some (.internalOperation .filterVerdict)),
   (.listLiteral [noOutput, bodyCopied], some (.declarationConflict .output)),
   (.listLiteral [bodyCopied, noOutput], some (.declarationConflict .output))]

/-- What the former declaration structure rules refused each of those fixtures with
    (`DeclarationStructureAdmission.structureRefusal?`), if they applied: distinct view tokens separated
    two `open` lists, a different `open` list was the owner view open conflict with the owner's label,
    the `open` rule came before the body rule, and the internal step rule came before both. -/
def formerStructureRefusals : List (Option AdmissionViolation) :=
  [none, some (.ownerOpensConflict "sharedView 990 1"), some (.ownerOpensConflict "shared 990"),
   some (.ownerOpensConflict "shared 990"), some (.algorithmBodyConflict .output), none, none,
   some (.algorithmBodyConflict .output), some (.ownerOpensConflict "sharedView 990 1"), none, none, none, none,
   none, some (.algorithmBodyConflict .output), some (.algorithmBodyConflict .output)]

def structureFixtures : List Expr := structureCases.map Prod.fst

-- Raw and identified, every fixture: the current check refuses with exactly its violation or admits it,
-- and so do the entry from two entry states and the public run.
#guard structureCases.all fun (e, expected) =>
  [e, (identifyPropertyExpr e).run' 0].all fun t =>
    match expected with
    | some v => checkRefuses t v && refuses t v.toError
    | none => checkAccepts t && accepts t
#guard structureCases.all fun (e, expected) =>
  match expected with
  | some v => runRefuses e v.toError
  | none => true
-- Raw and identified, every fixture: the earlier comparisons hold on them as well.
#guard structureFixtures.all fun e =>
  agreesWithFormer e && materializerOverFormer e && currentOverTargetOnly e && stepAdmittingOverIdentityTrusting e &&
    structureTrustingOverStepAdmitting e && structureTrustingAlgorithmOverStepAdmitting e
#guard structureFixtures.all fun e =>
  let i := (identifyPropertyExpr e).run' 0
  agreesWithFormer i && materializerOverFormer i && currentOverTargetOnly i && stepAdmittingOverIdentityTrusting i &&
    structureTrustingOverStepAdmitting i && structureTrustingAlgorithmOverStepAdmitting i
-- Raw and identified, every fixture: the former declaration structure rules are the only difference
-- between the checks after and before them (`DeclarationStructureAdmission`), for the program check and
-- the algorithm-level check with their entries. They applied exactly where `formerStructureRefusals`
-- lists a violation: one view token, an unmarked owner or a mixed one for two open lists, one
-- declaration for two bodies (view tokens did not separate bodies), the open rule before the body rule,
-- and the body rule before the walk on either side of it. The check before them admitted the witnesses
-- and reported the walk violation of the last two.
#guard structureFixtures.all fun e =>
  duplicateAdmittingOverStructureTrusting e && duplicateAdmittingAlgorithmOverStructureTrusting e
#guard structureFixtures.all fun e =>
  let i := (identifyPropertyExpr e).run' 0
  duplicateAdmittingOverStructureTrusting i && duplicateAdmittingAlgorithmOverStructureTrusting i
-- The duplicate name rule applies to none of them: the checks and entries after it are the ones before it.
#guard structureFixtures.all fun e => viewAdmittingOverDuplicateAdmitting e && viewAdmittingAlgorithmOverDuplicateAdmitting e
#guard structureFixtures.all fun e =>
  let i := (identifyPropertyExpr e).run' 0
  viewAdmittingOverDuplicateAdmitting i && viewAdmittingAlgorithmOverDuplicateAdmitting i
open KatLang.DuplicateNameAdmission in
#guard structureFixtures.all fun e =>
  (duplicateRefusal? e).isNone && (duplicateRefusal? ((identifyPropertyExpr e).run' 0)).isNone
open KatLang.DeclarationStructureAdmission in
#guard (structureFixtures.map fun e => reprStr (structureRefusal? e)) == formerStructureRefusals.map reprStr &&
  (structureFixtures.map fun e => reprStr (structureRefusal? ((identifyPropertyExpr e).run' 0))) ==
    formerStructureRefusals.map reprStr
open KatLang.DeclarationStructureAdmission in
#guard (structureFixtures.filter fun e => (structureRefusal? e).isSome).length == 8 &&
  (structureTrustingCheckProgramAdmission opensShared).toBool &&
  (structureTrustingCheckProgramAdmission bodyCopied).toBool &&
  reprStr (structureTrustingCheckProgramAdmission (.listLiteral [noOutput, bodyCopied])) ==
    reprStr (Except.error .explicitParamsRequireOutput : Except AdmissionViolation Unit)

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
   (.listLiteral [identityReused, unread true true], some (.declarationConflict (.property 970 "P" "P"))),
   (.listLiteral [stepHeld .keptBuiltin, unread true true], some (.internalOperation .filterVerdict)),
   (.listLiteral [bodyCopied, unread true true], some (.declarationConflict .output)),
   (.listLiteral [unread true true, bodyCopied], some (.declarationConflict .output)),
   (.listLiteral [noOutput, unread true true], some (.duplicateProperty "D")),
   (.listLiteral [unread true true, noOutput], some (.duplicateProperty "D"))]

def duplicateFixtures : List Expr := duplicateCases.map Prod.fst

-- Raw and identified, every fixture: the current check refuses with exactly its violation or admits it,
-- and so do the entry from two entry states and the public run.
#guard duplicateCases.all fun (e, expected) =>
  [e, (identifyPropertyExpr e).run' 0].all fun t =>
    match expected with
    | some v => checkRefuses t v && refuses t v.toError
    | none => checkAccepts t && accepts t
#guard duplicateCases.all fun (e, expected) =>
  match expected with
  | some v => runRefuses e v.toError
  | none => true
-- Raw and identified, every fixture: the earlier comparisons hold on them as well.
#guard duplicateFixtures.all fun e =>
  agreesWithFormer e && materializerOverFormer e && currentOverTargetOnly e && stepAdmittingOverIdentityTrusting e &&
    structureTrustingOverStepAdmitting e && structureTrustingAlgorithmOverStepAdmitting e &&
    duplicateAdmittingOverStructureTrusting e && duplicateAdmittingAlgorithmOverStructureTrusting e
#guard duplicateFixtures.all fun e =>
  let i := (identifyPropertyExpr e).run' 0
  agreesWithFormer i && materializerOverFormer i && currentOverTargetOnly i && stepAdmittingOverIdentityTrusting i &&
    structureTrustingOverStepAdmitting i && structureTrustingAlgorithmOverStepAdmitting i &&
    duplicateAdmittingOverStructureTrusting i && duplicateAdmittingAlgorithmOverStructureTrusting i
-- Raw and identified, every fixture: the duplicate name rule is the only difference from the check
-- before it, for the program check and the algorithm-level check with their entries. It applies exactly
-- where the fixture's violation is a duplicate name: an unread level in every visibility of its two
-- declarations, a level a failing row precedes, a host-supplied level (shadowed or not), a clause body
-- (selected or not), an alias's own declarations, an opened provider, the first repeated name of the
-- first level, and the rule before the walk on either side of it. The check before it admitted the
-- witnesses and reported the walk violation of the last two.
#guard duplicateFixtures.all fun e => viewAdmittingOverDuplicateAdmitting e && viewAdmittingAlgorithmOverDuplicateAdmitting e
#guard duplicateFixtures.all fun e =>
  let i := (identifyPropertyExpr e).run' 0
  viewAdmittingOverDuplicateAdmitting i && viewAdmittingAlgorithmOverDuplicateAdmitting i
open KatLang.DuplicateNameAdmission in
#guard duplicateCases.all fun (e, expected) =>
  let duplicate := match expected with
    | some (.duplicateProperty _) => expected
    | _ => none
  reprStr (duplicateRefusal? e) == reprStr duplicate &&
    reprStr (duplicateRefusal? ((identifyPropertyExpr e).run' 0)) == reprStr duplicate
open KatLang.DuplicateNameAdmission KatLang.DuplicateNameAdmission.Witness in
#guard (duplicateFixtures.filter fun e => (duplicateRefusal? e).isSome).length == 18 &&
  (duplicateAdmittingCheckProgramAdmission (unread true true)).toBool &&
  (duplicateAdmittingCheckProgramAdmission hostLevel).toBool &&
  reprStr (duplicateAdmittingCheckProgramAdmission (.listLiteral [noOutput, unread true true])) ==
    reprStr (Except.error .explicitParamsRequireOutput : Except AdmissionViolation Unit)

/-! ## The one declaration rule

The owner decision of 2026-12-10 (option B-2): one declaration identity is one written declaration, in
one declaring level and across two, and a view token separates nothing (`declarationViolation?`). The
cases are the fixtures on which the rule and the per-part rules before it (`FormerDeclarationRules`)
give different verdicts, and five controls on which they agree. -/

/-- The cases of the one declaration rule: a fixture, the verdict of the check before the rule and the
    verdict of the current check. The former rules compared an alias's parts in one declaring level
    only, let distinct view tokens separate two lists of own declarations or of `open` targets, and
    refused a different list of own declarations or of `open` targets under one token as an owner view
    conflict with the owner's label, a different member slot included. The order of the parts is
    theirs. -/
def declarationCases : List (Expr × Option AdmissionViolation × Option AdmissionViolation) :=
  [(aliasTwoLevels, none, some (.declarationConflict (.aliasTarget "F" "G"))),
   (kindTwoLevels, none, some (.declarationConflict (.aliasKind "G" true))),
   (twoViews (some 1) (some 2), none, some (.declarationConflict .declarations)),
   (opensFixture (.sharedView 990 1) (.sharedView 990 2), none, some (.declarationConflict .opens)),
   (oneList (some 1) (some 2), none, none),
   (oneList none (some 2), none, none),
   (memberSlot, some (.ownerViewConflict "shared 932"), some (.declarationConflict .declarations)),
   (opensShared, some (.ownerOpensConflict "sharedView 990 1"), some (.declarationConflict .opens)),
   (opensFixture (.shared 990) (.shared 990), some (.ownerOpensConflict "shared 990"),
     some (.declarationConflict .opens)),
   (opensFixture (.sharedView 990 1) (.shared 990), some (.ownerOpensConflict "shared 990"),
     some (.declarationConflict .opens)),
   (.listLiteral [opensShared, bodyCopied], some (.ownerOpensConflict "sharedView 990 1"),
     some (.declarationConflict .opens)),
   (.listLiteral [stepHeld .keptBuiltin, bodyCopied], some .internalFilterVerdict,
     some (.internalOperation .filterVerdict)),
   (oneList (some 1) (some 1), none, none),
   (bodyCopied, some (.algorithmBodyConflict .output), some (.declarationConflict .output)),
   (viewsUnmarked, some (.ownerViewConflict "shared 980"), some (.declarationConflict .declarations))]

/-- The fixtures of the one declaration rule that no other fixture list holds. -/
def declarationFixtures : List Expr :=
  [aliasTwoLevels, kindTwoLevels, oneList (some 1) (some 2), oneList none (some 2), memberSlot, oneList (some 1) (some 1)]

/-- Whether the one declaration rule changes the verdict of the fixture `e` (`declarationCases`). -/
def changedByDeclarationRule (e : Expr) : Bool :=
  declarationCases.any fun (fixture, former, current) => former != current && reprStr fixture == reprStr e

open KatLang.FormerDeclarationRules in
/-- The check before the one declaration rule gives `e` the verdict `expected`, and its entry translates
    that verdict from two entry states and returns each unchanged. -/
def formerVerdict (e : Expr) (expected : Option AdmissionViolation) : Bool :=
  let v := viewAdmittingValidateExplicitParamOutputInvariantExpr e
  let outcome : Except AdmissionViolation Unit := match expected with
    | some violation => .error violation
    | none => .ok ()
  reprStr (viewAdmittingCheckProgramAdmission e) == reprStr outcome &&
    reprStr (v.runState EvalState.empty) == reprStr (outcome.mapError AdmissionViolation.toError, EvalState.empty) &&
    reprStr (v.runState busy) == reprStr (outcome.mapError AdmissionViolation.toError, busy)

/-- The current check gives `e` the verdict `expected`, and so does its entry from two entry states. -/
def currentVerdict (e : Expr) (expected : Option AdmissionViolation) : Bool :=
  match expected with
  | some v => checkRefuses e v && refuses e v.toError
  | none => checkAccepts e && accepts e

-- Raw and identified, every case: the check before the rule gives the former verdict and the current
-- check the current one, each with its entry from two entry states; the public run refuses every case
-- the current check refuses, with the same error.
#guard declarationCases.all fun (e, former, current) =>
  [e, (identifyPropertyExpr e).run' 0].all fun t => formerVerdict t former && currentVerdict t current
#guard declarationCases.all fun (e, _, current) =>
  match current with
  | some v => runRefuses e v.toError
  | none => true
-- Ten cases change their verdict: four formerly admitted trees are refused, and six refused trees are
-- refused with another part: a different list of own declarations or `open` targets without distinct
-- view tokens, which the former rules refused with the owner's label.
#guard (declarationCases.filter fun (_, former, current) => former != current).length == 10 &&
  (declarationCases.filter fun (_, former, current) => former.isNone && current.isSome).length == 4
-- Raw and identified, every new fixture: the comparisons of the frozen layers hold on them as well.
#guard declarationFixtures.all fun e =>
  agreesWithFormer e && materializerOverFormer e && currentOverTargetOnly e && stepAdmittingOverIdentityTrusting e &&
    structureTrustingOverStepAdmitting e && structureTrustingAlgorithmOverStepAdmitting e &&
    duplicateAdmittingOverStructureTrusting e && duplicateAdmittingAlgorithmOverStructureTrusting e &&
    viewAdmittingOverDuplicateAdmitting e && viewAdmittingAlgorithmOverDuplicateAdmitting e
#guard declarationFixtures.all fun e =>
  let i := (identifyPropertyExpr e).run' 0
  agreesWithFormer i && materializerOverFormer i && currentOverTargetOnly i && stepAdmittingOverIdentityTrusting i &&
    structureTrustingOverStepAdmitting i && structureTrustingAlgorithmOverStepAdmitting i &&
    duplicateAdmittingOverStructureTrusting i && duplicateAdmittingAlgorithmOverStructureTrusting i &&
    viewAdmittingOverDuplicateAdmitting i && viewAdmittingAlgorithmOverDuplicateAdmitting i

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
  | .error _ => false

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
-- Both outcomes occur: twenty-one fixtures are admitted (a clause family with a nested collector, two
-- copies of one host level, `ownM`, the three controls of an alias's other parts: a fresh identity and an
-- unchanged copy whose own member carries one property identity or none, one property identity on one
-- definition, the internal operation rule's three controls: `similarNames`, `incrementWorksheet` and
-- `publicPipeline`, fresh declarations for two bodies and one body repeated under one declaration, the
-- duplicate name rule's three controls: one name in two levels, a clause group and a provider that
-- declares the opened name once, the incoming check's three controls, and one list of own declarations
-- under one view token twice, under two and under a token and none); ten hold an activated host level,
-- and of those the four without another
-- defect have an identified tree the public admission check accepts: the public run before the incoming
-- check evaluated them, and the current one refuses them.
#guard (allFixtures.filter admitsReceived).length == 21
#guard (allFixtures.filter (·.holdsActivatedHostLevel)).length == 10
#guard (allFixtures.filter fun e => e.holdsActivatedHostLevel && admitsIdentified e).map reprStr ==
  [hostWithActivation, activatedGrandparent, activatedInProperty, activatedInOpen].map reprStr
open KatLang.HostActivationAdmission in
#guard [(hostWithActivation, Result.atom 1), (activatedGrandparent, .atom 1), (activatedInProperty, .atom 7),
    (activatedInOpen, .atom 7)].all fun (e, former) =>
  (match (identifiedOnlyRunResultM e).run EvalState.empty with
   | .ok (r, _) => reprStr r == reprStr former
   | .error _ => false) &&
  runRefuses e (.illegalInEval hostIdentityMisplacedMessage)
#guard admitsIdentified (fieldLevel (gAlias 930) (gAlias 934 false)) &&
  admitsIdentified (fieldLevel (gAlias 932 false [resolve "L1"] [sharedX]) (gAlias 932 false [resolve "L1"] [sharedX]))
-- The unchanged unmarked list is admitted both before and after identification.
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
-- 2026-12-07, option 2; formerly it started its run on the identified tree).
#guard checkRefuses hostWithActivation .hostMisplaced && admitsIdentified hostWithActivation
  && prefixRefuses hostWithActivation
#guard prefixAdmits hostTokenOnly && prefixRunsIdentified hostTokenOnly && prefixAdmits untaggedActivated
  && prefixAdmits ordinarySource
#guard prefixRefuses hostOnAlgorithm && prefixRefuses aliasCopied && prefixRefuses competingArities

open KatLang.HostActivationAdmission KatLang.IdentityCoherenceAdmission in
/-- Compare the prefix after the incoming check and before the declaration identity rules
    (`IdentityCoherenceAdmission`) with the one before the incoming check, from two entry states: a
    program that holds an activated host level is refused with the misplaced-token error and the
    entry state, and every other program has the former outcome and final state. -/
def currentOverIdentifiedOnly (e : Expr) : Bool :=
  let old := identifiedOnlyWithAdmittedProgram e probeRun
  let new := identityTrustingWithAdmittedProgram e probeRun
  if e.holdsActivatedHostLevel then
    reprStr (new.runState EvalState.empty) ==
        reprStr ((Except.error (.illegalInEval hostIdentityMisplacedMessage) : Except Error Nat), EvalState.empty) &&
      reprStr (new.runState busy) ==
        reprStr ((Except.error (.illegalInEval hostIdentityMisplacedMessage) : Except Error Nat), busy)
  else
    reprStr (old.runState EvalState.empty) == reprStr (new.runState EvalState.empty) &&
      reprStr (old.runState busy) == reprStr (new.runState busy)

-- Every fixture: the incoming check is the only difference from the prefix before it.
#guard allFixtures.all currentOverIdentifiedOnly

open KatLang.IdentityCoherenceAdmission KatLang.InternalStepAdmission in
/-- Compare the prefix after the declaration identity rules and before the internal step rule
    (`InternalStepAdmission`) with the one before the declaration identity rules, from two entry
    states: a received program whose new diagnostic applies (`receivedIdentityRefusal?`) is refused
    with its error and the entry state, and every other program has the former outcome and final
    state. -/
def stepAdmittingOverIdentityTrustingPrefix (e : Expr) : Bool :=
  let old := identityTrustingWithAdmittedProgram e probeRun
  let new := stepAdmittingWithAdmittedProgram e probeRun
  match receivedIdentityRefusal? e with
  | some v =>
    reprStr (new.runState EvalState.empty) ==
        reprStr ((Except.error v.toError : Except Error Nat), EvalState.empty) &&
      reprStr (new.runState busy) == reprStr ((Except.error v.toError : Except Error Nat), busy)
  | none =>
    reprStr (old.runState EvalState.empty) == reprStr (new.runState EvalState.empty) &&
      reprStr (old.runState busy) == reprStr (new.runState busy)

-- Every fixture: the declaration identity rules are the only difference from the prefix before them.
#guard allFixtures.all stepAdmittingOverIdentityTrustingPrefix
open KatLang.IdentityCoherenceAdmission in
-- The former prefix reached the run with these two distinct lists under one unmarked owner.
#guard match (identityTrustingWithAdmittedProgram viewsUnmarked probeRun).runState busy with
  | (.ok 42, t) => t.tickCounter == 105
  | _ => false
#guard prefixRefuses viewsUnmarked

open KatLang.InternalStepAdmission KatLang.DeclarationStructureAdmission in
/-- Compare the prefix after the internal step rule (owner decision of 2026-12-08, option 4) and before
    the declaration structure rules (`DeclarationStructureAdmission`) with the one before the internal
    step rule, from two entry states: a received program whose new diagnostic applies
    (`receivedStepRefusal?`) is refused with its error and the entry state, and every other program has
    the former outcome and final state. -/
def structureTrustingOverStepAdmittingPrefix (e : Expr) : Bool :=
  let old := stepAdmittingWithAdmittedProgram e probeRun
  let new := structureTrustingWithAdmittedProgram e probeRun
  match receivedStepRefusal? e with
  | some v =>
    reprStr (new.runState EvalState.empty) ==
        reprStr ((Except.error v.toError : Except Error Nat), EvalState.empty) &&
      reprStr (new.runState busy) == reprStr ((Except.error v.toError : Except Error Nat), busy)
  | none =>
    reprStr (old.runState EvalState.empty) == reprStr (new.runState EvalState.empty) &&
      reprStr (old.runState busy) == reprStr (new.runState busy)

-- Every fixture: the internal step rule is the only difference from the prefix before it.
#guard allFixtures.all structureTrustingOverStepAdmittingPrefix
open KatLang.InternalStepAdmission in
-- The former prefix reached the run with the three uncalled steps of `otherInternalSteps` and with
-- each placement of the map element, filter verdict and take verdict steps; the current one refuses
-- them before the run starts.
#guard [otherInternalSteps].all (fun e => match (stepAdmittingWithAdmittedProgram e probeRun).runState busy with
    | (.ok 42, t) => t.tickCounter == 105
    | _ => false) &&
  ([Builtin.mappedBuiltin, .keptBuiltin, .takenBuiltin].flatMap stepPlacementsClean).all fun e =>
    match (stepAdmittingWithAdmittedProgram e probeRun).runState busy with
    | (.ok 42, t) => t.tickCounter == 105
    | _ => false
#guard prefixRefuses otherInternalSteps
open KatLang.DeclarationStructureAdmission KatLang.DuplicateNameAdmission in
/-- Compare the prefix after the declaration structure rules (the owner decision of 2026-12-08 on
    declaration structure, option 4) and before the duplicate name rule (`DuplicateNameAdmission`) with the
    one before the declaration structure rules, from two entry states: a received program whose new
    diagnostic applies (`receivedStructureRefusal?`) is refused with its error and the entry state, and
    every other program has the former outcome and final state. -/
def duplicateAdmittingOverStructureTrustingPrefix (e : Expr) : Bool :=
  let old := structureTrustingWithAdmittedProgram e probeRun
  let new := duplicateAdmittingWithAdmittedProgram e probeRun
  match receivedStructureRefusal? e with
  | some v =>
    reprStr (new.runState EvalState.empty) ==
        reprStr ((Except.error v.toError : Except Error Nat), EvalState.empty) &&
      reprStr (new.runState busy) == reprStr ((Except.error v.toError : Except Error Nat), busy)
  | none =>
    reprStr (old.runState EvalState.empty) == reprStr (new.runState EvalState.empty) &&
      reprStr (old.runState busy) == reprStr (new.runState busy)

-- Every fixture: the declaration structure rules are the only difference from the prefix before them.
#guard allFixtures.all duplicateAdmittingOverStructureTrustingPrefix
open KatLang.DeclarationStructureAdmission in
-- The former prefix reached the run with one view token, an unmarked owner and a mixed one for two open
-- lists and with one declaration for two bodies; the current one refuses them before the run starts.
#guard [opensShared, opensFixture (.shared 990) (.shared 990), opensFixture (.sharedView 990 1) (.shared 990),
    bodyCopied, bodyFixture 10 20 (.sharedView 991 1) (.sharedView 991 2)].all fun e =>
  (match (structureTrustingWithAdmittedProgram e probeRun).runState busy with
   | (.ok 42, t) => t.tickCounter == 105
   | _ => false) && prefixRefuses e
open KatLang.DuplicateNameAdmission KatLang.FormerDeclarationRules in
/-- Compare the prefix after the duplicate name rule (owner decision of 2026-12-10, option A-1) and before
    the one declaration rule (`FormerDeclarationRules`) with the one before the duplicate name rule, from
    two entry states: a received program whose new diagnostic applies (`receivedDuplicateRefusal?`) is
    refused with its error and the entry state, and every other program has the former outcome and final
    state. -/
def viewAdmittingOverDuplicateAdmittingPrefix (e : Expr) : Bool :=
  let old := duplicateAdmittingWithAdmittedProgram e probeRun
  let new := viewAdmittingWithAdmittedProgram e probeRun
  match receivedDuplicateRefusal? e with
  | some v =>
    reprStr (new.runState EvalState.empty) ==
        reprStr ((Except.error v.toError : Except Error Nat), EvalState.empty) &&
      reprStr (new.runState busy) == reprStr ((Except.error v.toError : Except Error Nat), busy)
  | none =>
    reprStr (old.runState EvalState.empty) == reprStr (new.runState EvalState.empty) &&
      reprStr (old.runState busy) == reprStr (new.runState busy)

-- Every fixture: the duplicate name rule is the only difference from the prefix before it.
#guard allFixtures.all viewAdmittingOverDuplicateAdmittingPrefix

open KatLang.FormerDeclarationRules in
/-- The current prefix and the one before the one declaration rule (`FormerDeclarationRules`) give `e`
    the same outcome and final state from two entry states. -/
def currentOverViewAdmittingPrefix (e : Expr) : Bool :=
  let old := viewAdmittingWithAdmittedProgram e probeRun
  let new := withAdmittedProgram e probeRun
  reprStr (old.runState EvalState.empty) == reprStr (new.runState EvalState.empty) &&
    reprStr (old.runState busy) == reprStr (new.runState busy)

-- Raw and identified, every fixture of this module: the one declaration rule is the only difference
-- from the check before it. The current check, its entry, the algorithm-level check of a root algorithm
-- with its entry, and the prefix are the ones before the rule exactly on the fixtures whose verdict the
-- rule does not change (`declarationCases`); it changes ten of them.
#guard allFixtures.all fun e =>
  let i := (identifyPropertyExpr e).run' 0
  let same := !changedByDeclarationRule e
  currentOverViewAdmitting e == same && currentOverViewAdmitting i == same
#guard allFixtures.all fun e =>
  let i := (identifyPropertyExpr e).run' 0
  match e with
  | .algorithmExpr _ =>
      let same := !changedByDeclarationRule e
      currentAlgorithmOverViewAdmitting e == same && currentAlgorithmOverViewAdmitting i == same
  | _ => currentAlgorithmOverViewAdmitting e && currentAlgorithmOverViewAdmitting i
#guard allFixtures.all fun e => currentOverViewAdmittingPrefix e == !changedByDeclarationRule e
#guard (allFixtures.filter changedByDeclarationRule).length == 10
open KatLang.FormerDeclarationRules in
-- The prefix before the rule reached the run with the four formerly admitted cases; the current one
-- refuses each before the run starts.
#guard (declarationCases.filter fun (_, former, current) => former.isNone && current.isSome).all fun (e, _, _) =>
  (match (viewAdmittingWithAdmittedProgram e probeRun).runState busy with
   | (.ok 42, t) => t.tickCounter == 105
   | _ => false) && prefixRefuses e
open KatLang.DuplicateNameAdmission KatLang.DuplicateNameAdmission.Witness in
-- The former prefix reached the run with a level that declares a name twice, read or not; the current
-- one refuses each before the run starts.
#guard [unread true true, unread true false, failingRowFirst, hostLevel, shadowedHostLevel, family 0, aliasOwn true,
    openedProvider [decl "D" 1, decl "D" 2], firstRepeated].all fun e =>
  (match (duplicateAdmittingWithAdmittedProgram e probeRun).runState busy with
   | (.ok 42, t) => t.tickCounter == 105
   | _ => false) && prefixRefuses e
open KatLang.HostActivationAdmission in
-- The former prefix started its run on `hostWithActivation`; the current one refuses it.
#guard match (identifiedOnlyWithAdmittedProgram hostWithActivation probeRun).runState busy with
  | (.ok 42, t) => t.tickCounter == 105
  | _ => false

/-! ## Axioms of the pure-run theorems -/

/-- info: 'KatLang.ValidationFrame.runResultWith_split_pure' depends on axioms: [propext, Quot.sound] -/
#guard_msgs (whitespace := lax) in
#print axioms runResultWith_split_pure

/-- info: 'KatLang.ValidationFrame.withAdmittedProgram_runState' depends on axioms: [propext, Quot.sound] -/
#guard_msgs (whitespace := lax) in
#print axioms withAdmittedProgram_runState

/-! ## Recovering the former public admission statements -/

open KatLang.AdmittedSet KatLang.EvaluatorCore KatLang.PublicRunBridge KatLang.HostActivationAdmission
open KatLang.IdentityCoherenceAdmission

-- The former `AdmittedSet.public_split`, for every program, of the public run before the incoming
-- check (owner decision of 2026-12-07, option 2), whose entry is the one before the declaration
-- identity rules (owner decision of 2026-12-07, option D) ...
example (e : Expr) (rootRows : RootRowInputs) (s : EvalState) :
    (identifiedOnlyRunResultM e rootRows).runState s =
      match (identityTrustingValidateExplicitParamOutputInvariantExpr (identified e)).runState s with
      | (.ok _, t) => (rootRun evalUnbounded (identified e) rootRows).runState t
      | (.error err, t) => (.error err, t) := by
  unfold identifiedOnlyRunResultM
  rw [identifiedOnlyWithAdmittedProgram_runState, identityTrustingValidate_runState]
  cases identityTrustingCheckProgramAdmission (identified e) <;> rfl

-- ... and of the current public run for every program that holds no activated host level.
example (e : Expr) (rootRows : RootRowInputs) (s : EvalState) (incoming : e.holdsActivatedHostLevel = false) :
    (runResultM e rootRows).runState s =
      match (validateExplicitParamOutputInvariantExpr (identified e)).runState s with
      | (.ok _, t) => (rootRun evalUnbounded (identified e) rootRows).runState t
      | (.error err, t) => (.error err, t) := by
  rw [public_split_clean e rootRows s incoming, validate_runState]
  cases checkProgramAdmission (identified e) <;> rfl

-- The admission of a received program is the incoming check and the admitted set of its identified tree.
example (e : Expr) : admitReceived e = .ok () ↔ (e.holdsActivatedHostLevel = false ∧ Admitted (identified e)) :=
  admitReceived_ok_iff_admitted e

example (e : Expr) : Frame (validateExplicitParamOutputInvariantExpr e) :=
  ⟨fun s => (validate_frame e s).1, validate_state_independent e, fun s => (validate_frame e s).2⟩

example (a : Algorithm) (name : Ident) : Frame (validateExplicitParamOutputInvariant a name) :=
  ⟨fun s => by rw [validateAlgorithm_runState],
   fun s s' => by rw [validateAlgorithm_runState, validateAlgorithm_runState],
   fun s err he => checkAlgorithmAdmission_range a name err (by rw [validateAlgorithm_runState] at he; exact he)⟩

example (e : Expr) : Passes (validateExplicitParamOutputInvariantExpr e) ↔ Admitted e :=
  ⟨fun h => (validate_ok_iff e EvalState.empty).1 (h _), fun h s => (validate_ok_iff e s).2 h⟩

-- The current admitted set requires clean host tokens, one written declaration for every declaration
-- identity (owner decision of 2026-12-10, option B-2), the absence of every internal pipeline operation,
-- declaration levels that each declare a name once (owner decision of 2026-12-10, option A-1) and the
-- walk.
example (e : Expr) :
    (hostTokenViolation? e = none ∧ declarationViolation? e = none ∧ internalOperationViolation? e = none ∧
      duplicateNameViolation? e = none ∧ AdmittedExpr e [] e.aliasCount) ↔ Admitted e := Iff.rfl

-- The admitted set before the one declaration rule (`FormerDeclarationRules.ViewAdmitted`) required clean
-- host provenance, agreeing alias declaration fields, coherent declaration identities, the absence of
-- every internal pipeline step, a declaration structure that agrees with the declaration identities and
-- declaration levels that each declare a name once.
open KatLang.FormerDeclarationRules in
example (e : Expr) :
    (TypedAdmission.untypedHostProvenanceViolation? e = none ∧ aliasDeclarationFieldViolation? e = none ∧
      declarationIdentityViolation? e = none ∧ internalStepViolation? e = none ∧
      declarationStructureViolation? e = none ∧ duplicateNameViolation? e = none ∧
      AdmittedExpr e [] e.aliasCount) ↔ ViewAdmitted e := by
  unfold ViewAdmitted
  have h := TypedAdmission.untypedHostProvenanceViolation_eq e
  cases h₁ : TypedAdmission.untypedHostProvenanceViolation? e <;>
    cases h₂ : hostProvenanceViolation? e <;> simp_all

private theorem frameOfRange {α : Type} {x : Except Error α} (h : ValidatorRange x) :
    Frame (monadLift x : EvalM α) :=
  ⟨fun s => by rw [lift_runState], fun s s' => by rw [lift_runState, lift_runState],
   fun s err he => h err (by rw [lift_runState] at he; exact he)⟩

example {α : Type} (x : Except Error α) : Frame (monadLift x : EvalM α) ↔ ValidatorRange x :=
  ⟨fun h err he => h.errors EvalState.empty err (by rw [lift_runState]; exact he), frameOfRange⟩

example (x : Except Error PUnit) : Passes (monadLift x : EvalM PUnit) ↔ x = .ok () :=
  ⟨fun h => by have := h EvalState.empty; rw [lift_runState] at this; exact this,
   fun h s => by rw [lift_runState]; exact h⟩

end KatLang.ValidationFrameGuards
