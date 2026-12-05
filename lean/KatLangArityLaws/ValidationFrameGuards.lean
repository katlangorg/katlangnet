import KatLangArityLaws.ValidationFrame

open KatLang KatLang.ValidationFrame

/-!
# E-6 Tier 2 guards: the total validation on host-built trees

The host-built fixtures cover each `ValidatorError` constructor. The guards exercise the pure
`checkProgramAdmission`, the `validateExplicitParamOutputInvariantExpr` wrapper from two entry
states, and `runResult` on selected trees. Wrapper guards also check that each state is returned
unchanged. The fixtures draw on `CoreTests/ParentScopeValidation.lean`,
`CoreTests/HostScopeIdentity.lean` and `KatLangArityLaws/CallReferenceGuards.lean`.

The diagnostic-precedence guards check which violation is reported first for competing clause
arities, host tokens and alias declaration conflicts (FWD-03). Literal expectations pin the arity
payload, the host-token messages and the alias declaration message.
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

/-! ## One fixture per `ValidatorError` constructor -/

-- hostMisplaced
def hostOnAlgorithm : Expr := .algorithmExpr ((alg [] [] [] [.num 1]).withDeclarationId (some (.host 0)))
#guard refuses hostOnAlgorithm (.illegalInEval hostIdentityMisplacedMessage)
-- hostIncoherent
def hostReused : Expr := twoOpened (hostAt 0 [pShared]) (hostAt 0)
#guard refuses hostReused (.illegalInEval (hostProvenanceIncoherentMessage 0))
-- aliasDeclaration (FWD-03): one declaration with two written targets in one declaring level
def aliasCopied : Expr :=
  holding [privateProp "F" (alg [] [] [] [num 1]), privateProp "G" (alg [] [] [] [num 2]),
    privateProp "A" (.alias none [] [] (resolve "F") (some (.shared 900))),
    privateProp "B" (.alias none [] [] (resolve "G") (some (.shared 900)))]
#guard refuses aliasCopied (.illegalInEval (aliasDeclarationConflictMessage "F" "G"))
-- illegal: the six fixed messages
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
-- aliasTarget
def numberAlias : Expr := holding [privateProp "Bad" (.alias none [] [] (num 1))]
#guard refuses numberAlias (.illegalInEval (aliasTargetNotStaticPathMessage "(num)"))
-- explicitParams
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

/-! ## The run refuses each fixture with the same innermost error -/

def innermost : Error → Error
  | .withContext _ inner => innermost inner
  | err => err

def runRefuses (e : Expr) (expected : Error) : Bool :=
  match runResult e with
  | .error err => reprStr (innermost err) == reprStr expected
  | .ok _ => false

#guard runRefuses hostOnAlgorithm (.illegalInEval hostIdentityMisplacedMessage)
#guard runRefuses hostReused (.illegalInEval (hostProvenanceIncoherentMessage 0))
#guard runRefuses aliasCopied (.illegalInEval (aliasDeclarationConflictMessage "F" "G"))
#guard runRefuses singletonPattern (.illegalInEval singletonSequencePatternMessage)
#guard runRefuses twoCollectors (.illegalInEval multipleCollectingBindingsPerLevelMessage)
#guard runRefuses repeatedCollector (.illegalInEval repeatedNameIncludesCollectingMessage)
#guard runRefuses nestedMeta (.illegalInEval invalidMetaParameterMessage)
#guard runRefuses aliasLoop (.illegalInEval aliasCycleMessage)
#guard runRefuses numberAlias (.illegalInEval (aliasTargetNotStaticPathMessage "(num)"))
#guard runRefuses noOutput .explicitParamsRequireOutput
#guard runRefuses unevenHeads (.branchArityMismatch "Bad" 1 2)
#guard runRefuses unevenOutputs (.branchOutputArityMismatch "Bad" 1 2)

/-! ## The pure check refuses each fixture with the same error -/

/-- The pure public admission check refuses `e` with exactly `expected`. -/
def checkRefuses (e : Expr) (expected : Error) : Bool :=
  match checkProgramAdmission e with
  | .error err => reprStr err == reprStr expected
  | .ok _ => false

/-- The pure public admission check accepts `e`. -/
def checkAccepts (e : Expr) : Bool :=
  match checkProgramAdmission e with
  | .ok _ => true
  | .error _ => false

#guard checkRefuses hostOnAlgorithm (.illegalInEval hostIdentityMisplacedMessage)
#guard checkRefuses hostReused (.illegalInEval (hostProvenanceIncoherentMessage 0))
#guard checkRefuses aliasCopied (.illegalInEval (aliasDeclarationConflictMessage "F" "G"))
#guard checkRefuses singletonPattern (.illegalInEval singletonSequencePatternMessage)
#guard checkRefuses twoCollectors (.illegalInEval multipleCollectingBindingsPerLevelMessage)
#guard checkRefuses repeatedCollector (.illegalInEval repeatedNameIncludesCollectingMessage)
#guard checkRefuses nestedMeta (.illegalInEval invalidMetaParameterMessage)
#guard checkRefuses aliasLoop (.illegalInEval aliasCycleMessage)
#guard checkRefuses familyDirectCollector (.illegalInEval familyDirectCollectorMessage)
#guard checkRefuses familyLoneCollector (.illegalInEval familyDirectCollectorMessage)
#guard checkRefuses familyTwoNestedCollectors (.illegalInEval multipleCollectingBindingsPerLevelMessage)
#guard checkRefuses familyRepeatedCollector (.illegalInEval repeatedNameIncludesCollectingMessage)
#guard checkRefuses familyTwoDirectCollectors (.illegalInEval multipleCollectingBindingsPerLevelMessage)
#guard checkAccepts familyNestedCollector
#guard checkRefuses numberAlias (.illegalInEval (aliasTargetNotStaticPathMessage "(num)"))
#guard checkRefuses noOutput .explicitParamsRequireOutput
#guard checkRefuses unevenHeads (.branchArityMismatch "Bad" 1 2)
#guard checkRefuses unevenOutputs (.branchOutputArityMismatch "Bad" 1 2)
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
  | .error (.branchArityMismatch "conditional" 1 2) => true
  | _ => false)
#guard refuses competingArities (.branchArityMismatch "conditional" 1 2)
#guard runRefuses competingArities (.branchArityMismatch "conditional" 1 2)

/-- The same family without its third branch: the output mismatch of the second branch is then
    the error. -/
def outputOnlyArities : Expr := .algorithmExpr (.conditional none [] [
  ⟨ .litInt 0, alg [] [] [] [num 1] ⟩,
  ⟨ .litInt 1, alg [] [] [] [num 1, num 2] ⟩])
#guard checkRefuses outputOnlyArities (.branchOutputArityMismatch "conditional" 1 2)
#guard refuses outputOnlyArities (.branchOutputArityMismatch "conditional" 1 2)
#guard runRefuses outputOnlyArities (.branchOutputArityMismatch "conditional" 1 2)

-- Held as the property `F`, the family's diagnostics carry the property's name; the
-- algorithm-level check carries the label it is given.
#guard checkRefuses (holding [privateProp "F" (.conditional none [] [
    ⟨ .litInt 0, alg [] [] [] [num 1] ⟩,
    ⟨ .litInt 1, alg [] [] [] [num 1, num 2] ⟩,
    ⟨ .sequenceValue [.bind "a", .bind "b"], alg [] [] [] [num 3] ⟩])])
  (.branchArityMismatch "F" 1 2)
#guard (match checkAlgorithmAdmission (.conditional none [] [
    ⟨ .litInt 0, alg [] [] [] [num 1] ⟩,
    ⟨ .litInt 1, alg [] [] [] [num 1, num 2] ⟩,
    ⟨ .sequenceValue [.bind "a", .bind "b"], alg [] [] [] [num 3] ⟩]) "G" with
  | .error err => reprStr err == reprStr (Error.branchArityMismatch "G" 1 2)
  | .ok _ => false)

/-- A host token on a property's identity is misplaced, like one on an algorithm. -/
def hostOnProperty : Expr := holding [{ privateProp "P" (alg [] [] [] [num 1]) with identity := some (.host 5) }]
#guard (match checkProgramAdmission hostOnProperty with
  | .error (.illegalInEval "a host scope identity may only mark an ownerless host-built parent scope level") => true
  | _ => false)
#guard refuses hostOnProperty (.illegalInEval hostIdentityMisplacedMessage)
#guard runRefuses hostOnProperty (.illegalInEval hostIdentityMisplacedMessage)

/-- A host level that carries an activation is misplaced. -/
def hostWithActivation : Expr :=
  .algorithmExpr (.mk (some (.mk none [] [] [] [] [] (some 3) (some (.host 4)))) [] [] [] [num 1])
#guard checkRefuses hostWithActivation (.illegalInEval hostIdentityMisplacedMessage)
#guard refuses hostWithActivation (.illegalInEval hostIdentityMisplacedMessage)

/-- One token on two different host levels is incoherent, reported with ITS token. -/
def hostReused17 : Expr := twoOpened (hostAt 17 [pShared]) (hostAt 17)
#guard checkRefuses hostReused17 (.illegalInEval (hostProvenanceIncoherentMessage 17))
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
#guard (match checkProgramAdmission (twoConflicts 17 23) with
  | .error (.illegalInEval "host scope identity 17 marks two different scope levels") => true
  | _ => false)
#guard (match checkProgramAdmission (twoConflicts 23 17) with
  | .error (.illegalInEval "host scope identity 23 marks two different scope levels") => true
  | _ => false)
#guard runRefuses (twoConflicts 23 17) (.illegalInEval (hostProvenanceIncoherentMessage 23))
-- A misplaced token outranks an incoherent one, wherever each occurs.
#guard checkRefuses (.listLiteral [hostReused17, hostOnAlgorithm]) (.illegalInEval hostIdentityMisplacedMessage)
#guard checkRefuses (.listLiteral [hostOnAlgorithm, hostReused17]) (.illegalInEval hostIdentityMisplacedMessage)
-- The host check runs before the walk: an incoherent token outranks an earlier walk violation.
#guard checkRefuses (.listLiteral [noOutput, hostReused17]) (.illegalInEval (hostProvenanceIncoherentMessage 17))
#guard refuses (.listLiteral [noOutput, hostReused17]) (.illegalInEval (hostProvenanceIncoherentMessage 17))

/-- Two copies of one host level whose property carries no shared identity. The raw tree is
    coherent. The public run checks the IDENTIFIED tree, where identification gives the two
    copies' properties different identities, so the token becomes incoherent. -/
def anonymousCopies : Expr :=
  let p := privateProp "P" (alg [] [] [] [num 1])
  twoOpened (hostAt 17 [p]) (hostAt 17 [p])
#guard checkAccepts anonymousCopies
#guard checkRefuses ((identifyPropertyExpr anonymousCopies).run' 0) (.illegalInEval (hostProvenanceIncoherentMessage 17))
#guard runRefuses anonymousCopies (.illegalInEval (hostProvenanceIncoherentMessage 17))

/-! ## The alias declaration rule (FWD-03) -/

-- The message names both targets and tells the host author the correction.
#guard aliasDeclarationConflictMessage "R.m" "C" ==
  "callable aliases with targets R.m and C share one declaration identity in one declaring scope; " ++
    "give the changed copy a fresh declaration identity (construct a new alias instead of copying one and changing its target)"
-- A host-token violation outranks an alias declaration conflict, in either order.
#guard checkRefuses (.listLiteral [aliasCopied, hostReused17]) (.illegalInEval (hostProvenanceIncoherentMessage 17))
#guard checkRefuses (.listLiteral [aliasCopied, hostOnAlgorithm]) (.illegalInEval hostIdentityMisplacedMessage)
-- An alias declaration conflict outranks every walk violation, even an earlier one.
#guard checkRefuses (.listLiteral [noOutput, aliasCopied]) (.illegalInEval (aliasDeclarationConflictMessage "F" "G"))
#guard refuses (.listLiteral [aliasLoop, aliasCopied]) (.illegalInEval (aliasDeclarationConflictMessage "F" "G"))
#guard runRefuses (.listLiteral [numberAlias, aliasCopied]) (.illegalInEval (aliasDeclarationConflictMessage "F" "G"))

/-- `aliasCopied` with the targets `first` and `second`. -/
def aliasCopiedTo (first second : Ident) : Expr :=
  holding [privateProp "A" (.alias none [] [] (resolve first) (some (.shared 900))),
    privateProp "B" (.alias none [] [] (resolve second) (some (.shared 900)))]
-- The first conflicting occurrence in traversal order is reported, with the first target recorded
-- for the declaration and the first one that disagrees with it.
#guard checkRefuses (.listLiteral [aliasCopiedTo "F" "G", aliasCopiedTo "H" "K"])
  (.illegalInEval (aliasDeclarationConflictMessage "F" "G"))
#guard checkRefuses (.listLiteral [aliasCopiedTo "H" "K", aliasCopiedTo "F" "G"])
  (.illegalInEval (aliasDeclarationConflictMessage "H" "K"))
#guard checkRefuses (holding [privateProp "A" (.alias none [] [] (resolve "F") (some (.shared 900))),
    privateProp "B" (.alias none [] [] (resolve "F") (some (.shared 900))),
    privateProp "C" (.alias none [] [] (resolve "G") (some (.shared 900))),
    privateProp "D" (.alias none [] [] (resolve "H") (some (.shared 900)))])
  (.illegalInEval (aliasDeclarationConflictMessage "F" "G"))
-- One target per declaration in each level: two levels with one declaration and different targets,
-- one target repeated in one level, and two declarations with one spelling are admitted.
#guard checkAccepts (.listLiteral [aliasCopiedTo "F" "F", holding [privateProp "F" (alg [] [] [] [num 1]),
  privateProp "A" (.alias none [] [] (resolve "F") (some (.shared 900)))]])
#guard checkAccepts (holding [privateProp "F" (alg [] [] [] [num 1]), privateProp "G" (alg [] [] [] [num 2]),
  privateProp "A" (.alias none [] [] (resolve "F") (some (.shared 900))),
  privateProp "L" (alg [] [] [privateProp "A" (.alias none [] [] (resolve "G") (some (.shared 900)))] [resolve "A"])])
#guard checkAccepts (holding [privateProp "F" (alg [] [] [] [num 1]), privateProp "G" (alg [] [] [] [num 2]),
  privateProp "A" (.alias none [] [] (resolve "F") (some (.shared 901))),
  privateProp "B" (.alias none [] [] (resolve "G") (some (.shared 902)))])

end KatLang.ValidationFrameGuards
