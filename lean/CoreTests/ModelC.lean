import KatLang
import CoreTests.Common

namespace KatLangTests.ModelC
open KatLang

def bad : Expr := .binary .div (.num 1) (.num 0)
def call (parameters : List Ident) (body : List Expr) (arguments : OutputBundle) : Expr :=
  .algorithmExpr (alg [] [] [] [.call (.algorithmExpr (alg parameters [] [] body)) arguments])

#guard (runResult (call ["x"] [.num 7] [bad])).toOption == some (.atom 7)
#guard (runResult (call ["x", "y"] [.param "x"] [.num 3, bad])).toOption == some (.atom 3)
#guard (runResult (call ["x"] [.binary .add (.param "x") (.param "x")] [.num 4])).toOption == some (.atom 8)
#guard match runResult (call ["x"] [.param "x"] [bad, .num 2]) with
  | .error error => innermostIsArityMismatch 1 2 error
  | _ => false
#guard match runResult (call ["x", "x", "y"] [.num 7] [.num 1, .num 2, bad]) with
  | .error error => innermostIsBadArity error
  | _ => false

-- NEED-04 checks each contribution immediately. The owner follow-up (2026-10-07)
-- preserves this ordered failure: satisfiability, rather than Error constructors,
-- is permutation-invariant. Int suffices; no Decimal128 representation is modeled.
def mixedRepeatedConflicts (arguments : OutputBundle) : Expr :=
  .algorithmExpr (algPrivate [] []
    [("A", alg [] [] [] [.num 1]), ("B", alg [] [] [] [.num 1])]
    [.call (.algorithmExpr (alg ["x", "x", "x"] [] [] [.param "x"])) arguments])
#guard match runResult (mixedRepeatedConflicts [.resolve "A", .resolve "B", .num 2]) with
  | .error error => innermostIsTypeMismatch "Repeated bind equality requires the same callable identity" error
  | _ => false
#guard match runResult (mixedRepeatedConflicts [.resolve "A", .num 2, .resolve "B"]) with
  | .error error => innermostIsTypeMismatch "Repeated bind equality cannot mix a callable identity with a value" error
  | _ => false
#guard match runResult (mixedRepeatedConflicts [.num 1, .num 2, .resolve "B"]) with
  | .error error => innermostIsBadArity error
  | _ => false

-- The complete six-permutation table remains unsatisfiable. The guards above
-- independently pin the intentionally different innermost errors: two different
-- callables, a callable beside a value (2 is never compared with A's 1), and two
-- unequal values.
#guard ([[.resolve "A", .resolve "B", .num 2],
         [.resolve "B", .resolve "A", .num 2],
         [.resolve "A", .num 2, .resolve "B"],
         [.resolve "B", .num 2, .resolve "A"],
         [.num 2, .resolve "A", .resolve "B"],
         [.num 2, .resolve "B", .resolve "A"]] : List OutputBundle).all
  (fun arguments => match runResult (mixedRepeatedConflicts arguments) with
    | .error _ => true
    | _ => false)

def collecting (body : List Expr) : Algorithm :=
  algWithParameters [{ name := "xs", kind := .collecting }] [] [] body
def collectingCall (body : List Expr) (arguments : OutputBundle) : Expr :=
  .algorithmExpr (alg [] [] [] [.call (.algorithmExpr (collecting body)) arguments])
#guard (runResult (collectingCall [.num 9] [bad])).toOption == some (.atom 9)
#guard (runResult (collectingCall [.call (.resolve "first") [.param "xs"]] [.num 1, bad])).toOption == some (.atom 1)
#guard match runResult (collectingCall [.param "xs"] [.num 1, bad]) with
  | .error error => innermostIsDivByZero error
  | _ => false
#guard (runResult (.algorithmExpr (alg [] [] [] [.call (.resolve "map") [.listLiteral [], bad]]))).toOption == some (.listValue [])
#guard (runResult (.algorithmExpr (alg [] [] [] [.call (.resolve "filter") [.listLiteral [], bad]]))).toOption == some (.listValue [])
#guard (runResult (.algorithmExpr (alg [] [] [] [.call (.resolve "reduce") [.listLiteral [], bad, .num 4]]))).toOption == some (.atom 4)
#guard (runResult (.algorithmExpr (algPrivate [] [] [("Eight", alg ["x"] [] [] [.num 8])] [.call (.resolve "repeat") [.call (.resolve "Eight") [bad], .num 1]]))).toOption == some (.atom 8)

def sharesAddress : EvalM Bool := do
  let address <- supplyNeed (.num 7) EvalCtx.empty []
  let transported <- supplyNeed (.param "x") { EvalCtx.empty with needEnv := [("x", address)] } []
  let first <- demandNeed transported
  let second <- demandNeed address
  pure (address == transported && first == second && (<- get).needs.size == 1)
#guard (runEvalM sharesAddress).toOption == some true

def stickyFailure : EvalM Bool := do
  let address <- supplyNeed bad EvalCtx.empty []
  let first <- evalAttempt (demandNeed address)
  let second <- evalAttempt (demandNeed address)
  pure (match first, second with | .error .divByZero, .error .divByZero => true | _, _ => false)
#guard (runEvalM stickyFailure).toOption == some true

def cycle : EvalM CountedResult := do
  let address <- allocateNeed (.expression (.param "x") { EvalCtx.empty with needEnv := [("x", 0)] } [])
  demandNeed address
#guard match runEvalM cycle with | .error .demandCycle => true | _ => false

-- These heap checks pin completion and address sharing independently of final values.
def isSuspended (address : Nat) : EvalM Bool := do
  match (<- get).needs[address]? with
  | some { state := .suspended, .. } => pure true
  | _ => pure false

def unusedSupply : EvalM Bool := do
  let address <- supplyNeed bad EvalCtx.empty []
  let result <- evalNeedUserSupply (alg ["x"] [] [] [.num 7]) [address] EvalCtx.empty []
  pure (result == (.atom 7, 1) && (<- isSuspended address))
#guard (runEvalM unusedSupply).toOption == some true

def completionDoesNoFurtherWork : EvalM Bool := do
  let source := Expr.call (.algorithmExpr (alg [] [] [] [.num 7])) []
  let address <- supplyNeed source EvalCtx.empty []
  let first <- demandNeed address
  let afterFirst := (<- get).nextBindingContext
  let second <- demandNeed address
  pure (first == second && afterFirst > 1 && (<- get).nextBindingContext == afterFirst)
#guard (runEvalM completionDoesNoFurtherWork).toOption == some true

def failedCompletionDoesNoFurtherWork : EvalM Bool := do
  let source := Expr.call (.algorithmExpr (alg [] [] [] [bad])) []
  let address <- supplyNeed source EvalCtx.empty []
  let first <- evalAttempt (demandNeed address)
  let afterFirst := (<- get).nextBindingContext
  let second <- evalAttempt (demandNeed address)
  pure ((match first with | .error err => innermostIsDivByZero err | .ok _ => false)
    && reprStr first == reprStr second && afterFirst > 1 && (<- get).nextBindingContext == afterFirst)
#guard (runEvalM failedCompletionDoesNoFurtherWork).toOption == some true

def attemptsShareCompletion : EvalM Bool := do
  let source := Expr.call (.algorithmExpr (alg [] [] [] [.num 1])) []
  let inspected <- supplyNeed source EvalCtx.empty []
  let ignored <- supplyNeed bad EvalCtx.empty []
  let first <- bindNeedPatterns ⟨demandNeed, projectNeedCallable⟩ [.literal (.litInt 0), .bind "x"] [inspected, ignored] true
  let afterFirst := (<- get).nextBindingContext
  let second <- bindNeedPatterns ⟨demandNeed, projectNeedCallable⟩ [.literal (.litInt 1), .bind "x"] [inspected, ignored] true
  pure (first.isNone && second.isSome && (<- get).nextBindingContext == afterFirst && (<- isSuspended ignored))
#guard (runEvalM attemptsShareCompletion).toOption == some true

def sliceTransport : EvalM Bool := do
  let element <- supplyNeed bad EvalCtx.empty []
  let collector <- allocateNeed (.collector [element])
  let ctx := { EvalCtx.empty with needEnv := [("xs", collector)] }
  let passed <- supplyNeed (.param "xs") ctx []
  let opened <- formNeedSupply [.sequenceSpread (.param "xs")] ctx []
  pure (passed == collector && opened == [element] && (<- isSuspended collector) && (<- isSuspended element))
#guard (runEvalM sliceTransport).toOption == some true

def projectionLeavesValueSuspended : EvalM Bool := do
  let address <- supplyNeed (.algorithmExpr (alg ["x"] [] [] [bad])) EvalCtx.empty []
  let identity <- projectNeedCallable address
  pure (identity.isSome && (<- isSuspended address))
#guard (runEvalM projectionLeavesValueSuspended).toOption == some true

def forwardingLeavesSupplySuspended : EvalM Bool := do
  let address <- supplyNeed bad EvalCtx.empty []
  let ctx := { EvalCtx.empty with needEnv := [("x", address)] }
  let supply <- formNeedSupply [.param "x"] ctx []
  let result <- evalNeedUserSupply (alg ["x"] [] [] [.num 7]) supply ctx []
  pure (supply == [address] && result.fst == .atom 7 && (<- isSuspended address))
#guard (runEvalM forwardingLeavesSupplySuspended).toOption == some true

#guard match runResult (call ["x"] [.num 7] [.sequenceSpread (.listLiteral [bad])]) with
  | .error err => innermostIsDivByZero err
  | _ => false

def choose : Algorithm := .conditional none []
  [ { pattern := .sequenceValue [.litBool true, .bind "yes", .bind "no"], body := alg [] [] [] [.param "yes"] }
  , { pattern := .sequenceValue [.litBool false, .bind "yes", .bind "no"], body := alg [] [] [] [.param "no"] }
  , { pattern := .sequenceValue [.bind "condition", .bind "yes", .bind "no"], body := alg [] [] [] [.unary .not (.param "condition")] } ]
def selector (callee : Expr) (arguments : OutputBundle) : Expr :=
  .algorithmExpr (algPrivate [] [] [("Choose", choose)] [.call callee arguments])
#guard ([ [.boolLiteral true, .num 7, bad], [.boolLiteral false, bad, .num 8], [.num 1, bad, bad] ] : List OutputBundle).all
  (fun arguments => reprStr (runResult (selector (.resolve "if") arguments)) ==
    reprStr (runResult (selector (.resolve "Choose") arguments)) ||
    (match runResult (selector (.resolve "if") arguments), runResult (selector (.resolve "Choose") arguments) with
    | .error left, .error right => innermostIsAnyTypeMismatch left && innermostIsAnyTypeMismatch right
    | _, _ => false))

-- Fresh recursive activations allocate fresh supplies; they are never a cyclic address.
def countdown : Algorithm := .conditional none []
  [ { pattern := .litInt 0, body := alg [] [] [] [.num 0] }
  , { pattern := .bind "n", body := alg [] [] [] [.call (.resolve "Down") [.binary .sub (.param "n") (.num 1)]] } ]
#guard (runResult (.algorithmExpr (algPrivate [] [] [("Down", countdown)] [.call (.resolve "Down") [.num 16]]))).toOption == some (.atom 0)

def aliasDoesNotForce : EvalM Bool := do
  let target := alg ["x"] [] [] [bad]
  let alias := Algorithm.alias none [] [] (.resolve "F")
  let root := algPrivate [] [] [("F", target), ("Alias", alias)] []
  let address <- supplyNeed (.resolve "Alias") (EvalCtx.empty.push root) []
  let identity <- projectNeedCallable address
  pure (identity.isSome && (<- isSuspended address) && (<- get).needs.size == 1)
#guard (runEvalM aliasDoesNotForce).toOption == some true

-- Cell completion and property caching are independent heap domains: supplying a cell
-- caches nothing, and completing the cell of the explicit call `Z()` neither completes nor
-- demands the bare cell. That owning zero-supply invocation establishes Z's entry
-- (CACHE-PUB-1), which the later VALUE demand of the bare cell reuses without a second entry.
def propertyCacheIsSeparate : EvalM Bool := do
  let root := algPrivate [] [] [("Z", alg [] [] [] [.num 7])] []
  let ctx := EvalCtx.empty.push root
  let unused <- supplyNeed (.resolve "Z") ctx []
  let emptyBefore := (<- get).zeroArgPropertyCache.isEmpty
  let fresh <- supplyNeed (.call (.resolve "Z") []) ctx []
  let _ <- demandNeed fresh
  let countAfterCall := (<- get).zeroArgPropertyCache.length
  let bareStillSuspended <- isSuspended unused
  let _ <- demandNeed unused
  let count := (<- get).zeroArgPropertyCache.length
  let _ <- demandNeed unused
  pure (emptyBefore && countAfterCall == 1 && bareStillSuspended && count == 1
    && (<- get).zeroArgPropertyCache.length == count)
#guard (runEvalM propertyCacheIsSeparate).toOption == some true

-- Ready data uses the same inspecting binder and never becomes a fake callable.
def readyBindingUsesCanonicalPath : EvalM Bool := do
  let first <- readyNeed (.atom 3, 1)
  let second <- readyNeed (.atom 4, 1)
  let some binding <- bindNeedPatterns ⟨demandNeed, projectNeedCallable⟩ [.bind "x", .bind "xs" true] [first, second] | return false
  let some x := lookupAssoc "x" binding | return false
  let some xs := lookupAssoc "xs" binding | return false
  let collected <- demandNeed xs
  let callable <- projectNeedCallable first
  pure (x == first && callable.isNone && collected == (.listValue [.atom 4], 1))
#guard (runEvalM readyBindingUsesCanonicalPath).toOption == some true

/-! Result-value boundary: algorithm results are calculation values. Inputs may expose
    VALUE and CALLABLE; no result construction exports callable identity, and an
    undersupplied call is an arity failure, never a partially applied callable. -/

def returnF : Algorithm := alg ["f"] [] [] [.param "f"]
def applyF : Algorithm := alg ["f", "x"] [] [] [.call (.param "f") [.param "x"]]
def addXY : Algorithm := alg ["x", "y"] [] [] [.binary .add (.param "x") (.param "y")]
def resultRoot (rows : List Expr) : Expr :=
  .algorithmExpr (algPrivate [] []
    [("Inc", incAlg), ("ReturnF", returnF), ("Apply", applyF), ("Choose", choose), ("Add", addXY)] rows)
def selectorOf (callee : Ident) : Expr :=
  .call (.resolve callee) [.boolLiteral true, .resolve "Inc", .resolve "Inc"]

-- Calls, selections, collections and captures project no callable, and projection forces nothing.
def computedSuppliesHaveNoCallable : EvalM Bool := do
  let root := algPrivate [] [] [("Inc", incAlg), ("ReturnF", returnF), ("Choose", choose)] []
  let ctx := EvalCtx.empty.push root
  let sources : List Expr :=
    [ .call (.resolve "ReturnF") [.resolve "Inc"], selectorOf "if", selectorOf "Choose"
    , .listLiteral [.resolve "Inc"], .index (.listLiteral [.resolve "Inc"]) [.num 0]
    , .capture [.resolve "Inc", .num 1] ]
  let addresses <- sources.mapM (fun source => supplyNeed source ctx [])
  let identities <- addresses.mapM projectNeedCallable
  let suspended <- addresses.allM isSuspended
  let named <- projectNeedCallable (<- supplyNeed (.resolve "Inc") ctx [])
  pure (identities.all Option.isNone && suspended && named.isSome)
#guard (runEvalM computedSuppliesHaveNoCallable).toOption == some true

-- A returned callable parameter is VALUE-demanded: the callable's own zero-supply rejection.
#guard match runResult (resultRoot [.call (.resolve "ReturnF") [.resolve "Inc"]]) with
  | .error error => innermostIsArityMismatch 1 0 error
  | _ => false
-- Applying a call result, or an if/Choose selection, finds no callable on the parameter.
#guard [ .call (.resolve "ReturnF") [.resolve "Inc"], selectorOf "if", selectorOf "Choose" ].all
  (fun argument => match runResult (resultRoot [.call (.resolve "Apply") [argument, .num 3]]) with
    | .error error => innermostIsNotAnAlgorithm "param(f)" error
    | _ => false)
-- Selected results agree between builtin `if` and an ordinary clause family.
#guard match runResult (resultRoot [selectorOf "if"]), runResult (resultRoot [selectorOf "Choose"]) with
  | .error left, .error right => innermostIsArityMismatch 1 0 left && innermostIsArityMismatch 1 0 right
  | _, _ => false
-- An undersupplied call is an arity failure and never becomes callable.
#guard match runResult (resultRoot [.call (.resolve "Add") [.num 10]]) with
  | .error error => innermostIsArityMismatch 2 1 error
  | _ => false
#guard match runResult (resultRoot [.call (.resolve "Apply") [.call (.resolve "Add") [.num 10], .num 3]]) with
  | .error error => innermostIsNotAnAlgorithm "param(f)" error
  | _ => false
-- Higher-order inputs and forwarding are unaffected: the INPUT still supplies its callable.
#guard (runResult (resultRoot [.call (.resolve "Apply") [.resolve "Inc", .num 3]])).toOption == some (.atom 4)

/-! Phase A3 (2026-10-10): the cardinality and payload laws CALL-04, PAT-02 and PAT-03 state since
    the Model-C reconciliation. -/

-- A clause family rejects a count that no clause head accepts as `arityMismatch`, before any
-- clause is tried and before any argument is demanded (NEED-05): neither call divides by zero.
#guard match runResult (selector (.resolve "Choose") [bad, bad]) with
  | .error err => innermostIsArityMismatch 3 2 err
  | _ => false
#guard match runResult (selector (.resolve "Choose") [bad, bad, bad, bad]) with
  | .error err => innermostIsArityMismatch 3 4 err
  | _ => false

-- An accepted count that no clause matches is `noMatchingBranch`, and only what a clause
-- inspects is demanded: the plain binder `y` never demands `bad` (NEED-04).
def literalTail : Algorithm := .conditional none []
  [ { pattern := .sequenceValue [.bind "y", .litInt 0], body := alg [] [] [] [.param "y"] }
  , { pattern := .sequenceValue [.bind "y", .litInt 1], body := alg [] [] [] [.param "y"] } ]
#guard match runResult (.algorithmExpr (algPrivate [] [] [("Q", literalTail)] [.call (.resolve "Q") [bad, .num 2]])) with
  | .error err => innermostIsNoMatchingBranch "Q" err
  | _ => false

-- An algorithm-only slot counts like every other supplied cell in the arity payload:
-- `F(x, y) = x(y)` with `F(Inc)` is `arityMismatch 2 1`, the complete supply (CALL-04;
-- until Model C the value-tier payload `(1, 0)`).
def callXY : Algorithm := alg ["x", "y"] [] [] [.call (.param "x") [.param "y"]]
#guard match runResult (.algorithmExpr (algPrivate [] [] [("F", callXY), ("Inc", incAlg)]
    [.call (.resolve "F") [.resolve "Inc"]])) with
  | .error err => innermostIsArityMismatch 2 1 err
  | _ => false

-- FORMAL-07: direct production channels, successful callable projection and
-- nonempty binding contexts. These inspect cells and contexts, not only values.
def repeatedBindingKeepsTheFirstCallableCell : EvalM Bool := do
  let a := Algorithm.withDeclarationId (some (.shared 701)) (alg [] [] [] [.num 1])
  let ctx := { EvalCtx.empty with callStack := [algPrivate [] [] [("A", a)] []] }
  let first <- supplyNeed (.resolve "A") ctx []
  let second <- supplyNeed (.resolve "A") ctx []
  let bound <- bindNeedPatterns ⟨demandNeed, projectNeedCallable⟩ [.bind "x", .bind "x"] [first, second]
  pure (first != second && bound == some [("x", first)] && (<- projectNeedCallable first).isSome
    && (<- isSuspended first) && (<- isSuspended second))
#guard (runEvalM repeatedBindingKeepsTheFirstCallableCell).toOption == some true

-- A callable beside a value is refused in either order, and the callable's cell is never
-- demanded: the two are not compared, although A computes the same 1.
def callableBesideValueIsRefusedWithoutDemand (callableFirst : Bool) : EvalM Bool := do
  let a := Algorithm.withDeclarationId (some (.shared 704)) (alg [] [] [] [.num 1])
  let ctx := { EvalCtx.empty with callStack := [algPrivate [] [] [("A", a)] []] }
  let data <- readyNeed (.atom 1, 1)
  let callable <- supplyNeed (.resolve "A") ctx []
  let outcome <- evalAttempt (bindNeedPatterns ⟨demandNeed, projectNeedCallable⟩
    [.bind "x", .bind "x"] (if callableFirst then [callable, data] else [data, callable]))
  pure ((match outcome with
      | .error (.typeMismatch "Repeated bind equality cannot mix a callable identity with a value") => true
      | _ => false) && (<- isSuspended callable))
#guard (runEvalM (callableBesideValueIsRefusedWithoutDemand true)).toOption == some true
#guard (runEvalM (callableBesideValueIsRefusedWithoutDemand false)).toOption == some true

def differentCallablePairStopsBeforeTheLaterFailure : EvalM Bool := do
  let a := Algorithm.withDeclarationId (some (.shared 702)) (alg [] [] [] [.num 1])
  let b := Algorithm.withDeclarationId (some (.shared 703)) (alg [] [] [] [.num 1])
  let ctx := { EvalCtx.empty with callStack := [algPrivate [] [] [("A", a), ("B", b)] []] }
  let first <- supplyNeed (.resolve "A") ctx []
  let second <- supplyNeed (.resolve "B") ctx []
  let last <- supplyNeed bad ctx []
  let outcome <- evalAttempt (bindNeedPatterns ⟨demandNeed, projectNeedCallable⟩
    [.bind "x", .bind "x", .bind "x"] [first, second, last])
  pure ((match outcome with
      | .error (.typeMismatch "Repeated bind equality requires the same callable identity") => true
      | _ => false) && (<- isSuspended last))
#guard (runEvalM differentCallablePairStopsBeforeTheLaterFailure).toOption == some true

-- The need-cell tier is the only inherited parameter tier `bindParameters` manages
-- (the algorithm-channel and counted tiers had no production writer and were
-- retired on 2026-10-13): the callee's names are shadowed out of it, names it does
-- not bind stay visible, and every binding opens a fresh binding context.
def needContextShadowsTheInheritedNeedTier : EvalM Bool := do
  let old <- readyNeed (.atom 99, 1)
  let fresh <- readyNeed (.atom 7, 1)
  let ctx := { EvalCtx.empty with needEnv := [("x", old), ("keep", old)] }
  let outer <- needBindingContext ctx [("outer", old)]
  let nested <- needBindingContext outer [("x", fresh)]
  pure (nested.needEnv == [("x", fresh), ("outer", old), ("keep", old)]
    && nested.bindingContext != outer.bindingContext && (<- get).nextBindingContext == 3)
#guard (runEvalM needContextShadowsTheInheritedNeedTier).toOption == some true

def valueFailureDoesNotEraseCallableIdentity : EvalM Bool := do
  let a := Algorithm.withDeclarationId (some (.shared 704)) (alg [] [] [] [bad])
  let ctx := { EvalCtx.empty with callStack := [algPrivate [] [] [("Bad", a)] []] }
  let cell <- supplyNeed (.resolve "Bad") ctx []
  let value <- evalAttempt (demandNeed cell)
  let afterValue := (<- get).nextBindingContext
  let callable <- projectNeedCallable cell
  pure ((match value with | .error _ => true | _ => false) && callable.isSome
    && (<- get).nextBindingContext == afterValue)
#guard (runEvalM valueFailureDoesNotEraseCallableIdentity).toOption == some true

end KatLangTests.ModelC
