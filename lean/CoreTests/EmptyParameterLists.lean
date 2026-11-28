import KatLang
import CoreTests.Common

--------------------------------------------------------------------------------
-- AN EXPLICITLY EMPTY PARAMETER LIST (Q-46, owner decision 2026-11-28)
--------------------------------------------------------------------------------
-- A written parameter list is complete and may be empty: a single `F() = body`
-- declares an ordinary algorithm with zero parameters. The clause head `F()` is the
-- head's own argument list with no item, `.sequenceValue []`, and the model needed no
-- change to read it: `Pattern.plainClauseParameterPatterns?` gives `some []`, so
-- `Algorithm.clauseGroupDefinitionKind` classifies a LONE such clause as ordinary and
-- `Algorithm.elaborateClauseGroup` installs the empty parameter-pattern list.
--
-- The whole same-name group is classified first. Two `F()` clauses are a clause
-- family with match-equivalent heads (`duplicateBranchPattern`), and `F()` beside a
-- clause of another arity violates the family's one input arity
-- (`branchArityMismatch`), so no VALID source family has a clause of top-level arity
-- zero. A host-built zero-arity family keeps its behavior, and `F(())` and `F([])`
-- each keep ONE input pattern.
--
-- CLOSEDNESS has no Lean counterpart. That a written list gains no inferred or lifted
-- parameter (PAR-04) is a decision of the C# front end, made before the tree these
-- guards evaluate exists; Lean's tree is already elaborated, so `F() = body` and a
-- parameterless `F = body` whose names are all defined are the same algorithm here.
-- The front-end side is pinned by `ExplicitEmptyParameterListTests`; the spec cases
-- are those of `conformance/features/explicit-empty-parameter-lists.json`.

namespace KatLangTests.EmptyParameterLists
open KatLang

private def emptyHead : Pattern := .sequenceValue []

private def body (out : List Expr) : Algorithm := alg [] [] [] out

private def clause (pattern : Pattern) (out : List Expr) : CondBranch :=
  { pattern := pattern, body := body out }

private def run (props : List (Prod Ident Algorithm)) (out : List Expr) : Except Error Result :=
  runResult (.algorithmExpr (algPrivate [] [] props out))

private def yields (props : List (Prod Ident Algorithm)) (out : List Expr) (expected : Result) : Bool :=
  match run props out with
  | .ok value => value == expected
  | _ => false

private def fails (props : List (Prod Ident Algorithm)) (out : List Expr) (classify : Error -> Bool) : Bool :=
  match run props out with
  | .error err => classify err
  | _ => false

private def call (name : Ident) (args : List Expr) : Expr := .call (.resolve name) args

private def isDuplicateBranchPattern : Error -> Bool
  | .withContext _ inner => isDuplicateBranchPattern inner
  | .duplicateBranchPattern => true
  | _ => false

-- 1. The empty head is the argument list with NO item ------------------------------

#guard (match Pattern.plainClauseParameterPatterns? emptyHead with
  | some [] => true
  | _ => false)
#guard emptyHead.topLevelArity == 0
#guard (Pattern.plainClauseParamNames? emptyHead) == some []

-- `F(())` and `F([])` are argument lists with ONE item: an empty-sequence pattern and
-- an empty-list pattern, each of which still consumes one argument.
#guard (match Pattern.plainClauseParameterPatterns? (.sequenceValue [.sequenceValue []]) with
  | some [.sequenceValue []] => true
  | _ => false)
#guard (match Pattern.plainClauseParameterPatterns? (.sequenceValue [.listValue []]) with
  | some [.listValue []] => true
  | _ => false)
#guard (Pattern.sequenceValue [.sequenceValue []]).topLevelArity == 1
#guard (Pattern.sequenceValue [.listValue []]).topLevelArity == 1
#guard !emptyHead.isMatchEquivalent (.sequenceValue [.sequenceValue []])
#guard !emptyHead.isMatchEquivalent (.sequenceValue [.listValue []])

-- 2. A LONE empty head is an ordinary algorithm with zero parameters ---------------

#guard (match Algorithm.clauseGroupDefinitionKind [clause emptyHead [.num 1]] with
  | .ordinary [] => true
  | _ => false)

-- BasePrice = 100 / UnitPrice() = BasePrice + 5 / PairPrice = UnitPrice + UnitPrice
private def unitPrice : Algorithm :=
  Algorithm.elaborateClauseGroup [clause emptyHead [.binary .add (.resolve "BasePrice") (.num 5)]]

#guard (Algorithm.params unitPrice).isEmpty
#guard (Algorithm.branches unitPrice).isEmpty
#guard unitPrice.acceptsZeroSuppliedArguments

private def prices : List (Prod Ident Algorithm) :=
  [ ("BasePrice", body [.num 100])
  , ("UnitPrice", unitPrice)
  , ("PairPrice", body [.binary .add (.resolve "UnitPrice") (.resolve "UnitPrice")]) ]

#guard yields prices [.resolve "PairPrice"] (.atom 210)
#guard yields prices [.resolve "UnitPrice", call "UnitPrice" []] (.sequenceValue [.atom 105, .atom 105])

-- READ VERSUS CALL. Next() = tick() / Next, Next, Next(): the two reads observe the
-- same tick (the property value) and the call is a fresh execution.
private def next : Algorithm := Algorithm.elaborateClauseGroup [clause emptyHead [call "tick" []]]

#guard yields [("Next", next)] [.resolve "Next", .resolve "Next", call "Next" []]
  (.sequenceValue [.atom 1, .atom 1, .atom 2])
#guard yields [("Next", next)] [call "Next" [], .resolve "Next", call "Next" [], .resolve "Next"]
  (.sequenceValue [.atom 1, .atom 1, .atom 2, .atom 1])
-- The declaration written without the list observes the same values.
#guard yields [("Next", body [call "tick" []])] [.resolve "Next", .resolve "Next", call "Next" []]
  (.sequenceValue [.atom 1, .atom 1, .atom 2])
-- An argument is the ordinary cardinality rejection, before it is demanded.
#guard fails [("Next", next)] [call "Next" [.binary .div (.num 1) (.num 0)]] (innermostIsArityMismatch 0 1)

-- LEXICAL CAPTURE. Invoice(amount) = { Total() = amount ⏎ Total() } / Invoice(7): `Total`
-- has no parameter of its own and reads `amount` from the enclosing call, so it is a
-- local-only member of `Invoice` (its exposure names the captured parameter).
private def invoice : Algorithm :=
  alg ["amount"] []
    [privateLocalProp "Total" (.localCapturedAncestorParams ["amount"])
      (Algorithm.elaborateClauseGroup [clause emptyHead [.param "amount"]])]
    [call "Total" []]

#guard yields [("Invoice", invoice)] [call "Invoice" [.num 7]] (.atom 7)

-- 3. The whole same-name group is classified ---------------------------------------

-- F() = 1 / F() = 2: a family of two clauses whose heads are match-equivalent.
#guard emptyHead.isMatchEquivalent emptyHead
#guard (match Algorithm.clauseGroupDefinitionKind [clause emptyHead [.num 1], clause emptyHead [.num 2]] with
  | .conditional => true
  | _ => false)

private def twoEmptyHeads : Algorithm :=
  Algorithm.elaborateClauseGroup [clause emptyHead [.num 1], clause emptyHead [.num 2]]

#guard twoEmptyHeads.hasDuplicateBranchPatterns
#guard fails [("F", twoEmptyHeads)] [call "F" []] isDuplicateBranchPattern

-- F() = 0 / F(x) = x, and the reversed order: one family, two top-level arities.
private def emptyThenOne : Algorithm :=
  Algorithm.elaborateClauseGroup [clause emptyHead [.num 0], clause (.bind "x") [.param "x"]]

private def oneThenEmpty : Algorithm :=
  Algorithm.elaborateClauseGroup [clause (.bind "x") [.param "x"], clause emptyHead [.num 0]]

#guard fails [("F", emptyThenOne)] [call "F" [.num 1]] (innermostIsBranchArityMismatch "F" 0 1)
#guard fails [("F", oneThenEmpty)] [call "F" [.num 1]] (innermostIsBranchArityMismatch "F" 1 0)
-- Validation runs before evaluation, so the family is rejected even when nothing calls it.
#guard fails [("F", emptyThenOne)] [.num 1] (innermostIsBranchArityMismatch "F" 0 1)

-- 4. A host-built zero-arity family keeps its behavior ------------------------------

-- A tree no valid source produces: ONE empty-head clause kept as a family. It accepts
-- the empty supply, so both the explicit call and the bare value demand dispatch it.
private def hostFamily : Algorithm := .conditional none [] [clause emptyHead [.num 7]]

#guard hostFamily.acceptsZeroSuppliedArguments
#guard yields [("Fam", hostFamily)] [call "Fam" [], .resolve "Fam"] (.sequenceValue [.atom 7, .atom 7])
#guard fails [("Fam", hostFamily)] [call "Fam" [.num 1]] innermostIsAnyArityMismatch

end KatLangTests.EmptyParameterLists
