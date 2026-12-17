import KatLang
import CoreTests.Common

namespace KatLangTests
open KatLang (alg algWithParameters algWithParameterPatterns algPrivate privateProp publicProp privateLocalProp publicLocalProp runFlat runResult Algorithm Error Result PropExposure EvalOutcome)

--------------------------------------------------------------------------------
-- missingOutput semantics tests
--------------------------------------------------------------------------------

def noOutputBraceAlg : Algorithm :=
  algPrivate [] [] [("X", alg [] [] [] [.num 1])] []

def missingOutputRootOnlyDefinitions : Algorithm :=
  algPrivate [] [] [("A", noOutputBraceAlg)] []

def missingOutputRootOnlyDefinitionsFails : Bool :=
  match runResult (.algorithmExpr missingOutputRootOnlyDefinitions) with
  | EvalOutcome.error err => innermostIsMissingOutput err
  | _ => false

#guard missingOutputRootOnlyDefinitionsFails

def missingOutputRootWithTrailingOutput : Bool :=
  match runFlat (.algorithmExpr (algPrivate [] [] [("T", alg [] [] [] [.num 4])] [
    .resolve "T"
  ])) with
  | EvalOutcome.ok [4] => true
  | _ => false

#guard missingOutputRootWithTrailingOutput

def missingOutputRootWithExplicitEmptyOutput : Bool :=
  match runResult (.algorithmExpr (algPrivate [] [] [("T", alg [] [] [] [.num 4])] [
    .emptySequence
  ])) with
  | EvalOutcome.ok (.sequenceValue []) => true
  | _ => false

#guard missingOutputRootWithExplicitEmptyOutput

def missingOutputRootValueDoesNotEqualEmpty : Bool :=
  match runResult (.algorithmExpr (algPrivate [] [] [("T", alg [] [] [] [.num 4])] [
    .compare .eq (.resolve "T") .emptySequence
  ])) with
  | EvalOutcome.ok (.bool false) => true
  | _ => false

#guard missingOutputRootValueDoesNotEqualEmpty

def missingOutputMultipleDefinitionsRoot : Bool :=
  match runResult (.algorithmExpr (algPrivate [] [] [
    ("Price", alg [] [] [] [.num 10]),
    ("Tax", alg [] [] [] [.num 2]),
    ("Total", alg [] [] [] [.binary .add (.resolve "Price") (.resolve "Tax")])
  ] [])) with
  | EvalOutcome.error err => innermostIsMissingOutput err
  | _ => false

#guard missingOutputMultipleDefinitionsRoot

def missingOutputMultipleDefinitionsWithOutput : Bool :=
  match runFlat (.algorithmExpr (algPrivate [] [] [
    ("Price", alg [] [] [] [.num 10]),
    ("Tax", alg [] [] [] [.num 2]),
    ("Total", alg [] [] [] [.binary .add (.resolve "Price") (.resolve "Tax")])
  ] [
    .resolve "Total"
  ])) with
  | EvalOutcome.ok [12] => true
  | _ => false

#guard missingOutputMultipleDefinitionsWithOutput

def missingOutputValid2Root : Algorithm :=
  algPrivate [] [] [("A", noOutputBraceAlg)] [
    .dotCall (.resolve "A") "X" none
  ]

def missingOutputValid2 : Bool :=
  match runFlat (.algorithmExpr missingOutputValid2Root) with
  | EvalOutcome.ok [1] => true
  | _ => false

#guard missingOutputValid2

def applyMissingOutputAlg : Algorithm :=
  alg ["f"] [] [] [
    .call (.param "f") [.num 4]
  ]

def incMissingOutputAlg : Algorithm :=
  alg ["x"] [] [] [
    .binary .add (.param "x") (.num 1)
  ]

def missingOutputValid3Root : Algorithm :=
  algPrivate [] [] [("Apply", applyMissingOutputAlg), ("Inc", incMissingOutputAlg)] [
    .call (.resolve "Apply") [.resolve "Inc"]
  ]

def missingOutputValid3 : Bool :=
  match runFlat (.algorithmExpr missingOutputValid3Root) with
  | EvalOutcome.ok [5] => true
  | _ => false

#guard missingOutputValid3

def holderMissingOutputAlg : Algorithm :=
  algPrivate [] [] [("F", noOutputBraceAlg)] [.num 0]

def missingOutputValid4Root : Algorithm :=
  algPrivate [] [] [("Holder", holderMissingOutputAlg)] [.resolve "Holder"]

def missingOutputValid4 : Bool :=
  match runFlat (.algorithmExpr missingOutputValid4Root) with
  | EvalOutcome.ok [0] => true
  | _ => false

#guard missingOutputValid4

def missingOutputError5Root : Algorithm :=
  algPrivate [] [] [("A", noOutputBraceAlg)] [.resolve "A"]

def missingOutputError5 : Bool :=
  match runResult (.algorithmExpr missingOutputError5Root) with
  | EvalOutcome.error err =>
      hasContext "while evaluating property A" err
      && innermostIsMissingOutput err
  | _ => false

#guard missingOutputError5

def missingOutputError6Root : Algorithm :=
  algPrivate [] [] [("A", noOutputBraceAlg)] [
    .call (.resolve "A") []
  ]

def missingOutputError6 : Bool :=
  match runResult (.algorithmExpr missingOutputError6Root) with
  | EvalOutcome.error err =>
      hasContext "while evaluating call to A" err
      && innermostIsMissingOutput err
  | _ => false

#guard missingOutputError6

def missingOutputError6bRoot : Algorithm :=
  algPrivate [] [] [("A", noOutputBraceAlg)] [
    .call (.resolve "A") [.num 6]
  ]

def missingOutputError6b : Bool :=
  match runResult (.algorithmExpr missingOutputError6bRoot) with
  | EvalOutcome.error err =>
      hasContext "while evaluating call to A" err
      && innermostIsArityMismatch 0 1 err
  | _ => false

#guard missingOutputError6b

def missingOutputError7Root : Algorithm :=
  algPrivate [] [] [("A", noOutputBraceAlg)] [
    .binary .add (.resolve "A") (.num 1)
  ]

def missingOutputError7 : Bool :=
  match runResult (.algorithmExpr missingOutputError7Root) with
  | EvalOutcome.error err =>
      hasContext "while evaluating property A" err
      && innermostIsMissingOutput err
  | _ => false

#guard missingOutputError7

def missingOutputError8Root : Algorithm :=
  algPrivate [] [] [("A", noOutputBraceAlg)] [
    .unary .minus (.resolve "A")
  ]

def missingOutputError8 : Bool :=
  match runResult (.algorithmExpr missingOutputError8Root) with
  | EvalOutcome.error err =>
      hasContext "while evaluating property A" err
      && innermostIsMissingOutput err
  | _ => false

#guard missingOutputError8

/-! Nested missing output is not the read property's (2026-11-08). `H2 = {} + 1` HAS an output;
its missing output is the `{}` operand's, `nested` once the operator consumes it (Q-36), so the
read of `H2` attaches no `while evaluating property H2` frame (`withMissingOutputCtx` frames only
`.missingOutput .own`). The own guards above (`missingOutputError5/7/8`) keep their frame, and a
named operand that has no output keeps ITS own frame through the consuming read (`G`). C#:
`NestedMissingOutputBlameTests`. -/

private def innermostIsNestedMissingOutput : Error -> Bool
  | .withContext _ inner => innermostIsNestedMissingOutput inner
  | .missingOutput .nested => true
  | _ => false

def nestedMissingOutputRoot : Algorithm :=
  algPrivate [] [] [
    ("H2", alg [] [] [] [.binary .add (.algorithmExpr (alg [] [] [] [])) (.num 1)])
  ] [.resolve "H2"]

def nestedMissingOutputIsNotThePropertys : Bool :=
  match runResult (.algorithmExpr nestedMissingOutputRoot) with
  | EvalOutcome.error err =>
      innermostIsNestedMissingOutput err
      && !hasContext "while evaluating property H2" err
  | _ => false

#guard nestedMissingOutputIsNotThePropertys

def namedOperandMissingOutputRoot : Algorithm :=
  algPrivate [] [] [
    ("G", noOutputBraceAlg),
    ("H2", alg [] [] [] [.binary .add (.resolve "G") (.num 1)])
  ] [.resolve "H2"]

def namedOperandMissingOutputKeepsItsOwnFrame : Bool :=
  match runResult (.algorithmExpr namedOperandMissingOutputRoot) with
  | EvalOutcome.error err =>
      hasContext "while evaluating property G" err
      && !hasContext "while evaluating property H2" err
      && innermostIsMissingOutput err
  | _ => false

#guard namedOperandMissingOutputKeepsItsOwnFrame

def missingOutputError9Root : Algorithm :=
  algPrivate [] [] [
    ("A", noOutputBraceAlg),
    ("B", alg [] [] [] [.resolve "A"])
  ] [
    .resolve "B"
  ]

def missingOutputError9 : Bool :=
  match runResult (.algorithmExpr missingOutputError9Root) with
  | EvalOutcome.error err => innermostIsMissingOutput err
  | _ => false

#guard missingOutputError9

def useMissingOutputAlg : Algorithm :=
  alg ["f"] [] [] [.num 0]

def missingOutputValid10Root : Algorithm :=
  algPrivate [] [] [("A", noOutputBraceAlg), ("Use", useMissingOutputAlg)] [
    .call (.resolve "Use") [.resolve "A"]
  ]

def missingOutputValid10 : Bool :=
  match runFlat (.algorithmExpr missingOutputValid10Root) with
  | EvalOutcome.ok [0] => true
  | _ => false

#guard missingOutputValid10

--------------------------------------------------------------------------------
-- empty sequence value () tests
--------------------------------------------------------------------------------

def explicitEmptyExpr : KatLang.Expr := .emptySequence

def explicitEmptyOutputBody : KatLang.Expr :=
  .algorithmExpr (alg [] [] [] [explicitEmptyExpr])

def missingOutputBodyExpr : KatLang.Expr :=
  .algorithmExpr (alg [] [] [] [])

def explicitEmptyIsEvenAlg : Algorithm :=
  alg ["x"] [] [] [
    .compare .eq (.binary .mod (.param "x") (.num 2)) (.num 0)
  ]

def explicitEmptyNoOutputContainer : Algorithm :=
  algPrivate [] [] [("Prop", alg [] [] [] [.num 7])] []

def explicitEmptyProducesZeroValues : Bool :=
  match runCountedProgram explicitEmptyExpr, runFlat explicitEmptyExpr with
  | EvalOutcome.ok (.sequenceValue [], 0), EvalOutcome.ok [] => true
  | _, _ => false

#guard explicitEmptyProducesZeroValues

def explicitEmptyCountsAsZero : Bool :=
  match runFlat (.algorithmExpr (algPrivate [] [] [("A", alg [] [] [] [explicitEmptyExpr])] [
    .dotCall explicitEmptyExpr "count" none,
    .call (.resolve "count") [explicitEmptyExpr],
    .dotCall explicitEmptyOutputBody "count" none,
    .dotCall (.algorithmExpr (alg [] [] [] [explicitEmptyExpr])) "count" none,
    .dotCall (.resolve "A") "count" none
  ])) with
  | EvalOutcome.ok [0, 0, 0, 0, 0] => true
  | _ => false

#guard explicitEmptyCountsAsZero

def explicitEmptyEquality : Bool :=
  match runResult (.algorithmExpr (alg [] [] [] [
    .compare .eq explicitEmptyExpr explicitEmptyExpr,
    .compare .ne explicitEmptyExpr explicitEmptyExpr,
    .compare .eq explicitEmptyExpr explicitEmptyOutputBody,
    .compare .eq explicitEmptyOutputBody explicitEmptyExpr,
    -- Collection builtins materialize exact lists, so an all-rejected filter
    -- and an all-skipped skip yield `[]`, which is NOT the empty sequence `()`.
    .compare .eq
      (.call (.resolve "filter") [
        .capture [.num 1, .num 3, .num 5],
        .algorithmExpr explicitEmptyIsEvenAlg
      ])
      explicitEmptyExpr,
    .compare .eq
      explicitEmptyExpr
      (.call (.resolve "filter") [
        .capture [.num 1, .num 3, .num 5],
        .algorithmExpr explicitEmptyIsEvenAlg
      ]),
    .compare .eq
      (.dotCall (.num 0) "skip" (some [.num 1]))
      explicitEmptyExpr
  ])) with
  | EvalOutcome.ok (.sequenceValue [.bool true, .bool false, .bool true, .bool true,
      .bool false, .bool false, .bool false]) => true
  | _ => false

#guard explicitEmptyEquality

-- `(1*, (), 2*)`: a written `()` between spreads is one visible item, and the group is one value.
def writtenEmptyBetweenSpreadsStaysOneItem : Bool :=
  match runCountedProgram (.capture [sequenceSpread (.num 1), explicitEmptyExpr, sequenceSpread (.num 2)]) with
  | EvalOutcome.ok (.sequenceValue [.atom 1, .sequenceValue [], .atom 2], 1) => true
  | _ => false

#guard writtenEmptyBetweenSpreadsStaysOneItem

-- `(1*, ()*, 2*)`: the explicit spread of `()` supplies no item.
def spreadEmptyBetweenSpreadsContributesNoItems : Bool :=
  match runCountedProgram
      (.capture [sequenceSpread (.num 1), sequenceSpread explicitEmptyExpr, sequenceSpread (.num 2)]) with
  | EvalOutcome.ok (.sequenceValue [.atom 1, .atom 2], 1) => true
  | _ => false

#guard spreadEmptyBetweenSpreadsContributesNoItems

-- `()*` spreads the empty sequence value, contributing zero items.
def spreadOfEmptyContributesNoItems : Bool :=
  match runCountedProgram (sequenceSpread explicitEmptyExpr) with
  | EvalOutcome.ok (.sequenceValue [], 0) => true
  | _ => false

#guard spreadOfEmptyContributesNoItems

-- A written sequence value with a spread beside a sibling slot splices the
-- spread items: source `A = 1, 2` then `(A*, 99)` is `(1, 2, 99)`, never the
-- grouped `((1, 2), 99)`. This pins `evalAlgOutputCore` as the value
-- projection of `evalAlgOutputCountedCore` (July 2026 fix): the plain and
-- counted evaluators must agree on value-position block output.
def valuePositionSpreadWithSiblingSplices : Bool :=
  match runResult (.algorithmExpr (algPrivate [] [] [("A", alg [] [] [] [.num 1, .num 2])] [
    .capture [sequenceSpread (.resolve "A"), .num 99]
  ])) with
  | EvalOutcome.ok (.sequenceValue [.atom 1, .atom 2, .atom 99]) => true
  | _ => false

#guard valuePositionSpreadWithSiblingSplices

-- The same splicing holds for the root program output observed through the
-- plain `runResult` path: `A*, 99` is three root slots `1, 2, 99`.
def rootSpreadWithSiblingSplices : Bool :=
  match runResult (.algorithmExpr (algPrivate [] [] [("A", alg [] [] [] [.num 1, .num 2])] [
    sequenceSpread (.resolve "A"), .num 99
  ])) with
  | EvalOutcome.ok (.sequenceValue [.atom 1, .atom 2, .atom 99]) => true
  | _ => false

#guard rootSpreadWithSiblingSplices

-- Splicing spreads never erases a written non-spread `()` slot between them:
-- `(1*, (), 2*)` keeps the empty sequence value as a visible item.
def spreadSiblingsKeepWrittenEmptySlot : Bool :=
  match runResult (.algorithmExpr (alg [] [] [] [
    .capture [sequenceSpread (.num 1), explicitEmptyExpr, sequenceSpread (.num 2)]
  ])) with
  | EvalOutcome.ok (.sequenceValue [.atom 1, .sequenceValue [], .atom 2]) => true
  | _ => false

#guard spreadSiblingsKeepWrittenEmptySlot

-- Structural equality observes the spliced value through the plain
-- (non-counted) evaluation path used for binary operands.
def spreadSeqLiteralEqualsFlatLiteral : Bool :=
  match runResult (.algorithmExpr (algPrivate [] [] [("P", alg [] [] [] [.num 1, .num 2])] [
    .compare .eq (.capture [sequenceSpread (.resolve "P"), .num 99])
      (.capture [.num 1, .num 2, .num 99])
  ])) with
  | EvalOutcome.ok (.bool true) => true
  | _ => false

#guard spreadSeqLiteralEqualsFlatLiteral

-- Spreading a DIRECT written block whose output is missing reports the
-- spread-specific error, exactly like the generic operand arm (T4-2, Aug
-- 2026): `{X = 1}*` is `spreadMissingOutput`, never raw `missingOutput`,
-- and the rule holds at every spread position — root row, list element,
-- and call-argument slot. C#: `EvalSequenceSpreadOperandItems` Block arm.
def directBlockSpreadMissingOutput : Bool :=
  match runResult (.algorithmExpr (alg [] [] [] [sequenceSpread (.algorithmExpr noOutputBraceAlg)])) with
  | EvalOutcome.error err => innermostIsSpreadMissingOutput err
  | _ => false

#guard directBlockSpreadMissingOutput

def directBlockSpreadInListMissingOutput : Bool :=
  match runResult (.algorithmExpr (alg [] [] [] [.listLiteral [sequenceSpread (.algorithmExpr noOutputBraceAlg)]])) with
  | EvalOutcome.error err => innermostIsSpreadMissingOutput err
  | _ => false

#guard directBlockSpreadInListMissingOutput

def directBlockSpreadCallArgMissingOutput : Bool :=
  match runResult (.algorithmExpr (algPrivate [] [] [("F", alg ["a"] [] [] [.param "a"])] [
    .call (.resolve "F") [sequenceSpread (.algorithmExpr noOutputBraceAlg)]
  ])) with
  | EvalOutcome.error err => innermostIsSpreadMissingOutput err
  | _ => false

#guard directBlockSpreadCallArgMissingOutput

-- Control: the resolved-name operand keeps its established behavior —
-- `Bad = {X = 1}` then `Bad*` reports the same spread-specific error, so
-- the direct-block and resolved spellings agree.
def resolvedSpreadMissingOutput : Bool :=
  match runResult (.algorithmExpr (algPrivate [] [] [("Bad", noOutputBraceAlg)] [
    sequenceSpread (.resolve "Bad")
  ])) with
  | EvalOutcome.error err => innermostIsSpreadMissingOutput err
  | _ => false

#guard resolvedSpreadMissingOutput

-- Control: only the missing-output failure is translated — any other
-- error from a direct block spread operand propagates unchanged.
def directBlockSpreadOtherErrorPropagates : Bool :=
  match runResult (.algorithmExpr (alg [] [] [] [
    sequenceSpread (.algorithmExpr (alg [] [] [] [.resolve "nope"]))
  ])) with
  | EvalOutcome.error err => innermostIsUnknownName "nope" err && !innermostIsSpreadMissingOutput err
  | _ => false

#guard directBlockSpreadOtherErrorPropagates

-- A written group keeps every `()` item: only an explicit spread opens an item, and `()*` opens the empty
-- sequence into no items. The C# twins are `EmptySequenceItemTests`.

-- `((), 1)` has two items, and its first item is `()`.
def writtenParenthesesKeepEmptyItemVisible : Bool :=
  match runResult (.capture [.emptySequence, .num 1]) with
  | EvalOutcome.ok (.sequenceValue [.sequenceValue [], .atom 1]) => true
  | _ => false

#guard writtenParenthesesKeepEmptyItemVisible

def writtenParenthesesKeepEveryEmptyItem : Bool :=
  evaluatesToResult (.call (.resolve "count") [.capture [.emptySequence, .num 1]]) (.atom 2) &&
  evaluatesToResult (.index (.capture [.emptySequence, .num 1]) [.num 0]) (.sequenceValue []) &&
  evaluatesToResult (.capture [.emptySequence, .emptySequence])
    (.sequenceValue [.sequenceValue [], .sequenceValue []]) &&
  evaluatesToResult (.capture [.capture [.num 1, .num 2], .emptySequence])
    (.sequenceValue [.sequenceValue [.atom 1, .atom 2], .sequenceValue []])

#guard writtenParenthesesKeepEveryEmptyItem

-- `(()*, 1)` is `1`: the spread of `()` supplies no item, and one item is that item.
-- `([()]*, 1)` is `((), 1)`: the list holds the item `()`, which the spread supplies whole.
def onlySpreadOfEmptyRemovesTheItem : Bool :=
  evaluatesToResult (.capture [.sequenceSpread .emptySequence, .num 1]) (.atom 1) &&
  evaluatesToResult (.capture [.sequenceSpread (.listLiteral [.emptySequence]), .num 1])
    (.sequenceValue [.sequenceValue [], .atom 1])

#guard onlySpreadOfEmptyRemovesTheItem

-- A grouped argument is ONE fixed-arity argument of a builtin: `take((1, 2, 5))` misses `count`.
def groupedBuiltinArgumentIsOneArgument : Bool :=
  (match runResult (.call (.resolve "take") [.capture [.num 1, .num 2, .num 5]]) with
    | EvalOutcome.error err => innermostIsArityMismatch 2 1 err
    | _ => false) &&
  evaluatesToResult (.call (.resolve "take") [.capture [.num 1, .num 2, .num 5], .num 2])
    (.listValue [.atom 1, .atom 2]) &&
  evaluatesToResult (.call (.resolve "sum") [.capture [.num 1, .num 2]]) (.atom 3)

#guard groupedBuiltinArgumentIsOneArgument

-- The parser builds `.emptySequence` for `()`, `(())` and `((()))`. A capture of that one value, which only a
-- host writes, has the same value: ordinary capture keeps one item as itself.
def emptyVsNestedEmptyEquality : Bool :=
  match runResult (.algorithmExpr (alg [] [] [] [
    .compare .eq .emptySequence .emptySequence,
    .compare .eq .emptySequence (.capture [.emptySequence]),
    .compare .ne .emptySequence (.capture [.emptySequence])
  ])) with
  | EvalOutcome.ok (.sequenceValue [.bool true, .bool true, .bool false]) => true
  | _ => false

#guard emptyVsNestedEmptyEquality

-- The empty sequence value has zero items; a capture of it does too.
def emptyAndNestedEmptyCount : Bool :=
  match runFlat (.algorithmExpr (alg [] [] [] [
    .call (.resolve "count") [.emptySequence],
    .call (.resolve "count") [.capture [.emptySequence]]
  ])) with
  | EvalOutcome.ok [0, 0] => true
  | _ => false

#guard emptyAndNestedEmptyCount

-- A capture of `()`, and a capture of that capture, is the canonical empty sequence value.
def nestedEmptyStructureCanonicalizes : Bool :=
  evaluatesToResult (.capture [.emptySequence]) (.sequenceValue []) &&
  evaluatesToResult (.capture [.capture [.emptySequence]]) (.sequenceValue [])

#guard nestedEmptyStructureCanonicalizes

-- `empty` is no longer reserved: it is an ordinary identifier that can be defined.
def emptyIsOrdinaryIdentifier : Bool :=
  match runFlat (.algorithmExpr (algPrivate [] [] [("empty", alg [] [] [] [.num 123])] [
    .resolve "empty"
  ])) with
  | EvalOutcome.ok [123] => true
  | _ => false

#guard emptyIsOrdinaryIdentifier

-- A block or root whose one output row is `()`, captured or not, is the empty sequence value.
def blockOutputOfOneEmptyRowIsEmpty : Bool :=
  evaluatesToResult .emptySequence (.sequenceValue []) &&
  evaluatesToResult (.algorithmExpr (alg [] [] [] [.emptySequence])) (.sequenceValue []) &&
  evaluatesToResult (.algorithmExpr (alg [] [] [] [.capture [.emptySequence]])) (.sequenceValue [])

#guard blockOutputOfOneEmptyRowIsEmpty

-- Mixed output: a normal non-spread `()` output is a VISIBLE slot, not dropped, so it sits
-- beside other outputs. (Only an explicit spread `()*` contributes zero items.) These would
-- fail if evalAlgOutputCore dropped count-0 non-spread slots.
def mixedOutputKeepsLeadingEmptySlot : Bool :=
  match runResult (.algorithmExpr (alg [] [] [] [.emptySequence, .num 1])) with
  | EvalOutcome.ok (.sequenceValue [.sequenceValue [], .atom 1]) => true
  | _ => false

#guard mixedOutputKeepsLeadingEmptySlot

def mixedOutputKeepsMiddleEmptySlot : Bool :=
  match runResult (.algorithmExpr (alg [] [] [] [.num 1, .emptySequence, .num 2])) with
  | EvalOutcome.ok (.sequenceValue [.atom 1, .sequenceValue [], .atom 2]) => true
  | _ => false

#guard mixedOutputKeepsMiddleEmptySlot

-- An explicit spread of `()` still contributes zero items, so it does NOT add a slot:
-- `(()*, 1)` is just `1`.
def mixedOutputSpreadOfEmptyContributesNoSlot : Bool :=
  match runResult (.algorithmExpr (alg [] [] [] [sequenceSpread .emptySequence, .num 1])) with
  | EvalOutcome.ok (.atom 1) => true
  | _ => false

#guard mixedOutputSpreadOfEmptyContributesNoSlot

-- A capture of `()` is not a one-item collection holding `()`: collection builtins
-- see it as the empty collection.
def collectionBuiltinAlwaysTrue : KatLang.Expr := .algorithmExpr (alg ["x"] [] [] [.boolLiteral true])

def filterNestedEmptyInputCanonicalizesToEmptyCollection : Bool :=
  match runResult (.call (.resolve "filter") [.capture [.emptySequence], collectionBuiltinAlwaysTrue]) with
  | EvalOutcome.ok (.listValue []) => true
  | _ => false

#guard filterNestedEmptyInputCanonicalizesToEmptyCollection

def countFilterNestedEmptyInputCanonicalizesToZero : Bool :=
  match runResult (.call (.resolve "count") [
        .call (.resolve "filter") [.capture [.emptySequence], collectionBuiltinAlwaysTrue]
      ]) with
  | EvalOutcome.ok (.atom 0) => true
  | _ => false

#guard countFilterNestedEmptyInputCanonicalizesToZero

def takeNestedEmptyInputCanonicalizesToEmptyCollection : Bool :=
  match runResult (.call (.resolve "take") [.capture [.emptySequence], .num 1]) with
  | EvalOutcome.ok (.listValue []) => true
  | _ => false

#guard takeNestedEmptyInputCanonicalizesToEmptyCollection

def skipNestedEmptyInputCanonicalizesToEmptyCollection : Bool :=
  match runResult (.call (.resolve "skip") [.capture [.emptySequence], .num 0]) with
  | EvalOutcome.ok (.listValue []) => true
  | _ => false

#guard skipNestedEmptyInputCanonicalizesToEmptyCollection

def distinctNestedEmptyInputCanonicalizesToEmptyCollection : Bool :=
  match runResult (.call (.resolve "distinct") [.capture [.emptySequence]]) with
  | EvalOutcome.ok (.listValue []) => true
  | _ => false

#guard distinctNestedEmptyInputCanonicalizesToEmptyCollection

-- Filtering a two-item collection down to one kept `(1, 2)` materializes the
-- exact one-element list `[(1, 2)]`: collection-producing builtins never apply
-- singleton-boundary erasure to their list results — the kept sequence value
-- stays one exact element (`[(1, 2)]` is a writable KatLang value).
def filterSingleKeptSequenceValueItemStaysExactElement : Bool :=
  let keepFirstPair : KatLang.Expr := .algorithmExpr (alg ["pair"] [] [] [
    .compare .eq (.index (.param "pair") [.num 0]) (.num 1)
  ])
  match runResult (.call (.resolve "filter") [
        .capture [
          .capture [.num 1, .num 2],
          .capture [.num 3, .num 4]
        ],
        keepFirstPair
      ]) with
  | EvalOutcome.ok (.listValue [.sequenceValue [.atom 1, .atom 2]]) => true
  | _ => false

#guard filterSingleKeptSequenceValueItemStaysExactElement

-- `F((A*, 2))` supplies ONE sequence-value argument, so it fails to bind a two-parameter
-- call; the separate arguments `F(A*, 2)` are an expression list instead.
def groupedSpreadIsOneSequenceValueArgument : Bool :=
  let useTwo := alg ["a", "b"] [] [] [.binary .add (.param "a") (.param "b")]
  let joined := algPrivate [] [] [("A", alg [] [] [] [.num 1]), ("F", useTwo)] [
    .call (.resolve "F") [.capture [sequenceSpread (.resolve "A"), .num 2]]
  ]
  match runFlat (.algorithmExpr joined) with
  | EvalOutcome.error err => innermostIsArityMismatch 2 1 err
  | _ => false

#guard groupedSpreadIsOneSequenceValueArgument

-- Source `1` followed by `depth` attached spread markers is the unary chain
-- `sequenceSpread (sequenceSpread (... (num 1)))`. Built tail-recursively to
-- avoid overflow while constructing the term.
partial def buildNestedSpread (depth : Nat) (acc : KatLang.Expr) : KatLang.Expr :=
  if depth = 0 then acc
  else buildNestedSpread (depth - 1) (KatLang.Expr.sequenceSpread acc)

def deeplyNestedSpreadExpr (depth : Nat) : KatLang.Expr :=
  buildNestedSpread depth (KatLang.Expr.num 1)

-- Deeply-nested unary spread must stay stack-safe: `evalSequenceSpreadCounted`
-- peels the nesting iteratively via `peelSequenceSpreadLayers` and applies the
-- extra layers with the tail-recursive total `reopenSpreadLayers`, rather than
-- recursing once per level. A recursive peel would overflow at this depth. Each
-- level spreads the same single item, so the flat result is `[1]` with count 1.
def deepNestedSequenceSpreadIsStackSafe : Bool :=
  match KatLang.runEvalM (KatLang.evalCounted (deeplyNestedSpreadExpr 8192)
      { callStack := [KatLang.preludeAlg] } []) with
  | EvalOutcome.ok (value, count) => KatLang.Result.hostAtoms value == [1] && count == 1
  | _ => false

#guard deepNestedSequenceSpreadIsStackSafe

def writtenGroupIsOneSequenceValue : Bool :=
  match runResult (.capture [.num 1, .num 2]), runFlat (.capture [.num 1, .num 2]) with
  | EvalOutcome.ok (.sequenceValue [.atom 1, .atom 2]), EvalOutcome.ok [1, 2] => true
  | _, _ => false

#guard writtenGroupIsOneSequenceValue

def writtenGroupEmitsOneValue : Bool :=
  let group := .capture [.num 1, .num 2, .num 3]
  match runResult (.algorithmExpr (alg [] [] [] [group])),
        KatLang.runEvalM (KatLang.evalCounted group { callStack := [KatLang.preludeAlg] } []) with
  | EvalOutcome.ok (.sequenceValue [.atom 1, .atom 2, .atom 3]),
    EvalOutcome.ok (.sequenceValue [.atom 1, .atom 2, .atom 3], 1) => true
  | _, _ => false

#guard writtenGroupEmitsOneValue

def writtenGroupKeepsAnInnerGroupWhole : Bool :=
  let group := .capture [.capture [.num 1, .num 2], .num 3]
  match runResult (.algorithmExpr (alg [] [] [] [group])),
        KatLang.runEvalM (KatLang.evalCounted group { callStack := [KatLang.preludeAlg] } []) with
  | EvalOutcome.ok (.sequenceValue [.sequenceValue [.atom 1, .atom 2], .atom 3]),
    EvalOutcome.ok (.sequenceValue [.sequenceValue [.atom 1, .atom 2], .atom 3], 1) => true
  | _, _ => false

#guard writtenGroupKeepsAnInnerGroupWhole

def writtenGroupOfRowsKeepsTheRows : Bool :=
  let leftRow := .capture [.num 1, .num 2, .num 3]
  let rightRow := .capture [.num 4, .num 5, .num 6]
  let table := .capture [leftRow, rightRow]
  match runResult (.algorithmExpr (alg [] [] [] [table])),
        KatLang.runEvalM (KatLang.evalCounted table { callStack := [KatLang.preludeAlg] } []) with
  | EvalOutcome.ok (.sequenceValue [
      .sequenceValue [.atom 1, .atom 2, .atom 3],
      .sequenceValue [.atom 4, .atom 5, .atom 6]
    ]),
    EvalOutcome.ok (.sequenceValue [
      .sequenceValue [.atom 1, .atom 2, .atom 3],
      .sequenceValue [.atom 4, .atom 5, .atom 6]
    ], 1) => true
  | _, _ => false

#guard writtenGroupOfRowsKeepsTheRows

-- `((1, 2), 3)` and `(1, (2, 3))` are different values: a group never joins an inner one.
def writtenGroupingIsNotAssociative : Bool :=
  evaluatesToResult (.capture [.capture [.num 1, .num 2], .num 3])
    (.sequenceValue [.sequenceValue [.atom 1, .atom 2], .atom 3]) &&
  evaluatesToResult (.capture [.num 1, .capture [.num 2, .num 3]])
    (.sequenceValue [.atom 1, .sequenceValue [.atom 2, .atom 3]])

#guard writtenGroupingIsNotAssociative

def explicitSequenceValueTripleStaysOneTopLevelValue : Bool :=
  let sequenceValueTriple := .capture [.num 1, .num 2, .num 3]
  let sequenceValueCount := .call (.resolve "count") [sequenceValueTriple]
  match runResult (.algorithmExpr (alg [] [] [] [sequenceValueTriple])), runFlat sequenceValueCount with
  | EvalOutcome.ok (.sequenceValue [.atom 1, .atom 2, .atom 3]), EvalOutcome.ok [3] => true
  | _, _ => false

#guard explicitSequenceValueTripleStaysOneTopLevelValue

def mixedCommaGroupPreservesRootSlots : Bool :=
  let mixed := alg [] [] [] [.num 1, .capture [.num 2, .num 3]]
  match runResult (.algorithmExpr mixed) with
  | EvalOutcome.ok (.sequenceValue [.atom 1, .sequenceValue [.atom 2, .atom 3]]) => true
  | _ => false

#guard mixedCommaGroupPreservesRootSlots

-- `(1, 2)*` supplies two items; one more pair of parentheses around the operand changes nothing.
def sequenceSpreadOfRegroupedOperandMatches : Bool :=
  match runFlat (sequenceSpread (.capture [.num 1, .num 2])),
        runFlat (sequenceSpread (.capture [.capture [.num 1, .num 2]])) with
  | EvalOutcome.ok [1, 2], EvalOutcome.ok [1, 2] => true
  | _, _ => false

#guard sequenceSpreadOfRegroupedOperandMatches

-- Single-collecting `X(*values)` collects the arguments supplied to it
-- exactly: the explicit-spread form `X((1, b)*)` supplies two items
-- (`values = [1, (2, 3)]`, count 2), while the constructed sequence-value
-- form `X((1, b))` supplies ONE argument (`values = [(1, (2, 3))]`, count 1).
-- Beside a second argument the grouped value is still one item:
-- `X((1, b), 0)` counts 2 (`[(1, (2, 3)), 0]`) while `X((1, b)*, 0)` counts 3.
def sequenceSpreadOpensTheConstructedSequenceValue : Bool :=
  let countValues := algWithParameters [{ name := "values", kind := .collecting }] [] [] [
    .dotCall (.param "values") "count" none
  ]
  let multiB := alg [] [] [] [.num 2, .num 3]
  let countOf (args : List KatLang.Expr) (expected : Int) : Bool :=
    match runFlat (.algorithmExpr (algPrivate [] [] [("b", multiB), ("X", countValues)] [
      .call (.resolve "X") args
    ])) with
    | EvalOutcome.ok [n] => n == expected
    | _ => false
  countOf [sequenceSpread (.capture [.num 1, .resolve "b"])] 2 &&
  countOf [.capture [.num 1, .resolve "b"]] 1 &&
  countOf [.capture [.num 1, .resolve "b"], .num 0] 2 &&
  countOf [sequenceSpread (.capture [.num 1, .resolve "b"]), .num 0] 3

#guard sequenceSpreadOpensTheConstructedSequenceValue

def missingOutputBodyAsResultStillFails : Bool :=
  match runResult (.algorithmExpr (alg [] [] [] [missingOutputBodyExpr])) with
  | EvalOutcome.error err => innermostIsMissingOutput err
  | _ => false

#guard missingOutputBodyAsResultStillFails

def missingOutputBodyCountStillFails : Bool :=
  let dotCount :=
    match runResult (.dotCall missingOutputBodyExpr "count" none) with
    | EvalOutcome.error err => innermostIsMissingOutput err
    | _ => false
  let plainCount :=
    match runResult (.call (.resolve "count") [missingOutputBodyExpr]) with
    | EvalOutcome.error err => innermostIsMissingOutput err
    | _ => false
  dotCount && plainCount

#guard missingOutputBodyCountStillFails

def missingOutputBodyEqualityStillFails : Bool :=
  let leftMissing :=
    match runResult (.compare .eq missingOutputBodyExpr explicitEmptyExpr) with
    | EvalOutcome.error err => innermostIsMissingOutput err
    | _ => false
  let rightMissing :=
    match runResult (.compare .eq explicitEmptyExpr missingOutputBodyExpr) with
    | EvalOutcome.error err => innermostIsMissingOutput err
    | _ => false
  let bothMissing :=
    match runResult (.compare .eq missingOutputBodyExpr missingOutputBodyExpr) with
    | EvalOutcome.error err => innermostIsMissingOutput err
    | _ => false
  leftMissing && rightMissing && bothMissing

#guard missingOutputBodyEqualityStillFails

def missingOutputContainerPropertyStillFails : Bool :=
  let countFails :=
    match runResult (.algorithmExpr (algPrivate [] [] [("Lib", explicitEmptyNoOutputContainer)] [
      .dotCall (.resolve "Lib") "count" none
    ])) with
    | EvalOutcome.error err => innermostIsMissingOutput err
    | _ => false
  let equalityFails :=
    match runResult (.algorithmExpr (algPrivate [] [] [("Lib", explicitEmptyNoOutputContainer)] [
      .compare .eq (.resolve "Lib") explicitEmptyExpr
    ])) with
    | EvalOutcome.error err => innermostIsMissingOutput err
    | _ => false
  countFails && equalityFails

#guard missingOutputContainerPropertyStillFails

--------------------------------------------------------------------------------
-- explicit algorithm params require output
--------------------------------------------------------------------------------

def noOutputHelperContainer : Algorithm :=
  algPrivate [] [] [("Prop", alg [] [] [] [.num 7])] []

def invalidExplicitParamClauseAlg : Algorithm :=
  Algorithm.elaborateClauseDefinition (KatLang.Pattern.bind "x") noOutputHelperContainer

def explicitParamsWithoutOutputRejected : Bool :=
  match KatLang.runEvalM (KatLang.validateExplicitParamOutputInvariant invalidExplicitParamClauseAlg) with
  | EvalOutcome.error Error.explicitParamsRequireOutput => true
  | _ => false

#guard explicitParamsWithoutOutputRejected

def explicitParamsWithoutOutputRejectedAtRun : Bool :=
  match runResult (.algorithmExpr (algPrivate [] [] [("Algo", invalidExplicitParamClauseAlg)] [.num 0])) with
  | EvalOutcome.error err => innermostIsExplicitParamsRequireOutput err
  | _ => false

#guard explicitParamsWithoutOutputRejectedAtRun

-- The stored Algorithm.mk field is the parameter-pattern LIST: a legal pattern
-- with ZERO captures (sequenceValue []) is still one explicit parameter
-- pattern, so an algorithm carrying it with empty output violates the
-- invariant in both root and property placement. C# twin:
-- ExplicitParameterOutputValidationTests (the C# walker must test the stored
-- ParameterPatterns list, not the flattened capture list).
def zeroCaptureAlg : Algorithm :=
  .mk none [KatLang.ParameterPattern.sequenceValue []] [] [] []

def zeroCapturePatternWithoutOutputRejectedAtRoot : Bool :=
  match runResult (.algorithmExpr zeroCaptureAlg) with
  | EvalOutcome.error err => innermostIsExplicitParamsRequireOutput err
  | _ => false

#guard zeroCapturePatternWithoutOutputRejectedAtRoot

def zeroCapturePatternWithoutOutputRejectedInPropertyPosition : Bool :=
  match runResult (.algorithmExpr (algPrivate [] [] [("G", zeroCaptureAlg)] [.num 7])) with
  | EvalOutcome.error err => innermostIsExplicitParamsRequireOutput err
  | _ => false

#guard zeroCapturePatternWithoutOutputRejectedInPropertyPosition

def parameterizedChildPropertyContainer : Algorithm :=
  algPrivate [] [] [("Prop", alg ["x", "y"] [] [] [.num 7])] []

def parameterizedChildPropertyWithoutOuterParamsStillValid : Bool :=
  match runFlat (.algorithmExpr (algPrivate [] [] [("Algo", parameterizedChildPropertyContainer)] [
    .dotCall (.resolve "Algo") "Prop" (some [.num 1, .num 2])
  ])) with
  | EvalOutcome.ok [7] => true
  | _ => false

#guard parameterizedChildPropertyWithoutOuterParamsStillValid

-- Test 3: Ordinary-dot lexical fallback
-- Receiver has no G, but lexical scope defines G(x) = x * 2
-- Receiver output = 5 → 10
def lexicalGAlg : Algorithm :=
  alg ["x"] [] [] [.binary .mul (.param "x") (.num 2)]

def outer3 : Algorithm :=
  algPrivate [] [] [("G", lexicalGAlg)] [
    .dotCall (.algorithmExpr (alg [] [] [] [.num 5])) "G" none
  ]

def test3 : Bool :=
  match runFlat (.algorithmExpr outer3) with
  | EvalOutcome.ok [10] => true
  | _ => false

#guard test3
-- EXPECTED: Except.ok [10]
#eval runFlat (.algorithmExpr outer3)

end KatLangTests
