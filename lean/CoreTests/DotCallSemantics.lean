import KatLang
import CoreTests.Common

namespace KatLangTests
open KatLang (alg algWithParameters algWithParameterPatterns algPrivate privateProp publicProp privateLocalProp publicLocalProp runFlat runResult Algorithm Error Result PropExposure EvalOutcome)

--------------------------------------------------------------------------------
-- Higher-order dot fallback: the ELABORATED lexical-fallback identity
-- After structural member lookup fails, `receiver.F(args...)` invokes the dot
-- edge's STORED fallback — `.param "F"` after front-end elaboration decides
-- the member is a parameter reference, `.resolve "F"` otherwise — through
-- canonical `resolveAlg`.
-- No runtime environment reconstructs the Param-vs-Resolve decision.
--------------------------------------------------------------------------------

-- `{a+1}`: the one-parameter increment algorithm passed as the `t` argument.
def higherOrderDotIncrement : Algorithm :=
  alg ["a"] [] [] [.binary .add (.param "a") (.num 1)]

-- K(a, t) = t(a) — plain-call control.
def higherOrderPlainCallK : Algorithm :=
  alg ["a", "t"] [] [] [.call (.param "t") [.param "a"]]

def higherOrderPlainCallControl : Bool :=
  match runFlat (.algorithmExpr (algPrivate [] [] [("K", higherOrderPlainCallK)] [
    .call (.resolve "K") [.num 7, .algorithmExpr higherOrderDotIncrement]
  ])) with
  | EvalOutcome.ok [8] => true
  | _ => false

#guard higherOrderPlainCallControl

-- K(a, t) = a.t — elaborated form: the member's fallback identity is
-- `.param "t"` (the front-end's decision), so the dot spelling agrees with
-- `t(a)` by consuming the same canonical parameter resolution.
def higherOrderDotParamK : Algorithm :=
  alg ["a", "t"] [] [] [.dotMember (.param "a") "t" (.param "t") none]

def higherOrderDotParamMemberResolvesStoredParamFallback : Bool :=
  match runFlat (.algorithmExpr (algPrivate [] [] [("K", higherOrderDotParamK)] [
    .call (.resolve "K") [.num 7, .algorithmExpr higherOrderDotIncrement]
  ])) with
  | EvalOutcome.ok [8] => true
  | _ => false

#guard higherOrderDotParamMemberResolvesStoredParamFallback

-- K(a, t) = {a.t} — nested scope: the front-end still elaborates the member's
-- fallback to `.param "t"` (captured ancestor parameter), and the stored
-- identity rides the node regardless of the runtime scope topology.
def higherOrderDotCapturedParamK : Algorithm :=
  alg ["a", "t"] [] [] [
    .algorithmExpr (alg [] [] [] [.dotMember (.param "a") "t" (.param "t") none])
  ]

def higherOrderDotParamMemberResolvesCapturedParameter : Bool :=
  match runFlat (.algorithmExpr (algPrivate [] [] [("K", higherOrderDotCapturedParamK)] [
    .call (.resolve "K") [.num 7, .algorithmExpr higherOrderDotIncrement]
  ])) with
  | EvalOutcome.ok [8] => true
  | _ => false

#guard higherOrderDotParamMemberResolvesCapturedParameter

-- Ordinary lexical fallback uses the same ownership-first lookup as a direct
-- callee name when the callable is owned by the dot-call algorithm's immediate
-- parent. Both output rows must therefore select the same `t` declaration.
def higherOrderImmediateParentT : Algorithm :=
  alg ["a"] [] [] [.binary .add (.param "a") (.num 2)]

def higherOrderImmediateParentK : Algorithm :=
  alg ["a"] [] [] [
    .dotCall (.param "a") "t" none,
    .call (.resolve "t") [.param "a"]
  ]

def higherOrderImmediateParentLexicalFallbackMatchesDirectCall : Bool :=
  match runFlat (.algorithmExpr (algPrivate [] [] [
    ("Outer", algPrivate [] [] [
      ("t", higherOrderImmediateParentT),
      ("K", higherOrderImmediateParentK)
    ] [.call (.resolve "K") [.num 7]])
  ] [.resolve "Outer"])) with
  | EvalOutcome.ok [9, 9] => true
  | _ => false

#guard higherOrderImmediateParentLexicalFallbackMatchesDirectCall

-- The same law crosses more than one lexical parent and obeys nearest-owner
-- shadowing: K is owned by Inner, the nearer `t` is owned by Outer, and the
-- root's same-name property must not win for either spelling.
def higherOrderGrandparentRootT : Algorithm :=
  alg ["a"] [] [] [.binary .add (.param "a") (.num 100)]

def higherOrderGrandparentNearT : Algorithm :=
  alg ["a"] [] [] [.binary .add (.param "a") (.num 10)]

def higherOrderGrandparentLexicalFallbackMatchesDirectCall : Bool :=
  match runFlat (.algorithmExpr (algPrivate [] [] [
    ("t", higherOrderGrandparentRootT),
    ("Outer", algPrivate [] [] [
      ("t", higherOrderGrandparentNearT),
      ("Inner", algPrivate [] [] [
        ("K", higherOrderImmediateParentK)
      ] [.call (.resolve "K") [.num 7]])
    ] [.resolve "Inner"])
  ] [.resolve "Outer"])) with
  | EvalOutcome.ok [17, 17] => true
  | _ => false

#guard higherOrderGrandparentLexicalFallbackMatchesDirectCall

-- Value-bound parameter parity: `K(7, 5)` fails with the SAME canonical
-- parameter-resolution error for `t(a)` and `a.t` — notAnAlgorithm "param(t)".
def higherOrderValueBoundPlainCallIsParamError : Bool :=
  match runResult (.algorithmExpr (algPrivate [] [] [("K", higherOrderPlainCallK)] [
    .call (.resolve "K") [.num 7, .num 5]
  ])) with
  | EvalOutcome.error err => innermostIsNotAnAlgorithm "param(t)" err
  | _ => false

#guard higherOrderValueBoundPlainCallIsParamError

def higherOrderValueBoundDotCallIsParamError : Bool :=
  match runResult (.algorithmExpr (algPrivate [] [] [("K", higherOrderDotParamK)] [
    .call (.resolve "K") [.num 7, .num 5]
  ])) with
  | EvalOutcome.error err => innermostIsNotAnAlgorithm "param(t)" err
  | _ => false

#guard higherOrderValueBoundDotCallIsParamError

-- Shadow rule (front-end elaborated): inside G(x) = x.t, `t` is NOT a
-- parameter of G and the visible property `t = 5` keeps the member's fallback
-- identity `.resolve "t"` (the `Expr.dotCall` sugar), so the fallback stays
-- LEXICAL: calling the zero-parameter property with the injected receiver is
-- arityMismatch 0 1 — exactly like the plain form `t(x)` written in G's body.
def higherOrderShadowG : Algorithm :=
  alg ["x"] [] [] [.dotCall (.param "x") "t" none]

def higherOrderShadowK : Algorithm :=
  alg ["a", "t"] [] [] [.call (.resolve "G") [.param "a"]]

def higherOrderShadowedDotMemberStaysLexical : Bool :=
  match runResult (.algorithmExpr (algPrivate [] [] [
    ("t", alg [] [] [] [.num 5]),
    ("G", higherOrderShadowG),
    ("K", higherOrderShadowK)
  ] [
    .call (.resolve "K") [.num 7, .algorithmExpr higherOrderDotIncrement]
  ])) with
  | EvalOutcome.error err => innermostIsArityMismatch 0 1 err
  | _ => false

#guard higherOrderShadowedDotMemberStaysLexical

-- Local parameter precedence: the front-end stores `.param "t"` for a member
-- that is a parameter of the current algorithm even when a same-name property
-- is visible, so the parameter wins exactly as for a bare callee name.
def higherOrderLocalParamBeatsProperty : Bool :=
  match runFlat (.algorithmExpr (algPrivate [] [] [
    ("t", alg [] [] [] [.num 5]),
    ("K", higherOrderDotParamK)
  ] [
    .call (.resolve "K") [.num 7, .algorithmExpr higherOrderDotIncrement]
  ])) with
  | EvalOutcome.ok [8] => true
  | _ => false

#guard higherOrderLocalParamBeatsProperty

-- A parameter bound to a BUILTIN algorithm takes the stored-Param channel too:
-- `K((1, 2, 3), count)` with `K(a, t) = a.t` calls builtin `count` with the
-- receiver as its one ordinary collection argument — the same boundary the
-- plain form `t(a)` uses (NOT the sequence-builtin dot-receiver view).
def higherOrderBuiltinBoundParamDotCall : Bool :=
  match runFlat (.algorithmExpr (algPrivate [] [] [("K", higherOrderDotParamK)] [
    .call (.resolve "K") [.capture [.num 1, .num 2, .num 3], .resolve "count"]
  ])) with
  | EvalOutcome.ok [3] => true
  | _ => false

#guard higherOrderBuiltinBoundParamDotCall

-- An UNELABORATED (hand-built) dot edge keeps plain lexical-fallback
-- semantics: the `Expr.dotCall` sugar stores `.resolve "t"`, so with no
-- lexical `t` in sight the member fails as unknownName even though a
-- dynamically visible `t` binding exists — the stored identity, not the
-- runtime environment, decides.
def higherOrderUnelaboratedDotKeepsLexicalFallback : Bool :=
  match runResult (.algorithmExpr (algPrivate [] [] [
    ("K", alg ["a", "t"] [] [] [.dotCall (.param "a") "t" none])
  ] [
    .call (.resolve "K") [.num 7, .algorithmExpr higherOrderDotIncrement]
  ])) with
  | EvalOutcome.error err => innermostIsUnknownName "t" err
  | _ => false

#guard higherOrderUnelaboratedDotKeepsLexicalFallback

--------------------------------------------------------------------------------
-- Grace composed with DotCall (`a~.t` / `a.~t`)
-- The C# front end consumes ordinary postfix Grace on receiver `a` or ordinary
-- prefix Grace on fallback occurrence `t`. Base source order (a,t) becomes
-- (t,a) in either graced form through the one general Grace pass. All three
-- sources encode the SAME `dotMember` body here; Lean has no Grace construct
-- and no source-spelling-specific evaluation rule.
--------------------------------------------------------------------------------

-- `K = a.t`, `K = a~.t`, and `K = a.~t` share this ONE body.
def graceDotBody : KatLang.Expr :=
  .dotMember (.param "a") "t" (.param "t") none

def ordinaryDotEdgeK : Algorithm :=
  alg ["a", "t"] [] [] [graceDotBody]

def postfixGraceDotK : Algorithm :=
  alg ["t", "a"] [] [] [graceDotBody]

def prefixMemberGraceDotK : Algorithm :=
  alg ["t", "a"] [] [] [graceDotBody]

-- Direct source `K = t(a)` has its own occurrence order (t, a), even though
-- the dot fallback arm later invokes the same callable/receiver arrangement.
-- Invocation order does not determine the containing algorithm's parameters.
def sourceOrderedDirectCallK : Algorithm :=
  alg ["t", "a"] [] [] [.call (.param "t") [.param "a"]]

def sourceOrderedDirectCallInvokesBoundAlgorithm : Bool :=
  match runFlat (.algorithmExpr (algPrivate [] [] [("K", sourceOrderedDirectCallK)] [
    .call (.resolve "K") [.algorithmExpr higherOrderDotIncrement, .num 7]
  ])) with
  | EvalOutcome.ok [8] => true
  | _ => false

#guard sourceOrderedDirectCallInvokesBoundAlgorithm

def graceDotMemberInvokesBoundAlgorithm : Bool :=
  let ordinary :=
    match runFlat (.algorithmExpr (algPrivate [] [] [("K", ordinaryDotEdgeK)] [
      .call (.resolve "K") [.num 7, .algorithmExpr higherOrderDotIncrement]
    ])) with
    | EvalOutcome.ok [8] => true
    | _ => false
  let postfixGraced :=
    match runFlat (.algorithmExpr (algPrivate [] [] [("K", postfixGraceDotK)] [
      .call (.resolve "K") [.algorithmExpr higherOrderDotIncrement, .num 7]
    ])) with
    | EvalOutcome.ok [8] => true
    | _ => false
  let prefixGraced :=
    match runFlat (.algorithmExpr (algPrivate [] [] [("K", prefixMemberGraceDotK)] [
      .call (.resolve "K") [.algorithmExpr higherOrderDotIncrement, .num 7]
    ])) with
    | EvalOutcome.ok [8] => true
    | _ => false
  ordinary && postfixGraced && prefixGraced

#guard graceDotMemberInvokesBoundAlgorithm

-- Structural precedence is SHARED: `Obj.V` and `Obj~.V` are the same edge, so
-- both read Obj's structural property (42) even though a lexical `V` exists.
-- Only the written CALL `V(Obj)` reaches the lexical declaration (99).
-- Obj also defines output so the call form binds Obj's value.
def graceDotSplitObj : Algorithm :=
  algPrivate [] [] [("V", alg [] [] [] [.num 42])] [.num 0]

def graceDotSplitLexicalV : Algorithm :=
  alg ["x"] [] [] [.num 99]

def graceDotSplitRoot (edge : KatLang.Expr) : KatLang.Expr :=
  .algorithmExpr (algPrivate [] [] [
    ("V", graceDotSplitLexicalV),
    ("Obj", graceDotSplitObj)
  ] [edge])

def ordinaryDotKeepsStructuralPrecedence : Bool :=
  match runFlat (graceDotSplitRoot (.dotCall (.resolve "Obj") "V" none)) with
  | EvalOutcome.ok [42] => true
  | _ => false

#guard ordinaryDotKeepsStructuralPrecedence

def writtenCallReachesLexicalDeclaration : Bool :=
  match runFlat (graceDotSplitRoot
    (.call (.resolve "V") [.resolve "Obj"])) with
  | EvalOutcome.ok [99] => true
  | _ => false

#guard writtenCallReachesLexicalDeclaration

-- Extra explicit arguments follow the receiver: `v~.F(1, 2)` is the ordinary
-- dot edge `v.F(1, 2)`, whose fallback arm calls `F(v, 1, 2)` (encoded here
-- with the receiver value inline).
def graceDotExtraArgs : Bool :=
  match runFlat (.algorithmExpr (algPrivate [] [] [
    ("F", alg ["x", "y", "z"] [] [] [
      .binary .add
        (.binary .add
          (.binary .mul (.param "x") (.num 100))
          (.binary .mul (.param "y") (.num 10)))
        (.param "z")])
  ] [
    .dotMember (.num 3) "F" (.resolve "F") (some [.num 1, .num 2])
  ])) with
  | EvalOutcome.ok [312] => true
  | _ => false

#guard graceDotExtraArgs

-- Dot-call passes a value, and Grace inherits that unchanged: a NAMED
-- receiver and a WRITTEN GROUP receiver are each ONE argument — the lone
-- collector collects the sequence value as one item (count 1) — while the
-- spread marker supplies the rows (count 2). A written group is not eligible
-- for postfix Grace; the executable named edge remains the same ordinary dot.
def graceDotCountItemsAlg : Algorithm :=
  algWithParameters [{ name := "items", kind := .collecting }] [] [] [
    .dotCall (.param "items") "count" none
  ]

def graceDotCountItemsRoot (edge : KatLang.Expr) : KatLang.Expr :=
  .algorithmExpr (algPrivate [] [] [
    ("S", alg [] [] [] [.num 1, .num 2]),
    ("CountItems", graceDotCountItemsAlg)
  ] [edge])

def namedReceiverIsOneArgumentAtLoneCollector : Bool :=
  match runFlat (graceDotCountItemsRoot
    (.dotCall (.resolve "S") "CountItems" none)) with
  | EvalOutcome.ok [1] => true
  | _ => false

#guard namedReceiverIsOneArgumentAtLoneCollector

def writtenGroupReceiverIsOneItemAndSpreadSuppliesRows : Bool :=
  (match runFlat (graceDotCountItemsRoot
    (.dotCall (.capture [.num 1, .num 2]) "CountItems" none)) with
  | EvalOutcome.ok [1] => true
  | _ => false) &&
  (match runFlat (graceDotCountItemsRoot
    (.dotCall (.sequenceSpread (.capture [.num 1, .num 2])) "CountItems" none)) with
  | EvalOutcome.ok [2] => true
  | _ => false) &&
  (match runFlat (graceDotCountItemsRoot
    (.dotCall (.sequenceSpread (.resolve "S")) "CountItems" none)) with
  | EvalOutcome.ok [2] => true
  | _ => false)

#guard writtenGroupReceiverIsOneItemAndSpreadSuppliesRows

-- Chaining composes by ordinary rules: `a~.t.string` is the ordinary chain
-- `a.t.string` — an ordinary `.string` dot on the first edge's result.
def graceDotChainOrdinaryString : Bool :=
  match runResult (.algorithmExpr (algPrivate [] [] [("K",
    alg ["t", "a"] [] [] [
      .dotCall (.dotMember (.param "a") "t" (.param "t") none) "string" none
    ])
  ] [
    .call (.resolve "K") [.algorithmExpr higherOrderDotIncrement, .num 7]
  ])) with
  | EvalOutcome.ok (KatLang.Result.str "8") => true
  | _ => false

#guard graceDotChainOrdinaryString

-- The `.string` value intrinsic is dot-only. Grace does NOT switch
-- channels: `v~.string` is the ordinary dot edge, so
-- it keeps the intrinsic ("5") even when a lexical `string` callable is
-- visible — only the written CALL reaches that declaration (105).
def dotStringIntrinsicIsSharedByBothSpellings : Bool :=
  let stringFn : Algorithm := alg ["x"] [] [] [.binary .add (.param "x") (.num 100)]
  let root (edge : KatLang.Expr) : KatLang.Expr :=
    .algorithmExpr (algPrivate [] [] [("string", stringFn)] [edge])
  let dotEdgeIntrinsic :=
    match runResult (root (.dotCall (.num 5) "string" none)) with
    | EvalOutcome.ok (KatLang.Result.str "5") => true
    | _ => false
  let writtenCallReachesDeclaration :=
    match runResult (root (.call (.resolve "string") [.num 5])) with
    | EvalOutcome.ok (KatLang.Result.atom 105) => true
    | _ => false
  let callWithoutDeclaration :=
    match runResult (.algorithmExpr (algPrivate [] [] [] [
      .call (.resolve "string") [.num 5]
    ])) with
    | EvalOutcome.error err => innermostIsUnknownName "string" err
    | _ => false
  dotEdgeIntrinsic && writtenCallReachesDeclaration && callWithoutDeclaration

#guard dotStringIntrinsicIsSharedByBothSpellings

-- A grace-marked open target (`open M~.C`) is a C# parse error — `open`
-- consumes structural algorithm identity and has no parameter inference to
-- reorder — so it never reaches Lean. The ORDINARY dotted open target is the
-- valid form and resolves through the argumentless dot path. The body must
-- reference an opened name so the (lazy) open resolution runs.
def ordinaryDottedOpenTargetResolves : Bool :=
  let inner : Algorithm :=
    Algorithm.mk none [] [] [publicProp "V" (alg [] [] [] [.num 5])] []
  let outer : Algorithm :=
    Algorithm.mk none [] [] [publicProp "C" inner] []
  match runFlat (.algorithmExpr (Algorithm.mk none []
    [.dotCall (.resolve "M") "C" none]
    [privateProp "M" outer]
    [.resolve "V"])) with
  | EvalOutcome.ok [5] => true
  | _ => false

#guard ordinaryDottedOpenTargetResolves

def userCollectingDotCallCountItemsAlg : Algorithm :=
  algWithParameters [{ name := "items", kind := .collecting }] [] [] [
    .dotCall (.param "items") "count" none
  ]

def userCollectingDotCallCountItemsRoot : Algorithm :=
  algPrivate [] [] [("CountItems", userCollectingDotCallCountItemsAlg)] [
    .dotCall (.capture [.num 1, .num 2]) "CountItems" none
  ]

-- Ordinary dot-call receiver injection — dot-call passes a value:
-- `(1, 2).CountItems` is `CountItems((1, 2))`, the written group is ONE
-- argument, so `items = [(1, 2)]` and `items.count` is 1 — exactly the written
-- call's binding. The spread marker supplies the rows as items:
-- `(1, 2)*.CountItems` is `CountItems(1, 2)`, `items = [1, 2]`, count 2.
def userCollectingDotCallReceiverBindsLikeWrittenCall : Bool :=
  (match runFlat (.algorithmExpr userCollectingDotCallCountItemsRoot) with
  | EvalOutcome.ok [1] => true
  | _ => false) &&
  (match runFlat (.algorithmExpr (algPrivate [] [] [("CountItems", userCollectingDotCallCountItemsAlg)] [
    .call (.resolve "CountItems") [.capture [.num 1, .num 2]]
  ])) with
  | EvalOutcome.ok [1] => true
  | _ => false) &&
  (match runFlat (.algorithmExpr (algPrivate [] [] [("CountItems", userCollectingDotCallCountItemsAlg)] [
    .dotCall (.sequenceSpread (.capture [.num 1, .num 2])) "CountItems" none
  ])) with
  | EvalOutcome.ok [2] => true
  | _ => false)

#guard userCollectingDotCallReceiverBindsLikeWrittenCall

def userCollectingDotCallMeanAlg : Algorithm :=
  algWithParameters [{ name := "vector", kind := .collecting }] [] [] [
    .dotCall (.param "vector") "sum" none
  ]

def userCollectingDotCallMeanRoot : Algorithm :=
  algPrivate [] [] [("Mean", userCollectingDotCallMeanAlg)] [
    .dotCall (.sequenceSpread (.capture [.num 1, .num 2])) "Mean" none
  ]

-- `(1, 2)*.Mean` is `Mean(1, 2)`: the spread supplies the rows as ordinary
-- arguments, `vector = [1, 2]`, and `vector.sum` is 3. The unspread
-- `(1, 2).Mean` is `Mean((1, 2))` — ONE argument, `vector = [(1, 2)]` — and a
-- LIST receiver is the same rule: `[1, 2].Mean` binds `vector = [[1, 2]]`; in
-- both the numeric sum rejects the structured element.
def userCollectingDotCallSpreadReceiverSumsSuppliedItems : Bool :=
  (match runFlat (.algorithmExpr userCollectingDotCallMeanRoot) with
  | EvalOutcome.ok [3] => true
  | _ => false) &&
  (match runFlat (.algorithmExpr (algPrivate [] [] [("Mean", userCollectingDotCallMeanAlg)] [
    .dotCall (.capture [.num 1, .num 2]) "Mean" none
  ])) with
  | EvalOutcome.error err => innermostIsAnyTypeMismatch err
  | _ => false) &&
  (match runFlat (.algorithmExpr (algPrivate [] [] [("Mean", userCollectingDotCallMeanAlg)] [
    .dotCall (.listLiteral [.num 1, .num 2]) "Mean" none
  ])) with
  | EvalOutcome.error err => innermostIsAnyTypeMismatch err
  | _ => false)

#guard userCollectingDotCallSpreadReceiverSumsSuppliedItems

def userNonCollectingDotCallCountOneAlg : Algorithm :=
  alg ["value"] [] [] [
    .dotCall (.param "value") "count" none
  ]

def userNonCollectingDotCallCountOneRoot : Algorithm :=
  algPrivate [] [] [("CountOne", userNonCollectingDotCallCountOneAlg)] [
    .dotCall (.capture [.num 1, .num 2]) "CountOne" none
  ]

def userNonCollectingDotCallReceiverIsOneSequenceArgument : Bool :=
  match runFlat (.algorithmExpr userNonCollectingDotCallCountOneRoot) with
  | EvalOutcome.ok [2] => true
  | _ => false

#guard userNonCollectingDotCallReceiverIsOneSequenceArgument

def flatCollectingSlotQmeanAlg : Algorithm :=
  algWithParameters [{ name := "args", kind := .collecting }] [] [] [
    .binary .div
      (.dotCall (.param "args") "sum" none)
      (.dotCall (.param "args") "count" none)
  ]

def flatCollectingSlotVectorAlg : Algorithm :=
  alg [] [] [] [.call (.resolve "range") [.num 1, .num 3]]

def flatCollectingSlotQmeanNormalRoot : Algorithm :=
  algPrivate [] [] [("Vector", flatCollectingSlotVectorAlg), ("Qmean", flatCollectingSlotQmeanAlg)] [
    .call (.resolve "Qmean") [.resolve "Vector"]
  ]

-- `Qmean(Vector)` supplies ONE grouped argument, so the collecting parameter collects
-- `args = [Vector]` and `args.sum` hits the numeric element constraint.
-- Supplying the items is the explicit-spread call `Qmean(Vector*)` below.
def flatCollectingSlotQmeanSingleGroupedArgumentIsNumericConstraintError : Bool :=
  match runResult (.algorithmExpr flatCollectingSlotQmeanNormalRoot) with
  | EvalOutcome.error err => innermostIsAnyTypeMismatch err
  | _ => false

#guard flatCollectingSlotQmeanSingleGroupedArgumentIsNumericConstraintError

def flatCollectingSlotQmeanExplicitRoot : Algorithm :=
  algPrivate [] [] [("Vector", flatCollectingSlotVectorAlg), ("Qmean", flatCollectingSlotQmeanAlg)] [
    .call (.resolve "Qmean") [sequenceSpread (.resolve "Vector")]
  ]

-- The explicit-spread call `Qmean(Vector*)` supplies Vector's items as
-- separate argument slots, so `args = [1, 2, 3]` and the mean is 2.
def flatCollectingSlotQmeanExplicitSpreadSuppliesItems : Bool :=
  match runFlat (.algorithmExpr flatCollectingSlotQmeanExplicitRoot) with
  | EvalOutcome.ok [2] => true
  | _ => false

#guard flatCollectingSlotQmeanExplicitSpreadSuppliesItems

def flatCollectingSlotQmeanDotRoot : Algorithm :=
  algPrivate [] [] [("Vector", flatCollectingSlotVectorAlg), ("Qmean", flatCollectingSlotQmeanAlg)] [
    .dotCall (.resolve "Vector") "Qmean" none
  ]

-- `Vector.Qmean` is `Qmean(Vector)`: the receiver is one leading argument
-- slot, so the grouped-argument numeric-constraint error matches the plain
-- call above.
def flatCollectingSlotQmeanDotCallMatchesGroupedCall : Bool :=
  match runResult (.algorithmExpr flatCollectingSlotQmeanDotRoot) with
  | EvalOutcome.error err => innermostIsAnyTypeMismatch err
  | _ => false

#guard flatCollectingSlotQmeanDotCallMatchesGroupedCall

def flatCollectingSlotCountAlg : Algorithm :=
  algWithParameters [{ name := "args", kind := .collecting }] [] [] [
    .dotCall (.param "args") "count" none
  ]

def flatCollectingSlotValuesAlg : Algorithm :=
  alg [] [] [] [.num 10, .num 20]

def flatCollectingSlotCountValuesRoot : Algorithm :=
  algPrivate [] [] [("Values", flatCollectingSlotValuesAlg), ("Count", flatCollectingSlotCountAlg)] [
    .call (.resolve "Count") [.resolve "Values"]
  ]

-- `Count(Values)` with a multi-output property supplies ONE argument (a
-- property reference is a value boundary) holding the sequence value
-- `(10, 20)`, and the collector collects it exactly — `args = [(10, 20)]`,
-- count 1 — while `Count(Values*)` supplies the two items (count 2).
def flatCollectingSlotMultiOutputPropertyIsOneArgument : Bool :=
  (match runFlat (.algorithmExpr flatCollectingSlotCountValuesRoot) with
  | EvalOutcome.ok [1] => true
  | _ => false) &&
  (match runFlat (.algorithmExpr (algPrivate [] []
      [("Values", flatCollectingSlotValuesAlg), ("Count", flatCollectingSlotCountAlg)] [
    .call (.resolve "Count") [sequenceSpread (.resolve "Values")]
  ])) with
  | EvalOutcome.ok [2] => true
  | _ => false)

#guard flatCollectingSlotMultiOutputPropertyIsOneArgument

def flatCollectingSlotSequenceValuePairAlg : Algorithm :=
  alg [] [] [] [.capture [.num 10, .num 20]]

def flatCollectingSlotCountSequenceValuePairRoot : Algorithm :=
  algPrivate [] [] [("Pair", flatCollectingSlotSequenceValuePairAlg), ("Count", flatCollectingSlotCountAlg)] [
    .call (.resolve "Count") [.resolve "Pair"]
  ]

-- A visible sequence-value property is likewise ONE argument: `Count(Pair)`
-- collects `args = [(10, 20)]`, so the count is 1.
def flatCollectingSlotVisibleSequenceValueIsOneArgument : Bool :=
  match runFlat (.algorithmExpr flatCollectingSlotCountSequenceValuePairRoot) with
  | EvalOutcome.ok [1] => true
  | _ => false

#guard flatCollectingSlotVisibleSequenceValueIsOneArgument

def flatCollectingSlotSumAlg : Algorithm :=
  algWithParameters [
    { name := "values", kind := .collecting },
    { name := "last", kind := .normal }
  ] [] [] [
    .binary .add (.dotCall (.param "values") "sum" none) (.param "last")
  ]

def flatCollectingSlotSumNormalRoot : Algorithm :=
  algPrivate [] [] [("Values", flatCollectingSlotValuesAlg), ("Sum", flatCollectingSlotSumAlg)] [
    .call (.resolve "Sum") [.resolve "Values", .num 7]
  ]

-- `Sum(Values, 7)`: the suffix takes `last = 7` FIRST, and the collector
-- collects the one remaining argument exactly — `values = [(10, 20)]`, whose
-- sequence element the numeric sum rejects — while the item-supplying
-- `Sum(Values*, 7)` binds `values = [10, 20]` and sums to 37.
def flatCollectingSlotGroupedMiddleArgumentIsOneItemAfterSuffix : Bool :=
  (match runResult (.algorithmExpr flatCollectingSlotSumNormalRoot) with
  | EvalOutcome.error err => innermostIsAnyTypeMismatch err
  | _ => false) &&
  (match runFlat (.algorithmExpr (algPrivate [] []
      [("Values", flatCollectingSlotValuesAlg), ("Sum", flatCollectingSlotSumAlg)] [
    .call (.resolve "Sum") [sequenceSpread (.resolve "Values"), .num 7]
  ])) with
  | EvalOutcome.ok [37] => true
  | _ => false)

#guard flatCollectingSlotGroupedMiddleArgumentIsOneItemAfterSuffix

def flatCollectingSlotSumExplicitRoot : Algorithm :=
  algPrivate [] [] [("Values", flatCollectingSlotValuesAlg), ("Sum", flatCollectingSlotSumAlg)] [
    .call (.resolve "Sum") [sequenceSpread (.resolve "Values")]
  ]

def flatCollectingSlotExplicitSpreadCanSatisfySuffix : Bool :=
  match runFlat (.algorithmExpr flatCollectingSlotSumExplicitRoot) with
  | EvalOutcome.ok [30] => true
  | _ => false

#guard flatCollectingSlotExplicitSpreadCanSatisfySuffix

def flatCollectingSlotSumSingleNormalRoot : Algorithm :=
  algPrivate [] [] [("Values", flatCollectingSlotValuesAlg), ("Sum", flatCollectingSlotSumAlg)] [
    .call (.resolve "Sum") [.resolve "Values"]
  ]

-- Sum(*values, last) receives one sequence-valued argument. Fixed positions
-- are allocated before the collector collects its segment, so `last`
-- receives the sequence value whole (the collector's segment is empty) and
-- the numeric body fails.
def flatCollectingSlotNormalSegmentDoesNotSatisfySuffixBySpreading : Bool :=
  match runResult (.algorithmExpr flatCollectingSlotSumSingleNormalRoot) with
  | EvalOutcome.error err => innermostIsAnyTypeMismatch err
  | _ => false

#guard flatCollectingSlotNormalSegmentDoesNotSatisfySuffixBySpreading

def flatCollectingSlotSumDotMissingSuffixRoot : Algorithm :=
  algPrivate [] [] [("Values", flatCollectingSlotValuesAlg), ("Sum", flatCollectingSlotSumAlg)] [
    .dotCall (.resolve "Values") "Sum" none
  ]

-- Same boundary through a dot-call receiver: Values.Sum passes the receiver as
-- one leading argument unless explicit spread is used.
def flatCollectingSlotDotReceiverDoesNotSatisfySuffixBySpreading : Bool :=
  match runResult (.algorithmExpr flatCollectingSlotSumDotMissingSuffixRoot) with
  | EvalOutcome.error err => innermostIsAnyTypeMismatch err
  | _ => false

#guard flatCollectingSlotDotReceiverDoesNotSatisfySuffixBySpreading

def flatCollectingSlotSumDotSuffixRoot : Algorithm :=
  algPrivate [] [] [("Values", flatCollectingSlotValuesAlg), ("Sum", flatCollectingSlotSumAlg)] [
    .dotCall (.resolve "Values") "Sum" (some [.num 7])
  ]

-- `Values.Sum(7)` is `Sum(Values, 7)`: the receiver is one leading argument,
-- so the collector collects it exactly and the numeric sum rejects the
-- sequence element, matching the plain call; `Values*.Sum(7)` is 37.
def flatCollectingSlotDotReceiverWithSuffixMatchesGroupedCall : Bool :=
  (match runResult (.algorithmExpr flatCollectingSlotSumDotSuffixRoot) with
  | EvalOutcome.error err => innermostIsAnyTypeMismatch err
  | _ => false) &&
  (match runFlat (.algorithmExpr (algPrivate [] []
      [("Values", flatCollectingSlotValuesAlg), ("Sum", flatCollectingSlotSumAlg)] [
    .dotCall (sequenceSpread (.resolve "Values")) "Sum" (some [.num 7])
  ])) with
  | EvalOutcome.ok [37] => true
  | _ => false)

#guard flatCollectingSlotDotReceiverWithSuffixMatchesGroupedCall

def flatFixedSlotAddAlg : Algorithm :=
  alg ["x", "y"] [] [] [.binary .add (.param "x") (.param "y")]

def flatFixedSlotAddPairRoot : Algorithm :=
  algPrivate [] [] [("Pair", flatCollectingSlotValuesAlg), ("Add", flatFixedSlotAddAlg)] [
    .call (.resolve "Add") [.resolve "Pair"]
  ]

def flatFixedCallStillDoesNotAutoSpread : Bool :=
  match runResult (.algorithmExpr flatFixedSlotAddPairRoot) with
  | EvalOutcome.error err => innermostIsArityMismatch 2 1 err
  | _ => false

#guard flatFixedCallStillDoesNotAutoSpread

def flatFixedSlotAddPairExplicitRoot : Algorithm :=
  algPrivate [] [] [("Pair", flatCollectingSlotValuesAlg), ("Add", flatFixedSlotAddAlg)] [
    .call (.resolve "Add") [sequenceSpread (.resolve "Pair")]
  ]

def flatFixedCallExplicitSpreadStillWorks : Bool :=
  match runFlat (.algorithmExpr flatFixedSlotAddPairExplicitRoot) with
  | EvalOutcome.ok [30] => true
  | _ => false

#guard flatFixedCallExplicitSpreadStillWorks

def collectingForwardingCountItemsAlg : Algorithm :=
  algWithParameters [{ name := "items", kind := .collecting }] [] [] [
    .dotCall (.param "items") "count" none
  ]

-- Collecting-parameter forwarding re-spreads the collector's own cells: `Use(*values) =
-- CountItems(values*)` re-supplies exactly the collected items
-- (spread(collect(xs)) = xs). The root call spreads its grouped sequence so the
-- collecting parameter collects the three items.
def collectingForwardingUseValuesAlg : Algorithm :=
  algWithParameters [{ name := "values", kind := .collecting }] [] [] [
    .call (.resolve "CountItems") [sequenceSpread (.param "values")]
  ]

def collectingForwardingTopLevelRoot : Algorithm :=
  algPrivate [] [] [("CountItems", collectingForwardingCountItemsAlg), ("Use", collectingForwardingUseValuesAlg)] [
    .call (.resolve "Use") [sequenceSpread (sequenceItems [.num 1, .num 2, .num 3])]
  ]

def collectingForwardingTopLevelCaptureStillWorks : Bool :=
  match runFlat (.algorithmExpr collectingForwardingTopLevelRoot) with
  | EvalOutcome.ok [3] => true
  | _ => false

#guard collectingForwardingTopLevelCaptureStillWorks

-- The bare-name forward `CountItems(values)` passes the collected list as ONE
-- list argument, so the callee's collecting parameter holds one element (the list): forwarding
-- items requires the explicit spread above.
def collectingForwardingBareNameUseValuesAlg : Algorithm :=
  algWithParameters [{ name := "values", kind := .collecting }] [] [] [
    .call (.resolve "CountItems") [.param "values"]
  ]

def collectingForwardingBareNamePassesOneListArgument : Bool :=
  match runFlat (.algorithmExpr (algPrivate [] [] [
    ("CountItems", collectingForwardingCountItemsAlg),
    ("Use", collectingForwardingBareNameUseValuesAlg)
  ] [
    .call (.resolve "Use") [.num 1, .num 2, .num 3]
  ])) with
  | EvalOutcome.ok [1] => true
  | _ => false

#guard collectingForwardingBareNamePassesOneListArgument

def collectingForwardingUseSequenceValueHistoryAlg : Algorithm :=
  algWithParameterPatterns [
    .sequenceValue [.capture { name := "history", kind := .collecting }]
  ] [] [] [
    .call (.resolve "CountItems") [sequenceSpread (.param "history")]
  ]

def collectingForwardingSequenceValueRoot : Algorithm :=
  algPrivate [] [] [("CountItems", collectingForwardingCountItemsAlg), ("Use", collectingForwardingUseSequenceValueHistoryAlg)] [
    .call (.resolve "Use") [.capture [.num 1, .num 2, .num 3]]
  ]

def collectingForwardingSequenceValueCaptureStillWorks : Bool :=
  match runFlat (.algorithmExpr collectingForwardingSequenceValueRoot) with
  | EvalOutcome.ok [3] => true
  | _ => false

#guard collectingForwardingSequenceValueCaptureStillWorks

def sequenceValueCollectingBoundaryCountSequenceValueAlg : Algorithm :=
  algWithParameterPatterns [
    .sequenceValue [.capture { name := "items", kind := .collecting }]
  ] [] [] [
    .dotCall (.param "items") "count" none
  ]

def sequenceValueCollectingBoundaryRoot : Algorithm :=
  algPrivate [] [] [("Pair", flatCollectingSlotValuesAlg), ("CountSequenceValue", sequenceValueCollectingBoundaryCountSequenceValueAlg)] [
    .call (.resolve "CountSequenceValue") [.resolve "Pair"]
  ]

def sequenceValueCollectingBoundaryDoesNotUseFlatSlotSpread : Bool :=
  match runFlat (.algorithmExpr sequenceValueCollectingBoundaryRoot) with
  | EvalOutcome.ok [2] => true
  | _ => false

#guard sequenceValueCollectingBoundaryDoesNotUseFlatSlotSpread

def explicitCallSiteSequenceValue123 : Nat -> KatLang.Expr
  | 0 => .capture [.num 1, .num 2, .num 3]
  | Nat.succ depth => .capture [explicitCallSiteSequenceValue123 depth]

def explicitCallSiteSequenceValueLeftNested : KatLang.Expr :=
  .capture [.capture [.num 1, .num 2], .num 3]

def explicitCallSiteSequenceValueRightNested : KatLang.Expr :=
  .capture [.num 1, .capture [.num 2, .num 3]]

def explicitCallSiteSequenceValueCountSequenceValue1Alg : Algorithm :=
  algWithParameterPatterns [
    .capture { name := "values", kind := .collecting }
  ] [] [] [
    .dotCall (.param "values") "count" none
  ]

def explicitCallSiteSequenceValueCountSequenceValue2Alg : Algorithm :=
  algWithParameterPatterns [
    .sequenceValue [.capture { name := "values", kind := .collecting }]
  ] [] [] [
    .dotCall (.param "values") "count" none
  ]

-- `CountSequenceValue3([(*values)]) = values.count`: a one-element LIST whose element
-- is a SEQUENCE. (The former `((*values))` is a one-item sequence pattern, invalid
-- since structural patterns became kind-specific: no one-item sequence exists.)
def explicitCallSiteSequenceValueCountSequenceValue3Alg : Algorithm :=
  algWithParameterPatterns [
    .listValue [.sequenceValue [.capture { name := "values", kind := .collecting }]]
  ] [] [] [
    .dotCall (.param "values") "count" none
  ]

def explicitCallSiteSequenceValueMatrixRoot : Algorithm :=
  algPrivate [] [] [
    ("CountSequenceValue1", explicitCallSiteSequenceValueCountSequenceValue1Alg),
    ("CountSequenceValue2", explicitCallSiteSequenceValueCountSequenceValue2Alg)
  ] [
    .call (.resolve "CountSequenceValue1") [explicitCallSiteSequenceValue123 0],
    .call (.resolve "CountSequenceValue1") [explicitCallSiteSequenceValue123 1],
    .call (.resolve "CountSequenceValue2") [explicitCallSiteSequenceValue123 0],
    .call (.resolve "CountSequenceValue2") [explicitCallSiteSequenceValue123 1],
    .call (.resolve "CountSequenceValue2") [explicitCallSiteSequenceValue123 2],
    .call (.resolve "CountSequenceValue2") [explicitCallSiteSequenceValueLeftNested],
    .call (.resolve "CountSequenceValue2") [explicitCallSiteSequenceValueRightNested]
  ]

-- PARENTHESES GROUP SYNTAX (September 2026). The C# parser erases every
-- redundant group, so the source `CountSequenceValue2(((1, 2, 3)))` reaches
-- Lean as `.call … [.capture [1, 2, 3]]`; the nested single captures built here
-- (`explicitCallSiteSequenceValue123 1/2`) are host-AST shapes that evaluate to
-- the very same value `(1, 2, 3)`. CountSequenceValue1 (flat collecting)
-- receives ONE argument and collects it exactly (count 1), and
-- CountSequenceValue2 (a sequence-value pattern) opens the argument's VALUE
-- one level (count 3) — there is no written-slot view for a group depth to
-- change, at any depth. Non-unary structure is preserved: `((1, 2), 3)` and
-- `(1, (2, 3))` count 2.
def sequenceValueCollectingParameterIgnoresRedundantCallSiteGrouping : Bool :=
  match runFlat (.algorithmExpr explicitCallSiteSequenceValueMatrixRoot) with
  | EvalOutcome.ok [1, 1, 3, 3, 3, 2, 2] => true
  | _ => false

#guard sequenceValueCollectingParameterIgnoresRedundantCallSiteGrouping

-- A nested pattern `[(*values)]` opens two REAL boundaries of two kinds: the
-- argument must be a one-element LIST whose element is a SEQUENCE. A sequence
-- argument is never a list, so `(1, 2, 3)` is the outer list pattern's kind
-- mismatch at every host-built capture depth, while the one-element list
-- `[(1, 2, 3)]` supplies the outer level and its sequence element the inner one.
def nestedSequenceValueCollectingParameterOpensOneRealBoundaryPerLevel : Bool :=
  let root (argument : KatLang.Expr) : Algorithm :=
    algPrivate [] [] [
      ("CountSequenceValue3", explicitCallSiteSequenceValueCountSequenceValue3Alg)
    ] [.call (.resolve "CountSequenceValue3") [argument]]
  let rejects (depth : Nat) : Bool :=
    match runResult (.algorithmExpr (root (explicitCallSiteSequenceValue123 depth))) with
    | EvalOutcome.error err => innermostIsAnyTypeMismatch err
    | _ => false
  let listOpens : Bool :=
    match runFlat (.algorithmExpr (root (.listLiteral [explicitCallSiteSequenceValue123 0]))) with
    | EvalOutcome.ok [3] => true
    | _ => false
  rejects 0 && rejects 1 && rejects 2 && listOpens

#guard nestedSequenceValueCollectingParameterOpensOneRealBoundaryPerLevel

def explicitPropertyReferenceSequenceValueRoot : Algorithm :=
  algPrivate [] [] [
    ("Inner", alg [] [] [] [explicitCallSiteSequenceValue123 0]),
    ("CountSequenceValue2", explicitCallSiteSequenceValueCountSequenceValue2Alg)
  ] [
    .call (.resolve "CountSequenceValue2") [.resolve "Inner"],
    .call (.resolve "CountSequenceValue2") [.capture [.resolve "Inner"]],
    .call (.resolve "CountSequenceValue2") [.capture [.capture [.resolve "Inner"]]]
  ]

-- A property reference opens through the pattern (count 3), and a host-built
-- single capture around it (`capture [Inner]` — the source `(Inner)` IS
-- `Inner` after parsing) is the very same value with the very same binding
-- (count 3 at every depth): grouping is never a written level.
def explicitPropertyReferenceGroupingIsErased : Bool :=
  match runFlat (.algorithmExpr explicitPropertyReferenceSequenceValueRoot) with
  | EvalOutcome.ok [3, 3, 3] => true
  | _ => false

#guard explicitPropertyReferenceGroupingIsErased

-- Test 4: Ambiguous ordinary-dot lexical fallback via opens (error case)
-- Two opens both export G → ambiguousOpen error
def libA : Algorithm :=
  alg [] [] [publicProp "G" (alg ["x"] [] [] [.binary .add (.param "x") (.num 1)])] []

def libB : Algorithm :=
  alg [] [] [publicProp "G" (alg ["x"] [] [] [.binary .add (.param "x") (.num 2)])] []

def caller4 : Algorithm :=
  alg [] [.algorithmExpr libA, .algorithmExpr libB] [] [
    .dotCall (.algorithmExpr (alg [] [] [] [.num 5])) "G" none
  ]

def test4 : Bool :=
  let rec isAmbiguousG : Error -> Bool
    | .withContext _ inner => isAmbiguousG inner
    | .ambiguousOpen name _ => name == "G"
    | _ => false
  match runResult (.algorithmExpr caller4) with
  | EvalOutcome.error err => isAmbiguousG err
  | _ => false

#guard test4
-- EXPECTED: Expect.error (Error.ambiguousOpen "G" [...])
#eval runResult (.algorithmExpr caller4)

-- Open resolution regressions
--------------------------------------------------------------------------------

def openPrivateHeadLib : Algorithm :=
  alg [] []
    [ publicProp "X" (alg [] [] [] [.num 1])
    , privateProp "Hidden" (alg [] [] [] [.num 2])
    , privateProp "PrivateSub" (alg [] [] [publicProp "Y" (alg [] [] [] [.num 3])] [])
    ]
    []

-- Models the surface form:
--   open Lib
--   Lib = { ... }
-- where the open appears first and `Lib` is defined later in the same body.
def openPrivateHeadLaterRoot : Algorithm :=
  algPrivate [] [.resolve "Lib"] [("Lib", openPrivateHeadLib)] [.resolve "X"]

def openPrivateHeadLaterWorks : Bool :=
  match runFlat (.algorithmExpr openPrivateHeadLaterRoot) with
  | EvalOutcome.ok [1] => true
  | _ => false

#guard openPrivateHeadLaterWorks

def openDoesNotExposePrivateMemberRoot : Algorithm :=
  algPrivate [] [.resolve "Lib"] [("Lib", openPrivateHeadLib)] [.resolve "Hidden"]

def openDoesNotExposePrivateMember : Bool :=
  match runResult (.algorithmExpr openDoesNotExposePrivateMemberRoot) with
  | EvalOutcome.error err => innermostIsUnknownName "Hidden" err
  | _ => false

#guard openDoesNotExposePrivateMember

def openMissingHeadRoot : Algorithm :=
  alg [] [.resolve "Missing"] [] [.resolve "X"]

def openMissingHeadStillErrors : Bool :=
  match runResult (.algorithmExpr openMissingHeadRoot) with
  | EvalOutcome.error err =>
      hasContext "while resolving open: Missing" err
      && innermostIsUnknownName "Missing" err
  | _ => false

#guard openMissingHeadStillErrors

def openBuiltinTargetRoot : Algorithm :=
  alg [] [.resolve "if"] [] [.resolve "X"]

def openBuiltinTargetStillIllegal : Bool :=
  match runResult (.algorithmExpr openBuiltinTargetRoot) with
  | EvalOutcome.error err =>
      hasContext "while resolving open: if" err
      && innermostIsIllegalInOpen "builtin 'if'" err
  | _ => false

#guard openBuiltinTargetStillIllegal

def openQualifiedPrivatePathRoot : Algorithm :=
  algPrivate [] [.dotCall (.resolve "Lib") "PrivateSub" none] [("Lib", openPrivateHeadLib)] [.resolve "Y"]

def openQualifiedPrivatePathStillRestricted : Bool :=
  match runResult (.algorithmExpr openQualifiedPrivatePathRoot) with
  | EvalOutcome.error err =>
      hasContext "while resolving open: Lib.PrivateSub" err
      && innermostIsNotPublicProperty "Lib" "PrivateSub" err
  | _ => false

#guard openQualifiedPrivatePathStillRestricted

def publicWrapperPrivateHelperAlg : Algorithm :=
  alg ["Candidate"] [] [
    privateLocalProp "Step" (.localCapturedAncestorParams ["Candidate"])
      (alg [] [] [] [.binary .add (.param "Candidate") (.num 1)])
  ] [.resolve "Step"]

def publicWrapperPrivateHelperApi : Algorithm :=
  alg ["N"] [] [] [
    .call (.resolve "PrivateHelper") [.param "N"]
  ]

def publicWrapperPrivateHelperLib : Algorithm :=
  alg [] [] [
    privateProp "PrivateHelper" publicWrapperPrivateHelperAlg,
    publicProp "PublicApi" publicWrapperPrivateHelperApi
  ] []

def publicWrapperPrivateHelperOpenRoot : Algorithm :=
  alg [] [.algorithmExpr publicWrapperPrivateHelperLib] [] [
    .call (.resolve "PublicApi") [.num 5]
  ]

def publicWrapperPrivateHelperImportsPublicApi : Bool :=
  match runFlat (.algorithmExpr publicWrapperPrivateHelperOpenRoot) with
  | EvalOutcome.ok [6] => true
  | _ => false

#guard publicWrapperPrivateHelperImportsPublicApi

def publicWrapperPrivateHelperHiddenRoot : Algorithm :=
  alg [] [.algorithmExpr publicWrapperPrivateHelperLib] [] [
    .call (.resolve "PrivateHelper") [.num 5]
  ]

def publicWrapperPrivateHelperKeepsPrivateHelperHidden : Bool :=
  match runResult (.algorithmExpr publicWrapperPrivateHelperHiddenRoot) with
  | EvalOutcome.error err => innermostIsUnknownName "PrivateHelper" err
  | _ => false

#guard publicWrapperPrivateHelperKeepsPrivateHelperHidden

def openedMemberBuiltinIfAlg : Algorithm :=
  alg ["x"] [] [] [
    .call (.resolve "if") [
      .compare .gt (.param "x") (.num 0),
      .num 1,
      .num 0
    ]
  ]

def openedMemberBuiltinIfVec : Algorithm :=
  alg [] [] [publicProp "Test" openedMemberBuiltinIfAlg] []

def openedMemberBuiltinIfRoot : Algorithm :=
  algPrivate [] [.resolve "Vec"] [("Vec", openedMemberBuiltinIfVec)] [
    .call (.resolve "Test") [.num 35]
  ]

def openedMemberBuiltinIfWorks : Bool :=
  match runFlat (.algorithmExpr openedMemberBuiltinIfRoot) with
  | EvalOutcome.ok [1] => true
  | _ => false

#guard openedMemberBuiltinIfWorks

def openedMemberBuiltinSumVec : Algorithm :=
  alg [] [] [publicProp "SumPair" (alg ["x", "y"] [] [] [
    .dotCall (.capture [.param "x", .param "y"]) "sum" none
  ])] []

def openedMemberBuiltinSumRoot : Algorithm :=
  algPrivate [] [.resolve "Vec"] [("Vec", openedMemberBuiltinSumVec)] [
    .call (.resolve "SumPair") [.num 3, .num 4]
  ]

def openedMemberBuiltinSumWorks : Bool :=
  match runFlat (.algorithmExpr openedMemberBuiltinSumRoot) with
  | EvalOutcome.ok [7] => true
  | _ => false

#guard openedMemberBuiltinSumWorks

def inlineOpenedMemberBuiltinSumVec : Algorithm :=
  alg [] [] [publicProp "SumPair" (alg ["x", "y"] [] [] [
    .dotCall (.capture [.param "x", .param "y"]) "sum" none
  ])] []

def inlineOpenedMemberBuiltinSumRoot : Algorithm :=
  alg [] [.algorithmExpr inlineOpenedMemberBuiltinSumVec] [] [
    .call (.resolve "SumPair") [.num 3, .num 4]
  ]

def inlineOpenedMemberBuiltinSumWorks : Bool :=
  match runFlat (.algorithmExpr inlineOpenedMemberBuiltinSumRoot) with
  | EvalOutcome.ok [7] => true
  | _ => false

#guard inlineOpenedMemberBuiltinSumWorks

def inlineOpenedMemberBuiltinSumShadowVec : Algorithm :=
  alg [] [] [publicProp "Use" (alg [] [] [] [
    .dotCall (.capture [.num 1, .num 2]) "sum" none
  ])] []

def inlineOpenedMemberBuiltinSumShadowRoot : Algorithm :=
  algPrivate [] [.algorithmExpr inlineOpenedMemberBuiltinSumShadowVec] [
    ("sum", alg [] [] [] [.num 99])
  ] [.resolve "Use"]

def inlineOpenedMemberBuiltinSumIgnoresOpenerShadow : Bool :=
  match runFlat (.algorithmExpr inlineOpenedMemberBuiltinSumShadowRoot) with
  | EvalOutcome.ok [3] => true
  | _ => false

#guard inlineOpenedMemberBuiltinSumIgnoresOpenerShadow

def openedMemberDefinitionSiteCaptureVec : Algorithm :=
  alg [] [] [
    publicProp "Test" (alg ["x"] [] [] [.binary .add (.resolve "A") (.param "x")])
  ] []

def openedMemberDefinitionSiteCaptureScope : Algorithm :=
  algPrivate [] [.resolve "Vec"] [("A", alg [] [] [] [.num 100])] [
    .call (.resolve "Test") [.num 5]
  ]

def openedMemberDefinitionSiteCaptureRoot : Algorithm :=
  algPrivate [] [] [
    ("A", alg [] [] [] [.num 10]),
    ("Vec", openedMemberDefinitionSiteCaptureVec),
    ("Scope", openedMemberDefinitionSiteCaptureScope)
  ] [.resolve "Scope"]

def openedMemberUsesDefinitionSiteNotOpenerSite : Bool :=
  match runFlat (.algorithmExpr openedMemberDefinitionSiteCaptureRoot) with
  | EvalOutcome.ok [15] => true
  | _ => false

#guard openedMemberUsesDefinitionSiteNotOpenerSite

-- Test 5: Structural property takes precedence over ordinary-dot lexical fallback
-- a.G where G(x) = x+1 is structural on receiver, no args → arity mismatch (navigation-only)
-- Even though lexical scope also defines G, structural match takes priority → error, not fallback
def lexicalG : Algorithm :=
  alg ["x"] [] [] [.binary .mul (.param "x") (.num 100)]

def receiver5 : Algorithm :=
  algPrivate [] [] [("G", incAlg)] [.num 5]

def outer5 : Algorithm :=
  algPrivate [] [] [("G", lexicalG)] [
    .dotCall (.algorithmExpr receiver5) "G" none
  ]

def test5a : Bool :=
  match runResult (.algorithmExpr outer5) with
  | EvalOutcome.error err => innermostIsArityMismatch 1 0 err   -- structural G found but arity mismatch (no fallback to lexical)
  | _ => false

#guard test5a
-- EXPECTED: Except.error (arityMismatch 1 0)
#eval runResult (.algorithmExpr outer5)

-- Test 5b: Structural property with explicit args → navigation wins over lexical
-- a.G(5) where structural G(x)=x+1 → 6 (not lexicalG which would give 500)
def test5b : Bool :=
  match runFlat (.algorithmExpr (algPrivate [] [] [("G", lexicalG)] [
    .dotCall (.algorithmExpr receiver5) "G" (some [.num 5])
  ])) with
  | EvalOutcome.ok [6] => true
  | _ => false

#guard test5b
-- EXPECTED: Except.ok [6] (structural incAlg wins, not lexicalG)
#eval runFlat (.algorithmExpr (algPrivate [] [] [("G", lexicalG)] [
    .dotCall (.algorithmExpr receiver5) "G" (some [.num 5])
  ]))


--------------------------------------------------------------------------------
-- Chained dot resolution: property-first / extension-fallback at EVERY level
-- `resolveDotReceiver` navigates an argumentless dot edge used as a RECEIVER
-- through its declared structural members, so `Lib.Sub.Q` reads Sub's own Q
-- before any lexical `Q(x)` is considered. A receiver that lacks the member
-- stays an ordinary dot RESULT and the chain continues by value (`3.A.B` is
-- `B(A(3))`), and the member-accessibility law holds at every level: a
-- declared intermediate member inaccessible from the site (a local-only
-- member outside its owner's activation) or a conditional-branch
-- intermediate member is the structural error, never a fallback. C#: `ChainedDotStructuralPrecedenceTests`.
--------------------------------------------------------------------------------

-- Lib = { public Sub = { public Q = 1 } }
def chainedLibSub : Algorithm :=
  alg [] [] [publicProp "Q" (alg [] [] [] [.num 1])] []

def chainedLib : Algorithm :=
  alg [] [] [publicProp "Sub" chainedLibSub] []

-- Q(x) = 99: the same-named visible extension.
def chainedExtensionQ : Algorithm :=
  alg ["x"] [] [] [.num 99]

-- Lib.Sub.Q with a visible Q(x) = 99: the structural member wins (1), exactly
-- as `Lib.Q` would read Lib's own Q.
def chainedStructuralMemberBeatsExtension : Bool :=
  match runFlat (.algorithmExpr (algPrivate [] [] [
    ("Lib", chainedLib), ("Q", chainedExtensionQ)
  ] [
    .dotCall (.dotCall (.resolve "Lib") "Sub" none) "Q" none
  ])) with
  | EvalOutcome.ok [1] => true
  | _ => false

#guard chainedStructuralMemberBeatsExtension

-- The same edge with the extension declared NEARER than the root (inside the
-- accessing algorithm) still selects the structural member.
def chainedStructuralMemberBeatsNestedExtension : Bool :=
  match runFlat (.algorithmExpr (algPrivate [] [] [
    ("Lib", chainedLib),
    ("Outer", algPrivate [] [] [("Q", chainedExtensionQ)] [
      .dotCall (.dotCall (.resolve "Lib") "Sub" none) "Q" none
    ])
  ] [.resolve "Outer"])) with
  | EvalOutcome.ok [1] => true
  | _ => false

#guard chainedStructuralMemberBeatsNestedExtension

-- A = x + 7, B = x * 5: `3.A.B` is `B(A(3))` and `B(3.A)` -- a value receiver
-- keeps falling back at every level of the chain.
def chainedExtensionA : Algorithm :=
  alg ["x"] [] [] [.binary .add (.param "x") (.num 7)]

def chainedExtensionB : Algorithm :=
  alg ["x"] [] [] [.binary .mul (.param "x") (.num 5)]

def chainedExtensionFallbackComposes : Bool :=
  match runFlat (.algorithmExpr (algPrivate [] [] [
    ("A", chainedExtensionA), ("B", chainedExtensionB)
  ] [
    .dotCall (.dotCall (.num 3) "A" none) "B" none,
    .call (.resolve "B") [.call (.resolve "A") [.num 3]],
    .call (.resolve "B") [.dotCall (.num 3) "A" none]
  ])) with
  | EvalOutcome.ok [50, 50, 50] => true
  | _ => false

#guard chainedExtensionFallbackComposes

-- A = { public B = { public C = { public D = 7 } } } with a lexical D(x) = 93:
-- `A.B.C.D` traverses the accessible members at every level.
def chainedDeepC : Algorithm :=
  alg [] [] [publicProp "D" (alg [] [] [] [.num 7])] []

def chainedDeepB : Algorithm :=
  alg [] [] [publicProp "C" chainedDeepC] []

def chainedDeepA : Algorithm :=
  alg [] [] [publicProp "B" chainedDeepB] []

def chainedNestedStructuralMembers : Bool :=
  match runFlat (.algorithmExpr (algPrivate [] [] [
    ("A", chainedDeepA), ("D", alg ["x"] [] [] [.num 93])
  ] [
    .dotCall (.dotCall (.dotCall (.resolve "A") "B" none) "C" none) "D" none
  ])) with
  | EvalOutcome.ok [7] => true
  | _ => false

#guard chainedNestedStructuralMembers

-- Structural access ignores `public` (but not exposure) at every level: a
-- PRIVATE intermediate `Sub` is still navigated.
def chainedPrivateLib : Algorithm :=
  alg [] [] [privateProp "Sub" chainedLibSub] []

def chainedPrivateIntermediateIsReachable : Bool :=
  match runFlat (.algorithmExpr (algPrivate [] [] [
    ("Lib", chainedPrivateLib), ("Q", chainedExtensionQ)
  ] [
    .dotCall (.dotCall (.resolve "Lib") "Sub" none) "Q" none
  ])) with
  | EvalOutcome.ok [1] => true
  | _ => false

#guard chainedPrivateIntermediateIsReachable

-- G(x) = { public Sub = { public Q = 1, x }, 0 } with Sub local-only (it reads
-- the captured x) and Q(v) = 99 visible: `G.Sub.Q` is the structural
-- localOnlyProperty error at Sub -- exactly what `G.Sub` reports -- never the
-- extension call.
def chainedLocalOnlySub : Algorithm :=
  alg [] [] [publicProp "Q" (alg [] [] [] [.num 1])] [.param "x"]

def chainedLocalOnlyG : Algorithm :=
  alg ["x"] [] [publicLocalProp "Sub" (.localCapturedAncestorParams ["x"]) chainedLocalOnlySub] [.num 0]

def chainedLocalOnlyIntermediateIsAnError : Bool :=
  match runResult (.algorithmExpr (algPrivate [] [] [
    ("G", chainedLocalOnlyG), ("Q", chainedExtensionQ)
  ] [
    .dotCall (.dotCall (.resolve "G") "Sub" none) "Q" none
  ])) with
  | EvalOutcome.error err => innermostIsLocalOnlyProperty "G" "Sub" (.localCapturedAncestorParams ["x"]) err
  | _ => false

#guard chainedLocalOnlyIntermediateIsAnError

-- A member defined only inside conditional branches is equally an error at an
-- intermediate level: C(0) = { public Q = { public R = 1 }, 0 }, C(1) = 2,
-- R(v) = 99, then `C.Q.R` reports the conditional local-only error at Q.
def chainedConditionalBranchBody : Algorithm :=
  alg [] [] [publicProp "Q" (alg [] [] [publicProp "R" (alg [] [] [] [.num 1])] [])] [.num 0]

def chainedConditionalC : Algorithm :=
  Algorithm.conditional none [] [
    { pattern := .litInt 0, body := chainedConditionalBranchBody },
    { pattern := .litInt 1, body := alg [] [] [] [.num 2] }
  ]

def chainedConditionalIntermediateIsAnError : Bool :=
  match runResult (.algorithmExpr (algPrivate [] [] [
    ("C", chainedConditionalC), ("R", alg ["v"] [] [] [.num 99])
  ] [
    .dotCall (.dotCall (.resolve "C") "Q" none) "R" none
  ])) with
  | EvalOutcome.error err => innermostIsLocalOnlyProperty "C" "Q" .localConditional err
  | _ => false

#guard chainedConditionalIntermediateIsAnError

-- The `.string` intrinsic over a chained STRUCTURAL receiver reads the member's
-- value: Lib = { public Sub = { 7 } }, `Lib.Sub.string` is "7".
def chainedStringLib : Algorithm :=
  alg [] [] [publicProp "Sub" (alg [] [] [] [.num 7])] []

def chainedStringIntrinsicReadsMemberValue : Bool :=
  match runResult (.algorithmExpr (algPrivate [] [] [("Lib", chainedStringLib)] [
    .dotCall (.dotCall (.resolve "Lib") "Sub" none) "string" none
  ])) with
  | EvalOutcome.ok (.str "7") => true
  | _ => false

#guard chainedStringIntrinsicReadsMemberValue

-- Lib = { public Sub = { public Q = 1, 5 } }, Q(x) = x * 10.
def chainedValueLib : Algorithm :=
  alg [] [] [publicProp "Sub" (alg [] [] [publicProp "Q" (alg [] [] [] [.num 1])] [.num 5])] []

def chainedTimesTenQ : Algorithm :=
  alg ["x"] [] [] [.binary .mul (.param "x") (.num 10)]

-- A hand-built CAPTURE over the chain (the C# parser keeps a capture layer only
-- around a bare name, so this is the model-level twin of `(Obj).V`): a capture
-- is a VALUE, never algorithm identity, so the
-- extension call over Sub's value (5) is selected -- 50.
def chainedCaptureReceiverFallsBack : Bool :=
  match runFlat (.algorithmExpr (algPrivate [] [] [
    ("Lib", chainedValueLib), ("Q", chainedTimesTenQ)
  ] [
    .dotCall (.capture [.dotCall (.resolve "Lib") "Sub" none]) "Q" none
  ])) with
  | EvalOutcome.ok [50] => true
  | _ => false

#guard chainedCaptureReceiverFallsBack

-- `Lib.Sub().Q`: an argument-bearing edge is a CALL, hence a value -- 50 again.
def chainedExplicitCallReceiverIsAValue : Bool :=
  match runFlat (.algorithmExpr (algPrivate [] [] [
    ("Lib", chainedValueLib), ("Q", chainedTimesTenQ)
  ] [
    .dotCall (.dotCall (.resolve "Lib") "Sub" (some [])) "Q" none
  ])) with
  | EvalOutcome.ok [50] => true
  | _ => false

#guard chainedExplicitCallReceiverIsAValue

-- Lib = { public Sub = { public Q(y) = y + 1 } }, Q(x) = 99: `Lib.Sub.Q(5)`
-- calls the STRUCTURAL member directly (no receiver injection) -- 6.
def chainedArgsLib : Algorithm :=
  alg [] [] [publicProp "Sub" (alg [] [] [
    publicProp "Q" (alg ["y"] [] [] [.binary .add (.param "y") (.num 1)])
  ] [])] []

def chainedArgumentBearingEdgeCallsStructuralMember : Bool :=
  match runFlat (.algorithmExpr (algPrivate [] [] [
    ("Lib", chainedArgsLib), ("Q", chainedExtensionQ)
  ] [
    .dotCall (.dotCall (.resolve "Lib") "Sub" none) "Q" (some [.num 5])
  ])) with
  | EvalOutcome.ok [6] => true
  | _ => false

#guard chainedArgumentBearingEdgeCallsStructuralMember

-- Lib = { public Sub = { 5 } }, F(a, b) = a * 100 + b: when structural lookup
-- does not apply, the free-call/dot-call law is untouched -- `Lib.Sub.F(2)` is
-- `F(Lib.Sub, 2)` (502 both ways).
def chainedFreeCallLawHolds : Bool :=
  match runFlat (.algorithmExpr (algPrivate [] [] [
    ("Lib", alg [] [] [publicProp "Sub" (alg [] [] [] [.num 5])] []),
    ("F", alg ["a", "b"] [] [] [
      .binary .add (.binary .mul (.param "a") (.num 100)) (.param "b")])
  ] [
    .dotCall (.dotCall (.resolve "Lib") "Sub" none) "F" (some [.num 2]),
    .call (.resolve "F") [.dotCall (.resolve "Lib") "Sub" none, .num 2]
  ])) with
  | EvalOutcome.ok [502, 502] => true
  | _ => false

#guard chainedFreeCallLawHolds

end KatLangTests
