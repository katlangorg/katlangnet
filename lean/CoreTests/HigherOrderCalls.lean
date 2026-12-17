import KatLang
import CoreTests.Common

namespace KatLangTests
open KatLang (alg algWithParameters algWithParameterPatterns algPrivate privateProp publicProp privateLocalProp publicLocalProp runFlat runResult Algorithm Error Result PropExposure EvalOutcome)

-- Test 6: Numbers.count as algorithm argument to Repeat
-- repeat(Step(init), Numbers.count) where Numbers = [10,20,30]
-- step(x) = x + 1, init = 0, count = Numbers.count = 3
-- Result: 0 → 1 → 2 → 3
open KatLang (resolve param num)

def numbersAlg : Algorithm :=
  alg [] [] [] [.num 10, .num 20, .num 30]

-- step: single-param algorithm that adds 1
def stepAlg : Algorithm :=
  alg ["x"] [] [] [.binary .add (.param "x") (.num 1)]

-- Root algorithm that calls repeat(Step(init), Numbers.count)
def repeatArityRoot : Algorithm :=
  algPrivate [] [] [("Numbers", numbersAlg), ("Step", stepAlg)] [
    .call (resolve "repeat") [.call (resolve "Step") [.num 0], .dotCall (resolve "Numbers") "count" none]
  ]

def test6 : Bool :=
  match runFlat (.algorithmExpr repeatArityRoot) with
  | EvalOutcome.ok [3] => true
  | _ => false

#guard test6
-- EXPECTED: Except.ok [3] (step applied 3 times: 0→1→2→3)
#eval runFlat (.algorithmExpr repeatArityRoot)

-- Test 7: Numbers.count as Repeat count (comprehensive)
-- Uses 6 output expressions to verify correct count
def numbersAlg7 : Algorithm :=
  alg [] [] [] [.num 3, .num 5, .num 9, .num 1, .num 0, .num 6]

def testAlg7 : Algorithm :=
  algPrivate [] [] [("Numbers", numbersAlg7), ("Inc", alg ["x"] [] [] [.binary .add (.param "x") (.num 1)])] [
    .call (resolve "repeat") [
        .call (resolve "Inc") [.num 0],              -- step: increment, init: 0
        .dotCall (resolve "Numbers") "count" none    -- count: 6
      ]
  ]

def test7 : Bool :=
  match runFlat (.algorithmExpr testAlg7) with
  | EvalOutcome.ok [6] => true
  | _ => false

#guard test7
-- EXPECTED: Except.ok [6] (step applied 6 times: 0→1→2→3→4→5→6)
#eval runFlat (.algorithmExpr testAlg7)

-- Test 8: 0-param structural property used as Algorithm argument
-- a.X in algorithm position where X has 0 params, returns 42
def xAlg : Algorithm :=
  alg [] [] [] [.num 42]

def receiver8 : Algorithm :=
  algPrivate [] [] [("X", xAlg)] []

-- Use Atoms to force evaluation of the arg algorithm
def test8 : Bool :=
  match runFlat (.call (.resolve "atoms") [.dotCall (.algorithmExpr receiver8) "X" none]) with
  | EvalOutcome.ok [42] => true
  | _ => false

#guard test8
#eval runFlat (.call (.resolve "atoms") [.dotCall (.algorithmExpr receiver8) "X" none])

-- Test 9: Structural property with params, no args → arity mismatch (navigation-only)
-- a.Inc where Inc(x) = x + 1, no args → error
def incAlg9 : Algorithm :=
  alg ["x"] [] [] [.binary .add (.param "x") (.num 1)]

def receiver9 : Algorithm :=
  algPrivate [] [] [("Inc", incAlg9)] [.num 5]

def test9a : Bool :=
  match runResult (.dotCall (.algorithmExpr receiver9) "Inc" none) with
  | EvalOutcome.error err => innermostIsArityMismatch 1 0 err   -- Inc expects 1 arg, got 0
  | _ => false

#guard test9a
#eval runResult (.dotCall (.algorithmExpr receiver9) "Inc" none)

-- Test 9b: Structural property with explicit args → direct binding
-- a.Inc(5) where Inc(x) = x + 1 → 6
def test9b : Bool :=
  match runFlat (.dotCall (.algorithmExpr receiver9) "Inc" (some [.num 5])) with
  | EvalOutcome.ok [6] => true
  | _ => false

#guard test9b
#eval runFlat (.dotCall (.algorithmExpr receiver9) "Inc" (some [.num 5]))

-- Test 10: dotCall with args (a.X(extra)) passed as builtin argument (navigation-only)
-- Repeat(step, a.Count(bias), init)
-- a has Count(b) = 2 + b, bias = 1 → count = 3
-- step(x) = x + 10, init = 0 → 0→10→20→30
-- Note: Count takes 1 param; no receiver injection in navigation-only semantics
def countAlg : Algorithm :=
  alg ["b"] [] [] [.binary .add (.num 2) (.param "b")]

def receiver10 : Algorithm :=
  algPrivate [] [] [("Count", countAlg)] [.num 99]

def test10 : Bool :=
  match runFlat (.algorithmExpr (algPrivate [] [] [("R", receiver10), ("Add10", alg ["x"] [] [] [.binary .add (.param "x") (.num 10)])] [
    .call (resolve "repeat") [
        .call (resolve "Add10") [.num 0],                 -- step, init
        .dotCall (resolve "R") "Count" (some [.num 1])    -- count: R.Count(1) = 3
      ]
  ])) with
  | EvalOutcome.ok [30] => true
  | _ => false

#guard test10
#eval runFlat (.algorithmExpr (algPrivate [] [] [("R", receiver10), ("Add10", alg ["x"] [] [] [.binary .add (.param "x") (.num 10)])] [
  .call (resolve "repeat") [
      .call (resolve "Add10") [.num 0],
      .dotCall (resolve "R") "Count" (some [.num 1])
    ]
]))

-- Test 11: dotCall none syntax for count in Repeat argument position
-- repeat(Add(0, 0), Numbers.count) where Numbers.count is encoded as .dotCall
-- Numbers = [3,5,9,1,0,6] → count = 6
-- Add(a,sum) = (a+1, sum + Numbers[a])
-- Result: sum of all Numbers = 3+5+9+1+0+6 = 24, extracted via index 1
def numbersAlg11 : Algorithm :=
  alg [] [] [] [.num 3, .num 5, .num 9, .num 1, .num 0, .num 6]

def addAlg11 : Algorithm :=
  alg ["a", "sum"] [] [] [
    .binary .add (.param "a") (.num 1),
    .binary .add (.param "sum") (.index (resolve "Numbers") [.param "a"])
  ]

def testAlg11 : Algorithm :=
  algPrivate [] [] [("Numbers", numbersAlg11), ("Add", addAlg11)] [
    .index
      (.call (resolve "repeat") [
          .call (resolve "Add") [.num 0, .num 0],
          .dotCall (resolve "Numbers") "count" none      -- ← no-arg dotCall
        ])
      [.num 1]
  ]

def test11 : Bool :=
  match runFlat (.algorithmExpr testAlg11) with
  | EvalOutcome.ok [24] => true
  | _ => false

#guard test11
-- EXPECTED: Except.ok [24]
#eval runFlat (.algorithmExpr testAlg11)

-- Test 12: dotCall count as Repeat count (simple increment)
-- Same as Test 7 but with dotCall none syntax
-- Numbers has 3 outputs → count = 3, step(x) = x + 1, init = 0 → 3
def numbersAlg12 : Algorithm :=
  alg [] [] [] [.num 10, .num 20, .num 30]

def testAlg12 : Algorithm :=
  algPrivate [] [] [("Numbers", numbersAlg12), ("Inc", alg ["x"] [] [] [.binary .add (.param "x") (.num 1)])] [
    .call (resolve "repeat") [
        .call (resolve "Inc") [.num 0],               -- step, init
        .dotCall (resolve "Numbers") "count" none     -- ← no-arg dotCall
      ]
  ]

def test12 : Bool :=
  match runFlat (.algorithmExpr testAlg12) with
  | EvalOutcome.ok [3] => true
  | _ => false

#guard test12
-- EXPECTED: Except.ok [3]
#eval runFlat (.algorithmExpr testAlg12)

-- Regression: recursive dot-call arguments bind both value and algorithm views,
-- but builtin argument preparation must use the current parameter value when it
-- exists. Otherwise atoms(values) re-enters list.skip(1) while list is computing.
-- `atoms` now traverses list values directly (issue #136); the explicit spread
-- (`rest = list.skip(1)*`) is kept because a sequence-shaped recursion
-- argument is what exercises the current-value binding — mirroring the C#
-- regression test.
def recursiveDotCallListAlg : Algorithm :=
  alg [] [] [] [
    .call (resolve "atoms") [.param "values"]
  ]

def recursiveDotCallRestAlg : Algorithm :=
  alg [] [] [] [
    .sequenceSpread (.dotCall (resolve "list") "skip" (some [.num 1]))
  ]

-- `list` reads the ancestor-owned parameter `values` (and `rest` reads `list`), so
-- both are local-only: the front end classifies them so, and the per-run
-- zero-argument property cache keys a local-only property by its binding
-- context. Declaring them exported would cache `list` once for the whole run and
-- make the recursion below read the OUTER call's list forever.
def recursiveDotCallReduceCollectionAlg : Algorithm :=
  alg ["values"] [] [
    privateLocalProp "list" (.localCapturedAncestorParams ["values"]) recursiveDotCallListAlg,
    privateLocalProp "rest" (.localCapturedAncestorParams ["values"]) recursiveDotCallRestAlg
  ] [
    .call (resolve "if") [
      .compare .le (.dotCall (resolve "list") "count" none) (.num 1),
      resolve "list",
      .dotCall (resolve "rest") "reduceCollection" none
    ]
  ]

def recursiveDotCallRoot : Algorithm :=
  algPrivate [] [] [("reduceCollection", recursiveDotCallReduceCollectionAlg)] [
    .call (resolve "reduceCollection") [
      .capture [.num 1, .num 2, .num 3, .num 4]
    ]
  ]

def test12a : Bool :=
  match runFlat (.algorithmExpr recursiveDotCallRoot) with
  | EvalOutcome.ok [4] => true
  | _ => false

#guard test12a

-- Test 13: named multi-output receiver no longer exposes arity
def arityRemovedRoot13 : Algorithm :=
  algPrivate [] [] [("Data", alg [] [] [] [.num 1, .num 7])] [
    .dotCall (resolve "Data") "arity" none
  ]

def test13 : Bool :=
  match runResult (.algorithmExpr arityRemovedRoot13) with
  | EvalOutcome.error err => innermostIsUnknownName "arity" err
  | _ => false

#guard test13
#eval runResult (.algorithmExpr arityRemovedRoot13)

-- Test 14: inline sequence-value receiver no longer exposes arity
def test14 : Bool :=
  match runResult (.dotCall (.capture [.num 1, .num 7]) "arity" none) with
  | EvalOutcome.error err => innermostIsUnknownName "arity" err
  | _ => false

#guard test14
#eval runResult (.dotCall (.capture [.num 1, .num 7]) "arity" none)

-- Test 14a: extra sequence-value receiver layer no longer exposes arity
def test14a : Bool :=
  match runResult (.dotCall (.capture [.capture [.num 1, .num 7]]) "arity" none) with
  | EvalOutcome.error err => innermostIsUnknownName "arity" err
  | _ => false

#guard test14a
#eval runResult (.dotCall (.capture [.capture [.num 1, .num 7]]) "arity" none)

-- Test 14b: count still works for named, inline, and nested sequence-value receivers
def countReceiverRoot14b : Algorithm :=
  algPrivate [] [] [("Data", alg [] [] [] [.num 1, .num 7])] [
    .dotCall (resolve "Data") "count" none,
    .dotCall (.capture [.num 1, .num 7]) "count" none,
    .dotCall (.capture [.capture [.num 1, .num 7]]) "count" none
  ]

def test14b : Bool :=
  match runFlat (.algorithmExpr countReceiverRoot14b) with
  | EvalOutcome.ok [2, 2, 2] => true
  | _ => false

#guard test14b
#eval runFlat (.algorithmExpr countReceiverRoot14b)

-- Test 14d: old length intrinsic name is no longer recognized
def test14d : Bool :=
  match runResult (.dotCall (.capture [.num 1, .num 2]) "length" none) with
  | EvalOutcome.error err => innermostIsUnknownName "length" err
  | _ => false

#guard test14d
#eval runResult (.dotCall (.capture [.num 1, .num 2]) "length" none)

-- Test 15: user-defined higher-order call keeps eager value ABI
-- ApplyTwice(f, x) = f(f(x)); passing Inc as an algorithm argument should work.
def incAlg15 : Algorithm :=
  alg ["x"] [] [] [.binary .add (.param "x") (.num 1)]

def applyTwiceAlg15 : Algorithm :=
  alg ["f", "x"] [] [] [
    .call (.param "f") [
      .call (.param "f") [.param "x"]
    ]
  ]

def test15 : Bool :=
  match runFlat (.algorithmExpr (algPrivate [] [] [("Inc", incAlg15), ("ApplyTwice", applyTwiceAlg15)] [
    .call (resolve "ApplyTwice") [resolve "Inc", .num 10]
  ])) with
  | EvalOutcome.ok [12] => true
  | _ => false

#guard test15
#eval runFlat (.algorithmExpr (algPrivate [] [] [("Inc", incAlg15), ("ApplyTwice", applyTwiceAlg15)] [
  .call (resolve "ApplyTwice") [resolve "Inc", .num 10]
]))

-- Test 16: higher-order args preserve flat fixed expression boundaries.
-- UsePair(f, x, y) = f(x) + y; a sequence-value second argument is one argument
-- expression, while a spread of a multi-output value
-- spreads x and y explicitly as separate argument slots.
def usePairAlg16 : Algorithm :=
  alg ["f", "x", "y"] [] [] [
    .binary .add
      (.call (.param "f") [.param "x"])
      (.param "y")
  ]

def pairArg16 : Algorithm :=
  alg [] [] [] [.num 10, .num 20]

-- Source: `UsePair(Inc, Pair)` where Pair = 10, 20 — the named property's
-- sequence value is ONE argument expression.
def test16SequenceValueArgDoesNotUnpack : Bool :=
  match runResult (.algorithmExpr (algPrivate [] []
    [("Inc", incAlg15), ("UsePair", usePairAlg16), ("Pair", pairArg16)] [
    .call (resolve "UsePair") [resolve "Inc", resolve "Pair"]
  ])) with
  | EvalOutcome.error err => innermostIsArityMismatch 3 2 err
  | _ => false

#guard test16SequenceValueArgDoesNotUnpack

-- Source: `UsePair(Inc, Pair*)` where Pair = 10, 20. The spread
-- `Pair*` spreads the pair's two values into the x and y argument slots:
-- Inc(10) + 20 = 31.
def test16SpreadSpreadsValues : Bool :=
  match runFlat (.algorithmExpr (algPrivate [] []
    [("Inc", incAlg15), ("UsePair", usePairAlg16), ("Pair", pairArg16)] [
    .call (resolve "UsePair") [resolve "Inc", sequenceSpread (resolve "Pair")]
  ])) with
  | EvalOutcome.ok [31] => true
  | _ => false

#guard test16SpreadSpreadsValues
#eval runFlat (.algorithmExpr (algPrivate [] []
  [("Inc", incAlg15), ("UsePair", usePairAlg16), ("Pair", pairArg16)] [
  .call (resolve "UsePair") [resolve "Inc", sequenceSpread (resolve "Pair")]
]))

-- Test 16a: ordinary dot-call fallback preserves receiver as one argument boundary.
def dotCallBoundaryAddAlg16a : Algorithm :=
  alg ["a", "b"] [] [] [
    .binary .add (.param "a") (.param "b")
  ]

def dotCallBoundaryPairReceiverAlg16a : Algorithm :=
  alg [] [] [] [.num 3, .num 7]

def dotCallBoundaryNormalCallsStillWork16a : Bool :=
  match runFlat (.algorithmExpr (algPrivate [] [] [("F", dotCallBoundaryAddAlg16a)] [
    .call (resolve "F") [.num 3, .num 7]
  ])) with
  | EvalOutcome.ok [10] => true
  | _ => false

#guard dotCallBoundaryNormalCallsStillWork16a

def dotCallBoundarySequenceValueDirectCallDoesNotUnpack16a : Bool :=
  match runResult (.algorithmExpr (algPrivate [] [] [("F", dotCallBoundaryAddAlg16a)] [
    .call (resolve "F") [.algorithmExpr dotCallBoundaryPairReceiverAlg16a]
  ])) with
  | EvalOutcome.error err => innermostIsArityMismatch 2 1 err
  | _ => false

#guard dotCallBoundarySequenceValueDirectCallDoesNotUnpack16a

def dotCallBoundaryScalarReceiverStillWorks16a : Bool :=
  match runFlat (.algorithmExpr (algPrivate [] [] [("F", dotCallBoundaryAddAlg16a)] [
    .dotCall (.num 3) "F" (some [.num 7])
  ])) with
  | EvalOutcome.ok [10] => true
  | _ => false

#guard dotCallBoundaryScalarReceiverStillWorks16a

def dotCallBoundaryMultiOutputReceiverNoArgsFails16a : Bool :=
  match runResult (.algorithmExpr (algPrivate [] [] [("F", dotCallBoundaryAddAlg16a)] [
    .dotCall (.algorithmExpr dotCallBoundaryPairReceiverAlg16a) "F" none
  ])) with
  | EvalOutcome.error err => innermostIsArityMismatch 2 1 err
  | _ => false

#guard dotCallBoundaryMultiOutputReceiverNoArgsFails16a

def dotCallBoundaryMultiOutputReceiverEmptyArgsFails16a : Bool :=
  match runResult (.algorithmExpr (algPrivate [] [] [("F", dotCallBoundaryAddAlg16a)] [
    .dotCall (.algorithmExpr dotCallBoundaryPairReceiverAlg16a) "F" (some [])
  ])) with
  | EvalOutcome.error err => innermostIsArityMismatch 2 1 err
  | _ => false

#guard dotCallBoundaryMultiOutputReceiverEmptyArgsFails16a

def dotCallBoundaryCountedPathDoesNotSpread16a : Bool :=
  match runResult (.algorithmExpr (algPrivate [] [] [("F", dotCallBoundaryAddAlg16a)] [
    .dotCall
      (.dotCall (.algorithmExpr dotCallBoundaryPairReceiverAlg16a) "F" none)
      "count"
      none
  ])) with
  | EvalOutcome.error err => innermostIsArityMismatch 2 1 err
  | _ => false

#guard dotCallBoundaryCountedPathDoesNotSpread16a

def dotCallBoundarySequenceValueReceiverAlg16a : Algorithm :=
  alg ["x"] [] [] [.param "x"]

def dotCallBoundaryOneParamGetsSequenceValueReceiver16a : Bool :=
  match runResult (.algorithmExpr (algPrivate [] [] [("G", dotCallBoundarySequenceValueReceiverAlg16a)] [
    .dotCall (.algorithmExpr dotCallBoundaryPairReceiverAlg16a) "G" none
  ])) with
  | EvalOutcome.ok (.sequenceValue [.atom 3, .atom 7]) => true
  | _ => false

#guard dotCallBoundaryOneParamGetsSequenceValueReceiver16a

def dotCallBoundaryFinalExplicitSequenceValueArgDoesNotUnpack16a : Bool :=
  let hAlg := alg ["a", "b", "c"] [] [] [
    .binary .add
      (.binary .add (.param "a") (.param "b"))
      (.param "c")
  ]
  match runResult (.algorithmExpr (algPrivate [] [] [("H", hAlg)] [
    .dotCall (.num 3) "H" (some [
      .capture [.num 4, .num 5]
    ])
  ])) with
  | EvalOutcome.error err => innermostIsArityMismatch 3 2 err
  | _ => false

#guard dotCallBoundaryFinalExplicitSequenceValueArgDoesNotUnpack16a

def dotCallBoundarySequenceSpreadSpreadsExtraArgs16a : Bool :=
  let hAlg := alg ["a", "b", "c"] [] [] [
    .binary .add
      (.binary .add (.param "a") (.param "b"))
      (.param "c")
  ]
  match runFlat (.algorithmExpr (algPrivate [] [] [("H", hAlg)] [
    .dotCall (.num 3) "H" (some [
      sequenceSpread (.capture [.num 4, .num 5])
    ])
  ])) with
  | EvalOutcome.ok [12] => true
  | _ => false

#guard dotCallBoundarySequenceSpreadSpreadsExtraArgs16a

def flatFixedIssue101PairAlg : Algorithm :=
  alg [] [] [] [.num 10, .num 20]

def flatFixedIssue101SequenceValuePairAlg : Algorithm :=
  alg [] [] [] [.algorithmExpr flatFixedIssue101PairAlg]

def flatFixedIssue101AddAlg : Algorithm :=
  alg ["x", "y"] [] [] [.binary .add (.param "x") (.param "y")]

def flatFixedIssue101UseAlg : Algorithm :=
  alg ["a", "b", "c"] [] [] [
    .binary .add
      (.binary .add (.param "a") (.param "b"))
      (.param "c")
  ]

def flatFixedIssue101PairDoesNotUnpack : Bool :=
  match runResult (.algorithmExpr (algPrivate [] [] [("Pair", flatFixedIssue101PairAlg), ("Add", flatFixedIssue101AddAlg)] [
    .call (resolve "Add") [resolve "Pair"]
  ])) with
  | EvalOutcome.error err => innermostIsArityMismatch 2 1 err
  | _ => false

#guard flatFixedIssue101PairDoesNotUnpack

def flatFixedIssue101AtomsDoesNotSpread : Bool :=
  match runResult (.algorithmExpr (algPrivate [] [] [("Pair", flatFixedIssue101SequenceValuePairAlg), ("Add", flatFixedIssue101AddAlg)] [
    .call (resolve "Add") [.dotCall (resolve "Pair") "atoms" none]
  ])) with
  | EvalOutcome.error err => innermostIsArityMismatch 2 1 err
  | _ => false

#guard flatFixedIssue101AtomsDoesNotSpread

def flatFixedIssue101SeparateArgsWork : Bool :=
  match runFlat (.algorithmExpr (algPrivate [] [] [("Add", flatFixedIssue101AddAlg)] [
    .call (resolve "Add") [.num 10, .num 20]
  ])) with
  | EvalOutcome.ok [30] => true
  | _ => false

#guard flatFixedIssue101SeparateArgsWork

def flatFixedIssue101ExplicitIndexingWorks : Bool :=
  match runFlat (.algorithmExpr (algPrivate [] [] [("Pair", flatFixedIssue101PairAlg), ("Add", flatFixedIssue101AddAlg)] [
    .call (resolve "Add") [
      .index (resolve "Pair") [.num 0],
      .index (resolve "Pair") [.num 1]
    ]
  ])) with
  | EvalOutcome.ok [30] => true
  | _ => false

#guard flatFixedIssue101ExplicitIndexingWorks

def flatFixedIssue101MixedPrefixDoesNotUnpack : Bool :=
  match runResult (.algorithmExpr (algPrivate [] [] [("Tail", alg [] [] [] [.num 2, .num 3]), ("Use", flatFixedIssue101UseAlg)] [
    .call (resolve "Use") [.num 1, resolve "Tail"]
  ])) with
  | EvalOutcome.error err => innermostIsArityMismatch 3 2 err
  | _ => false

#guard flatFixedIssue101MixedPrefixDoesNotUnpack

-- Source `Use(1, Tail*)`: a plain leading argument `1` followed by `Tail*`
-- which spreads Tail's items 2, 3. Three call arguments → 1 + 2 + 3 = 6.
def flatFixedIssue101SequenceSpreadSpreadsArgs : Bool :=
  match runFlat (.algorithmExpr (algPrivate [] [] [("Tail", alg [] [] [] [.num 2, .num 3]), ("Use", flatFixedIssue101UseAlg)] [
    .call (resolve "Use") [.num 1, sequenceSpread (resolve "Tail")]
  ])) with
  | EvalOutcome.ok [6] => true
  | _ => false

#guard flatFixedIssue101SequenceSpreadSpreadsArgs

def collectingParameterForwardingCountItemAlg : Algorithm :=
  algWithParameters [
    { name := "values", kind := .collecting },
    { name := "item", kind := .normal }
  ] [] [] [
    .dotCall
      (.dotCall (.param "values") "filter" (some [
        .algorithmExpr (alg ["value"] [] [] [
          .compare .eq (.param "value") (.param "item")
        ])
      ]))
      "count"
      none
  ]

-- Forwarding a collected list into another collecting callable is explicit list
-- spread (`CountItem(values*, candidate)`): spread(collect(xs)) = xs, so the
-- callee re-collects exactly the caller's items.
def collectingParameterForwardingModeFreqsExpr : KatLang.Expr :=
  .dotCall
    (.dotCall (.param "values") "distinct" none)
    "map"
    (some [
      .algorithmExpr (alg ["candidate"] [] [] [
        .call (resolve "CountItem") [sequenceSpread (.param "values"), .param "candidate"]
      ])
    ])

def collectingParameterForwardingDirectUseAlg : Algorithm :=
  algWithParameters [{ name := "values", kind := .collecting }] [] [] [
    .call (resolve "CountItem") [sequenceSpread (.param "values"), .num 1]
  ]

def collectingParameterForwardingDirectCall : Bool :=
  match runFlat (.algorithmExpr (algPrivate [] [] [
    ("CountItem", collectingParameterForwardingCountItemAlg),
    ("Use", collectingParameterForwardingDirectUseAlg)
  ] [
    .call (resolve "Use") [sequenceSpread (sequenceItems [.num 1, .num 1, .num 2, .num 4, .num 4])]
  ])) with
  | EvalOutcome.ok [2] => true
  | _ => false

#guard collectingParameterForwardingDirectCall

def collectingParameterForwardingFreqsAlg : Algorithm :=
  algWithParameters [{ name := "values", kind := .collecting }] [] [] [
    collectingParameterForwardingModeFreqsExpr
  ]

def collectingParameterForwardingCallbackBody : Bool :=
  match runFlat (.algorithmExpr (algPrivate [] [] [
    ("CountItem", collectingParameterForwardingCountItemAlg),
    ("Mode", collectingParameterForwardingFreqsAlg)
  ] [
    .call (resolve "Mode") [sequenceSpread (sequenceItems [.num 1, .num 1, .num 2, .num 4, .num 4])]
  ])) with
  | EvalOutcome.ok [2, 1, 2] => true
  | _ => false

#guard collectingParameterForwardingCallbackBody

-- `Freqs` reads the owner's `values` and `MaxFreq` reads `Freqs`, so both are LOCAL-ONLY, as the
-- front end classifies them. (EXPORTED-DETACHED, November 2026: the evaluator enforces the flag — a
-- capturing property left `exported` is evaluated detached and its read of `values` is refused.)
def collectingParameterForwardingModeAlg : Algorithm :=
  algWithParameters [{ name := "values", kind := .collecting }] [] [
    privateLocalProp "Freqs" (.localCapturedAncestorParams ["values"]) (alg [] [] [] [collectingParameterForwardingModeFreqsExpr]),
    privateLocalProp "MaxFreq" (.localCapturedAncestorParams ["values"]) (alg [] [] [] [.dotCall (resolve "Freqs") "max" none])
  ] [
    .dotCall
      (.dotCall (.param "values") "distinct" none)
      "filter"
      (some [
        .algorithmExpr (alg ["candidate"] [] [] [
          .compare .eq
            (.call (resolve "CountItem") [sequenceSpread (.param "values"), .param "candidate"])
            (resolve "MaxFreq")
        ])
      ])
  ]

def collectingParameterForwardingFullMode : Bool :=
  match runFlat (.algorithmExpr (algPrivate [] [] [
    ("CountItem", collectingParameterForwardingCountItemAlg),
    ("Mode", collectingParameterForwardingModeAlg)
  ] [
    .call (resolve "Mode") [sequenceSpread (sequenceItems [.num 1, .num 1, .num 2, .num 4, .num 4])]
  ])) with
  | EvalOutcome.ok [1, 4] => true
  | _ => false

#guard collectingParameterForwardingFullMode

def collectingParameterForwardingNonVariadicCollectAlg : Algorithm :=
  alg ["list"] [] [] [.dotCall (.param "list") "count" none]

def collectingParameterForwardingNonVariadicUseAlg : Algorithm :=
  algWithParameters [{ name := "values", kind := .collecting }] [] [] [
    .call (resolve "Collect") [.param "values"]
  ]

-- Passing the collected list WITHOUT spread passes one list argument: `Collect(values)`
-- binds the fixed parameter to the collected list, and `list.count` opens it
-- (the ForwardAsOne shape).
def collectingParameterForwardingNonVariadicCalleeConsumesCollectedList : Bool :=
  match runFlat (.algorithmExpr (algPrivate [] [] [
    ("Collect", collectingParameterForwardingNonVariadicCollectAlg),
    ("Use", collectingParameterForwardingNonVariadicUseAlg)
  ] [
    .call (resolve "Use") [sequenceSpread (sequenceItems [.num 10, .num 20, .num 30])]
  ])) with
  | EvalOutcome.ok [3] => true
  | _ => false

#guard collectingParameterForwardingNonVariadicCalleeConsumesCollectedList

def collectingParameterForwardingCountSequenceValueAlg : Algorithm :=
  algWithParameterPatterns [
    .sequenceValue [.capture { name := "values", kind := .collecting }]
  ] [] [] [.dotCall (.param "values") "count" none]

def collectingParameterForwardingSequenceValueUseAlg : Algorithm :=
  algWithParameters [{ name := "values", kind := .collecting }] [] [] [
    .call (resolve "CountSequenceValue") [.param "values"]
  ]

-- A bare-forwarded collected LIST is one list value: the LIST pattern callee
-- `CountList([*values])` opens it and reaches the items, while the SEQUENCE
-- pattern callee `CountSequenceValue((*values))` rejects it as its kind mismatch —
-- a structural pattern opens only its own kind (September 2026; formerly the
-- sequence pattern opened lists too). Re-spreading into a sequence,
-- `CountSequenceValue((values*))`, reaches the items through the sequence pattern.
def collectingParameterForwardingSequenceValueVariadicPatternPreservesBehavior : Bool :=
  let countList := algWithParameterPatterns [
    .listValue [.capture { name := "values", kind := .collecting }]
  ] [] [] [.dotCall (.param "values") "count" none]
  let useList := algWithParameters [{ name := "values", kind := .collecting }] [] [] [
    .call (resolve "CountList") [.param "values"]
  ]
  let useSpread := algWithParameters [{ name := "values", kind := .collecting }] [] [] [
    .call (resolve "CountSequenceValue") [.capture [sequenceSpread (.param "values")]]
  ]
  let props := [
    ("CountSequenceValue", collectingParameterForwardingCountSequenceValueAlg),
    ("Use", collectingParameterForwardingSequenceValueUseAlg),
    ("CountList", countList), ("UseList", useList), ("UseSpread", useSpread) ]
  let run (callee : String) :=
    runFlat (.algorithmExpr (algPrivate [] [] props [
      .call (resolve callee) [sequenceSpread (sequenceItems [.num 10, .num 20, .num 30])]
    ]))
  (match run "UseList" with
   | EvalOutcome.ok [3] => true
   | _ => false) &&
  (match run "UseSpread" with
   | EvalOutcome.ok [3] => true
   | _ => false) &&
  (match run "Use" with
   | EvalOutcome.error err => innermostIsAnyTypeMismatch err
   | _ => false)

#guard collectingParameterForwardingSequenceValueVariadicPatternPreservesBehavior

def collectingParameterForwardingSequenceValueHistoryArg : KatLang.Expr :=
  .capture [.num 1, .num 2, .num 3]

def collectingParameterForwardingFindNextAlg : Algorithm :=
  algWithParameters [
    { name := "history", kind := .collecting },
    { name := "pre1", kind := .normal },
    { name := "pre2", kind := .normal }
  ] [] [] [
    .binary .add
      (.binary .add (.dotCall (.param "history") "count" none) (.param "pre1"))
      (.param "pre2")
  ]

def collectingParameterForwardingSequenceValueStepAlg : Algorithm :=
  algWithParameterPatterns [
    .sequenceValue [.capture { name := "history", kind := .collecting }],
    .capture { name := "pre2", kind := .normal },
    .capture { name := "pre1", kind := .normal }
  ] [] [] [
    .call (resolve "FindNext") [sequenceSpread (.param "history"), .param "pre1", .param "pre2"]
  ]

def collectingParameterForwardingSequenceValueVariadicCaptureSpreadsCompatibleSlot : Bool :=
  match runFlat (.algorithmExpr (algPrivate [] [] [
    ("FindNext", collectingParameterForwardingFindNextAlg),
    ("YSStep", collectingParameterForwardingSequenceValueStepAlg)
  ] [
    .call (resolve "YSStep") [collectingParameterForwardingSequenceValueHistoryArg, .num 2, .num 3]
  ])) with
  | EvalOutcome.ok [8] => true
  | _ => false

#guard collectingParameterForwardingSequenceValueVariadicCaptureSpreadsCompatibleSlot

def collectingParameterForwardingCountItemsByOtherNameAlg : Algorithm :=
  algWithParameters [
    { name := "items", kind := .collecting },
    { name := "last", kind := .normal }
  ] [] [] [
    .binary .add (.dotCall (.param "items") "count" none) (.param "last")
  ]

def collectingParameterForwardingSequenceValueHistoryUseOtherNameAlg : Algorithm :=
  algWithParameterPatterns [
    .sequenceValue [.capture { name := "history", kind := .collecting }],
    .capture { name := "last", kind := .normal }
  ] [] [] [
    .call (resolve "CountItems") [sequenceSpread (.param "history"), .param "last"]
  ]

-- Spread forwarding is pure value semantics: the callee's collecting parameter may use any
-- parameter name — there is no name-based or provenance-based special path.
def collectingParameterForwardingSequenceValueCaptureSpreadForwardsUnderAnyName : Bool :=
  match runFlat (.algorithmExpr (algPrivate [] [] [
    ("CountItems", collectingParameterForwardingCountItemsByOtherNameAlg),
    ("Use", collectingParameterForwardingSequenceValueHistoryUseOtherNameAlg)
  ] [
    .call (resolve "Use") [collectingParameterForwardingSequenceValueHistoryArg, .num 7]
  ])) with
  | EvalOutcome.ok [10] => true
  | _ => false

#guard collectingParameterForwardingSequenceValueCaptureSpreadForwardsUnderAnyName

def collectingParameterForwardingSequenceValueHistoryNonVariadicUseAlg : Algorithm :=
  algWithParameterPatterns [
    .sequenceValue [.capture { name := "history", kind := .collecting }],
    .capture { name := "marker", kind := .normal }
  ] [] [] [
    .call (resolve "Collect") [.param "history"]
  ]

def collectingParameterForwardingSequenceValueCaptureForwardsSequenceValue : Bool :=
  match runFlat (.algorithmExpr (algPrivate [] [] [
    ("Collect", collectingParameterForwardingNonVariadicCollectAlg),
    ("Use", collectingParameterForwardingSequenceValueHistoryNonVariadicUseAlg)
  ] [
    .call (resolve "Use") [collectingParameterForwardingSequenceValueHistoryArg, .num 99]
  ])) with
  | EvalOutcome.ok [3] => true
  | _ => false

#guard collectingParameterForwardingSequenceValueCaptureForwardsSequenceValue

def collectingParameterForwardingTakeLastAlg : Algorithm :=
  algWithParameters [
    { name := "first", kind := .collecting },
    { name := "last", kind := .normal }
  ] [] [] [
    .dotCall (.param "first") "count" none
  ]

def collectingParameterForwardingSequenceValueHistoryTakeLastUseAlg : Algorithm :=
  algWithParameterPatterns [
    .sequenceValue [.capture { name := "history", kind := .collecting }],
    .capture { name := "marker", kind := .normal }
  ] [] [] [
    .call (resolve "TakeLast") [.num 0, .param "history"]
  ]

def collectingParameterForwardingSequenceValueCaptureOnlyExpandsInTargetVariadicSlot : Bool :=
  match runFlat (.algorithmExpr (algPrivate [] [] [
    ("TakeLast", collectingParameterForwardingTakeLastAlg),
    ("Use", collectingParameterForwardingSequenceValueHistoryTakeLastUseAlg)
  ] [
    .call (resolve "Use") [collectingParameterForwardingSequenceValueHistoryArg, .num 99]
  ])) with
  | EvalOutcome.ok [1] => true
  | _ => false

#guard collectingParameterForwardingSequenceValueCaptureOnlyExpandsInTargetVariadicSlot

def collectingParameterForwardingSequenceValueLoopStepAlg : Algorithm :=
  algWithParameterPatterns [
    .sequenceValue [.capture { name := "history", kind := .collecting }],
    .capture { name := "pre2", kind := .normal },
    .capture { name := "pre1", kind := .normal }
  ] [] [] [
    .call (resolve "FindNext") [sequenceSpread (.param "history"), .param "pre1", .param "pre2"],
    .param "pre1",
    .param "pre2"
  ]

def collectingParameterForwardingLoopStepSequenceValueCaptureSpreadsCompatibleSlot : Bool :=
  match runFlat (.algorithmExpr (algPrivate [] [] [
    ("FindNext", collectingParameterForwardingFindNextAlg),
    ("YSStep", collectingParameterForwardingSequenceValueLoopStepAlg)
  ] [
    .index
      (.dotCall (.call (resolve "YSStep") [collectingParameterForwardingSequenceValueHistoryArg, .num 2, .num 3]) "repeat" (some [.num 1]))
      [.num 0]
  ])) with
  | EvalOutcome.ok [8] => true
  | _ => false

#guard collectingParameterForwardingLoopStepSequenceValueCaptureSpreadsCompatibleSlot

def flatFixedIssue101NestedSequenceValueBoundaryPreserved : Bool :=
  match runResult (.algorithmExpr (algPrivate [] [] [("A", alg [] [] [] [.num 1, .capture [.num 2, .num 3]])] [
    resolve "A"
  ])) with
  | EvalOutcome.ok (.sequenceValue [.atom 1, .sequenceValue [.atom 2, .atom 3]]) => true
  | _ => false

#guard flatFixedIssue101NestedSequenceValueBoundaryPreserved

def flatFixedIssue101ExplicitOuterBodyGroupingEquivalent : Bool :=
  match runResult (.algorithmExpr (algPrivate [] [] [("A", alg [] [] [] [.capture [.num 1, .capture [.num 2, .num 3]]])] [
    resolve "A"
  ])) with
  | EvalOutcome.ok (.sequenceValue [.atom 1, .sequenceValue [.atom 2, .atom 3]]) => true
  | _ => false

#guard flatFixedIssue101ExplicitOuterBodyGroupingEquivalent

-- Internal value shaped like sequence-value source `(1, (2, 3)*)`: a leading `1`
-- combined with a spread of the sequence value (2, 3), whose items 2 and
-- 3 are flattened by the spread.
def flatFixedIssue101SequenceSpreadFlattensNestedBlock : Bool :=
  match runFlat (.algorithmExpr (algPrivate [] [] [("A", alg [] [] [] [.sequenceConstruct (.num 1) (sequenceSpread (.capture [.num 2, .num 3]))])] [
    resolve "A"
  ])) with
  | EvalOutcome.ok [1, 2, 3] => true
  | _ => false

#guard flatFixedIssue101SequenceSpreadFlattensNestedBlock

def flatFixedIssue101DotReceiverDoesNotUnpack : Bool :=
  match runResult (.algorithmExpr (algPrivate [] [] [("Pair", flatFixedIssue101PairAlg), ("Add", flatFixedIssue101AddAlg)] [
    .dotCall (resolve "Pair") "Add" none
  ])) with
  | EvalOutcome.error err => innermostIsArityMismatch 2 1 err
  | _ => false

#guard flatFixedIssue101DotReceiverDoesNotUnpack

def flatFixedIssue101SequenceSpreadDotReceiverDoesNotUnpack : Bool :=
  match runResult (.algorithmExpr (algPrivate [] [] [("Pair", flatFixedIssue101PairAlg), ("Add", flatFixedIssue101AddAlg)] [
    .dotCall (sequenceSpreadReceiver (resolve "Pair")) "Add" none
  ])) with
  | EvalOutcome.error err => innermostIsArityMismatch 2 1 err
  | _ => false

#guard flatFixedIssue101SequenceSpreadDotReceiverDoesNotUnpack

def dotCallBoundarySequenceBuiltinsStillExpand16a : Bool :=
  match runFlat (.algorithmExpr (alg [] [] [] [
    .dotCall (.algorithmExpr dotCallBoundaryPairReceiverAlg16a) "sum" none,
    .dotCall (.algorithmExpr dotCallBoundaryPairReceiverAlg16a) "count" none,
    .dotCall (.algorithmExpr dotCallBoundaryPairReceiverAlg16a) "first" none,
    .dotCall (.algorithmExpr dotCallBoundaryPairReceiverAlg16a) "last" none
  ])) with
  | EvalOutcome.ok [10, 2, 3, 7] => true
  | _ => false

#guard dotCallBoundarySequenceBuiltinsStillExpand16a

-- Test 17: extra higher-order args are not silently ignored
-- TakeFunc(f) called with two algorithm args should raise arity mismatch.
def takeFuncAlg17 : Algorithm :=
  alg ["f"] [] [] [.num 0]

def test17 : Bool :=
  match runResult (.algorithmExpr (algPrivate [] [] [("Inc", incAlg15), ("TakeFunc", takeFuncAlg17)] [
    .call (resolve "TakeFunc") [resolve "Inc", resolve "Inc"]
  ])) with
  | EvalOutcome.error err => innermostIsArityMismatch 1 2 err
  | _ => false

#guard test17
#eval runResult (.algorithmExpr (algPrivate [] [] [("Inc", incAlg15), ("TakeFunc", takeFuncAlg17)] [
  .call (resolve "TakeFunc") [resolve "Inc", resolve "Inc"]
]))

-- Test 18: structural property calls share higher-order binding semantics
-- Receiver.ApplyTwice(Inc, 10) should bind Inc's supplied cell, invoked through its
-- CALLABLE projection, and return 12.
def receiver18 : Algorithm :=
  algPrivate [] [] [("ApplyTwice", applyTwiceAlg15)] []

def outer18 : Algorithm :=
  algPrivate [] [] [("Inc", incAlg15), ("Receiver", receiver18)] [
    .dotCall (resolve "Receiver") "ApplyTwice" (some [resolve "Inc", .num 10])
  ]

def test18 : Bool :=
  match runFlat (.algorithmExpr outer18) with
  | EvalOutcome.ok [12] => true
  | _ => false

#guard test18
#eval runFlat (.algorithmExpr outer18)

-- Test 19: an inline algorithm block ALWAYS provides its contained Algorithm
-- on the algorithm channel, regardless of parameter/declaration/output count —
-- `{42}` is as much an Algorithm as `{a + 1}`. Reading the bound parameter as
-- a value still observes the block's value; calling it invokes the algorithm.
-- (A capture, by contrast, never crosses: see captureSuppressesCallableIdentity.)
def constSevenAlg19 : Algorithm :=
  alg [] [] [] [.num 7]

def twoValueAlg19 : Algorithm :=
  alg [] [] [] [.num 1, .num 2]

def readInlineArgAlg19 : Algorithm :=
  alg ["f"] [] [] [
    .param "f"
  ]

def callInlineArgAlg19 : Algorithm :=
  alg ["f"] [] [] [
    .call (.param "f") []
  ]

def test19 : Bool :=
  match runFlat (.algorithmExpr (algPrivate [] [] [("Apply", readInlineArgAlg19)] [
    .call (resolve "Apply") [.algorithmExpr constSevenAlg19]
  ])) with
  | EvalOutcome.ok [7] => true
  | _ => false

#guard test19
#eval runFlat (.algorithmExpr (algPrivate [] [] [("Apply", readInlineArgAlg19)] [
  .call (resolve "Apply") [.algorithmExpr constSevenAlg19]
]))

-- `Call0({7})`: the zero-parameter inline block crosses the higher-order
-- boundary and `f()` invokes it — exactly like a named zero-parameter
-- property (`Call0(Const)`).
def test19SingleOutputBlockCrossesHigherOrderBoundary : Bool :=
  match runFlat (.algorithmExpr (algPrivate [] [] [("Apply", callInlineArgAlg19)] [
    .call (resolve "Apply") [.algorithmExpr constSevenAlg19]
  ])) with
  | EvalOutcome.ok [7] => true
  | _ => false

#guard test19SingleOutputBlockCrossesHigherOrderBoundary
#eval runFlat (.algorithmExpr (algPrivate [] [] [("Apply", callInlineArgAlg19)] [
  .call (resolve "Apply") [.algorithmExpr constSevenAlg19]
]))

def test19MultiOutput : Bool :=
  match runFlat (.algorithmExpr (algPrivate [] [] [("Apply", readInlineArgAlg19)] [
    .call (resolve "Apply") [.algorithmExpr twoValueAlg19]
  ])) with
  | EvalOutcome.ok [1, 2] => true
  | _ => false

#guard test19MultiOutput
#eval runFlat (.algorithmExpr (algPrivate [] [] [("Apply", readInlineArgAlg19)] [
  .call (resolve "Apply") [.algorithmExpr twoValueAlg19]
]))

-- Multi-output blocks cross identically: output count never gates algorithm
-- identity, and `f()` emits the block algorithm's two outputs.
def test19MultiOutputBlockCrossesHigherOrderBoundary : Bool :=
  match runFlat (.algorithmExpr (algPrivate [] [] [("Apply", callInlineArgAlg19)] [
    .call (resolve "Apply") [.algorithmExpr twoValueAlg19]
  ])) with
  | EvalOutcome.ok [1, 2] => true
  | _ => false

#guard test19MultiOutputBlockCrossesHigherOrderBoundary
#eval runFlat (.algorithmExpr (algPrivate [] [] [("Apply", callInlineArgAlg19)] [
  .call (resolve "Apply") [.algorithmExpr twoValueAlg19]
]))

-- Test 19a: same-name clause-group elaboration classifies a sole plain-binder
-- clause as an ordinary algorithm, not a conditional.
def applyClauseBody19a : Algorithm :=
  alg [] [] [] [
    .call (.param "f") [.param "x"]
  ]

def applyClauseAlg19a : Algorithm :=
  Algorithm.elaborateClauseGroup [{
    pattern := KatLang.Pattern.sequenceValue [KatLang.Pattern.bind "x", KatLang.Pattern.bind "f"]
    body := applyClauseBody19a
  }]

def test19aShape : Bool :=
  match applyClauseAlg19a with
  | .mk _ [.capture { name := "x", kind := .normal }, .capture { name := "f", kind := .normal }] _ _ _ _ => true
  | _ => false

#guard test19aShape

def test19aRun : Bool :=
  match runFlat (.algorithmExpr (algPrivate [] [] [("Inc", incAlg15), ("Apply", applyClauseAlg19a)] [
    .call (resolve "Apply") [.num 9, resolve "Inc"]
  ])) with
  | EvalOutcome.ok [10] => true
  | _ => false

#guard test19aRun

def idClauseAlg19a : Algorithm :=
  Algorithm.elaborateClauseGroup [{
    pattern := KatLang.Pattern.bind "x"
    body := alg [] [] [] [.param "x"]
  }]

def test19aSingleBinderShape : Bool :=
  match Algorithm.elaborateClauseGroup [{
      pattern := KatLang.Pattern.bind "x"
      body := alg [] [] [] [.param "x"]
    }] with
  | .mk _ [.capture { name := "x", kind := .normal }] _ _ _ _ => true
  | _ => false

#guard test19aSingleBinderShape

def test19aSingleBinderRun : Bool :=
  match runFlat (.algorithmExpr (algPrivate [] [] [("Id", idClauseAlg19a)] [
    .call (resolve "Id") [.num 7]
  ])) with
  | EvalOutcome.ok [7] => true
  | _ => false

#guard test19aSingleBinderRun

def fallbackClauseAlg19a : Algorithm :=
  Algorithm.elaborateClauseGroup [
    {
      pattern := KatLang.Pattern.litInt 0
      body := alg [] [] [] [.num 0]
    },
    {
      pattern := KatLang.Pattern.bind "x"
      body := alg [] [] [] [.num 1]
    }
  ]

def test19aMultiClauseShape : Bool :=
  match fallbackClauseAlg19a with
  | .conditional _ _ [_, _] _ => true
  | _ => false

#guard test19aMultiClauseShape

def test19aMultiClauseRun : Bool :=
  match runFlat (.algorithmExpr (algPrivate [] [] [("F", fallbackClauseAlg19a)] [
    .call (resolve "F") [.num 2]
  ])) with
  | EvalOutcome.ok [1] => true
  | _ => false

#guard test19aMultiClauseRun

def test19aLiteralPatternIsConditional : Bool :=
  match Algorithm.elaborateClauseGroup [{
      pattern := KatLang.Pattern.litInt 1
      body := alg [] [] [] [.num 42]
    }] with
  | .conditional _ _ [_] _ => true
  | _ => false

#guard test19aLiteralPatternIsConditional

def test19aSequenceValuePatternIsOrdinaryStructuredParameter : Bool :=
  match Algorithm.elaborateClauseGroup [{
      pattern := KatLang.Pattern.sequenceValue [
        KatLang.Pattern.bind "x",
        KatLang.Pattern.sequenceValue [KatLang.Pattern.bind "acc", KatLang.Pattern.bind "counter"]
      ]
      body := alg [] [] [] [.param "x"]
    }] with
  | .mk _ [.capture { name := "x", kind := .normal }, .sequenceValue [.capture { name := "acc", kind := .normal }, .capture { name := "counter", kind := .normal }]] _ _ _ _ => true
  | _ => false

#guard test19aSequenceValuePatternIsOrdinaryStructuredParameter

def repeatedFlatClauseAlg : Algorithm :=
  Algorithm.elaborateClauseGroup [{
    pattern := KatLang.Pattern.sequenceValue [
      KatLang.Pattern.bind "x",
      KatLang.Pattern.bind "x"
    ]
    body := alg [] [] [] [.param "x"]
  }]

def repeatedFlatClauseEqualArgumentsMatch : Bool :=
  match runFlat (.algorithmExpr (algPrivate [] [] [("F", repeatedFlatClauseAlg)] [
    .call (resolve "F") [.num 1, .num 1]
  ])) with
  | EvalOutcome.ok [1] => true
  | _ => false

#guard repeatedFlatClauseEqualArgumentsMatch

def repeatedFlatClauseUnequalArgumentsFail : Bool :=
  match runResult (.algorithmExpr (algPrivate [] [] [("F", repeatedFlatClauseAlg)] [
    .call (resolve "F") [.num 1, .num 2]
  ])) with
  | EvalOutcome.error err => innermostIsBadArity err
  | _ => false

#guard repeatedFlatClauseUnequalArgumentsFail

def repeatedSequenceValueClauseAlg : Algorithm :=
  Algorithm.elaborateClauseGroup [{
    pattern := KatLang.Pattern.sequenceValue [
      KatLang.Pattern.sequenceValue [
        KatLang.Pattern.bind "x",
        KatLang.Pattern.bind "x"
      ]
    ]
    body := alg [] [] [] [.param "x"]
  }]

def repeatedSequenceValueClauseMatchesOnlyEqualItems : Bool :=
  let equalCall :=
    runFlat (.algorithmExpr (algPrivate [] [] [("F", repeatedSequenceValueClauseAlg)] [
      .call (resolve "F") [
        .capture [.num 1, .num 1]
      ]
    ]))
  let unequalCall :=
    runResult (.algorithmExpr (algPrivate [] [] [("F", repeatedSequenceValueClauseAlg)] [
      .call (resolve "F") [
        .capture [.num 1, .num 2]
      ]
    ]))
  match equalCall, unequalCall with
  | EvalOutcome.ok [1], EvalOutcome.error err => innermostIsBadArity err
  | _, _ => false

#guard repeatedSequenceValueClauseMatchesOnlyEqualItems

-- `F(x, [x]) = x`: the name repeats across a nested ONE-ELEMENT LIST pattern (the
-- one-element structural pattern; a one-item sequence pattern `(x)` is invalid).
def repeatedAcrossNestedClauseAlg : Algorithm :=
  Algorithm.elaborateClauseGroup [{
    pattern := KatLang.Pattern.sequenceValue [
      KatLang.Pattern.bind "x",
      KatLang.Pattern.listValue [KatLang.Pattern.bind "x"]
    ]
    body := alg [] [] [] [.param "x"]
  }]

def repeatedAcrossNestedClauseMatchesOnlyEqualItems : Bool :=
  let equalCall :=
    runFlat (.algorithmExpr (algPrivate [] [] [("F", repeatedAcrossNestedClauseAlg)] [
      .call (resolve "F") [
        .num 1,
        .listLiteral [.num 1]
      ]
    ]))
  let unequalCall :=
    runResult (.algorithmExpr (algPrivate [] [] [("F", repeatedAcrossNestedClauseAlg)] [
      .call (resolve "F") [
        .num 1,
        .listLiteral [.num 2]
      ]
    ]))
  match equalCall, unequalCall with
  | EvalOutcome.ok [1], EvalOutcome.error err => innermostIsBadArity err
  | _, _ => false

#guard repeatedAcrossNestedClauseMatchesOnlyEqualItems

-- Model-C inspecting patterns visit the written head left to right. Each repeated
-- contribution is demanded and checked immediately; the first failure or conflict
-- stops later patterns. Collector allocation alone does not demand its elements.
def precedenceCap (name : String) : KatLang.ParameterPattern := .capture { name := name }

def precedenceColl (name : String) : KatLang.ParameterPattern := .capture { name := name, kind := .collecting }

-- `A = 5` and `B = 5 + 0`: equal values from two distinct callables (a callable-identity
-- conflict, never a value conflict).
def precedenceRun (patterns : List KatLang.ParameterPattern) (output call : KatLang.Expr) : EvalOutcome Result :=
  runResult (.algorithmExpr (algPrivate [] [] [
    ("P", algWithParameterPatterns patterns [] [] [output]),
    ("Bad", alg [] [] [] [.binary .div (.num 1) (.num 0)]),
    ("Inc", alg ["y"] [] [] [.binary .add (.param "y") (.num 1)]),
    ("A", alg [] [] [] [.num 5]),
    ("B", alg [] [] [] [.binary .add (.num 5) (.num 0)])
  ] [call]))

def repeatedNameConflictStopsLaterPatterns : Bool :=
  let pair := KatLang.ParameterPattern.sequenceValue [precedenceCap "a", precedenceCap "b"]
  let callP (args : List KatLang.Expr) : KatLang.Expr := .call (resolve "P") args
  -- P((x, x, (a, b))) with P((1, 2, (7, 8, 9))): the nested (a, b) failure, not the
  -- unequal x; and a scalar there is (a, b)'s kind mismatch, which outranks it too.
  (match precedenceRun [.sequenceValue [precedenceCap "x", precedenceCap "x", pair]] (.param "a")
      (callP [.capture [.num 1, .num 2, .capture [.num 7, .num 8, .num 9]]]) with
   | .error err => innermostIsBadArity err | _ => false) &&
  (match precedenceRun [.sequenceValue [precedenceCap "x", precedenceCap "x", pair]] (.param "a")
      (callP [.capture [.num 1, .num 2, .num 7]]) with
   | .error err => innermostIsBadArity err | _ => false) &&
  -- P(x, x, (a, b)) with P(1, 2, Bad): the argument's retained division by zero.
  (match precedenceRun [precedenceCap "x", precedenceCap "x", pair] (.param "a")
      (callP [.num 1, .num 2, .resolve "Bad"]) with
   | .error err => innermostIsBadArity err | _ => false) &&
  -- P((x, x), (a, b)) with P((1, 2), 7): a conflict INSIDE a nested group is part of
  -- binding that group, so it precedes the later sibling's failure.
  (match precedenceRun [.sequenceValue [precedenceCap "x", precedenceCap "x"], pair] (.param "a")
      (callP [.capture [.num 1, .num 2], .num 7]) with
   | .error err => innermostIsBadArity err | _ => false) &&
  -- Callbacks bind in the same order: map([(1, 2, (7, 8, 9))], P) is (a, b)'s 2 vs 3.
  (match precedenceRun [.sequenceValue [precedenceCap "x", precedenceCap "x", pair]] (.listLiteral [.param "a"])
      (.call (resolve "map") [.listLiteral [.capture [.num 1, .num 2, .capture [.num 7, .num 8, .num 9]]], .resolve "P"]) with
   | .error err => innermostIsBadArity err | _ => false) &&
  -- Equal repeated values still bind: P(x, x, (a, b)) with P(1, 1, (2, 3)) is 3.
  (match precedenceRun [precedenceCap "x", precedenceCap "x", pair] (.param "b")
      (callP [.num 1, .num 1, .capture [.num 2, .num 3]]) with
   | .ok (.atom 3) => true | _ => false)

#guard repeatedNameConflictStopsLaterPatterns

def collectingPatternsInspectInWrittenOrder : Bool :=
  let pair := KatLang.ParameterPattern.sequenceValue [precedenceCap "a", precedenceCap "b"]
  let callP (args : List KatLang.Expr) : KatLang.Expr := .call (resolve "P") args
  -- P(x, x, *r, (a, b)) with P(1, 2, 7): the prefix merges BEFORE the suffix binds.
  (match precedenceRun [precedenceCap "x", precedenceCap "x", precedenceColl "r", pair] (.param "a")
      (callP [.num 1, .num 2, .num 7]) with
   | .error err => innermostIsBadArity err | _ => false) &&
  -- P(x, *r, x, (a, b)) with P(1, 2, 7): the suffix binds before the prefix/suffix merge
  -- (the scalar 7 is (a, b)'s kind mismatch).
  (match precedenceRun [precedenceCap "x", precedenceColl "r", precedenceCap "x", pair] (.param "a")
      (callP [.num 1, .num 2, .num 7]) with
   | .error err => innermostIsBadArity err | _ => false) &&
  -- P(x, *r, x) with P(1, Bad, 2): the collector's values are collected before that merge.
  (match precedenceRun [precedenceCap "x", precedenceColl "r", precedenceCap "x"] (.param "x")
      (callP [.num 1, .resolve "Bad", .num 2]) with
   | .error err => innermostIsBadArity err | _ => false) &&
  -- The counted callback binder: map([(1, 9, 2, (7, 8, 9))], P) with P((x, *m, x, (a, b))).
  (match precedenceRun [.sequenceValue [precedenceCap "x", precedenceColl "m", precedenceCap "x", pair]]
      (.listLiteral [.param "a"])
      (.call (resolve "map") [.listLiteral [.capture [.num 1, .num 9, .num 2, .capture [.num 7, .num 8, .num 9]]], .resolve "P"]) with
   | .error err => innermostIsBadArity err | _ => false)

#guard collectingPatternsInspectInWrittenOrder

def repeatedNameConstraintsRunLeftToRight : Bool :=
  let callP (args : List KatLang.Expr) : KatLang.Expr := .call (resolve "P") args
  let xxff := [precedenceCap "x", precedenceCap "x", precedenceCap "f", precedenceCap "f"]
  let ffxx := [precedenceCap "f", precedenceCap "f", precedenceCap "x", precedenceCap "x"]
  -- P(x, x, f, f) with P(1, 2, A, B): the (f, f) merge runs first — two distinct
  -- callables with equal values are the callable-identity type mismatch...
  (match precedenceRun xxff (.num 0) (callP [.num 1, .num 2, .resolve "A", .resolve "B"]) with
   | .error err => innermostIsBadArity err
   | _ => false) &&
  -- ...and P(f, f, x, x) with P(A, B, 1, 2) reports the unequal x first.
  (match precedenceRun ffxx (.num 0) (callP [.resolve "A", .resolve "B", .num 1, .num 2]) with
   | .error err => innermostIsTypeMismatch "Repeated bind equality requires the same callable identity" err | _ => false) &&
  -- Two references to ONE callable match by identity without any VALUE demand (NEED-04):
  -- `Inc` twice binds f, so the unequal x is the failure in either position.
  (match precedenceRun xxff (.num 0) (callP [.num 1, .num 2, .resolve "Inc", .resolve "Inc"]) with
   | .error err => innermostIsBadArity err | _ => false) &&
  (match precedenceRun ffxx (.num 0) (callP [.resolve "Inc", .resolve "Inc", .num 1, .num 2]) with
   | .error err => innermostIsBadArity err | _ => false)

#guard repeatedNameConstraintsRunLeftToRight

-- Model-C repeated-name compatibility constrains the whole group; NEED-04 (owner decision of
-- 2026-12-16, Option C) projects every occurrence's CALLABLE first. The first occurrence
-- chooses the comparison — one callable identity, or one value — and an occurrence of the
-- other kind is a mixture. Satisfiability is invariant under reordering, while the first
-- incompatible occurrence reached determines the reported failure (owner follow-up,
-- 2026-10-07): for P(f, f, f) = f, (Inc, 5, A) fails in every permutation — with the
-- identity mismatch where Inc and A meet first, and with the mixture where 5 meets a
-- callable first — and so does (A, A, 5), although A computes 5. (A, A, A) and
-- (A(), 5, 5) succeed in every order. No value is demanded from a definition.
def repeatedRun (patterns : List KatLang.ParameterPattern) (output : KatLang.Expr) (args : List KatLang.Expr)
    : EvalOutcome Result :=
  runResult (.algorithmExpr (algPrivate [] [] [
    ("P", algWithParameterPatterns patterns [] [] [output]),
    ("A", alg [] [] [] [.num 5]),
    ("B", alg [] [] [] [.num 6]),
    ("Inc", alg ["y"] [] [] [.binary .add (.param "y") (.num 1)])
  ] [.call (resolve "P") args]))

def repeatedPermutations (a b c : KatLang.Expr) : List (List KatLang.Expr) :=
  [[a, b, c], [a, c, b], [b, a, c], [b, c, a], [c, a, b], [c, b, a]]

def repeatedThreeCaptures : List KatLang.ParameterPattern :=
  [precedenceCap "f", precedenceCap "f", precedenceCap "f"]

/-- The identity mismatch of two different callables in one repeated name. -/
def isIdentityConflict (result : EvalOutcome Result) : Bool :=
  match result with
  | .error err => innermostIsTypeMismatch "Repeated bind equality requires the same callable identity" err
  | _ => false

/-- The value disagreement of a repeated name. -/
def isValueConflict (result : EvalOutcome Result) : Bool :=
  match result with
  | .error err => innermostIsBadArity err
  | _ => false

/-- A callable identity beside a value-only argument in one repeated name, in either order. -/
def isMixedConflict (result : EvalOutcome Result) : Bool :=
  match result with
  | .error err => innermostIsTypeMismatch "Repeated bind equality cannot mix a callable identity with a value" err
  | _ => false

def repeatedNameCompatibilityAndFirstFailure : Bool :=
  let three (args : List KatLang.Expr) := repeatedRun repeatedThreeCaptures (.param "f") args
  let inc : KatLang.Expr := .resolve "Inc"
  let a : KatLang.Expr := .resolve "A"
  let b : KatLang.Expr := .resolve "B"
  let five : KatLang.Expr := .num 5
  let callA : KatLang.Expr := .call (.resolve "A") []
  let binds (result : EvalOutcome Result) : Bool :=
    match result with | .ok (.atom 5) => true | _ => false
  -- (Inc, 5, A): every permutation fails, and Inc's VALUE is never demanded. Where Inc and A
  -- meet first their identities conflict; where 5 meets a callable first it is the mixture.
  isMixedConflict (three [inc, five, a]) && isIdentityConflict (three [inc, a, five]) &&
  isMixedConflict (three [five, inc, a]) && isMixedConflict (three [five, a, inc]) &&
  isIdentityConflict (three [a, inc, five]) && isMixedConflict (three [a, five, inc]) &&
  -- (A, A, 5): a mixture in every permutation, although A computes 5.
  (repeatedPermutations a a five).all (fun args => isMixedConflict (three args)) &&
  -- The homogeneous groups bind in every order: one callable identity throughout, or equal
  -- values throughout (an explicit call supplies a value with no callable identity).
  binds (three [a, a, a]) &&
  (repeatedPermutations callA five five).all (fun args => binds (three args)) &&
  -- (A, B, 5) with A = 5 and B = 6: every permutation fails — by identity where A and B meet
  -- first, by the mixture where 5 meets a callable first. B's value is never compared.
  isIdentityConflict (three [a, b, five]) && isMixedConflict (three [a, five, b]) &&
  isIdentityConflict (three [b, a, five]) && isMixedConflict (three [b, five, a]) &&
  isMixedConflict (three [five, a, b]) && isMixedConflict (three [five, b, a]) &&
  -- Unequal values of a value group are the value conflict, in every order.
  (repeatedPermutations callA five (.call (.resolve "B") [])).all (fun args => isValueConflict (three args)) &&
  -- (A, B, Inc): three different identities — the identity mismatch in every permutation.
  (repeatedPermutations a b inc).all (fun args => isIdentityConflict (three args)) &&
  -- Four occurrences: (A, 5, 5, Inc) fails in every order, by the first incompatibility reached.
  (let four (args : List KatLang.Expr) :=
    repeatedRun [precedenceCap "f", precedenceCap "f", precedenceCap "f", precedenceCap "f"] (.param "f") args
   isIdentityConflict (four [inc, a, five, five]) && isMixedConflict (four [a, five, five, inc]) &&
   isMixedConflict (four [five, inc, five, a]) && isIdentityConflict (four [a, inc, five, five]) &&
   isMixedConflict (four [five, five, five, a]) && binds (four [a, a, a, a])) &&
  -- Across a collector: P(f, *r, f, f) with (Inc, 5, A) around the collected 9 — the same
  -- verdicts as without it (the collector's cell is never inspected).
  (let across (x y z : KatLang.Expr) :=
    repeatedRun [precedenceCap "f", precedenceColl "r", precedenceCap "f", precedenceCap "f"] (.param "f")
      [x, .num 9, y, z]
   isMixedConflict (across inc five a) && isIdentityConflict (across inc a five) &&
   isMixedConflict (across five inc a) && isMixedConflict (across five a inc) &&
   isIdentityConflict (across a inc five) && isMixedConflict (across a five inc) &&
   binds (across a a a) && binds (across five callA five))

#guard repeatedNameCompatibilityAndFirstFailure

-- The one-verdict rule also fixes WHEN a 3+ occurrence name is decided: only once all of
-- its contributions are bound, so which occurrence holds the odd value no longer decides
-- whether a later binding failure is reported first. P(x, x, *m, x, (a, b)) with x
-- repeated across the collector reports the (a, b) failure for both (1, 2, 9, 1, 7) and
-- (1, 1, 9, 2, 7); the counted callback binder does the same.
def repeatedNameConflictStopsAtFirstIncompatibleContribution : Bool :=
  let pair := KatLang.ParameterPattern.sequenceValue [precedenceCap "a", precedenceCap "b"]
  let fixed := [precedenceCap "x", precedenceCap "x", precedenceColl "m", precedenceCap "x", pair]
  let direct (xs : List KatLang.Expr) := repeatedRun fixed (.param "a") xs
  let viaMap (xs : List KatLang.Expr) :=
    runResult (.algorithmExpr (algPrivate [] [] [
      ("P", algWithParameterPatterns [.sequenceValue fixed] [] [] [.listLiteral [.param "a"]])
    ] [.call (resolve "map") [.listLiteral [.capture xs], .resolve "P"]]))
  [[.num 1, .num 2, .num 9, .num 1, .num 7], [.num 1, .num 1, .num 9, .num 2, .num 7]].all (fun xs =>
    (match direct xs with | .error err => innermostIsBadArity err | _ => false) &&
    (match viaMap xs with | .error err => innermostIsBadArity err | _ => false))

#guard repeatedNameConflictStopsAtFirstIncompatibleContribution

-- The two-occurrence cases: (A, A) binds, and so do an explicit call beside its equal value
-- and two plain values; Inc beside A is the identity mismatch in both orders; and a definition
-- beside a plain value is the mixture in both orders, whether it would compute that value
-- (A) or has none (Inc) — (5, Inc) formerly bound the value 5 with Inc's algorithm, a binding
-- neither argument supplied (Q-05), and (A, 5) matched through A's computed value until
-- Option C.
def twoOccurrenceRepeatsKeepThePairwiseRule : Bool :=
  let two (args : List KatLang.Expr) := repeatedRun [precedenceCap "f", precedenceCap "f"] (.param "f") args
  let callA : KatLang.Expr := .call (.resolve "A") []
  isIdentityConflict (two [.resolve "Inc", .resolve "A"]) &&
  isIdentityConflict (two [.resolve "A", .resolve "Inc"]) &&
  (match two [.resolve "A", .resolve "A"] with | .ok (.atom 5) => true | _ => false) &&
  (match two [callA, .num 5] with | .ok (.atom 5) => true | _ => false) &&
  (match two [.num 5, callA] with | .ok (.atom 5) => true | _ => false) &&
  (match two [.num 5, .num 5] with | .ok (.atom 5) => true | _ => false) &&
  isMixedConflict (two [.resolve "A", .num 5]) &&
  isMixedConflict (two [.num 5, .resolve "A"]) &&
  isMixedConflict (two [.resolve "A", callA]) &&
  isMixedConflict (two [callA, .resolve "A"]) &&
  isMixedConflict (two [.num 5, .resolve "Inc"]) &&
  isMixedConflict (two [.resolve "Inc", .num 5])

#guard twoOccurrenceRepeatsKeepThePairwiseRule

-- Equal zero-argument values no longer permit choosing different callables by position.
-- The same declaration is accepted through rebuilt views; distinct declarations reject.
def repeatedCallableIdentityRun (args : List KatLang.Expr) (output : KatLang.Expr)
    : EvalOutcome Result :=
  runResult (.algorithmExpr (algPrivate [] [] [
    ("A", algWithParameters [{ name := "xs", kind := .collecting }] [] [] [.num 5]),
    ("B", algWithParameters [{ name := "xs", kind := .collecting }] [] []
      [.binary .add (.num 5) (.dotCall (.param "xs") "count" none)]),
    ("P", algWithParameterPatterns (args.map fun _ => precedenceCap "f") [] [] [output])
  ] [.call (resolve "P") args]))

def repeatedDistinctCallableIdentitiesReject : Bool :=
  let run (args : List KatLang.Expr) := repeatedCallableIdentityRun args (.call (.param "f") [.num 1])
  let a : KatLang.Expr := .resolve "A"
  let b : KatLang.Expr := .resolve "B"
  let five : KatLang.Expr := .num 5
  isIdentityConflict (run [a, b]) && isIdentityConflict (run [b, a]) &&
  -- Beside the plain value 5 every order still rejects: by identity where A and B meet first,
  -- by the mixture where 5 meets a callable first.
  isIdentityConflict (run [a, b, five]) && isMixedConflict (run [a, five, b]) &&
  isIdentityConflict (run [b, a, five]) && isMixedConflict (run [b, five, a]) &&
  isMixedConflict (run [five, a, b]) && isMixedConflict (run [five, b, a])

#guard repeatedDistinctCallableIdentitiesReject

-- One callable identity throughout binds the first occurrence's own cell, which keeps both
-- of its channels: f reads B's value 5 and f(1) invokes B. A plain 5 anywhere in the group is
-- a mixture — the callable and the value are never combined into one binding.
def repeatedCallableGroupKeepsBothChannels : Bool :=
  let run (args : List KatLang.Expr) :=
    repeatedCallableIdentityRun args (.listLiteral [.param "f", .call (.param "f") [.num 1]])
  let b : KatLang.Expr := .resolve "B"
  [[b, b], [b, b, b]].all (fun args =>
    match run args with
    | .ok (.listValue [.atom 5, .atom 6]) => true
    | _ => false) &&
  (repeatedPermutations b b (.num 5)).all (fun args => isMixedConflict (run args))

#guard repeatedCallableGroupKeepsBothChannels

-- Two names for the SAME identified callable are genuine aliases, not two
-- independently declared algorithms that happen to return an equal value.
def repeatedGenuineAliasesKeepCompleteBinding : Bool :=
  let shared := (algWithParameters [{ name := "xs", kind := .collecting }] [] []
    [.binary .add (.num 5) (.dotCall (.param "xs") "count" none)]).withDeclarationId (some (.shared 9001))
  let run (args : List KatLang.Expr) := runResult (.algorithmExpr (algPrivate [] [] [
    ("A", shared), ("Alias", shared),
    ("P", algWithParameterPatterns (args.map fun _ => precedenceCap "f") [] []
      [.listLiteral [.param "f", .call (.param "f") [.num 1],
        .call (resolve "map") [.listLiteral [.num 7], .param "f"]]])
  ] [.call (resolve "P") args]))
  let successful (args : List KatLang.Expr) := match run args with
    | .ok (.listValue [.atom 5, .atom 6, .listValue [.atom 6]]) => true
    | _ => false
  successful [.resolve "A", .resolve "A"] &&
  successful [.resolve "A", .resolve "Alias"] && successful [.resolve "Alias", .resolve "A"] &&
  (repeatedPermutations (.resolve "A") (.resolve "Alias") (.resolve "A")).all successful &&
  (repeatedPermutations (.resolve "Alias") (.resolve "A") (.resolve "Alias")).all
    (fun args => successful (args ++ [.resolve "A", .resolve "Alias"])) &&
  -- The plain value 5 beside the aliases is a mixture in every order.
  (repeatedPermutations (.resolve "A") (.resolve "Alias") (.num 5)).all
    (fun args => isMixedConflict (run args))

#guard repeatedGenuineAliasesKeepCompleteBinding

-- The counted channel is the WHOLE pair (NEED-04): the production binder compares every
-- repeated occurrence's complete counted value (`bindNeedName`: `before == value` over
-- `CountedResult`; C# `Evaluator.BindNeedPatterns` compares the emitted count and the value).
-- Equal values with different counts conflict in every order with the repeated-parameter
-- `badArity`, while equal pairs bind the name to the FIRST occurrence's cell (Ready cells
-- project no callable, so this is a value group). The cells are hand-built Ready cells: a
-- source program's cell count follows its value, so this is a unit check of the binder's
-- comparison.
def repeatedCountedBindingChecksTheCompletePairM : KatLang.EvalM Bool := do
  let channels : KatLang.NeedChannels := ⟨KatLang.demandNeed, KatLang.projectNeedCallable⟩
  let bindF (cells : List Nat) : KatLang.EvalM (Except Error (Option KatLang.NeedEnv)) :=
    KatLang.evalAttempt (KatLang.bindNeedPatterns channels
      (cells.map fun _ => KatLang.NeedPattern.bind "f") cells)
  let isRepeatedConflict : Except Error (Option KatLang.NeedEnv) -> Bool
    | .error err => innermostIsBadArity err
    | _ => false
  let pairs : List (KatLang.CountedResult × KatLang.CountedResult) :=
    [((.atom 5, 1), (.atom 5, 2)), ((.sequenceValue [], 0), (.sequenceValue [], 1))]
  pairs.allM fun (a, b) => do
    let one <- KatLang.readyNeed a
    let oneAgain <- KatLang.readyNeed a
    let two <- KatLang.readyNeed b
    let conflicts <- [ [one, two], [two, one], [one, two, one], [two, one, one],
        [one, oneAgain, one, two, one], [two, one, oneAgain, one, one] ].allM
      (fun cells => isRepeatedConflict <$> bindF cells)
    let agrees <- bindF [one, oneAgain, oneAgain]
    pure (conflicts && match agrees with
      | .ok (some bound) => bound == [("f", one)]
      | _ => false)

def repeatedCountedBindingChecksTheCompletePair : Bool :=
  (KatLang.runEvalM repeatedCountedBindingChecksTheCompletePairM).toOption == some true

#guard repeatedCountedBindingChecksTheCompletePair

-- A host-built group with TWO collecting captures (the parser rejects the written shape and
-- the C# front end an inferred one): a rejected signature (X-02,
-- `ParameterPattern.signatureViolation?`), refused by the pre-evaluation validation before
-- any argument is bound — never a binder allocation around two collectors.
def secondCollectingCaptureIsIllegalBeforeEvaluation : Bool :=
  let twoCollectors := [KatLang.ParameterPattern.sequenceValue [precedenceColl "a", precedenceColl "b"]]
  let viaMap (item : KatLang.Expr) :=
    precedenceRun twoCollectors (.listLiteral [.param "a"]) (.call (resolve "map") [.listLiteral [item], .resolve "P"])
  let illegal : EvalOutcome Result -> Bool
    | .error (.illegalInEval message) => message == KatLang.multipleCollectingBindingsPerLevelMessage
    | _ => false
  illegal (viaMap (.emptySequence 0)) && illegal (viaMap (.capture [.num 7, .num 8])) && illegal (viaMap (.num 7))

#guard secondCollectingCaptureIsIllegalBeforeEvaluation

def repeatedFlatClauseUsesStructuralSequenceValueEquality : Bool :=
  let sequenceValueAlg := Algorithm.elaborateClauseGroup [{
    pattern := KatLang.Pattern.sequenceValue [
      KatLang.Pattern.bind "x",
      KatLang.Pattern.bind "x"
    ]
    body := alg [] [] [] [.param "x"]
  }]
  match runFlat (.algorithmExpr (algPrivate [] [] [("F", sequenceValueAlg)] [
    .call (resolve "F") [
      .capture [.num 1, .num 2],
      .capture [.num 1, .num 2]
    ]
  ])) with
  | EvalOutcome.ok [1, 2] => true
  | _ => false

#guard repeatedFlatClauseUsesStructuralSequenceValueEquality

def repeatedPatternProducesOneBinding : Bool :=
  match KatLang.matchPattern
      (.sequenceValue [.bind "x", .bind "x"])
      (.sequenceValue [.atom 4, .atom 4]) with
  | some bindings => bindings == [("x", .atom 4)]
  | none => false

#guard repeatedPatternProducesOneBinding

-- Two references to ONE callable match by identity alone (NEED-04):
-- `ApplySame(Inc, Inc)` binds f to Inc without demanding its value, and the body's `f(1)` is 2.
-- (Until October 2026 the binder demanded each occurrence's VALUE first, so this was Inc's own
-- arity rejection.)
def repeatedCallableOnlyArgumentsMatchByIdentity : Bool :=
  let applySame := Algorithm.elaborateClauseGroup [{
    pattern := KatLang.Pattern.sequenceValue [
      KatLang.Pattern.bind "f",
      KatLang.Pattern.bind "f"
    ]
    body := alg [] [] [] [
      .call (.param "f") [.num 1]
    ]
  }]
  match runResult (.algorithmExpr (algPrivate [] [] [
    ("Inc", incAlg15),
    ("ApplySame", applySame)
  ] [
    .call (resolve "ApplySame") [resolve "Inc", resolve "Inc"]
  ])) with
  | EvalOutcome.ok (.atom 2) => true
  | _ => false

#guard repeatedCallableOnlyArgumentsMatchByIdentity

def repeatedConditionalFallbackAlg : Algorithm :=
  Algorithm.elaborateClauseGroup [
    {
      pattern := KatLang.Pattern.sequenceValue [
        KatLang.Pattern.bind "x",
        KatLang.Pattern.bind "x"
      ]
      body := alg [] [] [] [.num 1]
    },
    {
      pattern := KatLang.Pattern.sequenceValue [
        KatLang.Pattern.bind "x",
        KatLang.Pattern.bind "y"
      ]
      body := alg [] [] [] [.num 0]
    }
  ]

def repeatedConditionalFallbackWorks : Bool :=
  match runFlat (.algorithmExpr (algPrivate [] [] [("Equal", repeatedConditionalFallbackAlg)] [
    .call (resolve "Equal") [.num 1, .num 1],
    .call (resolve "Equal") [.num 1, .num 2]
  ])) with
  | EvalOutcome.ok [1, 0] => true
  | _ => false

#guard repeatedConditionalFallbackWorks

def repeatedSequenceValueConditionalFallbackWorks : Bool :=
  let samePair := Algorithm.elaborateClauseGroup [
    {
      pattern := KatLang.Pattern.sequenceValue [
        KatLang.Pattern.sequenceValue [
          KatLang.Pattern.bind "x",
          KatLang.Pattern.bind "x"
        ]
      ]
      body := alg [] [] [] [.num 1]
    },
    {
      pattern := KatLang.Pattern.sequenceValue [
        KatLang.Pattern.sequenceValue [
          KatLang.Pattern.bind "x",
          KatLang.Pattern.bind "y"
        ]
      ]
      body := alg [] [] [] [.num 0]
    }
  ]
  match runFlat (.algorithmExpr (algPrivate [] [] [("SamePair", samePair)] [
    .call (resolve "SamePair") [
      .capture [.num 5, .num 5]
    ],
    .call (resolve "SamePair") [
      .capture [.num 5, .num 6]
    ]
  ])) with
  | EvalOutcome.ok [1, 0] => true
  | _ => false

#guard repeatedSequenceValueConditionalFallbackWorks

-- Repeated-bind equality must also hold on the counted callback path
-- (map/filter/reduce), not only on direct user calls. The guards above exercise the
-- binder's repeated-name check (`bindNeedName`, via `bindNeedPatterns`) over argument
-- cells; these guards exercise the same check over callback item cells
-- (`evalResolvedCallbackCallCounted` -> `bindNeedPatterns`), so both paths stay aligned
-- with C# EvaluatorTests.Eval_Callback_Repeated*.

-- Ordinary sequenceValue repeated binder reused as a map callback: equal pair items
-- bind once and project the shared value.
def repeatedSequenceValueBinderCallbackEqualItemsMap : Bool :=
  match runFlat (.algorithmExpr (algPrivate [] [] [("Same", repeatedSequenceValueClauseAlg)] [
    .call (resolve "map") [
      sequenceItems [
        .capture [.num 1, .num 1],
        .capture [.num 2, .num 2]
      ],
      .resolve "Same"
    ]
  ])) with
  | EvalOutcome.ok [1, 2] => true
  | _ => false

#guard repeatedSequenceValueBinderCallbackEqualItemsMap

-- An unequal pair item fails the equality constraint with the same badArity
-- shape as the direct-call path.
def repeatedSequenceValueBinderCallbackUnequalItemMapFails : Bool :=
  match runResult (.algorithmExpr (algPrivate [] [] [("Same", repeatedSequenceValueClauseAlg)] [
    .call (resolve "map") [
      sequenceItems [
        .capture [.num 1, .num 2],
        .capture [.num 3, .num 3]
      ],
      .resolve "Same"
    ]
  ])) with
  | EvalOutcome.error err => innermostIsBadArity err
  | _ => false

#guard repeatedSequenceValueBinderCallbackUnequalItemMapFails

-- Conditional sequenceValue repeated binder reused as a map callback: the equality
-- branch matches equal pairs while unequal pairs fall through to the next clause.
def repeatedSequenceValueConditionalCallbackAlg : Algorithm :=
  Algorithm.elaborateClauseGroup [
    {
      pattern := KatLang.Pattern.sequenceValue [
        KatLang.Pattern.sequenceValue [
          KatLang.Pattern.bind "x",
          KatLang.Pattern.bind "x"
        ]
      ]
      body := alg [] [] [] [.num 1]
    },
    {
      pattern := KatLang.Pattern.sequenceValue [
        KatLang.Pattern.sequenceValue [
          KatLang.Pattern.bind "x",
          KatLang.Pattern.bind "y"
        ]
      ]
      body := alg [] [] [] [.num 0]
    }
  ]

def repeatedSequenceValueConditionalCallbackFallthroughMap : Bool :=
  match runFlat (.algorithmExpr (algPrivate [] [] [("Equal", repeatedSequenceValueConditionalCallbackAlg)] [
    .call (resolve "map") [
      sequenceItems [
        .capture [.num 1, .num 1],
        .capture [.num 1, .num 2]
      ],
      .resolve "Equal"
    ]
  ])) with
  | EvalOutcome.ok [1, 0] => true
  | _ => false

#guard repeatedSequenceValueConditionalCallbackFallthroughMap

-- A map callback whose parameter name collides with an enclosing call parameter
-- must not recurse without bound. `Wrap(x)` shares the name `x` with `Pick`'s
-- pattern variable; the bad map shape (`Pick` over scalar items) makes the
-- `Wrap` argument fail, which previously deferred it as a self-referential thunk
-- that re-entered the same map call forever (C#: process-crashing stack
-- overflow). The evaluator must instead terminate with a structured error.
-- Mirrors C# SequenceCallbackArgumentTests.CallbackArgumentInsideUserCall_FailsCleanly.
def callbackParamCollisionWrapAlg : Algorithm :=
  alg ["x"] [] [] [.param "x"]

def callbackParamCollisionPickAlg : Algorithm :=
  algWithParameterPatterns [
    .sequenceValue [.capture { name := "x", kind := .normal }, .capture { name := "y", kind := .normal }]
  ] [] [] [.param "x"]

def callbackParamCollisionProgram : KatLang.Expr :=
  .algorithmExpr (algPrivate [] [] [
    ("Wrap", callbackParamCollisionWrapAlg),
    ("Pick", callbackParamCollisionPickAlg)
  ] [
    .call (resolve "Wrap") [
      .dotCall
        (.dotCall (sequenceItems [.num 1, .num 2]) "map" (some [resolve "Pick"]))
        "sum" none
    ]
  ])

-- The key property is termination: it returns a structured error rather than
-- looping. (Before the fix the Lean model was non-terminating on this shape.)
def callbackParamCollisionFailsCleanly : Bool :=
  match runResult callbackParamCollisionProgram with
  | EvalOutcome.error _ => true
  | _ => false

#guard callbackParamCollisionFailsCleanly

-- Test 19b: compatibility fallback for a manually constructed single-branch
-- flat-binder conditional still preserves higher-order args in the core AST.
def applyCondAlg19b : Algorithm :=
  .conditional none [] [
    ⟨ KatLang.Pattern.sequenceValue [KatLang.Pattern.bind "x", KatLang.Pattern.bind "f"],
      alg [] [] [] [
        .call (.param "f") [.param "x"]
      ] ⟩
  ]

def test19b : Bool :=
  match runFlat (.algorithmExpr (algPrivate [] [] [("Inc", incAlg15), ("Apply", applyCondAlg19b)] [
    .call (resolve "Apply") [.num 9, resolve "Inc"]
  ])) with
  | EvalOutcome.ok [10] => true
  | _ => false

#guard test19b
#eval runFlat (.algorithmExpr (algPrivate [] [] [("Inc", incAlg15), ("Apply", applyCondAlg19b)] [
  .call (resolve "Apply") [.num 9, resolve "Inc"]
]))

-- Test 19c: structural property call preserves higher-order args for the same subset
def receiver19c : Algorithm :=
  algPrivate [] [] [("Apply", applyCondAlg19b)] []

def test19c : Bool :=
  match runFlat (.algorithmExpr (algPrivate [] [] [("Inc", incAlg15), ("Receiver", receiver19c)] [
    .dotCall (resolve "Receiver") "Apply" (some [.num 9, resolve "Inc"])
  ])) with
  | EvalOutcome.ok [10] => true
  | _ => false

#guard test19c
#eval runFlat (.algorithmExpr (algPrivate [] [] [("Inc", incAlg15), ("Receiver", receiver19c)] [
  .dotCall (resolve "Receiver") "Apply" (some [.num 9, resolve "Inc"])
]))

-- Test 19d: sequenceValue eager values stay whole when a sibling argument is used
-- only through its callable channel. The occurrence count is the kept-item count: filter materializes an
-- exact list ([(1, 2)] here) and count opens exactly that one list boundary, so one
-- kept pair counts as 1.
def occurrenceCountAlg19d : Algorithm :=
  alg ["values", "predicate"] [] [] [
    .dotCall
      (.call (.resolve "filter") [.param "values", .param "predicate"])
      "count"
      none
  ]

def test19d : Bool :=
  match runFlat (.algorithmExpr (algPrivate [] [] [
    ("OccurrenceCount", occurrenceCountAlg19d)
  ] [
    .call (.resolve "OccurrenceCount") [
      sequenceItems [
        .capture [.num 1, .num 2],
        .capture [.num 1, .num 3]
      ],
      .algorithmExpr evenPredicateAlg19d
    ]
  ])) with
  | EvalOutcome.ok [1] => true
  | _ => false

#guard test19d
#eval runFlat (.algorithmExpr (algPrivate [] [] [
  ("OccurrenceCount", occurrenceCountAlg19d)
] [
  .call (.resolve "OccurrenceCount") [
    sequenceItems [
      .capture [.num 1, .num 2],
      .capture [.num 1, .num 3]
    ],
    .algorithmExpr evenPredicateAlg19d
  ]
]))

-- Test 19e: inline predicate captures an outer value parameter rather than
-- re-declaring it as a local parameter.
--
-- The fixed collection argument is a grouped collection of explicit pair
-- items. One pair matches the target, so the
-- filter(...).count occurrence count is the kept-item count 1 (the kept pair
-- stays one exact list element; count opens only the list boundary).
def occurrenceCountAlg19e : Algorithm :=
  alg ["target"] [] [] [
    .dotCall
      (.call (.resolve "filter") [
        sequenceItems [
          .capture [.num 1, .num 10],
          .capture [.num 2, .num 20],
          .capture [.num 2, .num 30]
        ],
        .algorithmExpr (alg ["item"] [] [] [
          .compare .eq
            (.index (.param "item") [.num 1])
            (.index (.param "target") [.num 1])
        ])
      ])
      "count"
      none
  ]

def test19e : Bool :=
  match runFlat (.algorithmExpr (algPrivate [] [] [
    ("OccurrenceCount", occurrenceCountAlg19e)
  ] [
    .call (.resolve "OccurrenceCount") [
      .capture [.num 2, .num 20]
    ]
  ])) with
  | EvalOutcome.ok [1] => true
  | _ => false

#guard test19e
#eval runFlat (.algorithmExpr (algPrivate [] [] [
  ("OccurrenceCount", occurrenceCountAlg19e)
] [
  .call (.resolve "OccurrenceCount") [
    .capture [.num 2, .num 20]
  ]
]))

-- if builtin tests
-- if(cond, whenTrue, whenFalse): the only supported form.
--------------------------------------------------------------------------------

-- Test 20: 3-arg if true → produce then-branch value
-- if(true, 5, 6) → [5]
def test20 : Bool :=
  match runFlat (.call (resolve "if") [.boolLiteral true, .num 5, .num 6]) with
  | EvalOutcome.ok [5] => true
  | _ => false

#guard test20
#eval runFlat (.call (resolve "if") [.boolLiteral true, .num 5, .num 6])

-- Test 21: 3-arg if false → produce else-branch value
-- if(false, 5, 6) → [6]
def test21 : Bool :=
  match runFlat (.call (resolve "if") [.boolLiteral false, .num 5, .num 6]) with
  | EvalOutcome.ok [6] => true
  | _ => false

#guard test21
#eval runFlat (.call (resolve "if") [.boolLiteral false, .num 5, .num 6])

--------------------------------------------------------------------------------
-- Algorithm-channel parameter binding shadows the caller's value environment
--
-- A callee inherits the CALLER's value environment (`argEnv ++ env`), which is
-- what lets a nested property read an ancestor-owned parameter. A parameter the
-- call bound through its supplied cell (every Model-C binding) contributes no
-- `argEnv` entry, so without `ValEnv.shadow` a same-named caller binding would answer every value-position
-- read of that parameter: the callee would silently observe an unrelated caller
-- value instead of the argument bound at THIS invocation.
--
-- Shape under test, for each of the three user-call binding paths:
--   A(q) = q + 1        -- parameterized: binds only on the algorithm channel
--   G(x) = x + 1        -- reads x in value position
--   F(x) = G(A)         -- caller's own x = 7 must NOT be visible inside G
--   F(7)
-- Expected: the ordinary zero-argument value demand of a 1-parameter callable
-- (arityMismatch 1 0), never 8.
--------------------------------------------------------------------------------

def shadowedParameterizedArg : Algorithm :=
  alg ["q"] [] [] [.binary .add (.param "q") (.num 1)]

def shadowedCallerAlg (calleeName : String) : Algorithm :=
  alg ["x"] [] [] [.call (resolve calleeName) [resolve "A"]]

def shadowedCallRoot (calleeName : String) (callee : Algorithm) : Algorithm :=
  algPrivate [] [] [
    ("A", shadowedParameterizedArg),
    (calleeName, callee),
    ("F", shadowedCallerAlg calleeName)
  ] [
    .call (resolve "F") [.num 7]
  ]

-- Flat fixed binding: G(x) = x + 1
def shadowedFlatFixedCallee : Algorithm :=
  alg ["x"] [] [] [.binary .add (.param "x") (.num 1)]

def testAlgChannelParamShadowsCallerValueFlat : Bool :=
  match runFlat (.algorithmExpr (shadowedCallRoot "G" shadowedFlatFixedCallee)) with
  | EvalOutcome.error err => innermostIsArityMismatch 1 0 err
  | _ => false

#guard testAlgChannelParamShadowsCallerValueFlat
#eval runFlat (.algorithmExpr (shadowedCallRoot "G" shadowedFlatFixedCallee))

-- Patterned binding: P(x, (a, b)) = x + a — the first argument still binds through
-- its supplied cell, and the written group supplies the pattern's items.
def shadowedPatternedCallee : Algorithm :=
  algWithParameterPatterns
    [.capture { name := "x" }, .sequenceValue [.capture { name := "a" }, .capture { name := "b" }]]
    [] []
    [.binary .add (.param "x") (.param "a")]

def shadowedPatternedRoot : Algorithm :=
  algPrivate [] [] [
    ("A", shadowedParameterizedArg),
    ("P", shadowedPatternedCallee),
    ("F", alg ["x"] [] [] [.call (resolve "P") [resolve "A", .capture [.num 1, .num 2]]])
  ] [
    .call (resolve "F") [.num 7]
  ]

def testAlgChannelParamShadowsCallerValuePatterned : Bool :=
  match runFlat (.algorithmExpr shadowedPatternedRoot) with
  | EvalOutcome.error err => innermostIsArityMismatch 1 0 err
  | _ => false

#guard testAlgChannelParamShadowsCallerValuePatterned
#eval runFlat (.algorithmExpr shadowedPatternedRoot)

-- Item-supply (collecting) binding: C(x, *rest) = x + 1 — a fixed prefix
-- parameter allocated an algorithm-only argument takes the same rule.
def shadowedCollectingCallee : Algorithm :=
  algWithParameterPatterns
    [.capture { name := "x" }, .capture { name := "rest", kind := .collecting }]
    [] []
    [.binary .add (.param "x") (.num 1)]

def shadowedCollectingRoot : Algorithm :=
  algPrivate [] [] [
    ("A", shadowedParameterizedArg),
    ("C", shadowedCollectingCallee),
    ("F", alg ["x"] [] [] [.call (resolve "C") [resolve "A", .num 5]])
  ] [
    .call (resolve "F") [.num 7]
  ]

def testAlgChannelParamShadowsCallerValueCollecting : Bool :=
  match runFlat (.algorithmExpr shadowedCollectingRoot) with
  | EvalOutcome.error err => innermostIsArityMismatch 1 0 err
  | _ => false

#guard testAlgChannelParamShadowsCallerValueCollecting
#eval runFlat (.algorithmExpr shadowedCollectingRoot)

-- Positive control 1: shadowing removes ONLY the callee's own parameter names.
-- `Outer(v)`'s nested property still reads the ancestor-owned `v` — through `Outer`'s
-- ACTIVATION, its lexical owner's (captured reads are lexical-only) — because `Inner`
-- declares no parameter named `v`. `Inner` captures `v`, so it is local-only.
def ancestorParameterReaderRoot : Algorithm :=
  algPrivate [] [] [
    ("Outer",
      alg ["v"] []
        [privateLocalProp "Inner" (.localCapturedAncestorParams ["v"]) (alg [] [] [] [.binary .add (.param "v") (.num 1)])]
        [resolve "Inner"])
  ] [
    .call (resolve "Outer") [.num 7]
  ]

def testAncestorParameterStillVisible : Bool :=
  match runFlat (.algorithmExpr ancestorParameterReaderRoot) with
  | EvalOutcome.ok [8] => true
  | _ => false

#guard testAncestorParameterStillVisible
#eval runFlat (.algorithmExpr ancestorParameterReaderRoot)

-- Positive control 2: a parameter bound on BOTH channels keeps its value view.
-- `Z` is a zero-parameter property, so `G(Z)` binds `x` to Z's value as well as
-- to its algorithm; the value tier still answers and shadowing changes nothing.
def dualChannelArgRoot : Algorithm :=
  algPrivate [] [] [
    ("Z", alg [] [] [] [.num 41]),
    ("G", shadowedFlatFixedCallee),
    ("F", alg ["x"] [] [] [.call (resolve "G") [resolve "Z"]])
  ] [
    .call (resolve "F") [.num 7]
  ]

def testDualChannelArgumentKeepsValueView : Bool :=
  match runFlat (.algorithmExpr dualChannelArgRoot) with
  | EvalOutcome.ok [42] => true
  | _ => false

#guard testDualChannelArgumentKeepsValueView
#eval runFlat (.algorithmExpr dualChannelArgRoot)

--------------------------------------------------------------------------------
-- Value-channel parameter binding shadows the caller's algorithm environment
-- (K4-03 — the mirror image of the block above)
--
-- A callee's supplied cells are prepended to the CALLER's, which is what lets a
-- nested call still invoke an ancestor-owned callable parameter. The callee's
-- own parameter names are shadowed out of the inherited cells at every binding
-- site (`EvalCtx.bindParameters`), so a parameter bound to a VALUE (a cell with
-- no CALLABLE projection) never reaches a same-named caller callable: before
-- that shadowing (then on the retired algorithm-channel tier), `Inner(f) = f(2)`
-- called as `Inner(5)` inside `Apply(f)` invoked the caller's `f` and returned
-- 3, where the standalone `Inner(5)` fails as not-callable.
--
-- Shape under test, once per binding path:
--   Inc(x) = x + 1
--   Apply(f) = { Inner(f) = f(2)     -- f is bound to the VALUE 5 at this call
--                Inner(5) }
--   Apply(Inc)
-- Expected: notAnAlgorithm "param(f)" — never 3.
--------------------------------------------------------------------------------

def valueShadowIncArg : Algorithm :=
  alg ["x"] [] [] [.binary .add (.param "x") (.num 1)]

-- `Apply(f) = { Inner = <inner>; <body rows> }`, called as `Apply(Inc)`.
def valueShadowRoot (inner : Algorithm) (body : List KatLang.Expr) : Algorithm :=
  algPrivate [] [] [
    ("Inc", valueShadowIncArg),
    ("Apply", algPrivate ["f"] [] [("Inner", inner)] body)
  ] [
    .call (resolve "Apply") [resolve "Inc"]
  ]

def expectNotCallableParamF (result : EvalOutcome (List Int)) : Bool :=
  match result with
  | EvalOutcome.error err => innermostIsNotAnAlgorithm "param(f)" err
  | _ => false

-- Flat fixed binding: Inner(f) = f(2), Inner(5).
def valueShadowedFlatCallee : Algorithm :=
  alg ["f"] [] [] [.call (.param "f") [.num 2]]

def testValueParamShadowsCallerAlgorithmFlat : Bool :=
  expectNotCallableParamF (runFlat (.algorithmExpr
    (valueShadowRoot valueShadowedFlatCallee [.call (resolve "Inner") [.num 5]])))

#guard testValueParamShadowsCallerAlgorithmFlat
#eval runFlat (.algorithmExpr (valueShadowRoot valueShadowedFlatCallee [.call (resolve "Inner") [.num 5]]))

-- Standalone control: the same callee outside any enclosing `f` fails the same
-- way, so the enclosing algorithm's parameter name is unobservable.
def testValueParamNotCallableStandalone : Bool :=
  expectNotCallableParamF (runFlat (.algorithmExpr
    (algPrivate [] [] [("Inner", valueShadowedFlatCallee)] [.call (resolve "Inner") [.num 5]])))

#guard testValueParamNotCallableStandalone

-- Clause-family binder: Inner(0) = 0 / Inner(f) = f(2), Inner(5). A binder is
-- bound on the value channel only and shadows the algorithm tier the same way.
def valueShadowedConditionalCallee : Algorithm :=
  .conditional none [] [
    ⟨.litInt 0, alg [] [] [] [.num 0]⟩,
    ⟨.bind "f", alg [] [] [] [.call (.param "f") [.num 2]]⟩
  ]

def testValueBinderShadowsCallerAlgorithm : Bool :=
  expectNotCallableParamF (runFlat (.algorithmExpr
    (valueShadowRoot valueShadowedConditionalCallee [.call (resolve "Inner") [.num 5]])))

#guard testValueBinderShadowsCallerAlgorithm

-- Sequence-builtin callback: map([5], Inner) binds `f` on the counted channel only.
def testValueCallbackParamShadowsCallerAlgorithm : Bool :=
  expectNotCallableParamF (runFlat (.algorithmExpr
    (valueShadowRoot valueShadowedFlatCallee
      [.call (resolve "map") [.listLiteral [.num 5], resolve "Inner"]])))

#guard testValueCallbackParamShadowsCallerAlgorithm

-- Loop step: repeat(Inner(5), 1) binds the state slot to `f`.
def testValueLoopStepParamShadowsCallerAlgorithm : Bool :=
  expectNotCallableParamF (runFlat (.algorithmExpr
    (valueShadowRoot valueShadowedFlatCallee
      [.call (resolve "repeat") [.call (resolve "Inner") [.num 5], .num 1]])))

#guard testValueLoopStepParamShadowsCallerAlgorithm

-- Nested call frame inside the callee: Inner(f) = { Local(y) = f(y); Local(2) }.
-- The shadow established by Inner's binding survives Local's own binding,
-- which shadows only `y`.
def valueShadowedNestedCallee : Algorithm :=
  algPrivate ["f"] [] [("Local", alg ["y"] [] [] [.call (.param "f") [.param "y"]])]
    [.call (resolve "Local") [.num 2]]

def testValueParamShadowsCallerAlgorithmThroughNestedCall : Bool :=
  expectNotCallableParamF (runFlat (.algorithmExpr
    (valueShadowRoot valueShadowedNestedCallee [.call (resolve "Inner") [.num 5]])))

#guard testValueParamShadowsCallerAlgorithmThroughNestedCall

-- Positive control: shadowing removes ONLY the callee's own parameter names.
-- Inner(x) = f(x) declares no `f`, so the ancestor-owned callable stays
-- visible through the inherited algorithm environment: Inner(5) = Inc(5) = 6.
def ancestorCallableCallee : Algorithm :=
  alg ["x"] [] [] [.call (.param "f") [.param "x"]]

def testAncestorCallableStillVisible : Bool :=
  match runFlat (.algorithmExpr
    (valueShadowRoot ancestorCallableCallee [.call (resolve "Inner") [.num 5]])) with
  | EvalOutcome.ok [6] => true
  | _ => false

#guard testAncestorCallableStillVisible
#eval runFlat (.algorithmExpr (valueShadowRoot ancestorCallableCallee [.call (resolve "Inner") [.num 5]]))

-- Mirror direction, in this shape: Outer(f) = { Inner(f) = f + 1; Inner(Inc) },
-- Outer(5). The algorithm-only inner `f` hides the caller's value 5, so the
-- value read is Inc's zero-argument arity error — never 6.
def algorithmShadowsValueRoot : Algorithm :=
  algPrivate [] [] [
    ("Inc", valueShadowIncArg),
    ("Outer", algPrivate ["f"] []
      [("Inner", alg ["f"] [] [] [.binary .add (.param "f") (.num 1)])]
      [.call (resolve "Inner") [resolve "Inc"]])
  ] [
    .call (resolve "Outer") [.num 5]
  ]

def testAlgorithmParamStillShadowsCallerValue : Bool :=
  match runFlat (.algorithmExpr algorithmShadowsValueRoot) with
  | EvalOutcome.error err => innermostIsArityMismatch 1 0 err
  | _ => false

#guard testAlgorithmParamStillShadowsCallerValue


--------------------------------------------------------------------------------
-- Parameter callee and receiver names (aligned with C# on 2026-10-13)
--------------------------------------------------------------------------------
-- A parameter is a reference, so every report that names a callee or a receiver
-- names the parameter as written — the call frame of `f(x)`, a clause family's
-- `noMatchingBranch`, the receiver of a `dotCall` frame, a `localOnlyProperty`
-- object, and the name inside a `badOpenForm` or alias-target message — exactly as
-- C# does (`openExprName`'s `.param` arm; C# `ExprNameRenderer` renders
-- `Expr.Param` as its name). Until 2026-10-13 a parameter fell to the renderer's
-- `(kind)` fallback, so `Apply(f, x) = f(x)` / `Apply(F, 5)` was
-- `noMatchingBranch "(param)"` under "while evaluating call to (param)" in Lean and
-- `NoMatchingBranch("f")` in C#; the error categories always agreed.
--
-- The cross-engine table. Each program is the C# AST of the source in its doc
-- comment (elaborated; or host-built, as described), encoded by `LeanAstEncoder`;
-- the C# test class `ParameterCalleeNameTests` renders the C# error tree of the same
-- program in the same neutral spelling on every C# route, and checks that this
-- section holds the same programs and the same expectations. The neutral tree keeps
-- EVERY frame with its full description — receivers included — outermost first, then
-- the leaf with its payload.

section ParameterCalleeNames
open KatLang (Expr)

/-- One frame of the neutral tree. -/
def pcnNeutralFrame (message : String) : String :=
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

/-- A local-only member's exposure, as the neutral tree spells it. -/
def pcnExposure : PropExposure -> String
  | .localConditional => "conditional"
  | .localCapturedAncestorParams names => "captured [" ++ String.intercalate ", " names ++ "]"
  | other => s!"other {reprStr other}"

/-- The leaf of the neutral tree: the error kind and its payload. -/
def pcnNeutralLeaf : Error -> String
  | .noMatchingBranch name => s!"noMatchingBranch {name}"
  | .arityMismatch expected actual => s!"arityMismatch {expected} {actual}"
  | .notAnAlgorithm description => s!"notAnAlgorithm {description}"
  | .localOnlyProperty object member exposure =>
      s!"localOnlyProperty {object} {member} {pcnExposure exposure}"
  | .badOpenForm reason => s!"badOpenForm {reason}"
  | .illegalInEval reason => s!"illegalInEval {reason}"
  | .unknownName name => s!"unknownName {name}"
  | other => s!"other {reprStr other}"

/-- The neutral error tree: every frame outermost first, then the leaf. -/
def pcnNeutralError : Error -> String
  | .withContext message inner => pcnNeutralFrame message ++ " > " ++ pcnNeutralError inner
  | leaf => pcnNeutralLeaf leaf

/-- The neutral observation of a program: `ok`, or its neutral error tree. -/
def pcnObserve (program : Expr) : String :=
  match runResult program with
  | .ok _ => "ok"
  | .error err => pcnNeutralError err
  | .incomplete => "incomplete"

-- The renderer itself: a parameter is its written name in every report that names a
-- reference, and a dotted path from a parameter keeps that name.
#guard KatLang.openExprName (.param "f") == "f"
#guard KatLang.openExprName (.dotMember (.param "obj") "Q" (.resolve "Q") none) == "obj.Q"
#guard KatLang.CtxMsg.call (.param "f") == "while evaluating call to f"
#guard KatLang.CtxMsg.dotCall (.param "obj") "Q" == "while evaluating dotCall .Q of obj"
/-- `F(0) = 1` / `F(1) = 2` / `Apply(f, x) = f(x)` / `Apply(F, 5)` -/
def pcnFamilyThroughParameterCallee : Expr :=
  .algorithmExpr (alg [] [] [privateProp "F" (.conditional none [] [⟨.litInt 0, (alg [] [] [] [.num 1])⟩, ⟨.litInt 1, (alg [] [] [] [.num 2])⟩]), privateProp "Apply" (alg ["f", "x"] [] [] [(.call (.param "f") [.param "x"])])] [(.call (.resolve "Apply") [.resolve "F", .num 5])])
#guard pcnObserve pcnFamilyThroughParameterCallee == "call Apply > call f > noMatchingBranch f"

/-- `Inc(z) = z + 1` / `Apply(f) = f(1, 2)` / `Apply(Inc)` -/
def pcnArityThroughParameterCallee : Expr :=
  .algorithmExpr (alg [] [] [privateProp "Inc" (alg ["z"] [] [] [(.binary .add (.param "z") (.num 1))]), privateProp "Apply" (alg ["f"] [] [] [(.call (.param "f") [.num 1, .num 2])])] [(.call (.resolve "Apply") [.resolve "Inc"])])
#guard pcnObserve pcnArityThroughParameterCallee == "call Apply > call f > arityMismatch 1 2"

/-- `Apply(f) = f(1)` / `Apply(5)` -/
def pcnValueThroughParameterCallee : Expr :=
  .algorithmExpr (alg [] [] [privateProp "Apply" (alg ["f"] [] [] [(.call (.param "f") [.num 1])])] [(.call (.resolve "Apply") [.num 5])])
#guard pcnObserve pcnValueThroughParameterCallee == "call Apply > call f > notAnAlgorithm param(f)"

/-- `C(0) = { public Q = 1 ⏎ 0 }` / `C(1) = 2` / `Get(obj) = obj.Q` / `Get(C)` -/
def pcnBranchOnlyMemberOfParameterReceiver : Expr :=
  .algorithmExpr (alg [] [] [privateProp "C" (.conditional none [] [⟨.litInt 0, (alg [] [] [publicProp "Q" (alg [] [] [] [.num 1])] [.num 0])⟩, ⟨.litInt 1, (alg [] [] [] [.num 2])⟩]), privateProp "Get" (alg ["obj"] [] [] [(.dotCall (.param "obj") "Q" none)])] [(.call (.resolve "Get") [.resolve "C"])])
#guard pcnObserve pcnBranchOnlyMemberOfParameterReceiver == "call Get > dotCall .Q of obj > localOnlyProperty obj Q conditional"

/-- `G(x) = { public Sub = { public Q = 1 ⏎ x } ⏎ 0 }` / `Get(obj) = obj.Sub` / `Get(G)` -/
def pcnLocalOnlyMemberOfParameterReceiver : Expr :=
  .algorithmExpr (alg [] [] [privateProp "G" (alg ["x"] [] [{ (publicLocalProp "Sub" (.localCapturedAncestorParams ["x"]) (.alias none [] [publicProp "Q" (alg [] [] [] [.num 1])] (.param "x") none false)) with requiredOwnerDepths := some [("x", some 0)] }] [.num 0]), privateProp "Get" (alg ["obj"] [] [] [(.dotCall (.param "obj") "Sub" none)])] [(.call (.resolve "Get") [.resolve "G"])])
#guard pcnObserve pcnLocalOnlyMemberOfParameterReceiver == "call Get > dotCall .Sub of obj > localOnlyProperty obj Sub captured [x]"

/-- `C(0) = { public Q = 1 ⏎ 0 }` / `C(1) = 2` / `Apply(g) = g(1)` / `Get(obj) = Apply(obj.Q)` / `Get(C)` -/
def pcnCallableProjectionOfParameterReceiverPath : Expr :=
  .algorithmExpr (alg [] [] [privateProp "C" (.conditional none [] [⟨.litInt 0, (alg [] [] [publicProp "Q" (alg [] [] [] [.num 1])] [.num 0])⟩, ⟨.litInt 1, (alg [] [] [] [.num 2])⟩]), privateProp "Apply" (alg ["g"] [] [] [(.call (.param "g") [.num 1])]), privateProp "Get" (alg ["obj"] [] [] [(.call (.resolve "Apply") [(.dotCall (.param "obj") "Q" none)])])] [(.call (.resolve "Get") [.resolve "C"])])
#guard pcnObserve pcnCallableProjectionOfParameterReceiverPath == "call Get > call Apply > call g > localOnlyProperty obj Q conditional"

/-- `Lib = { public M(a) = a }` / `Get(obj) = obj.M` / `Get(Lib)` -/
def pcnMemberReadThroughParameterReceiver : Expr :=
  .algorithmExpr (alg [] [] [privateProp "Lib" (alg [] [] [publicProp "M" (alg ["a"] [] [] [.param "a"])] []), privateProp "Get" (alg ["obj"] [] [] [(.dotCall (.param "obj") "M" none)])] [(.call (.resolve "Get") [.resolve "Lib"])])
#guard pcnObserve pcnMemberReadThroughParameterReceiver == "call Get > dotCall .M of obj > arityMismatch 1 0"

/-- `F(0) = 1` / `F(1) = 2` / `Apply(f, x) = x.f` / `Apply(F, 5)` -/
def pcnDotFallbackThroughParameter : Expr :=
  .algorithmExpr (alg [] [] [privateProp "F" (.conditional none [] [⟨.litInt 0, (alg [] [] [] [.num 1])⟩, ⟨.litInt 1, (alg [] [] [] [.num 2])⟩]), privateProp "Apply" (alg ["f", "x"] [] [] [(.dotMember (.param "x") "f" (.param "f") none)])] [(.call (.resolve "Apply") [.resolve "F", .num 5])])
#guard pcnObserve pcnDotFallbackThroughParameter == "call Apply > dotCall .f of x > noMatchingBranch f"

/-- `G(x) = { public Sub = { public Q = 1 ⏎ x } ⏎ 0 }` / `A = G.Sub` / `P = { open A ⏎ Q }` / `P` — OD-C: the
    open navigates A's target path, and the inaccessible Sub names its receiver `G`, as `open G.Sub` does. -/
def pcnOpenReferenceLocalOnlyMember : Expr :=
  .algorithmExpr (alg [] [] [privateProp "A" (.alias none [] [] ((.dotCall (.resolve "G") "Sub" none))), privateProp "P" (.alias none [.resolve "A"] [] (.resolve "Q") none false), privateProp "G" (alg ["x"] [] [{ (publicLocalProp "Sub" (.localCapturedAncestorParams ["x"]) (.alias none [] [publicProp "Q" (alg [] [] [] [.num 1])] (.param "x") none false)) with requiredOwnerDepths := some [("x", some 0)] }] [.num 0])] [.resolve "P"])
#guard pcnObserve pcnOpenReferenceLocalOnlyMember == "while resolving open: A > localOnlyProperty G Sub captured [x]"

/-- `G(x) = { public Sub = { public Q = 1 ⏎ x + 0 } ⏎ 0 }` / `A = G.Sub` / `P = { open A ⏎ Q }` / `P` -/
def pcnOpenStaticReferenceLocalOnlyMember : Expr :=
  .algorithmExpr (alg [] [] [privateProp "A" (.alias none [] [] ((.dotCall (.resolve "G") "Sub" none))), privateProp "P" (.alias none [.resolve "A"] [] (.resolve "Q") none false), privateProp "G" (alg ["x"] [] [{ (publicLocalProp "Sub" (.localCapturedAncestorParams ["x"]) (alg [] [] [publicProp "Q" (alg [] [] [] [.num 1])] [(.binary .add (.param "x") (.num 0))])) with requiredOwnerDepths := some [("x", some 0)] }] [.num 0])] [.resolve "P"])
#guard pcnObserve pcnOpenStaticReferenceLocalOnlyMember == "while resolving open: A > localOnlyProperty G Sub captured [x]"

/-- `G(x) = { public Sub = { public Q = 1 ⏎ x + 0 } ⏎ 0 }` / `P = { open G.Sub ⏎ Q }` / `P` -/
def pcnOpenDirectLocalOnlyMember : Expr :=
  .algorithmExpr (alg [] [] [privateProp "P" (.alias none [(.dotCall (.resolve "G") "Sub" none)] [] (.resolve "Q") none false), privateProp "G" (alg ["x"] [] [{ (publicLocalProp "Sub" (.localCapturedAncestorParams ["x"]) (alg [] [] [publicProp "Q" (alg [] [] [] [.num 1])] [(.binary .add (.param "x") (.num 0))])) with requiredOwnerDepths := some [("x", some 0)] }] [.num 0])] [.resolve "P"])
#guard pcnObserve pcnOpenDirectLocalOnlyMember == "while resolving open: G.Sub > localOnlyProperty G Sub captured [x]"

/-- `G(x) = { public Sub = { public Inner = { public Q = 1 ⏎ x } ⏎ 0 } ⏎ 0 }` / `A = G.Sub.Inner` / `P = { open A ⏎ Q }` /
    `P` — a later step names its receiver path so far, `G.Sub`, as `open G.Sub.Inner` does. -/
def pcnOpenReferenceSecondStepLocalOnlyMember : Expr :=
  .algorithmExpr (alg [] [] [privateProp "A" (.alias none [] [] ((.dotCall (.dotCall (.resolve "G") "Sub" none) "Inner" none))), privateProp "P" (.alias none [.resolve "A"] [] (.resolve "Q") none false), privateProp "G" (alg ["x"] [] [publicProp "Sub" (alg [] [] [{ (publicLocalProp "Inner" (.localCapturedAncestorParams ["x"]) (.alias none [] [publicProp "Q" (alg [] [] [] [.num 1])] (.param "x") none false)) with requiredOwnerDepths := some [("x", some 1)] }] [.num 0])] [.num 0])] [.resolve "P"])
#guard pcnObserve pcnOpenReferenceSecondStepLocalOnlyMember == "while resolving open: A > localOnlyProperty G.Sub Inner captured [x]"

/-- `G(x) = { public Sub = { public Inner = { public Q = 1 ⏎ x } ⏎ 0 } ⏎ 0 }` / `P = { open G.Sub.Inner ⏎ Q }` / `P` -/
def pcnOpenDirectSecondStepLocalOnlyMember : Expr :=
  .algorithmExpr (alg [] [] [privateProp "P" (.alias none [(.dotCall (.dotCall (.resolve "G") "Sub" none) "Inner" none)] [] (.resolve "Q") none false), privateProp "G" (alg ["x"] [] [publicProp "Sub" (alg [] [] [{ (publicLocalProp "Inner" (.localCapturedAncestorParams ["x"]) (.alias none [] [publicProp "Q" (alg [] [] [] [.num 1])] (.param "x") none false)) with requiredOwnerDepths := some [("x", some 1)] }] [.num 0])] [.num 0])] [.resolve "P"])
#guard pcnObserve pcnOpenDirectSecondStepLocalOnlyMember == "while resolving open: G.Sub.Inner > localOnlyProperty G.Sub Inner captured [x]"

/-- `F(0) = 1` / `Run(step) = repeat(step, 1, 5)` / `Run(F)` (the step cell keeps its written source `F`) -/
def pcnLoopStepThroughParameter : Expr :=
  .algorithmExpr (alg [] [] [privateProp "F" (.conditional none [] [⟨.litInt 0, (alg [] [] [] [.num 1])⟩]), privateProp "Run" (alg ["step"] [] [] [(.call (.resolve "repeat") [(.call (.param "step") [.num 5]), .num 1])])] [(.call (.resolve "Run") [.resolve "F"])])
#guard pcnObserve pcnLoopStepThroughParameter == "call Run > call repeat > call F > noMatchingBranch F"

/-- host-built: a root whose `open` target is the parameter reference `f`, reading `Zzz` -/
def pcnHostOpenTargetParameter : Expr :=
  .algorithmExpr (alg [] [.param "f"] [] [.resolve "Zzz"])
#guard pcnObserve pcnHostOpenTargetParameter == "badOpenForm param: f"

/-- host-built: a callable alias `A` whose target is the parameter reference `f` -/
def pcnHostAliasTargetParameter : Expr :=
  .algorithmExpr (alg [] [] [privateProp "A" (.alias none [] [] (.param "f"))] [.resolve "A"])
#guard pcnObserve pcnHostAliasTargetParameter == "unknownName f"

/-! Since the never-passing read (owner decision of 2026-12-09, Option B) the five open cases above are refused before
they run: each open is written outside `G`, where no call of `G` can be active. Their guards pin the evaluator's report
of the same trees, as a host hands them over. -/
#guard [pcnOpenReferenceLocalOnlyMember, pcnOpenStaticReferenceLocalOnlyMember, pcnOpenDirectLocalOnlyMember,
    pcnOpenReferenceSecondStepLocalOnlyMember, pcnOpenDirectSecondStepLocalOnlyMember].all (fun program =>
  match KatLang.neverPassingReads program with
  | some (_ :: _) => true
  | _ => false)

end ParameterCalleeNames

end KatLangTests
