import KatLang
import CoreTests.Common

namespace KatLangTests
open KatLang (alg algWithParameters algWithParameterPatterns algPrivate privateProp publicProp privateLocalProp publicLocalProp runFlat runResult Algorithm Error Result PropExposure EvalOutcome)
open KatLang (resolve param num)

--------------------------------------------------------------------------------
-- Conditional algorithm tests
--------------------------------------------------------------------------------

open KatLang (Pattern CondBranch)

-- Test 22: K combinator via conditional algorithm
-- K(a, b) = a  →  K(10, 20) => 10
def kAlg : Algorithm :=
  .conditional none [] [
    ⟨ .sequenceValue [.bind "a", .bind "b"],
      alg [] [] [] [.param "a"] ⟩
  ]

def test34 : Bool :=
  match runFlat (.algorithmExpr (algPrivate [] [] [("K", kAlg)] [
    .call (resolve "K") [.num 10, .num 20]
  ])) with
  | EvalOutcome.ok [10] => true
  | _ => false

#guard test34
#eval runFlat (.algorithmExpr (algPrivate [] [] [("K", kAlg)] [
  .call (resolve "K") [.num 10, .num 20]
]))

-- Test 35: Multiple branches with literal match
-- Else(1, (a, b)) = a
-- Else(c, (a, b)) = b
def elseAlg : Algorithm :=
  .conditional none [] [
    ⟨ .sequenceValue [.litInt 1, .sequenceValue [.bind "a", .bind "b"]],
      alg [] [] [] [.param "a"] ⟩,
    ⟨ .sequenceValue [.bind "c", .sequenceValue [.bind "a", .bind "b"]],
      alg [] [] [] [.param "b"] ⟩
  ]

-- Else(1, (2, 3)) → first branch matches → a = 2
def test35a : Bool :=
  match runFlat (.algorithmExpr (algPrivate [] [] [("Else", elseAlg)] [
    .call (resolve "Else") [.num 1, .capture [.num 2, .num 3]]
  ])) with
  | EvalOutcome.ok [2] => true
  | _ => false

#guard test35a

-- Else(0, (2, 3)) → second branch matches → b = 3
def test35b : Bool :=
  match runFlat (.algorithmExpr (algPrivate [] [] [("Else", elseAlg)] [
    .call (resolve "Else") [.num 0, .capture [.num 2, .num 3]]
  ])) with
  | EvalOutcome.ok [3] => true
  | _ => false

#guard test35b

-- Test 36: Non-exhaustive — no match → error
-- Sign(1) = 1; Sign(-1) = -1;  Sign(0) → noMatchingBranch
def signAlg : Algorithm :=
  .conditional none [] [
    ⟨ .litInt 1,  alg [] [] [] [.num 1] ⟩,
    ⟨ .litInt (-1), alg [] [] [] [.num (-1)] ⟩
  ]

def test36 : Bool :=
  match runResult (.algorithmExpr (algPrivate [] [] [("Sign", signAlg)] [
    .call (resolve "Sign") [.num 0]
  ])) with
  | EvalOutcome.error err => innermostIsNoMatchingBranch "Sign" err
  | EvalOutcome.ok _ | EvalOutcome.incomplete => false

#guard test36

-- Test 37: First-match-wins
-- F(x) = 1  (catch-all, always matches)
-- F(1) = 2  (never reached)
-- F(1) → 1
def firstMatchAlg : Algorithm :=
  .conditional none [] [
    ⟨ .bind "x", alg [] [] [] [.num 1] ⟩,
    ⟨ .litInt 1,  alg [] [] [] [.num 2] ⟩
  ]

def test37 : Bool :=
  match runFlat (.algorithmExpr (algPrivate [] [] [("F", firstMatchAlg)] [
    .call (resolve "F") [.num 1]
  ])) with
  | EvalOutcome.ok [1] => true
  | _ => false

#guard test37

-- Test 22: 2-arg if is rejected by its arity contract (expected 3, actual 2).
-- The numeric would-be condition `1` is never demanded: cardinality fails first,
-- so a condition `typeMismatch` here would be a precedence regression.
def test22 : Bool :=
  match runResult (.call (resolve "if") [.num 1, .num 5]) with
  | EvalOutcome.error err => innermostIsArityMismatch 3 2 err
  | _ => false

#guard test22
#eval runResult (.call (resolve "if") [.num 1, .num 5])

-- Test 23: 2-arg if in addition is rejected by the same arity contract, before
-- the numeric would-be condition is demanded.
def test23 : Bool :=
  match runResult (.binary .add (.num 10) (.call (resolve "if") [.num 1, .num 5])) with
  | EvalOutcome.error err => innermostIsArityMismatch 3 2 err
  | _ => false

#guard test23
#eval runResult (.binary .add (.num 10) (.call (resolve "if") [.num 1, .num 5]))

-- Test 24: 2-arg if in multiplication is rejected by the same arity contract
-- (here the would-be condition is a valid Boolean).
def test24 : Bool :=
  match runResult (.binary .mul (.num 10) (.call (resolve "if") [
    .compare .lt (.num 7) (.num 6),
    .num 1
  ])) with
  | EvalOutcome.error err => innermostIsArityMismatch 3 2 err
  | _ => false

#guard test24
#eval runResult (.binary .mul (.num 10) (.call (resolve "if") [
  .compare .lt (.num 7) (.num 6),
  .num 1
]))

-- The `if` arity payload is NORMATIVE: `if` requires exactly three arguments,
-- so every reachable `if` arity failure carries expected = 3 with actual = the
-- assembled argument count (Q-27 payload hygiene: every builtin's payload is its
-- real minimum, `builtinMinimumArity`; formerly every builtin but `if` carried a
-- placeholder 0). Dot-call reproducers (`A = 1` / `A.if(2)`): the receiver is
-- one leading argument, so the assembled arities are 2 and 4. C# twin:
-- IfBuiltinArityPayloadTests (`WrongBuiltinArity`).
def ifDotCallUnderArityProgram : KatLang.Expr :=
  .algorithmExpr (algPrivate [] [] [("A", alg [] [] [] [.num 1])] [
    .dotCall (resolve "A") "if" (some [.num 2])
  ])

def ifDotCallUnderArityCarriesExpectedThree : Bool :=
  match runResult ifDotCallUnderArityProgram with
  | EvalOutcome.error err =>
      hasContext "while evaluating dotCall .if of A" err
        && hasContext "expected 3 arguments" err
        && innermostIsArityMismatch 3 2 err
  | _ => false

#guard ifDotCallUnderArityCarriesExpectedThree
#eval runResult ifDotCallUnderArityProgram

def ifDotCallOverArityProgram : KatLang.Expr :=
  .algorithmExpr (algPrivate [] [] [("A", alg [] [] [] [.num 1])] [
    .dotCall (resolve "A") "if" (some [.num 2, .num 3, .num 4])
  ])

def ifDotCallOverArityCarriesExpectedThree : Bool :=
  match runResult ifDotCallOverArityProgram with
  | EvalOutcome.error err =>
      hasContext "while evaluating dotCall .if of A" err
        && hasContext "expected 3 arguments" err
        && innermostIsArityMismatch 3 4 err
  | _ => false

#guard ifDotCallOverArityCarriesExpectedThree
#eval runResult ifDotCallOverArityProgram

-- Exactly three assembled arguments through the same dot-call surface still
-- dispatch: `A.if(20, 30)` is `if(A, 20, 30)` = `if(true, 20, 30)` → 20.
def ifDotCallExactArityStillDispatches : Bool :=
  match runFlat (.algorithmExpr (algPrivate [] [] [("A", alg [] [] [] [.boolLiteral true])] [
    .dotCall (resolve "A") "if" (some [.num 20, .num 30])
  ])) with
  | EvalOutcome.ok [20] => true
  | _ => false

#guard ifDotCallExactArityStillDispatches

-- Test 25: Spread of an internal constructed sequence `(1, if(false, 2, 9), 3)*` with a
-- 3-arg if that selects the else branch → [1, 9, 3]
def test25 : Bool :=
  match runFlat (sequenceSpread (.sequenceConstruct (.sequenceConstruct (.num 1) (.call (resolve "if") [.boolLiteral false, .num 2, .num 9])) (.num 3))) with
  | EvalOutcome.ok [1, 9, 3] => true
  | _ => false

#guard test25
#eval runFlat (sequenceSpread (.sequenceConstruct (.sequenceConstruct (.num 1) (.call (resolve "if") [.boolLiteral false, .num 2, .num 9])) (.num 3)))

-- Internal sequence `(1, 2, 3, 4)*`: spread over the constructed sequence value.
def sequenceSpread1234 : KatLang.Expr :=
  sequenceSpread (.sequenceConstruct (.sequenceConstruct (.sequenceConstruct (.num 1) (.num 2)) (.num 3)) (.num 4))

def test25a : Bool :=
  let sequence1234 := .sequenceConstruct (.sequenceConstruct (.sequenceConstruct (.num 1) (.num 2)) (.num 3)) (.num 4)
  match runFlat (.algorithmExpr (alg [] [] [] [
    .call (resolve "sum") [sequence1234],
    .call (resolve "count") [sequence1234],
    .call (resolve "first") [sequence1234],
    .call (resolve "last") [sequence1234]
  ])) with
  | EvalOutcome.ok [10, 4, 1, 4] => true
  | _ => false

#guard test25a

def test25b : Bool :=
  -- Internal constructed-sequence variants of `count(((1, 2)*, 3))` and
  -- `count((1, (2, 3)*))`: a flattening spread contributes inside the one
  -- sequence-valued argument.
  match runFlat (.algorithmExpr (alg [] [] [] [
    .call (resolve "count") [
      sequenceItems [sequenceSpread (.capture [.num 1, .num 2]), .num 3]
    ],
    .call (resolve "count") [
      sequenceItems [.num 1, sequenceSpread (.capture [.num 2, .num 3])]
    ]
  ])) with
  | EvalOutcome.ok [3, 3] => true
  | _ => false

#guard test25b

def test25bNestedSequenceValues : Bool :=
  let nestedLeft := .sequenceConstruct (sequenceSpread (.capture [.capture [.num 1, .num 2]])) (.num 3)
  let nestedMiddle := .sequenceConstruct (sequenceSpread (.capture [.num 1, .capture [.num 2, .num 3]])) (.num 4)
  match runResult (.algorithmExpr (alg [] [] [] [nestedLeft, nestedMiddle])) with
  | EvalOutcome.ok value =>
      value == Result.sequenceValue [
        Result.sequenceValue [Result.atom 1, Result.atom 2, Result.atom 3],
        Result.sequenceValue [Result.atom 1, Result.sequenceValue [Result.atom 2, Result.atom 3], Result.atom 4]
      ]
  | _ => false

#guard test25bNestedSequenceValues

def sequenceSpreadNamedSequenceValueOperandPreservesBoundary : Bool :=
  match runResult (.algorithmExpr (algPrivate [] [] [
    ("A", alg [] [] [] [.capture [.num 1, .num 2]])
  ] [
    .sequenceConstruct (sequenceSpread (resolve "A")) (.num 3)
  ])) with
  | EvalOutcome.ok (.sequenceValue [.atom 1, .atom 2, .atom 3]) => true
  | _ => false

#guard sequenceSpreadNamedSequenceValueOperandPreservesBoundary

def test25bCommaSimilarity : Bool :=
  match runFlat (.algorithmExpr (algPrivate [] [] [
    ("A", alg [] [] [] [.num 1, .num 2]),
    ("B", alg [] [] [] [sequenceSpread (.sequenceConstruct (.num 1) (.num 2))])
  ] [
    .dotCall (resolve "A") "count" none,
    .dotCall (resolve "B") "count" none
  ])) with
  | EvalOutcome.ok [2, 2] => true
  | _ => false

#guard test25bCommaSimilarity

def test25c : Bool :=
  -- Internal sequence `(P*, 3, 4, 5)` where P = 1, 2 is ONE collection argument,
  -- opened by the post-binding one-level collection view; sum 15.
  let pThenMore := sequenceItems [sequenceSpread (resolve "P"), .num 3, .num 4, .num 5]
  match runFlat (.algorithmExpr (algPrivate [] [] [
    ("P", alg [] [] [] [.num 1, .num 2]),
    ("X", alg [] [] [] [.call (resolve "sum") [pThenMore]])
  ] [
    resolve "X"
  ])) with
  | EvalOutcome.ok [15] => true
  | _ => false

#guard test25c

def test25dResultShape : Bool :=
  match runResult (.algorithmExpr (algPrivate [] [] [
    ("A", alg [] [] [] [.num 1, .num 2]),
    ("F", alg ["a"] [] [] [.param "a", .num 3])
  ] [
    .dotCall (resolve "A") "F" none
  ])) with
  | EvalOutcome.ok value =>
      value == Result.sequenceValue [Result.sequenceValue [Result.atom 1, Result.atom 2], Result.atom 3]
  | _ => false

#guard test25dResultShape

def test25e : Bool :=
  match runFlat (.algorithmExpr (algPrivate [] [] [
    ("A", alg [] [] [] [.num 1, .num 2]),
    ("F", alg ["a"] [] [] [.sequenceConstruct (sequenceSpread (.param "a")) (.num 3)])
  ] [
    .dotCall (resolve "A") "F" none
  ])) with
  | EvalOutcome.ok [1, 2, 3] => true
  | _ => false

#guard test25e

def test25f : Bool :=
  let a := alg [] [] [publicProp "X" (alg [] [] [] [.num 1])] [.num 10]
  let b := alg [] [] [publicProp "Y" (alg [] [] [] [.num 2])] [.num 20]
  match runFlat (.algorithmExpr (algPrivate [] [] [
    ("A", a),
    ("B", b),
    ("C", alg [] [] [] [.sequenceConstruct (sequenceSpread (resolve "A")) (sequenceSpread (resolve "B"))])
  ] [
    resolve "C"
  ])) with
  | EvalOutcome.ok [10, 20] => true
  | _ => false

#guard test25f

def test25g : Bool :=
  let a := alg [] [] [publicProp "X" (alg [] [] [] [.num 1])] [.num 10]
  let b := alg [] [] [publicProp "Y" (alg [] [] [] [.num 2])] [.num 20]
  match runFlat (.algorithmExpr (algPrivate [] [] [
    ("A", a),
    ("B", b),
    ("C", alg [] [] [] [.sequenceConstruct (sequenceSpread (resolve "A")) (sequenceSpread (resolve "B"))])
  ] [
    .dotCall (resolve "C") "X" none
  ])) with
  | EvalOutcome.error err => innermostIsUnknownName "X" err
  | _ => false

#guard test25g

-- A spread of a no-output operand fails with the spread
-- missing-output diagnostic: source `bad*` is `sequenceSpread bad`, whose
-- single operand produces no output. The direct `.algorithmExpr` operand reports
-- the spread-specific error, exactly like a resolved operand (T4-2).
def test25h : Bool :=
  let bad := .algorithmExpr (alg [] [] [privateProp "X" (alg [] [] [] [.num 1])] [])
  match runFlat (sequenceSpread bad) with
  | EvalOutcome.error err => innermostIsSpreadMissingOutput err
  | _ => false

#guard test25h

-- A spread is not a valid open target. Source `open A*`
-- is the spread node `sequenceSpread (resolve "A")`, rendered `A*`.
def test25j : Bool :=
  let a := alg [] [] [publicProp "X" (alg [] [] [] [.num 1])] []
  let b := alg [] [] [publicProp "Y" (alg [] [] [] [.num 2])] []
  match runFlat (.algorithmExpr (algPrivate [] [sequenceSpread (resolve "A")] [
    ("A", a),
    ("B", b)
  ] [
    .binary .add (resolve "X") (resolve "Y")
  ])) with
  | EvalOutcome.error err => innermostIsBadOpenForm "spread: A*" err
  | _ => false

#guard test25j

-- Test 26: Nested 3-arg if uses the selected inner branch
-- if(true, if(true, 5, 6), 9) → [5]
def test26 : Bool :=
  match runFlat (.call (resolve "if") [
    .boolLiteral true,
    .call (resolve "if") [.boolLiteral true, .num 5, .num 6],
    .num 9
  ]) with
  | EvalOutcome.ok [5] => true
  | _ => false

#guard test26

-- Test 27: Nested 3-arg if uses the outer else branch
-- if(false, if(true, 5, 6), 9) → [9]
def test27 : Bool :=
  match runFlat (.call (resolve "if") [
    .boolLiteral false,
    .call (resolve "if") [.boolLiteral true, .num 5, .num 6],
    .num 9
  ]) with
  | EvalOutcome.ok [9] => true
  | _ => false

#guard test27

-- Test 28: 3-arg if still works — if(true, 10, 20) → [10]
def test28 : Bool :=
  match runFlat (.call (resolve "if") [.boolLiteral true, .num 10, .num 20]) with
  | EvalOutcome.ok [10] => true
  | _ => false

#guard test28

-- Test 29: 3-arg if false → if(false, 10, 20) → [20]
def test29 : Bool :=
  match runFlat (.call (resolve "if") [.boolLiteral false, .num 10, .num 20]) with
  | EvalOutcome.ok [20] => true
  | _ => false

#guard test29

-- Test 30: a nonzero number is NOT a true condition — numbers have no truth
-- value, so if(42, 7, 9) is the value-kind error naming the condition
def test30 : Bool :=
  match runResult (.call (resolve "if") [.num 42, .num 7, .num 9]) with
  | EvalOutcome.error err => innermostIsBooleanRequired "if condition" "numeric value 42" err
  | _ => false

#guard test30

-- Test 31: a negative number is not a condition either — if(-1, 7, 9) rejects
def test31 : Bool :=
  match runResult (.call (resolve "if") [.num (-1), .num 7, .num 9]) with
  | EvalOutcome.error err => innermostIsBooleanRequired "if condition" "numeric value -1" err
  | _ => false

#guard test31

-- Test 31a: a comparison is the ordinary way to write a condition, and the
-- Boolean it yields selects the branch — if(3 > 2, 7, 9) → [7]
def test31a : Bool :=
  match runFlat (.call (resolve "if") [.compare .gt (.num 3) (.num 2), .num 7, .num 9]) with
  | EvalOutcome.ok [7] => true
  | _ => false

#guard test31a

--------------------------------------------------------------------------------
-- Conditional algorithms in value position fail like no-arg dot-call access
--------------------------------------------------------------------------------

def valueAccessConditionalAlg : Algorithm :=
  .conditional none [] [
    ⟨ .litInt 0, alg [] [] [] [.num 0] ⟩,
    ⟨ .bind "x", alg [] [] [] [.num 1] ⟩
  ]

-- Sanity: calling the conditional still selects branches normally.
def conditionalDirectCallStillSelectsBranch : Bool :=
  match runFlat (.algorithmExpr (algPrivate [] [] [("F", valueAccessConditionalAlg)] [
    .call (resolve "F") [.num 0],
    .call (resolve "F") [.num 7]
  ])) with
  | EvalOutcome.ok [0, 1] => true
  | _ => false

#guard conditionalDirectCallStillSelectsBranch

-- Bare property-style reference must raise noMatchingBranch, not return a
-- silently cached empty sequence value.
def bareConditionalPropertyReferenceFails : Bool :=
  match runResult (.algorithmExpr (algPrivate [] [] [("F", valueAccessConditionalAlg)] [
    resolve "F"
  ])) with
  | EvalOutcome.error err => innermostIsNoMatchingBranch "F" err
  | _ => false

#guard bareConditionalPropertyReferenceFails

-- Dot-call access without arguments agrees with the bare reference.
def dotCallConditionalWithoutArgsFails : Bool :=
  match runResult (.dotCall (.algorithmExpr (algPrivate [] [] [
    ("F", valueAccessConditionalAlg)
  ] [.num 0])) "F" none) with
  | EvalOutcome.error err => innermostIsNoMatchingBranch "F" err
  | _ => false

#guard dotCallConditionalWithoutArgsFails

-- Forcing a conditional through a sequence-builtin collection argument also
-- fails instead of silently contributing nothing.
def conditionalCollectionArgumentFails : Bool :=
  match runResult (.algorithmExpr (algPrivate [] [] [("F", valueAccessConditionalAlg)] [
    .call (resolve "sum") [resolve "F"]
  ])) with
  | EvalOutcome.error err => innermostIsNoMatchingBranch "F" err
  | _ => false

#guard conditionalCollectionArgumentFails

-- A conditional bound as a higher-order argument fails when referenced as a
-- bare zero-argument value inside the callee body. AT-MOST-ONCE ARGUMENT VALUE
-- EVALUATION (Q-01): the argument slot `F` was evaluated for its value once, at
-- the call, and failed there (`noMatchingBranch "F"`, named after the property
-- the caller wrote); reading the parameter `f` reports THAT failure instead of
-- re-judging the algorithm channel under the parameter's name.
def conditionalHigherOrderThunkReferenceFails : Bool :=
  match runResult (.algorithmExpr (algPrivate [] [] [
    ("F", valueAccessConditionalAlg),
    ("Apply", alg ["f"] [] [] [.param "f"])
  ] [
    .call (resolve "Apply") [resolve "F"]
  ])) with
  | EvalOutcome.error err => innermostIsNoMatchingBranch "F" err
  | _ => false

#guard conditionalHigherOrderThunkReferenceFails

--------------------------------------------------------------------------------
-- One-element LIST patterns match identically in direct and callback calls
--------------------------------------------------------------------------------

-- G([0]) = 100; G([x]) = x. The one-element structural pattern is the LIST pattern
-- `[x]`; a one-item SEQUENCE pattern `(x)` is invalid (no one-item sequence value
-- exists), so the former singleton adaptation — `(x)` taking any non-sequence
-- value whole — is gone. A list pattern matches only a list of its length.
def oneElementListConditionalAlg : Algorithm :=
  .conditional none [] [
    ⟨ .sequenceValue [.listValue [.litInt 0]], alg [] [] [] [.num 100] ⟩,
    ⟨ .sequenceValue [.listValue [.bind "x"]], alg [] [] [] [.param "x"] ⟩
  ]

def oneElementListPatternMatchesDirectCall : Bool :=
  (match runFlat (.algorithmExpr (algPrivate [] [] [("G", oneElementListConditionalAlg)] [
    .call (resolve "G") [.listLiteral [.num 0]],
    .call (resolve "G") [.listLiteral [.num 5]]
  ])) with
  | EvalOutcome.ok [100, 5] => true
  | _ => false) &&
  -- A scalar, a sequence and a list of another length match no clause.
  [KatLang.Expr.num 5, .capture [.num 0, .num 5], .listLiteral [], .listLiteral [.num 0, .num 5]].all fun arg =>
    match runFlat (.algorithmExpr (algPrivate [] [] [("G", oneElementListConditionalAlg)] [
      .call (resolve "G") [arg]
    ])) with
    | EvalOutcome.error err => innermostIsNoMatchingBranch "G" err
    | _ => false

#guard oneElementListPatternMatchesDirectCall

-- The same conditional must accept the same shapes through map callbacks.
def oneElementListPatternMatchesMapCallback : Bool :=
  match runFlat (.algorithmExpr (algPrivate [] [] [("G", oneElementListConditionalAlg)] [
    .call (resolve "map") [.listLiteral [.listLiteral [.num 0], .listLiteral [.num 5]], resolve "G"]
  ])) with
  | EvalOutcome.ok [100, 5] => true
  | _ => false

#guard oneElementListPatternMatchesMapCallback

-- A family holding a one-item sequence pattern `(x)` anywhere in a head is rejected
-- before evaluation (the singleton rule); the head's own parentheses are not a
-- sequence pattern, so `F(x)` and `F((a, b))` stay valid.
def singletonSequencePatternInAFamilyIsRejected : Bool :=
  let family : Algorithm :=
    .conditional none [] [
      ⟨ .sequenceValue [.sequenceValue [.bind "x"]], alg [] [] [] [.param "x"] ⟩,
      ⟨ .litInt 0, alg [] [] [] [.num 0] ⟩
    ]
  match runFlat (.algorithmExpr (algPrivate [] [] [("W", family)] [.num 1])) with
  | EvalOutcome.error err => innermostIsIllegalInEval KatLang.singletonSequencePatternMessage err
  | _ => false

#guard singletonSequencePatternInAFamilyIsRejected

-- Multi-member sequence patterns reject scalars, as every sequence pattern does:
-- a scalar is never a structure (September 2026).
def multiMemberSequencePatternRejectsScalars : Bool :=
  let pairFirst : Algorithm :=
    .conditional none [] [
      ⟨ .sequenceValue [.sequenceValue [.bind "a", .bind "b"]], alg [] [] [] [.num 1] ⟩,
      ⟨ .sequenceValue [.bind "x"], alg [] [] [] [.num 2] ⟩
    ]
  match runFlat (.algorithmExpr (algPrivate [] [] [("H", pairFirst)] [
    .call (resolve "H") [.num 9]
  ])) with
  | EvalOutcome.ok [2] => true
  | _ => false

#guard multiMemberSequencePatternRejectsScalars

--------------------------------------------------------------------------------
-- Conditional branch arity invariants are Lean-enforced before evaluation
--------------------------------------------------------------------------------
-- runResultM validates every conditional in the algorithm tree: all branches
-- must share one top-level pattern arity and one top-level output arity.
-- Mirrors the C# parser's clause-elaboration checks.

-- F(0) = 1; F(x, y) = x + y → top-level pattern arities 1 vs 2.
def branchInputArityMismatchIsRejected : Bool :=
  let cond : Algorithm := .conditional none [] [
    ⟨ .litInt 0, alg [] [] [] [.num 1] ⟩,
    ⟨ .sequenceValue [.bind "x", .bind "y"], alg [] [] [] [.binary .add (.param "x") (.param "y")] ⟩
  ]
  match runResult (.algorithmExpr (algPrivate [] [] [("F", cond)] [
    .call (resolve "F") [.num 0]
  ])) with
  | EvalOutcome.error err => innermostIsBranchArityMismatch "F" 1 2 err
  | _ => false

#guard branchInputArityMismatchIsRejected

-- F(0) = 1; F(x) = 1, 2 → top-level output arities 1 vs 2.
def branchOutputArityMismatchIsRejected : Bool :=
  let cond : Algorithm := .conditional none [] [
    ⟨ .litInt 0, alg [] [] [] [.num 1] ⟩,
    ⟨ .bind "x", alg [] [] [] [.num 1, .num 2] ⟩
  ]
  match runResult (.algorithmExpr (algPrivate [] [] [("F", cond)] [
    .call (resolve "F") [.num 0]
  ])) with
  | EvalOutcome.error err => innermostIsBranchOutputArityMismatch "F" 1 2 err
  | _ => false

#guard branchOutputArityMismatchIsRejected

-- F((0, y)) = y; F((x, y)) = x + y → both branches have ONE top-level
-- pattern (a sequence-value pair); nested substructure may vary.
def sequenceValuePatternsWithSameTopLevelArityPass : Bool :=
  let cond : Algorithm := .conditional none [] [
    ⟨ .sequenceValue [.sequenceValue [.litInt 0, .bind "y"]], alg [] [] [] [.param "y"] ⟩,
    ⟨ .sequenceValue [.sequenceValue [.bind "x", .bind "y"]], alg [] [] [] [.binary .add (.param "x") (.param "y")] ⟩
  ]
  match runFlat (.algorithmExpr (algPrivate [] [] [("F", cond)] [
    .call (resolve "F") [.capture [.num 0, .num 5]],
    .call (resolve "F") [.capture [.num 1, .num 2]]
  ])) with
  | EvalOutcome.ok [5, 3] => true
  | _ => false

#guard sequenceValuePatternsWithSameTopLevelArityPass

-- F(0) = 1, 2; F(x) = x, x → both branches emit TWO top-level outputs.
def uniformBranchOutputArityPasses : Bool :=
  let cond : Algorithm := .conditional none [] [
    ⟨ .litInt 0, alg [] [] [] [.num 1, .num 2] ⟩,
    ⟨ .bind "x", alg [] [] [] [.param "x", .param "x"] ⟩
  ]
  let program := .algorithmExpr (algPrivate [] [] [("F", cond)] [
    .call (resolve "F") [.num 0],
    .call (resolve "F") [.num 7]
  ])
  -- Keep whole-program validation, and separately read the actual root count: two
  -- call rows, each holding ONE two-value sequence (flattening would hide this).
  match runResult program, runCountedProgram program with
  | EvalOutcome.ok value, EvalOutcome.ok (countedValue, emitted) =>
      value == .sequenceValue [.sequenceValue [.atom 1, .atom 2], .sequenceValue [.atom 7, .atom 7]] &&
        countedValue == value && emitted == 2
  | _, _ => false

#guard uniformBranchOutputArityPasses

-- Validation covers nested local algorithms and runs before evaluation:
-- an arity-violating conditional nested inside an inner property is rejected
-- even though nothing ever references it.
def nestedUnusedConditionalIsStillValidated : Bool :=
  let badCond : Algorithm := .conditional none [] [
    ⟨ .litInt 0, alg [] [] [] [.num 1] ⟩,
    ⟨ .sequenceValue [.bind "x", .bind "y"], alg [] [] [] [.param "x"] ⟩
  ]
  let outer : Algorithm := algPrivate [] [] [("Bad", badCond)] [.num 1]
  match runResult (.algorithmExpr (algPrivate [] [] [("Outer", outer)] [.num 42])) with
  | EvalOutcome.error err => innermostIsBranchArityMismatch "Bad" 1 2 err
  | _ => false

#guard nestedUnusedConditionalIsStillValidated

--------------------------------------------------------------------------------
-- Clause-family opens are BRANCH-OWNED (MOD-05; constitution PV-24).
-- `Algorithm.elaborateClauseGroup` gives the family no opens (`opens := []`): an
-- `open` written in one clause provides its names to that branch body and its
-- nested scopes only. The family scope is the parent level of EVERY selected
-- branch (`wireSelectedBranchBody`), so a copy of branch 0's opens on the family
-- leaked into every sibling — `F(1) = Helper` read branch 0's inline `Helper`
-- (5) instead of the enclosing `open Lib` (7), and a branch-local named target
-- was re-resolved from the family's scope. Each program below is the one the C#
-- front end accepts (`Algorithm.ElaborateClauseGroup`, `Opens: []`), and the
-- elaborated family must evaluate exactly like the C#-shaped `.conditional none []`
-- family, in every clause order.
--------------------------------------------------------------------------------

-- F(0) = { open { public Helper = 5 }  Helper }
def branchOpenInlineBranch : CondBranch :=
  ⟨ .litInt 0,
    alg [] [.algorithmExpr (alg [] [] [publicProp "Helper" (alg [] [] [] [.num 5])] [])] []
      [resolve "Helper"] ⟩

-- F(1) = Helper
def branchOpenSiblingBranch : CondBranch := ⟨ .litInt 1, alg [] [] [] [resolve "Helper"] ⟩

-- F(n) = n
def branchOpenBinderBranch : CondBranch := ⟨ .bind "n", alg [] [] [] [.param "n"] ⟩

-- open Lib / Lib = { public Helper = 7 } / F… / F(0), F(1), F(2)
def branchOpenProgram (family : Algorithm) : KatLang.Expr :=
  .algorithmExpr (alg [] [resolve "Lib"]
    [privateProp "Lib" (alg [] [] [publicProp "Helper" (alg [] [] [] [.num 7])] []),
     privateProp "F" family]
    [.call (resolve "F") [.num 0], .call (resolve "F") [.num 1], .call (resolve "F") [.num 2]])

def branchOpenFamily : Algorithm :=
  Algorithm.elaborateClauseGroup [branchOpenInlineBranch, branchOpenSiblingBranch, branchOpenBinderBranch]

-- The family owns no opens, and every branch body keeps exactly its own.
def elaboratedFamilyOwnsNoOpens : Bool :=
  match branchOpenFamily with
  | .conditional _ [] [b0, b1, b2] _ =>
      (Algorithm.opens b0.body).length == 1
        && (Algorithm.opens b1.body).isEmpty
        && (Algorithm.opens b2.body).isEmpty
  | _ => false

#guard elaboratedFamilyOwnsNoOpens

-- A single literal clause (the conditional single-branch arm) owns no opens either.
#guard (Algorithm.opens (Algorithm.elaborateClauseGroup [branchOpenInlineBranch])).isEmpty

-- The sibling branch reads the ENCLOSING open (7), never branch 0's inline open (5).
def siblingBranchReadsEnclosingOpenNotBranchOpen : Bool :=
  match runFlat (branchOpenProgram branchOpenFamily) with
  | EvalOutcome.ok [5, 7, 2] => true
  | _ => false

#guard siblingBranchReadsEnclosingOpenNotBranchOpen

-- …exactly like the C#-shaped family the front end builds.
def csharpShapedFamilyAgreesOnBranchOpens : Bool :=
  match runFlat (branchOpenProgram
      (.conditional none [] [branchOpenInlineBranch, branchOpenSiblingBranch, branchOpenBinderBranch])) with
  | EvalOutcome.ok [5, 7, 2] => true
  | _ => false

#guard csharpShapedFamilyAgreesOnBranchOpens

-- Clause order decides nothing about open resolution: writing the sibling first
-- (whose own opens are empty) gives the same program meaning.
def branchOpenResolutionIgnoresClauseOrder : Bool :=
  match runFlat (branchOpenProgram (Algorithm.elaborateClauseGroup
      [branchOpenSiblingBranch, branchOpenInlineBranch, branchOpenBinderBranch])) with
  | EvalOutcome.ok [5, 7, 2] => true
  | _ => false

#guard branchOpenResolutionIgnoresClauseOrder

-- Without the enclosing open, the sibling's `Helper` names nothing: branch 0's
-- inline open never reaches it (the C# front end rejects this program statically
-- as an undeclared branch identifier; the evaluator fails the same way).
def siblingBranchDoesNotSeeBranchOpen : Bool :=
  match runResult (.algorithmExpr (alg [] [] [privateProp "F" branchOpenFamily]
      [.call (resolve "F") [.num 1]])) with
  | EvalOutcome.error err => innermostIsUnknownName "Helper" err
  | _ => false

#guard siblingBranchDoesNotSeeBranchOpen

-- A branch-local named target stays owned by its branch: `open L` resolves `L`
-- from the branch body that declares it, even for a single literal clause.
-- open Lib / Lib = { public Y = 9 } / F(0) = { open L  L = { public H = 1 }  Y } / F(0)
def branchLocalNamedOpenStaysInItsBranch : Bool :=
  let family := Algorithm.elaborateClauseGroup [⟨ .litInt 0,
    alg [] [resolve "L"] [privateProp "L" (alg [] [] [publicProp "H" (alg [] [] [] [.num 1])] [])]
      [resolve "Y"] ⟩]
  match runFlat (.algorithmExpr (alg [] [resolve "Lib"]
      [privateProp "Lib" (alg [] [] [publicProp "Y" (alg [] [] [] [.num 9])] []),
       privateProp "F" family]
      [.call (resolve "F") [.num 0]])) with
  | EvalOutcome.ok [9] => true
  | _ => false

#guard branchLocalNamedOpenStaysInItsBranch

-- All six orders of three disjoint heads: local opens in two different branches,
-- the enclosing open in the third, and a nested body in every branch.
def branchOpenNestedBody : Algorithm := alg [] [] [] [.algorithmExpr (alg [] [] [] [resolve "Helper"])]
def branchOpenNestedInline : CondBranch := ⟨ .litInt 0,
  alg [] [.algorithmExpr (alg [] [] [publicProp "Helper" (alg [] [] [] [.num 5])] [])] []
    (Algorithm.output branchOpenNestedBody) ⟩
def branchOpenNestedOuter : CondBranch := ⟨ .litInt 1, branchOpenNestedBody ⟩
def branchOpenNestedNamed : CondBranch := ⟨ .litInt 2,
  alg [] [resolve "Local"]
    [privateProp "Local" (alg [] [] [publicProp "Helper" (alg [] [] [] [.num 9])] [])]
    (Algorithm.output branchOpenNestedBody) ⟩

def branchOpenAllOrders : List (List CondBranch) :=
  let a := branchOpenNestedInline
  let b := branchOpenNestedOuter
  let c := branchOpenNestedNamed
  [[a, b, c], [a, c, b], [b, a, c], [b, c, a], [c, a, b], [c, b, a]]

#guard branchOpenAllOrders.all (fun branches =>
  match runFlat (branchOpenProgram (Algorithm.elaborateClauseGroup branches)) with
  | .ok [5, 7, 9] => true
  | _ => false)

end KatLangTests
