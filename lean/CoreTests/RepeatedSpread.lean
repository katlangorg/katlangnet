import KatLang
import CoreTests.Common

/-!
# Repeated spread routes through the total reopening helpers (Q-66 item 4, October 2026)

`KatLangArityLaws.lean` § Repeated spread over the real model proves the post-evaluation value
operation of a repeated spread as theorems over the TOTAL production helpers:
`reopenSpreadItems` (one further layer, `spread(capture(items))`), `reopenSpreadLayers` (one
step per extra written star), `spreadSupplyResult` (a spread expression's counted result), and
the grouped layer through the capture arm's `countedTopLevelValues` / `combineOutputSlots`
(`grouped_spread_layer_is_reopen`). That the evaluator APPLIES them is a theorem about its bodies
(`KatLangArityLaws/EvaluatorInstallation.lean`: `spread_installs`, `capture_arm`, `rows_step`,
`rows_combine_shallowly`) — `evalSequenceSpreadCounted` evaluates the operand once and returns `spreadSupplyResult`
of the checked opening `openSpreadItems (layers - 1) value` (CallReference S2), which is
`reopenSpreadLayers (layers - 1) value.spreadItems` when no opening at any layer exposes an
argument view (`openSpreadItems_eq_reopen`; no operand value below contains one), and a written
capture combines its spread row's recovered slots shallowly. That the two spellings agree as whole
evaluations, whatever the operand, state and outcome, is `KatLangArityLaws/RepeatedSpreadProduction.lean`.
These guards run that routing on whole programs, where neither the body equations nor the agreement say
anything about the values an operand evaluates to:

1. for every mixed spelling with one to three written stars (`A*`, `A**`, `(A*)*`, `A***`,
   `(A**)*`, `(A*)**`, `((A*)*)*`), every adversarial operand value, and every way of writing the
   operand (a literal, a property, a block, a call), the supply the spelling hands a collector is
   the helpers' prediction over the operand value's own spread view — so all spellings with the
   same number of stars agree, the stacked and grouped ones included;
2. a direct (root-free) evaluation of a spread over a literal operand returns exactly the
   predicted counted result (value AND emitted count);
3. hand-written expected supplies pin the observable shapes independently of the helpers: zero
   stays zero, a multi-item first spread is a fixed point that never flattens, and a lone
   structured item opens exactly one more boundary per star;
4. the operand is EVALUATED ONCE whatever the number of stars or groupings: every user call opens
   one binding context (`EvalState.nextBindingContext`), so a fresh call operand `Id(v)` opens
   one context under every spelling, including operands whose supply changes across layers;
5. hand-written group shapes: beside a second row, a lone structured item a spread supplies stays
   whole, a lone spread-supplied `()` stays an item, a stacked spread opens one boundary per star,
   and a written `()` row is an item too;
6. a spread row of a group evaluates its operand once, under every spelling;
7. the four source rows of the repeated-spread law (SUP-04), as one program, and four more operands in
   both spellings: a list whose items call `tick()` with a later `tick()`, a filtered list, an operand
   without output and a list that holds one. Each is the tree of a written program, run through the
   public runner.

C# twins: `StarSyntaxTests` (`RepeatedSpread_*`), `ListValueTests.StackedSpread_*` (1–4);
`EmptySequenceItemTests` and the `special__seqSpread*` explorer cases (5–6).
-/

namespace KatLangTests.RepeatedSpread
open KatLang

def n (i : Int) : Expr := .num i
def lit (items : List Expr) : Expr := .listLiteral items
def tup (items : List Expr) : Expr := .capture items
def unit : Expr := .emptySequence

/-- The adversarial operand values, as written expressions. -/
def operandValues : List Expr :=
  [ n 7, unit, lit [], tup [n 1, n 2], lit [n 1, n 2],
    lit [lit [n 7]], lit [lit [lit [n 7]]], lit [lit [n 1, n 2], lit [n 3, n 4]],
    lit [unit, lit []], lit [unit], lit [lit []], lit [tup [n 1, n 2]], lit [lit [unit]],
    lit [lit [n 1, n 2], n 3], tup [lit [n 1, n 2], lit [n 3, n 4]] ]

/-- Every mixed spelling of one to three written stars over the operand, with the number of
REOPENING layers it denotes (its stars minus one). -/
def spellings : List (Nat × (Expr -> Expr)) :=
  [ (0, fun a => .sequenceSpread a),
    (1, fun a => .sequenceSpread (.sequenceSpread a)),
    (1, fun a => .sequenceSpread (.capture [.sequenceSpread a])),
    (2, fun a => .sequenceSpread (.sequenceSpread (.sequenceSpread a))),
    (2, fun a => .sequenceSpread (.capture [.sequenceSpread (.sequenceSpread a)])),
    (2, fun a => .sequenceSpread (.sequenceSpread (.capture [.sequenceSpread a]))),
    (2, fun a => .sequenceSpread (.capture [.sequenceSpread (.capture [.sequenceSpread a])])) ]

/-- `Coll(*xs) = xs`: the exact list of the supplied items. -/
def collAlg : Algorithm :=
  algWithParameters [{ name := "xs", kind := .collecting }] [] [] [param "xs"]

/-- `Id(y) = y`: one binding context per call. -/
def idAlg : Algorithm := alg ["y"] [] [] [param "y"]

/-- A root with `Coll`, `Id` and the property `A` (whose body is the operand value). -/
def root (value : Expr) (out : List Expr) : Expr :=
  .algorithmExpr (algPrivate [] []
    [("Coll", collAlg), ("Id", idAlg), ("A", alg [] [] [] [value])] out)

/-- The ways of writing the operand: a literal, a property, a block, a fresh call. -/
def operandForms (value : Expr) : List Expr :=
  [ value, resolve "A", .algorithmExpr (alg [] [] [] [value]), .call (resolve "Id") [value] ]

/-- What the helpers predict a collector receives from `layers` reopening layers over the
operand value `v`: the spread row's recovered slots of `spreadSupplyResult`. -/
def predictedSupply (layers : Nat) (v : Result) : Result :=
  .listValue (countedTopLevelValues (spreadSupplyResult (reopenSpreadLayers layers v.spreadItems)))

/-- 1. Every spelling, operand value and operand form hands the collector the predicted supply. -/
def everySpellingCollectsThePredictedSupply : Bool :=
  operandValues.all fun value =>
    match runResult (root value [resolve "A"]) with
    | .ok v =>
        (operandForms value).all fun operand =>
          spellings.all fun (layers, spell) =>
            (runResult (root value [.call (resolve "Coll") [spell operand]])).toOption
              == some (predictedSupply layers v)
    | _ => false

#guard everySpellingCollectsThePredictedSupply

/-- Evaluate one expression directly (no root), counted. -/
def counted (e : Expr) : EvalOutcome CountedResult :=
  runEvalM (do
    let (value, count) <- evalCounted e { callStack := [preludeAlg] } []
    -- The operand value and the spread's items are compared as WHOLE values (lazy collections,
    -- issue #204): a spread reads the level it opens, so its items are values already.
    pure (<- materializeVia demandNeedRecursive value, count))

/-- 2. A direct spread over a literal operand returns exactly `spreadSupplyResult` of the
reopened supply — value and emitted count. -/
def directSpreadReturnsThePredictedCountedResult : Bool :=
  operandValues.all fun value =>
    match counted value with
    | .ok (v, _) =>
        spellings.all fun (layers, spell) =>
          match counted (spell value) with
          | .ok (result, count) =>
              let predicted := spreadSupplyResult (reopenSpreadLayers layers v.spreadItems)
              result == predicted.fst && count == predicted.snd
          | _ => false
    | _ => false

#guard directSpreadReturnsThePredictedCountedResult

/-- The supply a collector receives from `spell` over the property `A = value`. -/
def collected (value : Expr) (spell : Expr -> Expr) : Option Result :=
  (runResult (root value [.call (resolve "Coll") [spell (resolve "A")]])).toOption

def stacked2 (a : Expr) : Expr := .sequenceSpread (.sequenceSpread a)
def grouped2 (a : Expr) : Expr := .sequenceSpread (.capture [.sequenceSpread a])
def stacked3 (a : Expr) : Expr := .sequenceSpread (.sequenceSpread (.sequenceSpread a))
def grouped3 (a : Expr) : Expr :=
  .sequenceSpread (.capture [.sequenceSpread (.capture [.sequenceSpread a])])

def atomList (items : List Int) : Result := .listValue (items.map Result.atom)

/-- 3. Hand-written supplies, independent of the helpers. -/
def repeatedSpreadSuppliesHaveTheirPinnedShapes : Bool :=
  -- ZERO stays zero: `()**` and `[]**` supply nothing (their first spread is already empty).
  [unit, lit []].all (fun value =>
    collected value stacked2 == some (.listValue []) &&
    collected value grouped2 == some (.listValue [])) &&
  -- A LONE visible empty reopens to nothing (the singleton law with a lone `()` or `[]`):
  -- `[()]**` and `[[]]**`, and `[[()]]***` one star later — whose lone `()` is still one
  -- visible item at `[[()]]**`.
  [lit [unit], lit [lit []]].all (fun value =>
    collected value stacked2 == some (.listValue []) &&
    collected value grouped2 == some (.listValue [])) &&
  collected (lit [lit [unit]]) stacked3 == some (.listValue []) &&
  collected (lit [lit [unit]]) grouped3 == some (.listValue []) &&
  collected (lit [lit [unit]]) stacked2 == some (.listValue [.sequenceValue []]) &&
  -- MULTI-ITEM first spreads are fixed points whose items are never opened: `[[1, 2], [3, 4]]`
  -- keeps its two inner lists at every layer (never `1, 2, 3, 4`).
  [stacked2, grouped2, stacked3, grouped3].all (fun spell =>
    collected (lit [lit [n 1, n 2], lit [n 3, n 4]]) spell
      == some (.listValue [atomList [1, 2], atomList [3, 4]])) &&
  collected (lit [unit, lit []]) stacked2
    == some (.listValue [.sequenceValue [], .listValue []]) &&
  collected (lit [unit, lit []]) grouped2
    == some (.listValue [.sequenceValue [], .listValue []]) &&
  -- A LONE structured item opens exactly one more boundary per star: `[[[7]]]` supplies
  -- `[[7]]`, then `[7]`, then `7`; a lone sequence `(1, 2)` or list `[1, 2]` opens one level.
  collected (lit [lit [lit [n 7]]]) (fun a => .sequenceSpread a)
    == some (.listValue [.listValue [atomList [7]]]) &&
  collected (lit [lit [lit [n 7]]]) stacked2 == some (.listValue [atomList [7]]) &&
  collected (lit [lit [lit [n 7]]]) stacked3 == some (atomList [7]) &&
  collected (lit [lit [lit [n 7]]]) grouped3 == some (atomList [7]) &&
  collected (lit [tup [n 1, n 2]]) stacked2 == some (atomList [1, 2]) &&
  collected (lit [lit [n 1, n 2]]) grouped2 == some (atomList [1, 2]) &&
  -- A lone scalar is itself at every layer.
  collected (lit [n 7]) stacked3 == some (atomList [7])

#guard repeatedSpreadSuppliesHaveTheirPinnedShapes

/-- The binding contexts a SUCCESSFUL root run opens (`none` for a failed run). -/
def contextsOpened (value : Expr) (out : List Expr) : Option Nat :=
  match (runResultM (root value out)).runState EvalState.empty with
  | (.ok _, state) => some (state.nextBindingContext - 1)
  | _ => none

/-- 4. A fresh call operand `Id(v)` runs ONCE under every spelling — also when its supply changes
across the layers (a lone structured item) — while writing the call twice runs it twice. -/
def operandIsEvaluatedOnceUnderEverySpelling : Bool :=
  let call (value : Expr) : Expr := .call (resolve "Id") [value]
  [lit [lit [lit [n 7]]], lit [unit], lit [tup [n 1, n 2]], lit [lit [n 1, n 2], lit [n 3, n 4]]].all
    fun value =>
      contextsOpened value [call value] == some 1 &&
      contextsOpened value [call value, call value] == some 2 &&
      spellings.all fun (_, spell) => contextsOpened value [spell (call value)] == some 1

#guard operandIsEvaluatedOnceUnderEverySpelling

/-- 5. Hand-written observations of the group `(row, 3)`: a LONE structured item that a spread row
supplies stays whole, a lone spread-supplied `()` stays an item, a stacked spread opens one
boundary per star, and a written `()` row is an item. -/
def groupSpreadRowShapesArePinned : Bool :=
  let group (row : Expr) : Option Result :=
    match counted (.capture [row, n 3]) with
    | .ok (value, 1) => some value
    | _ => none
  group (.sequenceSpread (lit [lit [n 7]])) == some (.sequenceValue [atomList [7], .atom 3]) &&
  group (.sequenceSpread (lit [unit])) == some (.sequenceValue [.sequenceValue [], .atom 3]) &&
  group (.sequenceSpread (lit [tup [n 1, n 2]]))
    == some (.sequenceValue [.sequenceValue [.atom 1, .atom 2], .atom 3]) &&
  group (stacked2 (lit [lit [lit [n 7]]])) == some (.sequenceValue [atomList [7], .atom 3]) &&
  group (.sequenceSpread (tup [n 1, n 2])) == some (.sequenceValue [.atom 1, .atom 2, .atom 3]) &&
  group (.sequenceSpread unit) == some (.atom 3) &&
  group unit == some (.sequenceValue [.sequenceValue [], .atom 3])

#guard groupSpreadRowShapesArePinned

/-- 6. A spread row of a group evaluates its FRESH call operand once, under every spelling.
The twice-written control opens two binding contexts; property caching cannot mask replay. -/
def groupSpreadRowEvaluatesItsOperandOnce : Bool :=
  [lit [lit [lit [n 7]]], lit [unit], lit [tup [n 1, n 2]]].all fun value =>
    let call := Expr.call (resolve "Id") [value]
    spellings.all fun (_, spell) =>
      contextsOpened value [.capture [spell call, n 3]] == some 1 &&
      contextsOpened value [.capture [spell call, spell call, n 3]] == some 2

#guard groupSpreadRowEvaluatesItsOperandOnce

/-- 7. The written program
```
Coll(*xs) = xs
Coll([[7]]*)
Coll([[7]]**)
Coll(([[7]]*)*)
Coll([[1, 2], [3, 4]]**)
```
whose rows are `[[7]]`, `[7]`, `[7]` and `[[1, 2], [3, 4]]`. -/
def sourceRows : Expr :=
  let coll (slot : Expr) : Expr := .call (resolve "Coll") [slot]
  let sevens := lit [lit [n 7]]
  .algorithmExpr (algPrivate [] [] [("Coll", collAlg)]
    [coll (.sequenceSpread sevens), coll (stacked2 sevens), coll (grouped2 sevens),
     coll (stacked2 (lit [lit [n 1, n 2], lit [n 3, n 4]]))])

#guard evaluatesToResult sourceRows
  (.sequenceValue [.listValue [atomList [7]], atomList [7], atomList [7],
    .listValue [atomList [1, 2], atomList [3, 4]]])

/-- The program `Coll(*xs) = xs`, `Odd(i) = i mod 2 == 1`, `Nothing = { }`, then `Coll(operand**)` or
`Coll((operand*)*)`, then `tick()`. -/
def observed (operand : Expr) (spell : Expr -> Expr) : EvalOutcome Result :=
  runResult (.algorithmExpr (algPrivate [] []
    [("Coll", collAlg), ("Odd", alg ["i"] [] [] [.compare .eq (.binary .mod (param "i") (n 2)) (n 1)]),
     ("Nothing", alg [] [] [] [])]
    [.call (resolve "Coll") [spell operand], .call (resolve "tick") []]))

/-- Both spellings read each item once, so the later `tick()` is the third call after two items and the
first after a filtered list. -/
def bothSpellingsAreObservedAlike : Bool :=
  let ticking := lit [.call (resolve "tick") [], .call (resolve "tick") []]
  let filtered := Expr.call (resolve "filter") [lit [n 1, n 2, n 3], resolve "Odd"]
  [stacked2, grouped2].all fun spell =>
    (observed ticking spell).toOption == some (.sequenceValue [atomList [1, 2], .atom 3]) &&
    (observed filtered spell).toOption == some (.sequenceValue [atomList [1, 3], .atom 1]) &&
    -- The operand's OWN missing output, and the nested one of a list item, keep their two categories.
    (match observed (resolve "Nothing") spell with
      | .error err => innermostIsSpreadMissingOutput err
      | _ => false) &&
    (match observed (lit [resolve "Nothing"]) spell with
      | .error err => innermostIsMissingOutput err
      | _ => false)

#guard bothSpellingsAreObservedAlike

end KatLangTests.RepeatedSpread
