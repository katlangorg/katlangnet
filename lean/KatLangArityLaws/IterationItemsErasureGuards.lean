import KatLangArityLaws.IterationItemsErasure
import KatLangArityLaws.PublicRunBridge
import KatLangArityLaws.ArgumentViewGuards
import CoreTests.BuiltinArgumentRoles
import CoreTests.SelectiveCollectorReads

open KatLang KatLang.IterationItemsErasure

/-!
# Guards for the bound collection without a stored iteration list (ledger E-32)

Whole programs run through the public run composition (`PublicRunBridge.runResultWith`) twice: over the
CURRENT evaluator core (`evalFuel`) and over the FORMER one (`legacyFuel`: the frozen producer and consumer of
`IterationItemsErasure.lean` beside the shared bodies, over the frozen product layer of ledger E-33). The
guards compare the printed outcome and final state, including cells and their order, and check the production
outcome (`runResult`). `legacyFuel_eq` with `productFuel_eq` (`legacyFuel_current`) proves the former evaluator
equal to the translation of the sum type's evaluator as it stood until 2026-12-05
(`HandBuiltCallbackStages.historicalEvalFuel`). The current one differs from that evaluator only where a `map` or
`filter` binding takes no supplied callback cell, which no whole program produces.
The programs cover `reduce` over empty and non-empty collections (its deferred start demanded once, or never
when the reducer ignores it), `filter` and `map` stages, their empty collections and an arity failure, pending
lists under `take`, `count` and a second stage, selective and strict reads, a retained collector slice and an
argument view. Then the derived view of each alternative's record, and the synthetic former record on which
the former consumer and the current one disagree. These complement, never replace, the universal theorems of
`IterationItemsErasure.lean`.
-/

namespace KatLang.IterationItemsErasureGuards

/-- The guard fuel: every program below completes within it (`agrees`). -/
def fuel : Nat := 400

def runNow (e : Expr) : Except Error Result × EvalState :=
  (PublicRunBridge.runResultWith (evalFuel fuel) e).runState EvalState.empty

def runFormer (e : Expr) : Except Error Result × EvalState :=
  (PublicRunBridge.runResultWith (legacyFuel fuel).other e).runState EvalState.empty

/-- Compare the printed outcome and final state of a completed run and its production outcome. -/
def agrees (e : Expr) : Bool :=
  let now := runNow e
  !now.1.isIncomplete && reprStr now == reprStr (runFormer e) && reprStr now.1 == reprStr (runResult e)

def valueIs (e : Expr) (expected : Result) : Bool :=
  match (runNow e).1 with
  | .ok value => value == expected
  | .error _ => false

def failsWith (p : Error → Bool) (e : Expr) : Bool :=
  match (runNow e).1 with
  | .error err => p err
  | .ok _ => false

/-- Programs over the declarations of `CoreTests/BuiltinArgumentRoles.lean`: `Id`, `Bad = Id(1) / 0`,
    `A = Id(5)`, `Add(e, a) = e + a`, `Pick(e, a) = e`, `Inc(z) = z + 1`, … -/
def br (out : List Expr) : Expr := KatLangTests.brRoot out
def c (f : String) (as : List Expr) : Expr := KatLangTests.brCall f as
def list (xs : List Expr) : Expr := .listLiteral xs
def big : Expr := .algorithmExpr (alg ["x"] [] [] [.compare .gt (param "x") (num 1)])
def two : List Expr := [num 1, num 2]
def three : List Expr := [num 1, num 2, num 3]
def divZero : Error → Bool := KatLangTests.innermostIsDivByZero

/-! ## `reduce`: the fold reads the derived view; an empty collection demands the start once -/

#guard agrees (br [c "reduce" [list two, resolve "Add", c "Id" [num 5]]])
#guard valueIs (br [c "reduce" [list two, resolve "Add", c "Id" [num 5]]]) (.atom 8)
#guard agrees (br [c "reduce" [list [], resolve "Add", c "Id" [num 5]]])
#guard valueIs (br [c "reduce" [list [], resolve "Add", c "Id" [num 5]]]) (.atom 5)
-- a reducer that never reads its accumulator leaves the deferred start undemanded
#guard agrees (br [c "reduce" [list two, resolve "Pick", resolve "Bad"]])
#guard valueIs (br [c "reduce" [list two, resolve "Pick", resolve "Bad"]]) (.atom 2)
-- the start of an empty fold is demanded, and its failure is the call's
#guard agrees (br [c "reduce" [list [], resolve "Add", resolve "Bad"]])
#guard failsWith divZero (br [c "reduce" [list [], resolve "Add", resolve "Bad"]])
-- a failing element reaches the reducer only through its position
#guard agrees (br [c "reduce" [list [num 1, resolve "Bad"], resolve "Add", num 0]])
#guard failsWith divZero (br [c "reduce" [list [num 1, resolve "Bad"], resolve "Add", num 0]])

/-! ## `filter` and `map`: stages over the positions; an empty collection is `[]` at once -/

#guard agrees (br [c "map" [list two, resolve "Inc"]])
#guard valueIs (br [c "map" [list two, resolve "Inc"]]) (.listValue [.atom 2, .atom 3])
#guard agrees (br [c "filter" [list three, big]])
#guard valueIs (br [c "filter" [list three, big]]) (.listValue [.atom 2, .atom 3])
#guard agrees (br [c "map" [list [], resolve "Bad"]])
#guard valueIs (br [c "map" [list [], resolve "Bad"]]) (.listValue [])
#guard agrees (br [c "filter" [list [], resolve "Bad"]])
#guard valueIs (br [c "filter" [list [], resolve "Bad"]]) (.listValue [])
-- the mapper's arity failure, reached when the mapped position is read
#guard agrees (br [c "map" [list [num 1], resolve "A"]])
#guard failsWith (KatLangTests.innermostIsArityMismatch 0 1) (br [c "map" [list [num 1], resolve "A"]])

/-! ## Pending lists: a later stage binds the candidates, never a prepared list -/

#guard agrees (br [c "take" [c "map" [list three, resolve "Inc"], num 2]])
#guard valueIs (br [c "take" [c "map" [list three, resolve "Inc"], num 2]]) (.listValue [.atom 2, .atom 3])
#guard agrees (br [c "count" [c "filter" [list three, big]]])
#guard valueIs (br [c "count" [c "filter" [list three, big]]]) (.atom 2)
#guard agrees (br [c "map" [c "map" [list two, resolve "Inc"], resolve "Inc"]])
#guard valueIs (br [c "map" [c "map" [list two, resolve "Inc"], resolve "Inc"]]) (.listValue [.atom 3, .atom 4])
#guard agrees (br [c "reduce" [c "map" [list two, resolve "Inc"], resolve "Add", num 0]])
#guard valueIs (br [c "reduce" [c "map" [list two, resolve "Inc"], resolve "Add", num 0]]) (.atom 5)

/-! ## Selective and strict reads -/

#guard agrees (br [c "first" [list [num 1, resolve "Bad"]]])
#guard valueIs (br [c "first" [list [num 1, resolve "Bad"]]]) (.atom 1)
#guard agrees (br [c "count" [list [resolve "Bad", resolve "Bad"]]])
#guard valueIs (br [c "count" [list [resolve "Bad", resolve "Bad"]]]) (.atom 2)
#guard agrees (br [c "sum" [list three]])
#guard valueIs (br [c "sum" [list three]]) (.atom 6)
#guard agrees (br [c "sum" [list [num 1, resolve "Bad"]]])
#guard failsWith divZero (br [c "sum" [list [num 1, resolve "Bad"]]])

/-! ## A retained collector slice and an argument view bind no prepared items -/

/-- `F(*xs) = body` called with `1, 1 / 0, 3`. -/
def collector (body : List Expr) : Expr :=
  .algorithmExpr (alg [] [] []
    [.call (.algorithmExpr (KatLangTests.SelectiveCollectorReads.collecting body))
      [num 1, KatLangTests.SelectiveCollectorReads.bad, num 3]])

def xs : Expr := KatLangTests.SelectiveCollectorReads.xs

#guard agrees (collector [c "count" [xs]])
#guard valueIs (collector [c "count" [xs]]) (.atom 3)
#guard agrees (collector [c "first" [xs]])
#guard valueIs (collector [c "first" [xs]]) (.atom 1)
#guard agrees (collector [c "take" [xs, num 1]])
#guard valueIs (collector [c "take" [xs, num 1]]) (.listValue [.atom 1])

/-- `R = Capture(Add(10, 20))` with `rows`, as in `ArgumentViewGuards.lean`. -/
def captured (rows : List Expr) : Expr :=
  KatLang.CallReferenceGuards.program (KatLang.ArgumentViewGuards.withR KatLang.ArgumentViewGuards.add1020) rows

def viewOf : Expr := KatLang.ArgumentViewGuards.args KatLang.ArgumentViewGuards.R

#guard agrees (captured [c "count" [viewOf]])
#guard valueIs (captured [c "count" [viewOf]]) (.atom 2)
#guard agrees (captured [c "last" [viewOf]])
#guard valueIs (captured [c "last" [viewOf]]) (.atom 20)

/-! ## The derived view of each alternative's record -/

def ordinaryRecord : BoundCollectionAlternatives.ProductBoundSequenceBuiltinArguments :=
  { preparedInput := { items := [.atom 1, .atom 2, .atom 3] }, suffixArgs := [] }

#guard ordinaryRecord.iterationItems == [(.atom 1, 1), (.atom 2, 1), (.atom 3, 1)]
#guard ({ preparedInput := { items := [] }, suffixArgs := [], view? := some 4 } :
  BoundCollectionAlternatives.ProductBoundSequenceBuiltinArguments).iterationItems.isEmpty
#guard ({ preparedInput := { items := [] }, suffixArgs := [], slice? := some [4, 5] } :
  BoundCollectionAlternatives.ProductBoundSequenceBuiltinArguments).iterationItems.isEmpty
#guard ({ preparedInput := { items := [] }, suffixArgs := [], pending? := some [(4, 5)] } :
  BoundCollectionAlternatives.ProductBoundSequenceBuiltinArguments).iterationItems.isEmpty
-- derivation stores exactly the view, and erasure gives the record back
#guard (withIteration ordinaryRecord).iterationItems == ordinaryRecord.iterationItems
#guard reprStr (withIteration ordinaryRecord).erase == reprStr ordinaryRecord

/-! ## The synthetic former record -/

-- its stored item is not the view of its (empty) prepared items, which is all its erasure keeps
#guard syntheticRecord.iterationItems != syntheticRecord.erase.iterationItems
#guard reprStr syntheticRecord.erase ==
  reprStr (withIteration { preparedInput := { items := [] }, suffixArgs := [] }).erase

def syntheticCall : EvalCall := .applyBuiltinCountedSequence .filterBuiltin {} [] { callStack := [] } []

-- the former consumer reads the stored item and asks for the predicate, which this oracle refuses …
#guard match (((legacyStep (syntheticOracle .badArity)).other syntheticCall : EvalM CountedResult).runState {}).1 with
  | .error err => KatLangTests.innermostIsBadArity err
  | .ok _ => false
-- … while the product consumer over the erased oracle finds no prepared item
#guard match (((BoundCollectionAlternatives.productStep (syntheticOracle .badArity).erased).other syntheticCall :
    EvalM CountedResult).runState {}).1 with
  | .ok (value, _) => value == .listValue []
  | .error _ => false

end KatLang.IterationItemsErasureGuards
