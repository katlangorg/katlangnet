import KatLangArityLaws.BoundCollectionAlternatives
import KatLangArityLaws.PublicRunBridge
import KatLangArityLaws.ArgumentViewGuards
import CoreTests.BuiltinArgumentRoles
import CoreTests.SelectiveCollectorReads

open KatLang KatLang.BoundCollectionAlternatives

/-!
# Guards for the bound collection as a sum of its alternatives (ledger E-33)

Whole programs run through the public run composition (`PublicRunBridge.runResultWith`) twice: over the
CURRENT evaluator core (`evalFuel`) and over the FORMER one (`productFuel`: the frozen product producer and
consumer of `BoundCollectionAlternatives.lean` beside the shared bodies). The guards compare the printed
outcome and final state, including cells and their order, and check the production outcome (`runResult`).
`productFuel_eq` proves the former evaluator equal to the translation of the sum type's evaluator as it stood
until 2026-12-05 (`HandBuiltCallbackStages.historicalEvalFuel`). The current one differs from that evaluator only
where a `map` or `filter` binding takes no supplied callback cell or carries controls its metadata does not
describe, which no whole program produces: every argument the evaluator builds is a supplied cell under the
builtin's own metadata (`HandBuiltCallbackStages.historicalEvalStep_eq_checked`).

The programs cover every alternative of a binding and its failures:
* ORDINARY: `count`; `reduce` over an empty collection (its deferred start demanded once, its failure the
  call's) and a non-empty one (a start the reducer never reads stays undemanded); `map` and `filter` stages and
  an empty `map`; a strict `sum` and a selective `first`.
* ARGUMENT VIEW: `count` and `last` read the view's cells; `take` refuses the view before its control is
  demanded.
* RETAINED SLICE: `count`, `first` and `take` read only the cells they select; `take` validates its control
  before any cell.
* PENDING CANDIDATES: `take` stops after its quota, `count` discovers a filter stage's matches, `filter` and
  `map` preserve pending verdicts from that stage, and `take` validates its control before discovery.
* FAILURES: the ordered arity gate (an extra or a missing argument is the arity error, before any argument is
  demanded) and a failing callback demand.
Then the precedence of each alternative's former record, and three CONTRADICTORY former records read by the
frozen consumer and by the current consumer over their precedence (`witnessOracle`): an argument view beside a
slice, a pending list and an item; a retained slice beside an item; a pending list beside an item. These
complement, never replace, the universal theorems of `BoundCollectionAlternatives.lean`.
-/

namespace KatLang.BoundCollectionAlternativesGuards

/-- The guard fuel: every program below completes within it (`agrees`). -/
def fuel : Nat := 400

def runNow (e : Expr) : Except Error Result × EvalState :=
  (PublicRunBridge.runResultWith (evalFuel fuel) e).runState EvalState.empty

def runFormer (e : Expr) : Except Error Result × EvalState :=
  (PublicRunBridge.runResultWith (productFuel fuel).other e).runState EvalState.empty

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
def gtAlg (n : Int) : Expr := .algorithmExpr (alg ["x"] [] [] [.compare .gt (param "x") (num n)])
def two : List Expr := [num 1, num 2]
def three : List Expr := [num 1, num 2, num 3]
def divZero : Error → Bool := KatLangTests.innermostIsDivByZero
def invalidTakeCount : Error → Bool :=
  KatLangTests.innermostIsTypeMismatch "take count must be exactly one whole-number value, but was a Boolean value: true"

/-! ## The ordinary alternative -/

#guard agrees (br [c "count" [list three]])
#guard valueIs (br [c "count" [list three]]) (.atom 3)
#guard agrees (br [c "reduce" [list two, resolve "Add", c "Id" [num 5]]])
#guard valueIs (br [c "reduce" [list two, resolve "Add", c "Id" [num 5]]]) (.atom 8)
-- zero items: the deferred start is demanded once and is the value …
#guard agrees (br [c "reduce" [list [], resolve "Add", c "Id" [num 5]]])
#guard valueIs (br [c "reduce" [list [], resolve "Add", c "Id" [num 5]]]) (.atom 5)
-- … and its failure is the call's
#guard agrees (br [c "reduce" [list [], resolve "Add", resolve "Bad"]])
#guard failsWith divZero (br [c "reduce" [list [], resolve "Add", resolve "Bad"]])
-- a reducer that never reads its accumulator leaves the deferred start undemanded
#guard agrees (br [c "reduce" [list two, resolve "Pick", resolve "Bad"]])
#guard valueIs (br [c "reduce" [list two, resolve "Pick", resolve "Bad"]]) (.atom 2)
#guard agrees (br [c "map" [list two, resolve "Inc"]])
#guard valueIs (br [c "map" [list two, resolve "Inc"]]) (.listValue [.atom 2, .atom 3])
#guard agrees (br [c "filter" [list three, gtAlg 1]])
#guard valueIs (br [c "filter" [list three, gtAlg 1]]) (.listValue [.atom 2, .atom 3])
#guard agrees (br [c "map" [list [], resolve "Bad"]])
#guard valueIs (br [c "map" [list [], resolve "Bad"]]) (.listValue [])
#guard agrees (br [c "sum" [list [num 1, resolve "Bad"]]])
#guard failsWith divZero (br [c "sum" [list [num 1, resolve "Bad"]]])
#guard agrees (br [c "first" [list [num 1, resolve "Bad"]]])
#guard valueIs (br [c "first" [list [num 1, resolve "Bad"]]]) (.atom 1)

/-! ## The argument-view alternative -/

/-- `R = Capture(Add(10, 20))` with `rows`, as in `ArgumentViewGuards.lean`. -/
def captured (rows : List Expr) : Expr :=
  KatLang.CallReferenceGuards.program (KatLang.ArgumentViewGuards.withR KatLang.ArgumentViewGuards.add1020) rows

def viewOf : Expr := KatLang.ArgumentViewGuards.args KatLang.ArgumentViewGuards.R

#guard agrees (captured [c "count" [viewOf]])
#guard valueIs (captured [c "count" [viewOf]]) (.atom 2)
#guard agrees (captured [c "last" [viewOf]])
#guard valueIs (captured [c "last" [viewOf]]) (.atom 20)
-- `take` refuses the view, before its control is demanded
#guard agrees (captured [c "take" [viewOf, num 1]])
#guard failsWith (KatLangTests.innermostIsTypeMismatch (argumentViewUnsupportedMessage "take"))
  (captured [c "take" [viewOf, num 1]])
#guard agrees (captured [c "take" [viewOf, .binary .div (num 1) (num 0)]])
#guard failsWith (KatLangTests.innermostIsTypeMismatch (argumentViewUnsupportedMessage "take"))
  (captured [c "take" [viewOf, .binary .div (num 1) (num 0)]])

/-! ## The retained-slice alternative -/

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
-- the control is validated before any cell (the failing cell is never read)
#guard agrees (collector [c "take" [xs, .boolLiteral true]])
#guard failsWith invalidTakeCount (collector [c "take" [xs, .boolLiteral true]])

/-! ## The pending-candidates alternative -/

-- The first verdict rejects 1, the next accepts 2, and the quota leaves Bad unread.
def filteredTail : Expr := c "filter" [list [num 1, num 2, resolve "Bad"], gtAlg 1]

#guard agrees (br [c "take" [filteredTail, num 1]])
#guard valueIs (br [c "take" [filteredTail, num 1]]) (.listValue [.atom 2])
#guard agrees (br [c "count" [c "filter" [list three, gtAlg 1]]])
#guard valueIs (br [c "count" [c "filter" [list three, gtAlg 1]]]) (.atom 2)
-- a second filter keeps the first one's candidates pending; its matches are discovered when read
#guard agrees (br [c "filter" [c "filter" [list three, gtAlg 1], gtAlg 2]])
#guard valueIs (br [c "filter" [c "filter" [list three, gtAlg 1], gtAlg 2]]) (.listValue [.atom 3])
#guard agrees (br [c "count" [c "filter" [c "filter" [list three, gtAlg 1], gtAlg 2]]])
#guard valueIs (br [c "count" [c "filter" [c "filter" [list three, gtAlg 1], gtAlg 2]]]) (.atom 1)
-- Counting mapped candidates discovers the filter verdicts without invoking the invalid mapper.
def filteredThree : Expr := c "filter" [list three, gtAlg 1]
#guard agrees (br [c "count" [c "map" [filteredThree, resolve "A"]]])
#guard valueIs (br [c "count" [c "map" [filteredThree, resolve "A"]]]) (.atom 2)
#guard agrees (br [c "map" [filteredThree, resolve "Inc"]])
#guard valueIs (br [c "map" [filteredThree, resolve "Inc"]]) (.listValue [.atom 3, .atom 4])
-- `take` validates its control before any candidate (the failing element is never read)
def invalidPendingTake : Expr := br [c "take" [c "filter" [list [resolve "Bad"], gtAlg 1], .boolLiteral true]]
#guard agrees invalidPendingTake
#guard failsWith invalidTakeCount invalidPendingTake

/-! ## Failures -/

-- the ordered arity gate: an extra argument is the arity error, and neither argument is demanded
#guard agrees (br [c "count" [resolve "Bad", resolve "Bad"]])
#guard failsWith (KatLangTests.innermostIsArityMismatch 1 2) (br [c "count" [resolve "Bad", resolve "Bad"]])
-- a missing control
#guard agrees (br [c "take" [list two]])
#guard failsWith (KatLangTests.innermostIsArityMismatch 2 1) (br [c "take" [list two]])
-- a failing callback demand: the mapper's arity, reached when the mapped position is read
#guard agrees (br [c "map" [list [num 1], resolve "A"]])
#guard failsWith (KatLangTests.innermostIsArityMismatch 0 1) (br [c "map" [list [num 1], resolve "A"]])

/-! ## The former records -/

-- each alternative's former record is read back as the alternative
#guard reprStr (ofProduct (toProduct (.ordinary { items := [.atom 1] } []))) ==
  reprStr (BoundSequenceBuiltinArguments.ordinary { items := [.atom 1] } [])
#guard reprStr (ofProduct (toProduct (.argumentView 4))) == reprStr (BoundSequenceBuiltinArguments.argumentView 4)
#guard reprStr (ofProduct (toProduct (.retainedSlice [4, 5] [.wholeNumber 1]))) ==
  reprStr (BoundSequenceBuiltinArguments.retainedSlice [4, 5] [.wholeNumber 1])
#guard reprStr (ofProduct (toProduct (.pendingCandidates [(4, 5)] []))) ==
  reprStr (BoundSequenceBuiltinArguments.pendingCandidates [(4, 5)] [])
-- the contradictory record is read as its argument view, and its round trip forgets the rest
#guard reprStr (ofProduct contradictoryRecord) == reprStr (BoundSequenceBuiltinArguments.argumentView 0)
#guard reprStr (toProduct (ofProduct contradictoryRecord)) != reprStr contradictoryRecord

/-! ## Contradictory former records under the frozen consumer -/

/-- A former oracle whose binding answer is `r`, whose argument-view reader answers with the view's plan as an
    atom, and whose every other request fails with `badArity`. -/
def witnessOracle (r : ProductBoundSequenceBuiltinArguments) : ProductOracle :=
  ⟨fun c => match c with
    | .evalArgumentViewBuiltin _ a => pure (.atom (Int.ofNat a), 1)
    | _ => EvalM.error .badArity,
   fun _ _ _ _ _ => pure r⟩

def countCall : EvalCall := .applyBuiltinCountedSequence .countBuiltin {} [] { callStack := [] } []

/-- The frozen consumer over `r`, and the current consumer over its precedence. -/
def formerCountRun (r : ProductBoundSequenceBuiltinArguments) : EvalM CountedResult :=
  (productStep (witnessOracle r)).other countCall

def currentCountRun (r : ProductBoundSequenceBuiltinArguments) : EvalM CountedResult :=
  evalStep (witnessOracle r).erased countCall

/-- Their printed outcomes. -/
def formerCount (r : ProductBoundSequenceBuiltinArguments) : String := reprStr ((formerCountRun r).runState {}).1

def currentCount (r : ProductBoundSequenceBuiltinArguments) : String := reprStr ((currentCountRun r).runState {}).1

/-- A retained slice beside a prepared item. -/
def sliceAndItem : ProductBoundSequenceBuiltinArguments :=
  { preparedInput := { items := [.atom 5] }, suffixArgs := [], slice? := some [] }

/-- A pending list beside a prepared item. -/
def pendingAndItem : ProductBoundSequenceBuiltinArguments :=
  { preparedInput := { items := [.atom 5] }, suffixArgs := [], pending? := some [] }

-- the view is read first: the reader's answer for plan 0, not the slice's cells or the item
#guard formerCount contradictoryRecord == reprStr (Except.ok (Result.atom 0, 1) : Except Error CountedResult)
#guard formerCount contradictoryRecord == currentCount contradictoryRecord
-- the slice is read before the item: an empty slice counts 0, the item would count 1
#guard formerCount sliceAndItem == reprStr (Except.ok (Result.atom 0, 1) : Except Error CountedResult)
#guard formerCount sliceAndItem == currentCount sliceAndItem
-- a pending list is read before the item: `count` is never bound to one, so it is the arity error
#guard match ((formerCountRun pendingAndItem).runState {}).1 with
  | .error err => KatLangTests.innermostIsArityMismatch 1 0 err
  | .ok _ => false
#guard formerCount pendingAndItem == currentCount pendingAndItem
-- none of them is well-formed: the former oracle is not the translation of its precedence
#guard reprStr (toProduct (ofProduct sliceAndItem)) != reprStr sliceAndItem
#guard reprStr (toProduct (ofProduct pendingAndItem)) != reprStr pendingAndItem

end KatLang.BoundCollectionAlternativesGuards
