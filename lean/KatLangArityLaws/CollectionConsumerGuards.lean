import KatLangArityLaws.PublicRunBridge
import KatLangArityLaws.ArgumentViewGuards
import CoreTests.BuiltinArgumentRoles
import CoreTests.SelectiveCollectorReads

open KatLang

/-!
# Guards for the consumers of a bound collection (ledger E-32, E-33)

Whole programs run through the public run composition (`PublicRunBridge.runResultWith`) over the bounded
evaluator core (`evalFuel`). Each guard checks that the bounded run completes with the outcome of the
production run (`runResult`) and pins that outcome, a value or an error.

The programs cover every alternative of a binding (`BoundSequenceBuiltinArguments`) and its failures:
* ORDINARY: `count`; `reduce` over an empty collection (its deferred start demanded once, its failure the
  call's) and a non-empty one (a start the reducer never reads stays undemanded); `map` and `filter` stages
  and their empty collections; strict `sum`, selective `first` and `count`.
* ARGUMENT VIEW: `count` and `last` read the view's cells; `take` refuses the view before its control is
  demanded.
* RETAINED SLICE: `count`, `first` and `take` read only the cells they select; `take` validates its control
  before any cell.
* PENDING CANDIDATES: `take` stops after its quota, `count` discovers a filter stage's matches, `map`,
  `filter` and `reduce` read another stage's pending list, and `take` validates its control before discovery.
* FAILURES: the ordered arity gate (an extra or a missing argument is the arity error, before any argument
  is demanded) and a failing callback demand.
-/

namespace KatLang.CollectionConsumerGuards

/-- The guard fuel: every program below completes within it (`settles`). -/
def fuel : Nat := 400

/-- The outcome of the bounded run. -/
def outcome (e : Expr) : Except Error Result :=
  ((PublicRunBridge.runResultWith (evalFuel fuel) e).runState EvalState.empty).1

/-- The bounded run completes with the outcome of the production run. -/
def settles (e : Expr) : Bool :=
  let now := outcome e
  !now.isIncomplete && reprStr now == reprStr (runResult e)

/-- The bounded run settles with the value `expected`. -/
def valueIs (e : Expr) (expected : Result) : Bool :=
  settles e && match outcome e with
    | .ok value => value == expected
    | .error _ => false

/-- The bounded run settles with an error that satisfies `p`. -/
def failsWith (p : Error → Bool) (e : Expr) : Bool :=
  settles e && match outcome e with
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

#guard valueIs (br [c "count" [list three]]) (.atom 3)
#guard valueIs (br [c "reduce" [list two, resolve "Add", c "Id" [num 5]]]) (.atom 8)
-- zero items: the deferred start is demanded once and is the value …
#guard valueIs (br [c "reduce" [list [], resolve "Add", c "Id" [num 5]]]) (.atom 5)
-- … and its failure is the call's
#guard failsWith divZero (br [c "reduce" [list [], resolve "Add", resolve "Bad"]])
-- a reducer that never reads its accumulator leaves the deferred start undemanded
#guard valueIs (br [c "reduce" [list two, resolve "Pick", resolve "Bad"]]) (.atom 2)
-- a failing element reaches the reducer only through its position
#guard failsWith divZero (br [c "reduce" [list [num 1, resolve "Bad"], resolve "Add", num 0]])
#guard valueIs (br [c "map" [list two, resolve "Inc"]]) (.listValue [.atom 2, .atom 3])
#guard valueIs (br [c "filter" [list three, gtAlg 1]]) (.listValue [.atom 2, .atom 3])
-- an empty collection is `[]` at once
#guard valueIs (br [c "map" [list [], resolve "Bad"]]) (.listValue [])
#guard valueIs (br [c "filter" [list [], resolve "Bad"]]) (.listValue [])
#guard valueIs (br [c "sum" [list three]]) (.atom 6)
#guard failsWith divZero (br [c "sum" [list [num 1, resolve "Bad"]]])
#guard valueIs (br [c "first" [list [num 1, resolve "Bad"]]]) (.atom 1)
#guard valueIs (br [c "count" [list [resolve "Bad", resolve "Bad"]]]) (.atom 2)

/-! ## The argument-view alternative -/

/-- `R = Capture(Add(10, 20))` with `rows`, as in `ArgumentViewGuards.lean`. -/
def captured (rows : List Expr) : Expr :=
  KatLang.CallReferenceGuards.program (KatLang.ArgumentViewGuards.withR KatLang.ArgumentViewGuards.add1020) rows

def viewOf : Expr := KatLang.ArgumentViewGuards.args KatLang.ArgumentViewGuards.R

#guard valueIs (captured [c "count" [viewOf]]) (.atom 2)
#guard valueIs (captured [c "last" [viewOf]]) (.atom 20)
-- `take` refuses the view, before its control is demanded
#guard failsWith (KatLangTests.innermostIsTypeMismatch (argumentViewUnsupportedMessage "take"))
  (captured [c "take" [viewOf, num 1]])
#guard failsWith (KatLangTests.innermostIsTypeMismatch (argumentViewUnsupportedMessage "take"))
  (captured [c "take" [viewOf, .binary .div (num 1) (num 0)]])

/-! ## The retained-slice alternative -/

/-- `F(*xs) = body` called with `1, 1 / 0, 3`. -/
def collector (body : List Expr) : Expr :=
  .algorithmExpr (alg [] [] []
    [.call (.algorithmExpr (KatLangTests.SelectiveCollectorReads.collecting body))
      [num 1, KatLangTests.SelectiveCollectorReads.bad, num 3]])

def xs : Expr := KatLangTests.SelectiveCollectorReads.xs

#guard valueIs (collector [c "count" [xs]]) (.atom 3)
#guard valueIs (collector [c "first" [xs]]) (.atom 1)
#guard valueIs (collector [c "take" [xs, num 1]]) (.listValue [.atom 1])
-- the control is validated before any cell (the failing cell is never read)
#guard failsWith invalidTakeCount (collector [c "take" [xs, .boolLiteral true]])

/-! ## The pending-candidates alternative -/

-- The first verdict rejects 1, the next accepts 2, and the quota leaves Bad unread.
def filteredTail : Expr := c "filter" [list [num 1, num 2, resolve "Bad"], gtAlg 1]

#guard valueIs (br [c "take" [filteredTail, num 1]]) (.listValue [.atom 2])
#guard valueIs (br [c "take" [c "map" [list three, resolve "Inc"], num 2]]) (.listValue [.atom 2, .atom 3])
#guard valueIs (br [c "count" [c "filter" [list three, gtAlg 1]]]) (.atom 2)
-- a second filter keeps the first one's candidates pending; its matches are discovered when read
#guard valueIs (br [c "filter" [c "filter" [list three, gtAlg 1], gtAlg 2]]) (.listValue [.atom 3])
#guard valueIs (br [c "count" [c "filter" [c "filter" [list three, gtAlg 1], gtAlg 2]]]) (.atom 1)
-- Counting mapped candidates discovers the filter verdicts without invoking the invalid mapper.
def filteredThree : Expr := c "filter" [list three, gtAlg 1]
#guard valueIs (br [c "count" [c "map" [filteredThree, resolve "A"]]]) (.atom 2)
#guard valueIs (br [c "map" [filteredThree, resolve "Inc"]]) (.listValue [.atom 3, .atom 4])
#guard valueIs (br [c "map" [c "map" [list two, resolve "Inc"], resolve "Inc"]]) (.listValue [.atom 3, .atom 4])
#guard valueIs (br [c "reduce" [c "map" [list two, resolve "Inc"], resolve "Add", num 0]]) (.atom 5)
-- `take` validates its control before any candidate (the failing element is never read)
#guard failsWith invalidTakeCount
  (br [c "take" [c "filter" [list [resolve "Bad"], gtAlg 1], .boolLiteral true]])

/-! ## Failures -/

-- the ordered arity gate: an extra argument is the arity error, and neither argument is demanded
#guard failsWith (KatLangTests.innermostIsArityMismatch 1 2) (br [c "count" [resolve "Bad", resolve "Bad"]])
-- a missing control
#guard failsWith (KatLangTests.innermostIsArityMismatch 2 1) (br [c "take" [list two]])
-- a failing callback demand: the mapper's arity, reached when the mapped position is read
#guard failsWith (KatLangTests.innermostIsArityMismatch 0 1) (br [c "map" [list [num 1], resolve "A"]])

end KatLang.CollectionConsumerGuards
