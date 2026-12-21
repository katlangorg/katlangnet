import KatLangArityLaws.SelectionLoop
import KatLangArityLaws.ArgumentViewGuards

open KatLang KatLang.SelectionLoop

/-!
# The ONE ordered selection loop, executed at production

Executable witnesses beside the kernel theorems of `SelectionLoop.lean`. Whole programs run through
the public run (`runResultM`, from `EvalState.empty`) and are observed as the run's outcome TOGETHER
WITH the `tick()` counter of its exit state, also when the run fails: every selector demand,
predicate verdict and cell demand that calls `tick()` is counted, so a guard pins which requests ran.
The receivers are a completed filter, an argument view (R.Arguments, using the fixtures of
ArgumentViewGuards.lean) and a list literal. Each pins an empty, an invalid, an out-of-range, a
repeated and an effectful selector supply. The legacy column runs the `.index` arm written over the
two retired loops (legacyIndexArm) over production on receivers that evaluate in the prelude
context, and compares outcome AND whole exit state with the current arm.
-/

namespace KatLang.SelectionLoopGuards

def tick : Expr := .call (.resolve "tick") []
def gt (a b : Expr) : Expr := .comparison a [{ op := .gt, operand := b }]
def sub (a b : Expr) : Expr := .binary .sub a b
def neg (n : Int) : Expr := .unary .minus (.num n)
def block (param : String) (body : Expr) : Expr := .algorithmExpr (alg [param] [] [] [body])

/-- The public run: its outcome and the `tick()` counter of its exit state. -/
def runTicks (e : Expr) : EvalOutcome Result × Nat :=
  match (runResultM e).runState EvalState.empty with
  | (outcome, s) => (outcome, s.tickCounter)

def gives (r : EvalOutcome Result × Nat) (v : Result) (ticks : Nat) : Bool :=
  match r with
  | (.ok value, n) => value == v && n == ticks
  | _ => false

def failsBadIndex (r : EvalOutcome Result × Nat) (ticks : Nat) : Bool :=
  match r with
  | (.error e, n) =>
      (match KatLang.CallReferenceGuards.innermost e with | .badIndex => true | _ => false) && n == ticks
  | _ => false

def failsNotANumber (r : EvalOutcome Result × Nat) (ticks : Nat) : Bool :=
  match r with
  | (.error e, n) =>
      (match KatLang.CallReferenceGuards.innermost e with | .typeMismatch _ _ => true | _ => false) && n == ticks
  | _ => false

def atoms (xs : List Int) : Result := .sequenceValue (xs.map Result.atom)

/-! ## 1. A filter completes before the selectors run -/

/-- `Big(n) = tick() > 0 and n > 2`: every verdict is one `tick`. -/
def bigAlg : Algorithm := alg ["n"] [] [] [.binary .and (gt tick (.num 0)) (gt (.param "n") (.num 2))]

/-- `F = [1, 2, 3, 4].filter(Big)`: positions 0 and 1 are the candidates 3 and 4. -/
def filteredAlg : Algorithm :=
  alg [] [] [] [.dotCall (.listLiteral [.num 1, .num 2, .num 3, .num 4]) "filter" (some [.resolve "Big"])]

def onF (selectors : List Expr) : EvalOutcome Result × Nat :=
  runTicks (.algorithmExpr (algPrivate [] [] [("Big", bigAlg), ("F", filteredAlg)]
    [.index (.resolve "F") selectors]))

-- Even an empty or invalid selector supply follows all four predicates.
#guard gives (onF []) (atoms []) 4
#guard gives (onF [.num 0, .num 0]) (atoms [3, 3]) 4
#guard gives (onF [.num 1, .num 0]) (atoms [4, 3]) 4
#guard failsBadIndex (onF [neg 1, .num 0]) 4
#guard failsNotANumber (onF [.boolLiteral true, .num 0]) 4
-- Once a selector fails, a later selector never runs.
#guard failsBadIndex (onF [.num 0, .num 2, tick]) 4
#guard gives (onF [sub tick (.num 5), sub tick (.num 5)]) (atoms [3, 4]) 6

/-! ## 2. An argument view: the supply prepared after a valid selector, one cell demanded -/

/-- `R = Capture(Add(tick(), tick()))`: the view's two cells each run `tick()` when demanded. -/
def onView (selectors : List Expr) : EvalOutcome Result × Nat :=
  runTicks (KatLang.CallReferenceGuards.program
    (KatLang.ArgumentViewGuards.withR (KatLang.ArgumentViewGuards.callF "Add" [tick, tick]))
    [.index (KatLang.ArgumentViewGuards.args KatLang.ArgumentViewGuards.R) selectors])

-- EMPTY: no supply, no cell.
#guard gives (onView []) (atoms []) 0
-- ORDER AND REPETITION: cell 1 is demanded first (tick 1), cell 0 second (tick 2); the repeated
-- selector finds cell 1's memo.
#guard gives (onView [.num 1, .num 0, .num 1]) (atoms [1, 2, 1]) 2
-- INVALID: no cell demanded and the later selector `tick()` never demanded.
#guard failsBadIndex (onView [neg 1, tick]) 0
#guard failsNotANumber (onView [.boolLiteral true, tick]) 0
-- OUT OF RANGE: past the two cells; no cell demanded, the later selector never demanded.
#guard failsBadIndex (onView [.num 2, tick]) 0
-- EFFECTFUL: `tick()` is 1 and demands cell 1 (tick 2); `tick() - 2` is then 1, cell 1's memo.
-- Demanding both selectors first would select cells 1 and 0, both demanded after them.
#guard gives (onView [tick, sub tick (.num 2)]) (atoms [2, 2]) 3

/-! ## 3. A list literal completes in written order -/

def onList (items : List Expr) (selectors : List Expr) : EvalOutcome Result × Nat :=
  runTicks (.algorithmExpr (algPrivate [] [] [] [.index (.listLiteral items) selectors]))

#guard gives (onList [tick] []) (atoms []) 1
#guard failsBadIndex (onList [tick] [neg 1, tick]) 1
#guard failsNotANumber (onList [tick] [.boolLiteral true, tick]) 1
#guard gives (onList [tick, tick, tick] [.num 2, .num 0, .num 2]) (atoms [3, 1, 3]) 3
#guard failsBadIndex (onList [tick, tick] [.num 5, tick]) 2
#guard gives (onList [tick, tick] [sub tick (.num 2), sub tick (.num 4)]) (atoms [2, 1]) 4

/-! ## 4. The legacy column

The arm over the retired loops (`legacyIndexArm evalUnbounded`) against the current `.index` arm,
from the empty state in the prelude context: the same outcome and the same whole exit state. -/

def ctx0 : EvalCtx := { callStack := [preludeAlg] }

def sameAsLegacy (receiver : Expr) (selectors : List Expr) : Bool :=
  reprStr ((evalCounted (.index receiver selectors) ctx0 []).runState EvalState.empty) ==
    reprStr ((legacyIndexArm evalUnbounded receiver selectors ctx0 []).runState EvalState.empty)

/-- `[1, 2, 3, 4].filter{tick() > 0 and n > 2}`. -/
def filterBlock : Expr :=
  .dotCall (.listLiteral [.num 1, .num 2, .num 3, .num 4]) "filter"
    (some [block "n" (.binary .and (gt tick (.num 0)) (gt (.param "n") (.num 2)))])

#guard sameAsLegacy filterBlock []
#guard sameAsLegacy filterBlock [.num 0, .num 0]
#guard sameAsLegacy filterBlock [.num 1, .num 0]
#guard sameAsLegacy filterBlock [neg 1, .num 0]
#guard sameAsLegacy filterBlock [.num 0, .num 2, tick]
#guard sameAsLegacy filterBlock [sub tick (.num 5), sub tick (.num 5)]
#guard sameAsLegacy (.listLiteral [tick, tick, tick]) [.num 2, .num 0, .num 2]
#guard sameAsLegacy (.listLiteral [tick, tick]) [.num 5, tick]
#guard sameAsLegacy (.listLiteral [tick, tick]) [sub tick (.num 3), sub tick (.num 3)]
#guard sameAsLegacy (.listLiteral [.num 10, .num 20]) [.boolLiteral true]

-- A positive control of the comparison itself: the same arm run from a different entry state.
#guard reprStr ((evalCounted (.index (.listLiteral [tick]) [.num 0]) ctx0 []).runState EvalState.empty) !=
  reprStr ((legacyIndexArm evalUnbounded (.listLiteral [tick]) [.num 0] ctx0 []).runState
    { EvalState.empty with tickCounter := 1 })

end KatLang.SelectionLoopGuards
