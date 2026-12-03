import KatLangArityLaws.SelectionLoop
import KatLangArityLaws.ArgumentViewGuards

open KatLang KatLang.SelectionLoop

/-!
# The ONE ordered selection loop, executed at production

Executable witnesses beside the kernel theorems of `SelectionLoop.lean`. Whole programs run through
the public run (`runResultM`, from `EvalState.empty`) and are observed as the run's outcome TOGETHER
WITH the `tick()` counter of its exit state, also when the run fails: every selector demand,
predicate verdict and cell demand that calls `tick()` is counted, so a guard pins which requests ran.
Each reader is covered by its own receiver: a pending `filter` stage (positions discovered on
demand), an argument view (`R.Arguments`, the fixtures of `ArgumentViewGuards.lean`) and a list
literal whose positions are deferred cells. Each pins an empty, an invalid, an out-of-range, a
repeated and an effectful selector supply. The legacy column runs the `.index` arm written over the
three retired loops (`legacyIndexArm`) over production on receivers that evaluate in the prelude
context, and compares outcome AND whole exit state with the current arm.
-/

namespace KatLang.SelectionLoopGuards

def tick : Expr := .call (.resolve "tick") []
def gt (a b : Expr) : Expr := .comparison a [{ op := .gt, operand := b }]
def sub (a b : Expr) : Expr := .binary .sub a b
def neg (n : Int) : Expr := .unary .minus (.num n)
def block (param : String) (body : Expr) : Expr := .algorithmExpr (alg [param] [] [] [body])

/-- The public run: its outcome and the `tick()` counter of its exit state. -/
def runTicks (e : Expr) : Except Error Result × Nat :=
  match (runResultM e).runState EvalState.empty with
  | (outcome, s) => (outcome, s.tickCounter)

def gives (r : Except Error Result × Nat) (v : Result) (ticks : Nat) : Bool :=
  match r with
  | (.ok value, n) => value == v && n == ticks
  | (.error _, _) => false

def failsBadIndex (r : Except Error Result × Nat) (ticks : Nat) : Bool :=
  match r with
  | (.error e, n) =>
      (match KatLang.CallReferenceGuards.innermost e with | .badIndex => true | _ => false) && n == ticks
  | (.ok _, _) => false

def failsNotANumber (r : Except Error Result × Nat) (ticks : Nat) : Bool :=
  match r with
  | (.error e, n) =>
      (match KatLang.CallReferenceGuards.innermost e with | .typeMismatch _ => true | _ => false) && n == ticks
  | (.ok _, _) => false

def atoms (xs : List Int) : Result := .sequenceValue (xs.map Result.atom)

/-! ## 1. A pending `filter` stage: positions discovered on demand -/

/-- `Big(n) = tick() > 0 and n > 2`: every verdict is one `tick`. -/
def bigAlg : Algorithm := alg ["n"] [] [] [.binary .and (gt tick (.num 0)) (gt (.param "n") (.num 2))]

/-- `F = [1, 2, 3, 4].filter(Big)`: positions 0 and 1 are the candidates 3 and 4. -/
def filteredAlg : Algorithm :=
  alg [] [] [] [.dotCall (.listLiteral [.num 1, .num 2, .num 3, .num 4]) "filter" (some [.resolve "Big"])]

def onF (selectors : List Expr) : Except Error Result × Nat :=
  runTicks (.algorithmExpr (algPrivate [] [] [("Big", bigAlg), ("F", filteredAlg)]
    [.index (.resolve "F") selectors]))

-- EMPTY: no discovery.
#guard gives (onF []) (atoms []) 0
-- PREFIX: `F[0, 0]` discovers through candidate 3 only (three verdicts); the repeated selector
-- reuses those verdicts. `F[1, 0]` needs all four verdicts, each evaluated once.
#guard gives (onF [.num 0, .num 0]) (atoms [3, 3]) 3
#guard gives (onF [.num 1, .num 0]) (atoms [4, 3]) 4
-- INVALID: the first selector fails its validation before any verdict.
#guard failsBadIndex (onF [neg 1, .num 0]) 0
#guard failsNotANumber (onF [.boolLiteral true, .num 0]) 0
-- OUT OF RANGE: `F[2]` discovers to exhaustion (four verdicts) and finds no position; the later
-- selector `tick()` is never demanded.
#guard failsBadIndex (onF [.num 0, .num 2, tick]) 4
-- EFFECTFUL: each selector is demanded right before its own discovery. `tick() - 1` is 0 after one
-- tick, its discovery takes three; `tick() - 4` is then 1, its discovery one more. Demanding both
-- selectors first would select `F[0, -2]`.
#guard gives (onF [sub tick (.num 1), sub tick (.num 4)]) (atoms [3, 4]) 6

/-! ## 2. An argument view: the supply prepared after a valid selector, one cell demanded -/

/-- `R = Capture(Add(tick(), tick()))`: the view's two cells each run `tick()` when demanded. -/
def onView (selectors : List Expr) : Except Error Result × Nat :=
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

/-! ## 3. A list literal: deferred positions read in selector order -/

def onList (items : List Expr) (selectors : List Expr) : Except Error Result × Nat :=
  runTicks (.algorithmExpr (algPrivate [] [] [] [.index (.listLiteral items) selectors]))

-- Empty and invalid selector supplies leave the deferred positions untouched.
#guard gives (onList [tick] []) (atoms []) 0
#guard failsBadIndex (onList [tick] [neg 1, tick]) 0
#guard failsNotANumber (onList [tick] [.boolLiteral true, tick]) 0
-- ORDER AND REPETITION: position 2 is read first (tick 1), position 0 second (tick 2), position 2
-- again from its memo.
#guard gives (onList [tick, tick, tick] [.num 2, .num 0, .num 2]) (atoms [1, 2, 1]) 2
-- OUT OF RANGE: no position read, the later selector never demanded.
#guard failsBadIndex (onList [tick, tick] [.num 5, tick]) 0
-- EFFECTFUL: `tick()` is 1 and reads position 1 (tick 2); `tick() - 3` is then 0 and reads
-- position 0 (tick 4). Demanding both selectors first would select position -1.
#guard gives (onList [tick, tick] [tick, sub tick (.num 3)]) (atoms [2, 4]) 4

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
#guard sameAsLegacy filterBlock [sub tick (.num 1), sub tick (.num 4)]
#guard sameAsLegacy (.listLiteral [tick, tick, tick]) [.num 2, .num 0, .num 2]
#guard sameAsLegacy (.listLiteral [tick, tick]) [.num 5, tick]
#guard sameAsLegacy (.listLiteral [tick, tick]) [tick, sub tick (.num 3)]
#guard sameAsLegacy (.listLiteral [.num 10, .num 20]) [.boolLiteral true]

-- A positive control of the comparison itself: the same arm run from a different entry state.
#guard reprStr ((evalCounted (.index (.listLiteral [tick]) [.num 0]) ctx0 []).runState EvalState.empty) !=
  reprStr ((legacyIndexArm evalUnbounded (.listLiteral [tick]) [.num 0] ctx0 []).runState
    { EvalState.empty with tickCounter := 1 })

end KatLang.SelectionLoopGuards
