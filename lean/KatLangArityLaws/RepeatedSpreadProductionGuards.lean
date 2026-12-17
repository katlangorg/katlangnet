import KatLangArityLaws.RepeatedSpreadProduction
import KatLangArityLaws.ArgumentViewGuards

open KatLang KatLang.CallReferenceGuards KatLang.ArgumentViewGuards

/-!
# Repeated spread through expression evaluation: production instances and counterexamples (Q-66 item 4)

`RepeatedSpreadProduction.lean` relates `evalCounted`, `evalSupplySpread` and supply formation on the two
spellings `E**` and `(E*)*` from every entry state. A theorem about every state says nothing about which
outcomes occur, so these guards run the production evaluator and pin the OUTCOMES its cases speak of: a
value, an unchanged failure, a reframed failure, a refused view, transported cells. They also keep two
counterexamples to stronger statements. They are finite evidence, not proofs.

§§ 1–3 run constructed expressions over constructed environments and states. § 4 runs whole programs through the
public runner and checks supply formation directly. `CoreTests/RepeatedSpread.lean` holds the source
rows of the Constitution's example.
-/

namespace KatLang.RepeatedSpreadProductionGuards

open KatLang.RepeatedSpread (stacked grouped spreadBase writtenStars semanticError firstLayers groupedFailure
  RespelledRow AgreeUpTo FormationFailsAs repeated_spread_formation)

/-! ## 1. One expression, both spellings, one entry state -/

def star (e : Expr) : Expr := .sequenceSpread e
def list (items : List Expr) : Expr := .listLiteral items
def tick : Expr := .call (.resolve "tick") []
def boom : Expr := .binary .div (.num 1) (.num 0)
/-- A block without written output: demanding it is its OWN missing output. -/
def noOutput : Expr := .algorithmExpr (alg [] [] [] [])

def ctx : EvalCtx := { callStack := [preludeAlg] }

abbrev Run := EvalOutcome CountedResult × EvalState

def runFrom (e : Expr) (env : ValEnv) (s : EvalState) : Run := (evalCounted e ctx env).runState s
def stackedRun (outer : Nat) (e : Expr) (env : ValEnv := []) (s : EvalState := .empty) : Run :=
  runFrom (stacked outer e) env s
def groupedRun (outer : Nat) (e : Expr) (env : ValEnv := []) (s : EvalState := .empty) : Run :=
  runFrom (grouped outer e) env s

/-- Compare the printed states as a regression check. The theorem proves state equality directly. -/
def sameState (a b : Run) : Bool := reprStr a.2 == reprStr b.2

/-- Both spellings return the items `expected`, recaptured, with their number, in the same state, after
    `ticks` executions of `tick()`. -/
def bothSupply (outer : Nat) (e : Expr) (expected : List Result) (ticks : Nat := 0) (env : ValEnv := []) : Bool :=
  let a := stackedRun outer e env
  let b := groupedRun outer e env
  (match a.1, b.1 with
    | .ok x, .ok y => x == spreadSupplyResult expected && y == x && x.2 == expected.length
    | _, _ => false) && sameState a b && a.2.tickCounter == ticks

def atoms (xs : List Int) : Result := .listValue (xs.map Result.atom)

-- Empty, singleton, nested singleton, multi-item, mixed and empty-sequence elements.
#guard bothSupply 0 (list []) []
#guard bothSupply 0 .emptySequence []
#guard bothSupply 0 (.num 7) [.atom 7]
#guard bothSupply 0 (list [.num 7]) [.atom 7]
#guard bothSupply 0 (list [list [.num 7]]) [.atom 7]
#guard bothSupply 0 (list [list [list [.num 7]]]) [atoms [7]]
#guard bothSupply 1 (list [list [list [.num 7]]]) [.atom 7]
#guard bothSupply 0 (list [list [.num 1, .num 2]]) [.atom 1, .atom 2]
#guard bothSupply 0 (list [list [.num 1, .num 2], list [.num 3, .num 4]]) [atoms [1, 2], atoms [3, 4]]
#guard bothSupply 2 (list [list [.num 1, .num 2], list [.num 3, .num 4]]) [atoms [1, 2], atoms [3, 4]]
#guard bothSupply 0 (list [list [.num 1], .num 2, .emptySequence]) [atoms [1], .atom 2, .sequenceValue []]
#guard bothSupply 0 (list [.emptySequence]) []
#guard bothSupply 0 (list [.emptySequence, .emptySequence]) [.sequenceValue [], .sequenceValue []]

-- An already spread operand `e = E*` with `E = [[[7]]]` compares `E***` and `(E**)*`.
#guard bothSupply 0 (star (list [list [list [.num 7]]])) [.atom 7]
#guard writtenStars (star (star (.num 1))) == 2 && reprStr (spreadBase (star (star (.num 1)))) == reprStr (Expr.num 1)

-- ONE execution of the operand, seen by the run's counter; the operand written twice is the control.
#guard bothSupply 0 tick [.atom 1] (ticks := 1)
#guard bothSupply 3 tick [.atom 1] (ticks := 1)
#guard (runFrom (.capture [star tick, star tick]) [] .empty).2.tickCounter == 2
-- The positions a star opens are read once each, in order, by both spellings …
#guard bothSupply 0 (list [tick, tick]) [.atom 1, .atom 2] (ticks := 2)
#guard bothSupply 0 (list [list [tick, tick]]) [.atom 1, .atom 2] (ticks := 2)
-- … and an item beyond the opened levels stays deferred in both: no `tick()` runs.
#guard (stackedRun 0 (list [list [tick], .num 5])).2.tickCounter == 0
#guard sameState (stackedRun 0 (list [list [tick], .num 5])) (groupedRun 0 (list [list [tick], .num 5]))

/-! ## 2. Failures -/

/-- Both spellings fail in the same state after `ticks` executions, with `check` of the two errors. -/
def bothFail (e : Expr) (check : Error → Error → Bool) (ticks : Nat := 0) (env : ValEnv := [])
    (s : EvalState := .empty) : Bool :=
  let a := stackedRun 0 e env s
  let b := groupedRun 0 e env s
  (match a.1, b.1 with
    | .error x, .error y => check x y && reprStr (semanticError x) == reprStr (semanticError y)
    | _, _ => false) && sameState a b && a.2.tickCounter == ticks

def unchanged (x y : Error) : Bool := reprStr x == reprStr y
def innermostOf (x : Error) : Error := KatLang.RepeatedSpread.innermost x

-- A failing operand: the same error, frames included.
#guard bothFail boom fun x y => unchanged x y && (innermostOf x matches .divByZero)
-- The operand's OWN missing output is `spreadMissingOutput` in both, unchanged …
#guard bothFail noOutput fun x y => unchanged x y && (innermostOf x matches .spreadMissingOutput)
-- … and a NESTED one stays `missingOutput` in both; only the grouped report has the extra frame.
#guard bothFail (.binary .add noOutput (.num 1)) fun x y =>
  !unchanged x y && (innermostOf x matches .missingOutput .nested) && (innermostOf y matches .missingOutput .nested)
-- A failure while a level is FORCED: the first `tick()` ran, the second did not, in both.
#guard bothFail (list [tick, boom, tick]) (ticks := 1) fun x y => unchanged x y && (innermostOf x matches .divByZero)
#guard bothFail (list [noOutput]) fun x y =>
  !unchanged x y && (innermostOf x matches .missingOutput .nested) && (innermostOf y matches .missingOutput .nested)
-- A failure at the LAST star, after the shared layers succeeded: never reframed.
#guard bothFail (list [list [noOutput]]) fun x y => unchanged x y && (innermostOf x matches .missingOutput .nested)

/-! ### Two stronger statements that are FALSE

`groupedFailure_innermost` keeps the internal origin mark except for a raw own missing output of the shared layers.
The exception is real: this hand-made state holds a pending list whose verdict cell stores one. Both spellings
still end in the same state with the same SEMANTIC error. No reachable state is claimed to hold such a cell. -/

def forgedState : EvalState :=
  { EvalState.empty with needs := #[
      { suspension := .ready (.atom 1, 1), state := .completed (.ok (.atom 1, 1)) },
      { suspension := .expression noOutput ctx [], state := .completed (.error (.missingOutput .own)) }] }

#guard bothFail (.param "xs") (env := [("xs", .pendingList [(0, 1)])]) (s := forgedState) fun x y =>
  (innermostOf x matches .missingOutput .own) && (innermostOf y matches .missingOutput .nested)

-- Equal ERRORS fail for an ordinary program: the frame of the nested case above is a difference.
#guard match (stackedRun 0 (.binary .add noOutput (.num 1))).1, (groupedRun 0 (.binary .add noOutput (.num 1))).1 with
  | .error x, .error y =>
    reprStr y == reprStr (groupedFailure (.binary .add noOutput (.num 1)) x) &&
    reprStr y == reprStr (Error.withContext (CtxMsg.spread (.capture [star (.binary .add noOutput (.num 1))])) x)
  | _, _ => false

/-! ## 3. Argument views, reached by an inner star or by the last one -/

-- The operand's value IS a view: the first star is an inner star, refused in both spellings.
#guard bothFail (.param "v") (env := [("v", .argView 0)]) fun x y =>
  unchanged x y && (match innermostOf x with | .typeMismatch m => m == argumentViewSpreadMessage | _ => false)
-- A list holding one view: the first star leaves the lone view and the last star meets it. In value position it is refused.
#guard (match ((firstLayers (.param "v") ctx [("v", .listValue [.argView 0])]).runState .empty).1 with
  | .ok items => items == [.argView 0]
  | _ => false)
#guard bothFail (.param "v") (env := [("v", .listValue [.argView 0])]) fun x y =>
  unchanged x y && (match innermostOf x with | .typeMismatch m => m == argumentViewSpreadMessage | _ => false)

/-! ## 4. Supplies of whole programs -/

/-- `Coll(*xs) = xs`, `Odd(n) = n mod 2 == 1`, `Bad(n) = 1 / (n - 2) == -1`,
    `Seen(n) = tick() > 0`, `Direct(*xs) = First(xs*)` and the two repeated spellings of it. -/
def decls : List (Ident × Algorithm) :=
  let collecting (body : Expr) : Algorithm :=
    algWithParameters [{ name := "xs", kind := .collecting }] [] [] [body]
  [("Coll", collecting (.param "xs")),
   ("Odd", alg ["n"] [] [] [.compare .eq (.binary .mod (.param "n") (.num 2)) (.num 1)]),
   ("Bad", alg ["n"] [] [] [.compare .eq (.binary .div (.num 1) (.binary .sub (.param "n") (.num 2))) (.num (-1))]),
   ("Seen", alg ["n"] [] [] [.compare .gt tick (.num 0)]),
   ("Direct", collecting (callF "First" [star (.param "xs")])),
   ("Stacked", collecting (callF "First" [stacked 0 (.param "xs")])),
   ("Grouped", collecting (callF "First" [grouped 0 (.param "xs")]))]

def runWith (captured : Expr) (rows : List Expr) : EvalOutcome (Result × EvalState) :=
  runResultWithState (program (withR captured decls) rows)

/-- Both spellings of the slot, placed by `rows`, return `expected`. The two programs' states hold their own
    trees, so they are compared by what they counted: `tick()` runs, cells, activations and binding contexts. -/
def bothReturn (captured : Expr) (e : Expr) (rows : Expr → List Expr) (expected : Result) (outer : Nat := 0) : Bool :=
  match runWith captured (rows (stacked outer e)), runWith captured (rows (grouped outer e)) with
  | .ok (x, s), .ok (y, t) => x == expected && y == expected && s.tickCounter == t.tickCounter &&
    s.needs.size == t.needs.size && s.lexicalActivations.size == t.lexicalActivations.size &&
    s.nextBindingContext == t.nextBindingContext
  | _, _ => false

def bothRefuse (captured : Expr) (e : Expr) (rows : Expr → List Expr) (check : EvalOutcome Result → Bool) : Bool :=
  check (run captured (rows (stacked 0 e)) decls) && check (run captured (rows (grouped 0 e)) decls)

def coll (slot : Expr) : List Expr := [callF "Coll" [slot]]

-- A DEFERRED list whose items tick, with a later observation of the counter.
#guard bothReturn add1020 (list [tick, tick]) (fun slot => coll slot ++ [tick])
  (.sequenceValue [atoms [1, 2], .atom 3])
#guard bothReturn add1020 tick (fun slot => coll slot ++ [tick]) (.sequenceValue [atoms [1], .atom 2])
-- A FILTERED (pending) list: its verdicts are discovered once, in order, by either spelling.
#guard bothReturn add1020 (callF "filter" [list [.num 1, .num 2, .num 3], .resolve "Odd"]) coll (atoms [1, 3])
#guard bothReturn add1020 (callF "filter" [list [.num 1, .num 2, .num 3], .resolve "Seen"])
  (fun slot => coll slot ++ [tick]) (.sequenceValue [atoms [1, 2, 3], .atom 4])
#guard bothRefuse add1020 (callF "filter" [list [.num 1, .num 2, .num 3], .resolve "Bad"]) coll isDivByZero

-- TRANSPORT at the last supply star: `Mul([R.Arguments]**)` receives the original arguments of `R`.
#guard bothReturn addSq (list [args R]) (fun slot => [callF "Mul" [slot]]) (.atom 900)
-- …the ORIGINAL cells: the second argument of `R`, which would fail, is never demanded.
#guard bothReturn (callF "Add" [.num 5, boom]) (list [args R]) (fun slot => [callF "First" [slot]]) (.atom 5)
-- …and their memo is shared with `R` itself: `Sq(5)` and `Sq(6)` run once each.
#guard [stacked 0 (list [args R]), grouped 0 (list [args R])].all fun slot =>
  cellsOf (heap addSq [add (callF "Add" [slot]) (invoke R)] decls) xx == 2
-- REFUSAL at an inner star: `Mul(R.Arguments**)` and `Mul((R.Arguments*)*)`.
#guard bothRefuse add1020 (args R) (fun slot => [callF "Mul" [slot]]) (isTypeMismatch · argumentViewSpreadMessage)
-- …and one star more than the transporting spelling makes its last star an inner one.
#guard bothRefuse add1020 (star (list [args R])) (fun slot => [callF "Mul" [slot]])
  (isTypeMismatch · argumentViewSpreadMessage)
-- The same slot in VALUE position is refused even where a supply transports the view.
#guard bothRefuse add1020 (list [args R]) (fun slot => [list [slot]]) (isTypeMismatch · argumentViewSpreadMessage)

-- THE KNOWN SLICE belongs to the single star alone: `First(xs*)` passes the two original cells and never reads
-- the failing one, while either repeated spelling computes the collector's value first and fails.
#guard valueIs (run add1020 [callF "Direct" [.num 5, boom]] decls) (.atom 5)
#guard isDivByZero (run add1020 [callF "Stacked" [.num 5, boom]] decls)
#guard isDivByZero (run add1020 [callF "Grouped" [.num 5, boom]] decls)

-- COMPOSITION with the other written slots: plain, single-star and empty slots on either side.
#guard bothReturn add1020 (list [list [.num 7, .num 8]])
  (fun slot => [callF "Coll" [.num 0, slot, star (list []), callF "Sq" [.num 3], slot]])
  (atoms [0, 7, 8, 9, 7, 8])
-- A failing slot ends the formation before the next slot: the later `tick()` never runs.
#guard [stacked 0 boom, grouped 0 boom].all fun slot =>
  match (formNeedSupplySourced [star tick, slot, star tick] ctx []).runState .empty with
  | (.error err, s) => (innermostOf err matches .divByZero) && s.tickCounter == 1
  | _ => false

/-- The formation theorem at one written supply: the slot between two others, respelled. -/
example (entry : ValEnv) : AgreeUpTo FormationFailsAs
    (formNeedSupplySourced [.num 0, stacked 0 (list [list [.num 7]]), star tick] ctx entry)
    (formNeedSupplySourced [.num 0, grouped 0 (list [list [.num 7]]), star tick] ctx entry) :=
  repeated_spread_formation (.cons (.same _) (.cons (.spread 0 _) (RespelledRow.refl _))) ctx entry

end KatLang.RepeatedSpreadProductionGuards
