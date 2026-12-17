import KatLangArityLaws.CallbackEvaluationConsumers
import KatLangArityLaws.CallReferenceGuards

open KatLang KatLang.CallReferenceGuards

/-!
# Callback calls and ordinary calls: production instances and counterexamples (Q-66 item 3)

`CallbackEvaluation.lean` and `CallbackEvaluationConsumers.lean` prove equations between production computations, for
every callee, argument list and entry state in their domains. An equation does not say which outcomes occur, so the
guards here pin OUTCOMES: values, failures, executions, cells. They are finite evidence, not proofs.

§ 1 runs one resolved callee by both invocations. § 2 keeps the counterexamples to stronger statements: an empty
supply, an alias resolved after the allocation, and the cells a written argument supplies that a callback never
does. § 3 runs whole programs. § 4 instantiates each main theorem with every premise discharged.
-/

namespace KatLang.CallbackEvaluationGuards

open KatLang.CallbackEvaluation KatLang.EvaluatorCore

/-! ## 1. One resolved callee, both invocations, one entry state -/

abbrev Run := EvalOutcome CountedResult × EvalState

def callF (f : Ident) (args : List Expr) : Expr := .call (.resolve f) args
def tick : Expr := callF "tick" []
def boom : Expr := .binary .div (.num 1) (.num 0)
def pairPattern : ParameterPattern := .sequenceValue [.capture { name := "x" }, .capture { name := "y" }]

/-- `AddPair((x, y)) = x + y`, `Only(*xs) = xs`, `Rows(x) = x, 0`, `Boom(x) = 1 / 0`, `Tick(x) = x + tick()`,
    `Skip(x) = 9`, `Zero(0) = 100`, the flat binder `Simple(a, b) = a + b` as a clause, `Big(n) = n > 1`,
    `Seen(n) = tick() > 0`, `Pick(item, acc) = item`, `Twice(item, acc) = acc + acc`, `CallAcc(item, acc) = acc()`,
    `CallIt(g) = g()`, `Const = 5`,
    `Ask(meta op) = op.Invoke()`. `Add(a, b) = a + b`, `Sq` and the family `Sign(0) = 100`, `Sign(n) = n` are
    `CallReferenceGuards.decls`. -/
def callees : List (Ident × Algorithm) :=
  [("AddPair", algWithParameterPatterns [pairPattern] [] [] [add (.param "x") (.param "y")]),
   ("Only", algWithParameters [{ name := "xs", kind := .collecting }] [] [] [.param "xs"]),
   ("Rows", alg ["x"] [] [] [.param "x", .num 0]),
   ("Boom", alg ["x"] [] [] [boom]),
   ("Tick", alg ["x"] [] [] [add (.param "x") tick]),
   ("Skip", alg ["x"] [] [] [.num 9]),
   ("Zero", .conditional none [] [⟨.litInt 0, alg [] [] [] [.num 100]⟩]),
   ("Simple", .conditional none [] [⟨.sequenceValue [.bind "a", .bind "b"], alg [] [] [] [add (.param "a") (.param "b")]⟩]),
   ("Big", alg ["n"] [] [] [.compare .gt (.param "n") (.num 1)]),
   ("Seen", alg ["n"] [] [] [.compare .gt tick (.num 0)]),
   ("Pick", alg ["item", "acc"] [] [] [.param "item"]),
   ("Twice", alg ["item", "acc"] [] [] [add (.param "acc") (.param "acc")]),
   ("CallAcc", alg ["item", "acc"] [] [] [.call (.param "acc") []]),
   ("CallIt", alg ["g"] [] [] [.call (.param "g") []]),
   ("Const", alg [] [] [] [.num 5]),
   ("Ask", algWithParameters [metaParam "op"] [] [] [invoke (.param "op")])]

/-- The owner of every callee, under the prelude. -/
def owner : Algorithm :=
  childOfInContext preludeAlg (algPrivate [] [] (decls ++ callees) []) { callStack := [preludeAlg] }
def ctx : EvalCtx := { callStack := [owner, preludeAlg] }

def callee (name : Ident) : Algorithm :=
  match (decls ++ callees).find? (·.1 == name) with
  | some (_, a) => childOfInContext owner a ctx
  | none => .builtin .ifBuiltin

def callback (c : Algorithm) (args : List CountedResult) (s : EvalState := .empty) : Run :=
  (evalResolvedCallbackCallCounted c args ctx [] "guard").runState s
def ordinary (c : Algorithm) (args : List CountedResult) (s : EvalState := .empty) : Run :=
  (ordinaryInvocation c args ctx [] "guard").runState s
def written (c : Algorithm) (args : List Expr) (s : EvalState := .empty) : Run :=
  (evalResolvedCallCounted c args ctx [] "guard").runState s

/-- One cell, read by its kind and its memo. -/
def cellTrace (cell : NeedCell) : String :=
  let kind := match cell.suspension with
    | .ready _ => "ready"
    | .expression .. => "written"
    | .collector _ => "collector"
    | .applied _ _ _ _ name => name
  match cell.state with
  | .suspended => kind
  | .evaluating => kind ++ ": evaluating"
  | .completed (.ok v) => s!"{kind}: {resultDiagnosticString v.1}"
  | .completed (.error _) => kind ++ ": failed"

def trace (s : EvalState) : List String := s.needs.toList.map cellTrace

/-- Both outcomes as printed, the heaps as traced and the run counters. The theorem proves the states equal. -/
def sameRun (a b : Run) : Bool :=
  reprStr a.1 == reprStr b.1 && trace a.2 == trace b.2 && a.2.tickCounter == b.2.tickCounter &&
  a.2.nextBindingContext == b.2.nextBindingContext && a.2.lexicalActivations.size == b.2.lexicalActivations.size

def ok (v : Result) : EvalOutcome CountedResult → Bool
  | .ok r => r.1 == v && r.2 == 1
  | _ => false

def failsWith (check : Error → Bool) : EvalOutcome CountedResult → Bool
  | .error e => check (innermost e)
  | _ => false

/-- The two invocations agree, with an expected outcome. -/
def agree (c : Algorithm) (args : List CountedResult) (expected : EvalOutcome CountedResult → Bool)
    (s : EvalState := .empty) : Bool :=
  let called := callback c args s
  expected called.1 && sameRun called (ordinary c args s)

def n (k : Int) : CountedResult := (.atom k, 1)
def pair (a b : Int) : Result := .sequenceValue [.atom a, .atom b]
def list (items : List Result) : Result := .listValue items

-- User algorithms: a structural pattern, fixed parameters, a collector, several rows.
#guard agree (callee "AddPair") [(pair 1 2, 1)] (ok (.atom 3))
#guard agree (callee "Add") [n 1, n 2] (ok (.atom 3))
#guard agree (callee "Add") [(pair 1 2, 1)] (failsWith fun e => e matches .arityMismatch 2 1)
#guard agree (callee "Only") [(pair 1 2, 1), n 3] (ok (list [pair 1 2, .atom 3]))
#guard agree (callee "Rows") [n 4] (ok (pair 4 0))
#guard agree (callee "Id") [(.sequenceValue [], 0)] (· matches .ok (.sequenceValue [], 0))
-- A failing body and an effect.
#guard agree (callee "Boom") [n 4] (failsWith fun e => e matches .divByZero)
#guard agree (callee "Tick") [n 4] (ok (.atom 7)) { EvalState.empty with tickCounter := 2 }
-- Clause families: a literal clause, the fallback, no match, the flat binder that runs as a user algorithm.
#guard agree (callee "Sign") [n 0] (ok (.atom 100))
#guard agree (callee "Sign") [n 5] (ok (.atom 5))
#guard agree (callee "Zero") [n 5] (failsWith fun e => e matches .noMatchingBranch "guard")
#guard (flatBinderUserEquivalent? (callee "Simple")).isSome && agree (callee "Simple") [n 5, n 1] (ok (.atom 6))
-- Builtins: a collection builtin, and a value builtin with its arity rejection.
#guard agree (.builtin .countBuiltin) [(list [.atom 1, .atom 2], 1)] (ok (.atom 2))
#guard agree (.builtin .ifBuiltin) [(.bool true, 1), n 1, n 2] (ok (.atom 1))
#guard agree (.builtin .ifBuiltin) [n 1] (failsWith fun e => e matches .arityMismatch ..)

/-- `A = Capture(Sq(5)).Algorithm`: a callable alias known only at run time. -/
def link : Algorithm := childOfInContext owner
  (.alias none [] [] (.dotCall (callF "Capture" [callF "Sq" [.num 5]]) "Algorithm" none)) ctx
#guard agree link [n 3] (ok (.atom 9))

/-! ## 2. Counterexamples to stronger statements -/

-- AN EMPTY SUPPLY with a property origin. The ordinary call publishes the property's cache entry; a callback of
-- no arguments has no origin to publish under. The values agree and the states do not, so the theorem needs
-- `args ≠ []`.
def constBinding : PropDef :=
  { name := "Const", alg := alg [] [] [] [.num 5], isPublic := false }
#guard
  let direct := (evalSuppliedCallCounted (.bound owner constBinding) (callee "Const") [] ctx [] "guard").runState .empty
  let called := callback (callee "Const") []
  ok (.atom 5) direct.1 && ok (.atom 5) called.1 &&
    direct.2.zeroArgPropertyCache.length == 1 && called.2.zeroArgPropertyCache.length == 0

-- AN ALIAS RESOLVED AFTER THE ALLOCATION. Dispatching the alias over cells that already exist resolves it second,
-- and resolving this one allocates. Same value, different heap: `ordinaryInvocation` resolves first, as the
-- written call does, and `callback_is_supplied_call` is stated for a callee that is no alias.
#guard
  let late := (readyInvocation link [n 3] ctx [] "guard").runState .empty
  ok (.atom 9) late.1 && trace late.2 ==
    ["ready: 3", "written", "written: a call reference", "written", "ready: a call reference", "written", "written: 9"]
#guard trace (callback link [n 3]).2 ==
    ["written", "written: a call reference", "written", "ready: a call reference", "written", "ready: 3", "written: 9"]

-- THE CELLS A WRITTEN ARGUMENT SUPPLIES are more capable than a callback's values.
-- A suspended argument is not demanded; a callback's value was computed before the call.
#guard ok (.atom 9) (written (callee "Skip") [boom]).1 && trace (written (callee "Skip") [boom]).2 == ["written"]
#guard trace (callback (callee "Skip") [n 1]).2 == ["ready"]
-- A written algorithm argument keeps its callable identity; the value it would yield has none.
#guard ok (.atom 5) (written (callee "CallIt") [.resolve "Const"]).1
#guard failsWith (· matches .notAnAlgorithm _) (callback (callee "CallIt") [n 5]).1
-- A written call argument can be captured as a call; its value cannot.
#guard ok (.atom 25) (written (callee "Ask") [callF "Sq" [.num 5]]).1
#guard failsWith (· matches .notAnAlgorithm _) (callback (callee "Ask") [n 25]).1

/-- So a plain written argument does NOT form a callback's supply, even one whose value is a constant: its cell is
    suspended. `FormsReady` excludes it, and no theorem here covers it. -/
theorem plain_argument_is_not_ready (ctx : EvalCtx) (env : ValEnv) : ¬ FormsReady ctx env [.num 1] [n 1] := by
  intro h
  have h := congrArg (fun m => ((m.runState .empty).2.needs[0]?).map fun c => c.suspension matches .ready _) h
  cases h

/-! ## 3. Whole programs -/

def evalRows (rows : List Expr) : EvalOutcome (Result × EvalState) := runResultWithState (program callees rows)
def run (row : Expr) : EvalOutcome Result := runResult (program callees [row])
def gives (row : Expr) (v : Result) : Bool := valueIs (run row) v
def seq (items : List Expr) : Expr := .capture items
def lst (items : List Expr) : Expr := .listLiteral items
def nums (ks : List Int) : Expr := lst (ks.map .num)
def map (items : Expr) (f : Ident) : Expr := callF "map" [items, .resolve f]
def filter (items : Expr) (f : Ident) : Expr := callF "filter" [items, .resolve f]
def reduce (items : Expr) (f : Ident) (start : Expr) : Expr := callF "reduce" [items, .resolve f, start]
def at0 (e : Expr) : Expr := .index e [.num 0]
def at1 (e : Expr) : Expr := .index e [.num 1]

-- The examples of the language reference.
#guard gives (callF "AddPair" [seq [.num 1, .num 2]]) (.atom 3)
#guard gives (map (lst [seq [.num 1, .num 2], seq [.num 3, .num 4]]) "AddPair") (list [.atom 3, .atom 7])
#guard isArity (run (callF "Add" [seq [.num 1, .num 2]])) 2 1
#guard isArity (run (at0 (map (lst [seq [.num 1, .num 2]]) "Add"))) 2 1
-- A collector, the fallback clause, a non-match, several rows kept as one element.
#guard gives (callF "Only" [seq [.num 1, .num 2]]) (list [pair 1 2])
#guard gives (map (lst [seq [.num 1, .num 2]]) "Only") (list [list [pair 1 2]])
#guard gives (map (nums [0, 5]) "Sign") (list [.atom 100, .atom 5])
#guard match run (at0 (map (nums [5]) "Zero")) with
  | .error e => (innermost e matches .noMatchingBranch "map transform")
  | _ => false
#guard gives (callF "Rows" [.num 4]) (pair 4 0) && gives (map (nums [4, 5]) "Rows") (list [pair 4 0, pair 5 0])
#guard gives (callF "count" [map (nums [4, 5]) "Rows"]) (.atom 2)
-- A written call in the proved class: `F([c]*)`, beside the callback on `c`.
#guard gives (callF "Rows" [.sequenceSpread (nums [4])]) (pair 4 0)
#guard gives (callF "Add" [.sequenceSpread (nums [1, 2])]) (.atom 3)

-- A failing transform fails where it is demanded, and only there.
#guard isDivByZero (run (at0 (map (nums [1, 2]) "Boom")))
#guard gives (callF "count" [map (nums [1, 2]) "Boom"]) (.atom 2)
#guard gives (at1 (map (lst [boom, .num 2]) "Rows")) (pair 2 0)
-- `Skip(1 / 0)` is 9, and `map([1 / 0], Skip)[0]` fails: a demanded position reads its item first.
#guard gives (callF "Skip" [boom]) (.atom 9) && isDivByZero (run (at0 (map (lst [boom]) "Skip")))
-- A demanded position's effect is seen by the next demand; a skipped position has none; a position runs once.
#guard valueIs ((evalRows [lst [at1 (map (nums [10, 20]) "Tick"), tick]]).map Prod.fst) (list [.atom 21, .atom 2])
#guard valueIs (runResult (program (callees ++ [("M", alg [] [] [] [map (nums [10, 20]) "Tick"])])
  [lst [at1 (.resolve "M"), at1 (.resolve "M"), tick]])) (list [.atom 21, .atom 21, .atom 2])

-- `filter`: the ordinary call, its whole result checked; the search stops at the position it needs.
#guard gives (filter (nums [1, 2, 3]) "Big") (list [.atom 2, .atom 3])
#guard isTypeMismatchAny (run (filter (nums [1]) "Rows"))
#guard isDivByZero (run (filter (nums [1]) "Boom"))
-- The outer verdict is demanded, but the source rejected the item. Calling Boom would fail.
#guard gives (filter (filter (nums [1]) "Big") "Boom") (list [])
#guard gives (callF "first" [filter (lst [.num 1, .num 2, boom]) "Big"]) (.atom 2)
#guard valueIs ((evalRows [lst [callF "first" [filter (nums [7, 8]) "Seen"], tick]]).map Prod.fst)
  (list [.atom 7, .atom 2])

-- `reduce`: the reducer's ordinary call on the element and the DEFERRED accumulator.
#guard gives (reduce (nums [1, 2]) "Pick" boom) (.atom 2)
#guard isDivByZero (run (reduce (nums [1, 2]) "Add" boom))
#guard gives (reduce (nums [1, 2]) "Add" (.num 10)) (.atom 13)
-- The accumulator's value is computed once, however often the reducer reads it.
#guard valueIs ((evalRows [lst [reduce (nums [1, 2]) "Twice" tick, tick]]).map Prod.fst) (list [.atom 4, .atom 2])
-- The accumulator is a VALUE: a start with a callable identity loses it, where the written call keeps it.
#guard gives (callF "CallAcc" [.num 1, .resolve "Const"]) (.atom 5)
#guard match run (reduce (nums [1]) "CallAcc" (.resolve "Const")) with
  | .error e => (innermost e matches .notAnAlgorithm _)
  | _ => false
-- The empty collection returns its start and never uses the reducer.
#guard gives (reduce (nums []) "Pick" (.num 7)) (.atom 7)
#guard gives (callF "reduce" [nums [], boom, .num 7]) (.atom 7)
#guard isDivByZero (run (reduce (nums []) "Pick" boom))

-- A reducer with no output fails inside the demand. Its cell keeps the nested failure without
-- the enclosing fold's step frame, and the next demand reuses it.
#guard
  let r := alg ["item", "acc"] [] [] []
  let s := { EvalState.empty with needs := #[readyCell (n 0)] }
  let (out, t) := (evalReduceCounted [n 1] r (0, none) ctx []).runState s
  match out, (t.needs[4]?).map NeedCell.state, ((demandNeedRecursive 4).runState t).1 with
  | .error (.withContext frame e), some (.completed (.error stored)), .error again =>
    frame == reduceStepContext && (innermost e matches .missingOutput .nested) &&
      reprStr e == reprStr stored && reprStr again == reprStr stored
  | _, _, _ => false

/-- The heap of a fold over `[1, 2]` from the start `1 / 0`, the start's written cell first. -/
def foldRun (reducer : Ident) : Run :=
  (evalReduceCounted [n 1, n 2] (callee reducer) (0, none) ctx []).runState
    { EvalState.empty with needs := #[{ suspension := .expression boom ctx [] }] }

-- `Pick` runs the LAST step alone: the first element, the first step and the start are never touched.
#guard ok (.atom 2) (foldRun "Pick").1 &&
  trace (foldRun "Pick").2 == ["written", "ready", "reduce", "ready", "reduce step", "ready: 2", "reduce step: 2"]
-- `Add` demands the accumulator before it, down to the failing start, and every cell keeps that failure.
#guard failsWith (· matches .divByZero) (foldRun "Add").1 &&
  trace (foldRun "Add").2 == ["written: failed", "ready: ()", "reduce: failed", "ready: 1", "reduce step: failed",
    "ready: 2", "reduce step: failed"]


/-! ## 4. Each main theorem at one production instance, with no premise left -/

/-- Theorem 1 at `AddPair` on the pair `(1, 2)`, from every entry state and for every origin. -/
example (origin : CalleeOrigin) (s : EvalState) :
    ProductionCompletes (evalResolvedCallbackCallCounted (callee "AddPair") [(pair 1 2, 1)] ctx [] "AddPair") s ↔
      ProductionCompletes (ordinaryInvocation (callee "AddPair") [(pair 1 2, 1)] ctx [] "AddPair" origin) s :=
  callback_completes_iff _ _ (List.cons_ne_nil _ _) ctx [] "AddPair" origin s

/-- Theorem 2: `Add([1, 2]*)` IS the callback of `Add` on 1 and 2. -/
example (origin : CalleeOrigin) :
    evalResolvedCallCounted (callee "Add") [.sequenceSpread (nums [1, 2])] ctx [] "Add" origin =
      evalResolvedCallbackCallCounted (callee "Add") [n 1, n 2] ctx [] "Add" :=
  number_spread_call_is_callback _ 1 [2] ctx [] "Add" origin

/-- The call `map` makes on the item 4 IS the written call `Rows([4]*)`. -/
example (origin : CalleeOrigin) :
    evalSequenceCallbackCallCounted (callee "Rows") (n 4) ctx [] "map transform" =
      evalResolvedCallCounted (callee "Rows") [.sequenceSpread (nums [4])] ctx [] "map transform" origin :=
  constant_item_call_is_written_call _ (.num 4) ctx [] "map transform" origin

/-- A spread operand that needs PREPARATION: `F(tick()*)`, where the operand runs before the allocation. The two
    entry states differ by that run, and the theorem compares from the state after it. -/
def ticked : EvalState := (evalSupplySpread (.sequenceSpread tick) ctx []).runState .empty |>.2
#guard match ((evalSupplySpread (.sequenceSpread tick) ctx []).runState .empty).1 with
  | .ok (.items [v]) => v == .atom 1 && ticked.tickCounter == 1
  | _ => false
#guard sameRun (written (callee "Rows") [.sequenceSpread tick]) (callback (callee "Rows") [n 1] ticked)

/-- The state after `map` allocated its position over the Ready item 4 and the written mapper `f`. -/
def mapped (f : Ident) : EvalState :=
  ((LazyList.mappedCell (1, some (.resolve f)) ctx [] 0).runState
    { EvalState.empty with needs := #[readyCell (n 4), { suspension := .expression (.resolve f) ctx [] }] }).2

/-- The demanded `map` position, every premise discharged by the stage's own allocation. -/
example (f : Ident) : (demandNeedRecursive 2).runState (mapped f) =
    demanded 2 (mappedPosition 0 1 ctx []) (mapped f) :=
  demand_map_position (mapper := (1, some (.resolve f))) (a := 2) (s := mapped f) rfl rfl rfl
#guard ok (pair 4 0) ((demandNeedRecursive 2).runState (mapped "Rows")).1 &&
  trace ((demandNeedRecursive 2).runState (mapped "Rows")).2 ==
    ["ready: 4", "written", "map transform: (4, 0)", "ready: 4"]

/-- The state after `filter` allocated its verdict over the list `[4]` and the written predicate `f`. -/
def filtered (f : Ident) : EvalState :=
  ((LazyList.filterItems (0, some (.resolve f)) ctx [] [.atom 4]).runState
    { EvalState.empty with needs := #[{ suspension := .expression (.resolve f) ctx [] }] }).2

/-- The demanded `filter` verdict, likewise. -/
example (f : Ident) : (demandNeedRecursive 4).runState (filtered f) =
    demanded 4 (filteredVerdict 0 2 3 1 3 ctx []) (filtered f) :=
  demand_filter_verdict (predicate := (0, some (.resolve f))) (a := 4) (s := filtered f) rfl rfl rfl
#guard ok (.bool true) ((demandNeedRecursive 4).runState (filtered "Big")).1

/-- `reduce([1, 2], R, start)`, for every reducer, start and entry state. -/
example (reducer : Algorithm) (start : NeedSupply.Sourced) (s : EvalState) :
    let base : Nat := s.needs.size + 1 + 2 * 1
    (evalReduceCounted [n 1, n 2] reducer start ctx []).runState s =
      match demanded (base + 2)
        (evalSuppliedCallCounted .none reducer [(base + 1, none), (base, none)] ctx [] "reduce step")
        (foldState [n 1, n 2] reducer start ctx [] s) with
      | (.ok r, t) => (.ok r, t)
      | (.error e, t) => (.error (.withContext reduceStepContext e), t)
      | (.incomplete, _) => (.incomplete, s) :=
  reduce_is_last_step [n 1, n 2] 1 rfl reducer start ctx [] s

/-- The accumulator of that last step is the FIRST step's suspended cell, which has no callable identity. -/
example (reducer : Algorithm) (start : NeedSupply.Sourced) (s : EvalState) :
    let heap := foldState [n 1, n 2] reducer start ctx [] s
    (projectNeedCallable (s.needs.size + 3)).runState heap =
      (.ok none, KatLang.NeedControl.Projection.setCallable (s.needs.size + 3) (.projected (.ok none)) heap) :=
  (fold_accumulator [n 1, n 2] reducer start ctx [] s 1 (by decide)).2.1

/-- Forwarding the last step's two cells in a written call of `Pick` preserves its dispatch. -/
example (start : NeedSupply.Sourced) (s : EvalState) :
    let pick := alg ["item", "acc"] [] [] [.param "item"]
    let base : Nat := s.needs.size + 3
    let caller : EvalCtx := { callStack := [], needEnv := [("x", base + 1), ("y", base)] }
    let t := marked (base + 2) (foldState [n 1, n 2] pick start caller [] s)
    (evalResolvedCallCounted pick [.param "x", .param "y"] caller [] "reduce step").runState t =
      (evalSuppliedCallCounted .none pick [(base + 1, none), (base, none)] caller [] "reduce step").runState t := by
  intro pick base caller t
  exact forwarded_call_is_step_call (reducer := pick) (ctx := caller) (env := []) (s := t)
    (x := "x") (y := "y") (element := base + 1) (accumulator := base)
    (.inl ⟨_, _, _, _, _, _, rfl⟩) rfl rfl "reduce step" .none

end KatLang.CallbackEvaluationGuards
