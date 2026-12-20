import CoreTests.Common

open KatLang

/-!
# Hand-built callbacks (E-33)

Each run receives a fresh Ready cell and a written callback block in its own context.
Test a literal input and the same items produced by a successful filter.
-/

namespace KatLang.HandBuiltCallbackStagesGuards

open KatLangTests (innermostIsDivByZero innermostIsArityMismatch innermostIsNotAnAlgorithm)

/-! ## The callbacks and the runs -/

/-- `10 / (2 - x)`: `10` at `1`, a division by zero at `2`. -/
def quotient : Expr := .binary .div (.num 10) (.binary .sub (.num 2) (.param "x"))

/-- `F(x) = 10 / (2 - x)`. -/
def reciprocal : Algorithm := alg ["x"] [] [] [quotient]

/-- `P(x) = 10 / (2 - x) > 0`: `true` at `1`, a division by zero at `2`. -/
def positiveReciprocal : Algorithm := alg ["x"] [] [] [.comparison quotient [{ op := .gt, operand := .num 0 }]]

/-- `G(x) = 1 / 0`: fails whenever it is used. -/
def alwaysFails : Algorithm := alg ["x"] [] [] [.binary .div (.num 1) (.num 0)]

def keepAll : Algorithm := alg ["x"] [] [] [.boolLiteral true]

def rejectAll : Algorithm := alg ["x"] [] [] [.boolLiteral false]

/-- A value supplied in a fresh Ready cell. -/
def supply (v : Result) : EvalM ResolvedArgumentAlgorithm := do
  pure { need := (<- allocateNeed (.ready (v, 1))) }

/-- Builds `b`'s stage over `v` with the written block `f`, supplied in the row's context. -/
def stage (b : Builtin) (v : Result) (f : Algorithm) (ctx : EvalCtx := EvalCtx.empty) : EvalM Result := do
  let collection <- supply v
  let callback <- allocateNeed (.expression (.algorithmExpr f) ctx [])
  pure (<- applyBuiltinCounted b [collection, { need := callback }] ctx []).1

/-- Reads `v` with `reader` (`first`, `last`, `count`). -/
def read (reader : Builtin) (v : Result) : EvalM Result := do
  pure (<- applyBuiltinCounted reader [<- supply v] EvalCtx.empty []).1

def ordinary : Result := .listValue [.atom 1, .atom 2]

/-- The source a row maps or filters: `[1, 2]`, or the filtered list `filter([1, 2], keepAll)`. -/
def source (filtered : Bool) : EvalM Result :=
  if filtered then stage .filterBuiltin ordinary keepAll else pure ordinary

/-- Each read's outcome, each read from the state the previous one ended in. -/
def readsFrom (v : Result) : List Builtin → EvalState → List (EvalOutcome Result)
  | [], _ => []
  | r :: rs, s =>
    let (o, s') := (read r v).runState s
    o :: readsFrom v rs s'

/-- Builds the source and `b`'s stage over it with `f`, then makes `reads` in order: the stage's outcome and every
    read's outcome. -/
def scenario (b : Builtin) (filtered : Bool) (f : Algorithm) (reads : List Builtin) :
    EvalOutcome Result × List (EvalOutcome Result) :=
  match (do stage b (<- source filtered) f : EvalM Result).runState {} with
  | (.ok v, s) => (.ok v, readsFrom v reads s)
  | (.error e, _) => (.error e, [])
  | (.incomplete, _) => (.incomplete, [])

def isAtom (n : Int) : EvalOutcome Result → Bool
  | .ok (.atom m) => m == n
  | _ => false

def isDivByZero : EvalOutcome Result → Bool
  | .error e => innermostIsDivByZero e
  | _ => false

def bothSources : List Bool := [false, true]

-- Either failure prevents the entire list from becoming available.
#guard bothSources.all fun filtered =>
  [Builtin.mapBuiltin, .filterBuiltin].all fun b =>
    [alwaysFails, if b == .mapBuiltin then reciprocal else positiveReciprocal].all fun f =>
      let (outcome, reads) := scenario b filtered f [.firstBuiltin, .lastBuiltin, .countBuiltin]
      isDivByZero outcome && reads.isEmpty

-- Successful callbacks leave exact, reusable results for every reader.
#guard bothSources.all fun filtered =>
  [Builtin.mapBuiltin, .filterBuiltin].all fun b =>
    let (outcome, reads) := scenario b filtered (if b == .mapBuiltin then alg ["n"] [] [] [.param "n"] else keepAll)
      [.lastBuiltin, .firstBuiltin, .countBuiltin]
    match outcome, reads with
    | .ok v, [last, first, count] => v == ordinary && isAtom 2 last && isAtom 1 first && isAtom 2 count
    | _, _ => false

-- A transparent parameter-target alias needs the row's context to select its callable.
-- A projection in an empty context would lose this binding.
#guard bothSources.all fun filtered =>
  [Builtin.mapBuiltin, .filterBuiltin].all fun b =>
    let f := if b == .mapBuiltin then reciprocal else positiveReciprocal
    let build := do
      let v ← source filtered
      let fn ← allocateNeed (.expression (.algorithmExpr f) EvalCtx.empty [])
      stage b v (.alias none [] [] (.param "fn")) { EvalCtx.empty with needEnv := [("fn", fn)] }
    isDivByZero (build.runState {}).1

-- Projection and invocation fail differently on a value-only target.
#guard bothSources.all fun filtered =>
  [Builtin.mapBuiltin, .filterBuiltin].all fun b =>
    [(false, innermostIsArityMismatch 0 1), (true, innermostIsNotAnAlgorithm (invokingSlotRole b))].all fun (reference, reported) =>
      let build := do
        let v ← source filtered
        let fn ← readyNeed (.atom 7, 1)
        stage b v (.alias none [] [] (.param "fn") none reference) { EvalCtx.empty with needEnv := [("fn", fn)] }
      match build.runState {} with
      | (.error e, _) => reported e
      | _ => false

-- These callbacks can succeed on every input. It is the second source position or verdict that fails.
#guard bothSources.all fun filtered =>
  [Builtin.mapBuiltin, .filterBuiltin].all fun (b : Builtin) =>
    let build := do
      let v ← if filtered then stage .filterBuiltin ordinary positiveReciprocal else stage .mapBuiltin ordinary reciprocal
      stage b v (if b == Builtin.mapBuiltin then alg ["x"] [] [] [.num 7] else keepAll)
    isDivByZero (build.runState {}).1

/-! ## An empty collection never uses the callback -/

-- `[]` at once: nothing is allocated beyond the supplied collection and callback cells.
#guard [Builtin.mapBuiltin, .filterBuiltin].all fun b =>
  match (stage b (.listValue []) alwaysFails).runState {} with
  | (.ok (.listValue []), s) => s.needs.size == 2
  | _ => false

-- A filter with no matches leaves the next callback unused.
#guard [Builtin.mapBuiltin, .filterBuiltin].all fun b =>
  match (do let none <- stage .filterBuiltin ordinary rejectAll; read .countBuiltin (<- stage b none alwaysFails) : EvalM Result).runState {} with
  | (.ok (.atom 0), _) => true
  | _ => false

-- The written block remains unprojected on an empty input.
#guard [Builtin.mapBuiltin, .filterBuiltin].all fun b =>
  match (stage b (.listValue []) reciprocal).runState {} with
  | (.ok _, s) =>
    reprStr s.needs[1]? ==
      reprStr (some ({ suspension := .expression (.algorithmExpr reciprocal) EvalCtx.empty [] } : NeedCell))
  | _ => false

end KatLang.HandBuiltCallbackStagesGuards
