import CoreTests.Common

open KatLang

/-!
# Guards: a hand-built `map` or `filter` call builds the lazy stage (ledger E-33)

The C# counterpart is `dotnet/tests/KatLang.Tests/HandBuiltCallbackStageTests.cs`. Each call is built by hand: its
collection is supplied in a fresh Ready cell and its callback as a written block in a fresh cell, in the row's context.
The calls run over the ordinary list `[1, 2]`, and over a PENDING list with the same items
(`filter([1, 2], keepAll)`, itself a stage). The callbacks fail at the second item (`reciprocal`,
`positiveReciprocal`) or at every item (`alwaysFails`).

* BUILDING THE STAGE reads no item and uses no callback: it succeeds although the callback fails, and the callback's
  cell stays as supplied, suspended and unprojected.
* THE FIRST DEMAND (`first`) reads only the first position: `map` gives `F(1) = 10`, `filter` the first match `1`.
  Finding a `map` stage's positions uses no callback (`count` is `2`).
* A LATER DEMAND (`last`; for `filter` also `count`) reaches the second item and exposes its division by zero. The
  first position keeps its value: reading it again still succeeds.
* AN ALIAS is projected in the row's context when the stage first invokes it. A value-only target has no callable: a
  forwarding block reports its call's arity, a transparent reference reports that it is no algorithm.
* AN EMPTY COLLECTION is `[]` at once, allocating nothing and using no callback. Over a pending list with no
  surviving candidate, `count` judges the source's candidates and uses no callback.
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

/-- The source a row maps or filters: `[1, 2]`, or the pending list `filter([1, 2], keepAll)`. -/
def source (pending : Bool) : EvalM Result :=
  if pending then stage .filterBuiltin ordinary keepAll else pure ordinary

/-- Each read's outcome, each read from the state the previous one ended in. -/
def readsFrom (v : Result) : List Builtin → EvalState → List (EvalOutcome Result)
  | [], _ => []
  | r :: rs, s =>
    let (o, s') := (read r v).runState s
    o :: readsFrom v rs s'

/-- Builds the source and `b`'s stage over it with `f`, then makes `reads` in order: the stage's outcome and every
    read's outcome. -/
def scenario (b : Builtin) (pending : Bool) (f : Algorithm) (reads : List Builtin) :
    EvalOutcome Result × List (EvalOutcome Result) :=
  match (do stage b (<- source pending) f : EvalM Result).runState {} with
  | (.ok v, s) => (.ok v, readsFrom v reads s)
  | (.error e, _) => (.error e, [])
  | (.incomplete, _) => (.incomplete, [])

def isAtom (n : Int) : EvalOutcome Result → Bool
  | .ok (.atom m) => m == n
  | _ => false

def isDivByZero : EvalOutcome Result → Bool
  | .error e => innermostIsDivByZero e
  | _ => false

def built : EvalOutcome Result → Bool
  | .ok (.listValue _) | .ok (.pendingList _) => true
  | _ => false

def bothSources : List Bool := [false, true]

/-! ## `map` -/

-- Building succeeds; finding the positions uses no mapper; the first demand gives F(1); a later demand exposes
-- F(2)'s failure; the first position keeps its value.
#guard bothSources.all fun pending =>
  let (stageOutcome, reads) := scenario .mapBuiltin pending reciprocal [.countBuiltin, .firstBuiltin, .lastBuiltin, .firstBuiltin]
  built stageOutcome &&
    match reads with
    | [c, f, l, f'] => isAtom 2 c && isAtom 10 f && isDivByZero l && isAtom 10 f'
    | _ => false

-- A mapper that fails at every item still builds the stage; only a demanded item fails.
#guard bothSources.all fun pending =>
  let (stageOutcome, reads) := scenario .mapBuiltin pending alwaysFails [.countBuiltin, .firstBuiltin]
  built stageOutcome &&
    match reads with
    | [c, f] => isAtom 2 c && isDivByZero f
    | _ => false

/-! ## `filter` -/

-- Building judges no candidate; the first match is returned before the later predicate fails; a further demand
-- judges the second candidate and exposes P(2)'s failure; the first match stays found.
#guard bothSources.all fun pending =>
  let (stageOutcome, reads) := scenario .filterBuiltin pending positiveReciprocal
    [.firstBuiltin, .countBuiltin, .lastBuiltin, .firstBuiltin]
  built stageOutcome &&
    match reads with
    | [f, c, l, f'] => isAtom 1 f && isDivByZero c && isDivByZero l && isAtom 1 f'
    | _ => false

-- A predicate that fails at every item still builds the stage; judging a candidate fails.
#guard bothSources.all fun pending =>
  let (stageOutcome, reads) := scenario .filterBuiltin pending alwaysFails [.firstBuiltin]
  built stageOutcome &&
    match reads with
    | [f] => isDivByZero f
    | _ => false

/-! ## The callback's cell keeps its context, and the stage its source's deferred failures -/

-- A transparent parameter-target alias needs the row's context to select its callable.
-- A projection in an empty context would lose this binding.
#guard bothSources.all fun pending =>
  [Builtin.mapBuiltin, .filterBuiltin].all fun b =>
    let f := if b == .mapBuiltin then reciprocal else positiveReciprocal
    let build := do
      let v ← source pending
      let fn ← allocateNeed (.expression (.algorithmExpr f) EvalCtx.empty [])
      stage b v (.alias none [] [] (.param "fn")) { EvalCtx.empty with needEnv := [("fn", fn)] }
    match build.runState {} with
    | (.ok v, s) =>
      match readsFrom v [.firstBuiltin, .lastBuiltin] s with
      | [first, last] => isAtom (if b == .mapBuiltin then 10 else 1) first && isDivByZero last
      | _ => false
    | _ => false

-- A value-only target. A written forwarding block has its own callable identity and forwards the item to `fn`: the
-- first demand reports that call's arity. A transparent reference has no callable projection: the first demand reports
-- that it is no algorithm. Construction succeeds over both.
#guard bothSources.all fun pending =>
  [Builtin.mapBuiltin, .filterBuiltin].all fun b =>
    [(false, innermostIsArityMismatch 0 1), (true, innermostIsNotAnAlgorithm (invokingSlotRole b))].all fun (reference, reported) =>
      let build := do
        let v ← source pending
        let fn ← readyNeed (.atom 7, 1)
        stage b v (.alias none [] [] (.param "fn") none reference) { EvalCtx.empty with needEnv := [("fn", fn)] }
      match build.runState {} with
      | (.ok v, s) =>
        match (read .firstBuiltin v).runState s with
        | (.error e, _) => reported e
        | _ => false
      | _ => false

-- These callbacks can succeed on every input. It is the second source position or verdict that fails.
#guard bothSources.all fun pending =>
  [Builtin.mapBuiltin, .filterBuiltin].all fun (b : Builtin) =>
    let build := do
      let v ← if pending then stage .filterBuiltin ordinary positiveReciprocal else stage .mapBuiltin ordinary reciprocal
      stage b v (if b == Builtin.mapBuiltin then alg ["x"] [] [] [.num 7] else keepAll)
    match build.runState {} with
    | (.ok v, s) =>
      match readsFrom v [.firstBuiltin, .lastBuiltin] s with
      | [first, last] => isAtom (if b == Builtin.mapBuiltin then 7 else if pending then 1 else 10) first && isDivByZero last
      | _ => false
    | _ => false

/-! ## An empty collection never uses the callback -/

-- `[]` at once: nothing is allocated beyond the supplied collection and callback cells.
#guard [Builtin.mapBuiltin, .filterBuiltin].all fun b =>
  match (stage b (.listValue []) alwaysFails).runState {} with
  | (.ok (.listValue []), s) => s.needs.size == 2
  | _ => false

-- Over a pending list with no surviving candidate, counting the stage uses no callback.
#guard [Builtin.mapBuiltin, .filterBuiltin].all fun b =>
  match (do let none <- stage .filterBuiltin ordinary rejectAll; read .countBuiltin (<- stage b none alwaysFails) : EvalM Result).runState {} with
  | (.ok (.atom 0), _) => true
  | _ => false

/-! ## Building the stage leaves the callback's cell alone -/

-- The callback's cell (cell 1, after the collection's cell 0) after building over `[1, 2]`: as supplied, suspended and
-- unprojected, holding the callback's written block.
#guard [Builtin.mapBuiltin, .filterBuiltin].all fun b =>
  match (stage b ordinary reciprocal).runState {} with
  | (.ok _, s) =>
    reprStr s.needs[1]? ==
      reprStr (some ({ suspension := .expression (.algorithmExpr reciprocal) EvalCtx.empty [] } : NeedCell))
  | _ => false

end KatLang.HandBuiltCallbackStagesGuards
