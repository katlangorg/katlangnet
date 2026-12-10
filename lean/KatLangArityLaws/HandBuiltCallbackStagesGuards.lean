import KatLangArityLaws.HandBuiltCallbackStages
import CoreTests.Common

open KatLang KatLang.EvaluatorCore

/-!
# Guards: a `map` or `filter` callback without a cell builds the lazy stage (ledger E-33)

The C# counterpart, `dotnet/tests/KatLang.Tests/HandBuiltCallbackStageTests.cs`, supplies each callback in a cell.
For a value-only target its forwarding block reaches the same arity error as the hand-built alias here.
Its supplied transparent reference has no callable projection and reports `NotAnAlgorithm` on first demand.
A callback WITHOUT a cell (`handBuilt f`: `need? := none`, the hand-built fixture seam) is given to `map` or `filter`
over the ordinary list `[1, 2]`, and over a PENDING list with the same items (`filter([1, 2], keepAll)`, itself a stage
over a callback without a cell). The callbacks fail at the second item (`reciprocal`, `positiveReciprocal`) or at
every item (`alwaysFails`).

* BUILDING THE STAGE reads no item and uses no callback: it succeeds although the callback fails. The stage's
  callback cell is ONE fresh cell holding the callback as a written block in the empty context, unprojected; the
  hand-built route ends in exactly the state of the supplied-cell route whose callback cell already holds that block, apart from its invocation role,
  over an ordinary and over a pending list (`routes`).
* THE FIRST DEMAND (`first`) reads only the first position: `map` gives `F(1) = 10`, `filter` the first match `1`.
  Finding a `map` stage's positions uses no callback (`count` is `2`).
* A LATER DEMAND (`last`; for `filter` also `count`) reaches the second item and exposes its division by zero. The
  first position keeps its value: reading it again still succeeds.
* AN EMPTY COLLECTION is `[]` at once, allocating nothing and using no callback. Over a pending list with no
  surviving candidate, `count` judges the source's candidates and uses no callback.
* THE FROZEN CONSUMER (`HandBuiltCallbackStages.historicalEvalFuel`) evaluated such a call EAGERLY: building either
  stage fails with the second item's division by zero, over an ordinary and over a pending list, where the
  current evaluator builds the stage.
-/

namespace KatLang.HandBuiltCallbackStagesGuards

open KatLang.HandBuiltCallbackStages
open KatLangTests (innermostIsDivByZero innermostIsArityMismatch)

/-! ## The callbacks and the runs -/

def anyAlg : Algorithm := .builtin .countBuiltin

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

/-- A callback WITHOUT a cell: the direct-invocation seam. -/
def handBuilt (f : Algorithm) : ResolvedArgumentAlgorithm := { need? := none, algorithm := f }

/-- A value supplied in a fresh Ready cell. -/
def supply (v : Result) : EvalM ResolvedArgumentAlgorithm := do
  pure { need? := some (<- allocateNeed (.ready (v, 1))), algorithm := anyAlg }

/-- Builds `b`'s stage over `v` with the callback `f` without a cell. -/
def stage (b : Builtin) (v : Result) (f : Algorithm) (ctx : EvalCtx := EvalCtx.empty) : EvalM Result := do
  pure (<- applyBuiltinCounted b [<- supply v, handBuilt f] ctx []).1

/-- Reads `v` with `reader` (`first`, `last`, `count`). -/
def read (reader : Builtin) (v : Result) : EvalM Result := do
  pure (<- applyBuiltinCounted reader [<- supply v] EvalCtx.empty []).1

def ordinary : Result := .listValue [.atom 1, .atom 2]

/-- The source a row maps or filters: `[1, 2]`, or the pending list `filter([1, 2], keepAll)`. -/
def source (pending : Bool) : EvalM Result :=
  if pending then stage .filterBuiltin ordinary keepAll else pure ordinary

/-- Each read's outcome, each read from the state the previous one ended in. -/
def readsFrom (v : Result) : List Builtin → EvalState → List (Except Error Result)
  | [], _ => []
  | r :: rs, s =>
    let (o, s') := (read r v).runState s
    o :: readsFrom v rs s'

/-- Builds the source and `b`'s stage over it with `f`, then makes `reads` in order: the stage's outcome and every
    read's outcome. -/
def scenario (b : Builtin) (pending : Bool) (f : Algorithm) (reads : List Builtin) :
    Except Error Result × List (Except Error Result) :=
  match (do stage b (<- source pending) f : EvalM Result).runState {} with
  | (.ok v, s) => (.ok v, readsFrom v reads s)
  | (.error e, _) => (.error e, [])

def isAtom (n : Int) : Except Error Result → Bool
  | .ok (.atom m) => m == n
  | _ => false

def isDivByZero : Except Error Result → Bool
  | .error e => innermostIsDivByZero e
  | .ok _ => false

def built : Except Error Result → Bool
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

/-! ## The stage retains a resolved alias, and its source's deferred failures -/

-- A transparent parameter-target alias needs the stage context to select its callable.
-- A structure projection in an empty context would lose this binding.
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

-- Invoking the value view of a runtime alias with one item is a call of a zero-parameter
-- algorithm. Construction succeeds, and the first demand reports that call's arity.
#guard bothSources.all fun pending =>
  [Builtin.mapBuiltin, .filterBuiltin].all fun b =>
    let build := do
      let v ← source pending
      let fn ← readyNeed (.atom 7, 1)
      stage b v (.alias none [] [] (.param "fn")) { EvalCtx.empty with needEnv := [("fn", fn)] }
    match build.runState {} with
    | (.ok v, s) =>
      match (read .firstBuiltin v).runState s with
      | (.error e, _) => innermostIsArityMismatch 0 1 e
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

-- `[]` at once: nothing is allocated beyond the supplied collection cell.
#guard [Builtin.mapBuiltin, .filterBuiltin].all fun b =>
  match (stage b (.listValue []) alwaysFails).runState {} with
  | (.ok (.listValue []), s) => s.needs.size == 1
  | _ => false

-- Over a pending list with no surviving candidate, counting the stage uses no callback.
#guard [Builtin.mapBuiltin, .filterBuiltin].all fun b =>
  match (do let none <- stage .filterBuiltin ordinary rejectAll; read .countBuiltin (<- stage b none alwaysFails) : EvalM Result).runState {} with
  | (.ok (.atom 0), _) => true
  | _ => false

/-! ## The same stage as over a supplied callback cell -/

/-- From `s`, with `v` supplied in a fresh cell: the hand-built route, and the supplied-cell route whose callback cell
    (the next cell) already holds the callback's written block. Compare outcomes and final states after accounting for the direct control's invocation role. -/
def routes (b : Builtin) (v : Result) (f : Algorithm) (s : EvalState) : String × String :=
  match (supply v).runState s with
  | (.ok arg, s) =>
    let cell := s.needs.size
    let withCell := { s with needs := s.needs.push { suspension := .expression (.algorithmExpr f) EvalCtx.empty [] } }
    let (answer, supplied) := (applyBuiltinCounted b [arg, { need? := some cell, algorithm := anyAlg }] EvalCtx.empty []).runState withCell
    let tagged := { supplied with needs := supplied.needs.modify cell fun c => { c with invocation := .stageCallback } }
    (reprStr ((applyBuiltinCounted b [arg, handBuilt f] EvalCtx.empty []).runState s),
      reprStr (answer, tagged))
  | (.error _, _) => ("", "supply failed")

/-- The state the pending source's construction ends in, and the source. -/
def pendingSource : Except Error Result × EvalState := (source true).runState {}

#guard [Builtin.mapBuiltin, .filterBuiltin].all fun b =>
  let f := if b == .mapBuiltin then reciprocal else positiveReciprocal
  (routes b ordinary f {}).1 == (routes b ordinary f {}).2 &&
    match pendingSource with
    | (.ok v, s) => (routes b v f s).1 == (routes b v f s).2
    | _ => false

-- The callback's cell after building over `[1, 2]` (cell 0): cell 1, a fresh suspended and unprojected cell holding
-- the callback's written block in the empty context.
#guard [Builtin.mapBuiltin, .filterBuiltin].all fun b =>
  match (stage b ordinary reciprocal).runState {} with
  | (.ok _, s) =>
    reprStr s.needs[1]? ==
      reprStr (some ({ suspension := .expression (.algorithmExpr reciprocal) EvalCtx.empty [], invocation := .stageCallback } : NeedCell))
  | _ => false

/-! ## The frozen consumer evaluated the call eagerly -/

/-- The historical evaluator at one request, with ample fuel. -/
def historical (c : EvalCall) : EvalM c.Ret := historicalEvalFuel 4096 c

/-- Builds `b`'s stage over `v` with `f` without a cell, on the historical evaluator. -/
def historicalStage (b : Builtin) (v : Result) (f : Algorithm) : EvalM Result := do
  pure (<- historical (.applyBuiltinCounted b [<- supply v, handBuilt f] EvalCtx.empty [])).1

-- Building the stage fails with the second item's division by zero, over `[1, 2]` and over the pending list; the
-- current evaluator builds it.
#guard [(Builtin.mapBuiltin, reciprocal), (.filterBuiltin, positiveReciprocal)].all fun (b, f) =>
  isDivByZero ((historicalStage b ordinary f).runState {}).1 &&
    built ((stage b ordinary f).runState {}).1 &&
    match pendingSource with
    | (.ok v, s) => isDivByZero ((historicalStage b v f).runState s).1 && built ((stage b v f).runState s).1
    | _ => false

-- With a supplied callback cell under the builtin's own metadata the two evaluators agree
-- (`historicalApply_eq_checked`).
#guard [(Builtin.mapBuiltin, reciprocal), (.filterBuiltin, positiveReciprocal)].all fun (b, f) =>
  let s : EvalState := { needs := #[{ suspension := .ready (ordinary, 1) },
    { suspension := .expression (.algorithmExpr f) EvalCtx.empty [] }] }
  let args : List ResolvedArgumentAlgorithm := [{ need? := some 0, algorithm := anyAlg }, { need? := some 1, algorithm := anyAlg }]
  reprStr ((historical (.applyBuiltinCounted b args EvalCtx.empty [])).runState s) ==
    reprStr ((applyBuiltinCounted b args EvalCtx.empty []).runState s)

/-! ## Axiom footprints -/

/-- info: 'KatLang.HandBuiltCallbackStages.historicalApply_eq_current' depends on axioms: [propext, Quot.sound] -/
#guard_msgs (whitespace := lax) in #print axioms KatLang.HandBuiltCallbackStages.historicalApply_eq_current

/-- info: 'KatLang.HandBuiltCallbackStages.Witness.steps_differ' depends on axioms: [propext, Classical.choice, Quot.sound] -/
#guard_msgs (whitespace := lax) in #print axioms KatLang.HandBuiltCallbackStages.Witness.steps_differ

end KatLang.HandBuiltCallbackStagesGuards
