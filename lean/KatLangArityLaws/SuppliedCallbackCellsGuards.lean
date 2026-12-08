import KatLangArityLaws.SuppliedCallbackCells
import CoreTests.Common
import LanguageSpecCases

open KatLang KatLang.EvaluatorCore

/-!
# Guards: supplied callback cells survive binding (ledger E-33)

Runs of the compiled evaluator for `SuppliedCallbackCells.lean`.

* THE BINDER (`bindSequenceBuiltinArguments`, production) over supplied cells: `map` and `filter` over an ordinary and
  over a pending collection carry the callback's OWN cell (`[.needAlgorithm c]`), `reduce` its step cell beside the
  deferred start, `take` its count as a whole number; every such request is in the domain (`suppliedCallback`). A
  callback without a cell (the fixture seam) leaves the domain, and the binder carries it as `.algorithm`.
* AN EMPTY PENDING STAGE (a supplied `.pendingList []`), from the production evaluator: the
  outcome is the empty pending list on every route; `map` over a supplied cell allocates no cell, `filter` over a
  supplied cell one (its Ready source), and a callback without a cell adds its stage callback cell (one for `map`,
  two in all for `filter`). Counting the stage gives 0 and leaves the callback's cell suspended and unprojected: the
  cells are heap and resource observations, and no callback is demanded (`alwaysFails` would fail). The frozen
  evaluator builds the same stage over a supplied cell, allocating the same cells, and returns `[]` over a callback
  without a cell, allocating nothing.
* SOURCE EXAMPLES: fourteen generated corpus programs and three hand-constructed elaborated trees with `map` and `filter` — callbacks written as blocks, named, a runtime alias of
  a projection, forwarded through a parameter, a value where a callback belongs (`map([1, 2], 5)`, `.map(7)`); `map`
  called through an alias (`M = map`); over ranges, empty collections and pending lists (filter, map, filter, take in
  one chain; a pipeline built in one call and read in another); dot chains; failures — never stop the replay with
  `handBuiltStop` (`openRunStops … = some false`, the premise of `publicRun_agree`), and their frozen and current
  public runs give the same outcome and final state. Both hold for every program the observation accepts
  (`openRunStops_handBuilt`, `agrees_iff`), so these runs check the compiled evaluator on instances of the theorem.
  Each example reaches a `map` or `filter` request of the sequence consumer or the binder (a breakpoint there stops
  its replay), so `source_mapFilter_entry` is not vacuous on them.
* FORGED REQUESTS stop it: `map` with a callback without a cell, and `map` under forged two-callback metadata with
  every cell supplied. There the frozen fuel evaluator fails dividing by zero and the current one builds the stage.
-/

namespace KatLang.SuppliedCallbackCellsGuards

open KatLang.SuppliedCallbackCells KatLang.HandBuiltCallbackStages KatLang.BreakpointReplay

/-! ## Arguments -/

def anyAlg : Algorithm := .builtin .countBuiltin

/-- `F(x) = 10 / (2 - x)`: `10` at `1`, a division by zero at `2`. -/
def reciprocal : Algorithm := alg ["x"] [] [] [.binary .div (.num 10) (.binary .sub (.num 2) (.param "x"))]

def keepAll : Algorithm := alg ["x"] [] [] [.boolLiteral true]

/-- `G(x) = 1 / 0`: fails whenever it is used. -/
def alwaysFails : Algorithm := alg ["x"] [] [] [.binary .div (.num 1) (.num 0)]

def add : Algorithm := alg ["a", "b"] [] [] [.binary .add (.param "a") (.param "b")]

/-- A value supplied in a fresh Ready cell. -/
def supply (v : Result) : EvalM ResolvedArgumentAlgorithm := do
  pure { need? := some (← allocateNeed (.ready (v, 1))), algorithm := anyAlg }

/-- A callback supplied in a fresh cell holding its written block: an argument as the evaluator's bodies build it. -/
def supplyCallback (f : Algorithm) : EvalM ResolvedArgumentAlgorithm := do
  pure { need? := some (← allocateNeed (.expression (.algorithmExpr f) EvalCtx.empty [])), algorithm := anyAlg }

/-- A callback WITHOUT a cell: the fixture seam. -/
def handBuilt (f : Algorithm) : ResolvedArgumentAlgorithm := { need? := none, algorithm := f }

/-- The builtin's own metadata. -/
def own (b : Builtin) : SequenceBuiltinMetadata := (sequenceBuiltinMetadata? b).getD {}

def ordinary : Result := .listValue [.atom 1, .atom 2]

/-- A pending list: `filter([1, 2], keepAll)` over a supplied callback cell. -/
def pendingSource : EvalM Result := do
  pure (← applyBuiltinCounted .filterBuiltin [← supply ordinary, ← supplyCallback keepAll] EvalCtx.empty []).1

/-! ## The binder keeps every supplied callback cell -/

/-- Binds `b` over the collection `source` and the control arguments `controls`, each supplied in order: the binding
    answer and the arguments, collection first. -/
def bindRow (b : Builtin) (source : EvalM Result) (controls : List (EvalM ResolvedArgumentAlgorithm)) :
    Option (BoundSequenceBuiltinArguments × List ResolvedArgumentAlgorithm) :=
  let run : EvalM (BoundSequenceBuiltinArguments × List ResolvedArgumentAlgorithm) := do
    let coll ← supply (← source)
    let cs ← controls.mapM id
    pure (← bindSequenceBuiltinArguments b (own b) (coll :: cs) EvalCtx.empty [], coll :: cs)
  match run.runState {} with
  | (.ok r, _) => some r
  | (.error _, _) => none

def isOrdinary : BoundSequenceBuiltinArguments → Bool
  | .ordinary .. => true
  | _ => false

def isPending : BoundSequenceBuiltinArguments → Bool
  | .pendingCandidates .. => true
  | _ => false

/-- The control is the argument's own cell. -/
def sameCell (c : PreparedSequenceBuiltinSuffixArg) (arg : ResolvedArgumentAlgorithm) : Bool :=
  match c, arg.need? with
  | .needAlgorithm a, some a' => a == a'
  | _, _ => false

-- `map` and `filter` over an ordinary and over a pending collection: ONE control, the callback's own cell.
#guard [Builtin.mapBuiltin, .filterBuiltin].all fun b =>
  [(pure ordinary, isOrdinary), (pendingSource, isPending)].all fun (source, alternative) =>
    match bindRow b source [supplyCallback reciprocal] with
    | some (bound, args) =>
      alternative bound && callbackSupplyDomain (.bindSequenceBuiltinArguments b (own b) args EvalCtx.empty []) &&
        match controls? bound, args with
        | some [c], [_, callback] => sameCell c callback
        | _, _ => false
    | none => false

-- `reduce`: the step's own cell, then the start deferred with its cell.
#guard
  match bindRow .reduceBuiltin (pure ordinary) [supplyCallback add, supply (.atom 0)] with
  | some (bound, [coll, step, start]) =>
    callbackSupplyDomain (.bindSequenceBuiltinArguments .reduceBuiltin (own .reduceBuiltin) [coll, step, start] EvalCtx.empty []) &&
      match controls? bound with
      | some [c, .deferred item] => sameCell c step && item.need? == start.need?
      | _ => false
  | _ => false

-- `take`: the count, no callback.
#guard
  match bindRow .takeBuiltin (pure ordinary) [supply (.atom 1)] with
  | some (bound, args) =>
    callbackSupplyDomain (.bindSequenceBuiltinArguments .takeBuiltin (own .takeBuiltin) args EvalCtx.empty []) &&
      match controls? bound with
      | some [.wholeNumber 1] => true
      | _ => false
  | none => false

-- A callback WITHOUT a cell leaves the domain, and the binder carries it as the cell-less fallback control.
#guard [Builtin.mapBuiltin, .filterBuiltin].all fun b =>
  match bindRow b (pure ordinary) [pure (handBuilt reciprocal)] with
  | some (bound, args) =>
    !suppliedCallback b (own b) args &&
      match controls? bound with
      | some [.algorithm f] => reprStr f == reprStr reciprocal
      | _ => false
  | none => false

/-! ## An empty pending stage: cells, and no callback demand -/

/-- Builds `b`'s stage over a supplied `.pendingList []` with the callback `G` supplied in a cell (`supplied`) or without
    one, then counts it: the stage, the cells building it allocated, the count, and whether the callback's cell — the
    supplied one, or the stage callback cell — is still suspended and unprojected. -/
def emptyPending (b : Builtin) (supplied : Bool) : Option (Result × Nat × Result × Bool) :=
  let run : EvalM (Result × Nat × Result × Bool) := do
    let coll ← supply (.pendingList [])
    let callback ← if supplied then supplyCallback alwaysFails else pure (handBuilt alwaysFails)
    let before := (← get).needs.size
    let stage := (← applyBuiltinCounted b [coll, callback] EvalCtx.empty []).1
    let allocated := (← get).needs.size - before
    let count := (← applyBuiltinCounted .countBuiltin [← supply stage] EvalCtx.empty []).1
    let cell := callback.need?.getD before
    let untouched := match (← get).needs[cell]? with
      | some c =>
        (match c.state with | .suspended => true | _ => false) &&
          (match c.callable with | .unprojected => true | _ => false)
      | none => false
    pure (stage, allocated, count, untouched)
  match run.runState {} with
  | (.ok r, _) => some r
  | (.error _, _) => none

def isEmptyPending : Result → Bool
  | .pendingList [] => true
  | _ => false

def isAtom (n : Int) : Result → Bool
  | .atom m => m == n
  | _ => false

-- `map`: a supplied cell allocates nothing, a callback without a cell its ONE stage callback cell.
-- `filter`: a supplied cell allocates its Ready source, a callback without a cell that and the stage callback cell.
#guard [(Builtin.mapBuiltin, true, 0), (.mapBuiltin, false, 1), (.filterBuiltin, true, 1), (.filterBuiltin, false, 2)].all
  fun (b, supplied, cells) =>
    match emptyPending b supplied with
    | some (stage, allocated, count, untouched) =>
      isEmptyPending stage && allocated == cells && isAtom 0 count && untouched
    | none => false

def isEmptyList : Result → Bool
  | .listValue [] => true
  | _ => false

-- The frozen evaluator: over a supplied cell the current stage and cells; over a callback without a cell `[]`,
-- allocating nothing.
#guard [(Builtin.mapBuiltin, true, 0), (.filterBuiltin, true, 1), (.mapBuiltin, false, 0), (.filterBuiltin, false, 0)].all
  fun (b, supplied, cells) =>
    let run : EvalM (Result × Nat) := do
      let coll ← supply (.pendingList [])
      let callback ← if supplied then supplyCallback alwaysFails else pure (handBuilt alwaysFails)
      let before := (← get).needs.size
      let out ← historicalEvalFuel 4096 (.applyBuiltinCounted b [coll, callback] EvalCtx.empty [])
      pure (out.1, (← get).needs.size - before)
    match run.runState {} with
    | (.ok (out, allocated), _) => (if supplied then isEmptyPending out else isEmptyList out) && allocated == cells
    | _ => false

/-! ## Source examples on the fuel-agreement domain -/

-- A positive but insufficient fuel from a nonempty heap. The replay-completion premise fails
-- here, while sourceFuel_agree still compares the complete answer, including the final heap.
#guard
  match (supply ordinary).runState {} with
  | (.ok _, s) =>
    let c := openRunCall (alg [] [] [] [.num 7])
    let current := (evalFuel 1 c).runState s
    callbackSupplyDomain c && current.1.isIncomplete && ((openBreakAt handBuiltStop 1 c).runState s).1.isIncomplete &&
      reprStr ((historicalEvalFuel 1 c).runState s) == reprStr current
  | _ => false

/-- The replay with `handBuiltStop` does not stop (`openRunStops … = some false`), and the frozen and current public runs
    give the same outcome and final state. -/
def agrees (expr : KatLang.Expr) : Bool :=
  openRunStops expr handBuiltStop == some false &&
    match openRunRoot? expr with
    | some root =>
      reprStr ((openNameRun (historicalEvalFuel initialFuel) root).runState EvalState.empty) ==
        reprStr ((openNameRun (evalFuel initialFuel) root).runState EvalState.empty)
    | none => false

/-- `agrees` holds on EXACTLY the programs the observation accepts (`openRunStops_handBuilt`, `sourceRoot_agree`). The
    guard below runs the compiled evaluator on instances. -/
theorem agrees_iff (expr : KatLang.Expr) : agrees expr = (openRunRoot? expr).isSome := by
  unfold agrees
  rw [openRunStops_handBuilt]
  cases hr : openRunRoot? expr with
  | none => rfl
  | some root =>
    show (some false == some false &&
        reprStr ((openNameRun (historicalEvalFuel initialFuel) root).runState EvalState.empty) ==
          reprStr ((openNameRun (evalFuel initialFuel) root).runState EvalState.empty)) = true
    rw [sourceRoot_agree initialFuel root EvalState.empty]
    simp

private def bad : KatLang.Expr := .binary .div (.num 1) (.num 0)
private def lst (xs : List KatLang.Expr) : KatLang.Expr := .listLiteral xs
private def dot (target : KatLang.Expr) (name : String) (args : Option (List KatLang.Expr) := none) : KatLang.Expr :=
  .dotCall target name args
/-- `{param => body}`: the block `{body}` over its one implicit parameter. -/
private def block (param : String) (body : KatLang.Expr) : KatLang.Expr :=
  .algorithmExpr (alg [param] [] [] [body])
private def n : KatLang.Expr := .param "n"
private def gt (a b : KatLang.Expr) : KatLang.Expr := .comparison a [{ op := .gt, operand := b }]
private def lt (a b : KatLang.Expr) : KatLang.Expr := .comparison a [{ op := .lt, operand := b }]
private def eq (a b : KatLang.Expr) : KatLang.Expr := .comparison a [{ op := .eq, operand := b }]
private def call (name : String) (args : List KatLang.Expr) : KatLang.Expr := .call (.resolve name) args
private def program (props : List (String × Algorithm)) (rows : List KatLang.Expr) : KatLang.Expr :=
  .algorithmExpr (algPrivate [] [] props rows)

/-- `[1, 2, 3, 4, 1 / 0].filter{n > 1}.map{n * 10}.filter{n < 40}.take(2)`: stages over pending lists. -/
def alternating : KatLang.Expr := program [] [dot
    (dot (dot (dot (lst [.num 1, .num 2, .num 3, .num 4, bad]) "filter" (some [block "n" (gt n (.num 1))]))
      "map" (some [block "n" (.binary .mul n (.num 10))]))
      "filter" (some [block "n" (lt n (.num 40))]))
    "take" (some [.num 2])]

/-- `Evens(xs) = xs.filter{n mod 2 == 0}.map{n * n}` with `Evens([1, 2, 3, 4, 1 / 0])[1]`: a pipeline built in one call
    and read in another. -/
def evens : KatLang.Expr := program [("Evens", alg ["xs"] [] [] [dot
      (dot (.param "xs") "filter" (some [block "n" (eq (.binary .mod n (.num 2)) (.num 0))]))
      "map" (some [block "n" (.binary .mul n n)])])]
  [.index (call "Evens" [lst [.num 1, .num 2, .num 3, .num 4, bad]]) [.num 1]]

/-- `[1, 2, 3].filter{n > 1}.map(7).count`: a mapped pending list, its mapper never projected. -/
def mappedPending : KatLang.Expr := program [] [dot (dot (dot (lst [.num 1, .num 2, .num 3]) "filter"
    (some [block "n" (gt n (.num 1))])) "map" (some [.num 7])) "count"]

open LanguageSpecCases in
/-- The source examples: fourteen corpus programs and the three constructed pipelines. -/
def sourceExamples : List KatLang.Expr :=
  [case_boolean_predicates_and_patterns, case_boolean_predicate_rejects_visible_empty,
    case_alias_of_a_builtin_is_the_builtin, case_filter_keeps_matching, case_map_transforms_items,
    case_lazy_map_runs_its_mapper_only_for_the_positions_read, case_lazy_filter_discovers_only_the_matches_it_needs,
    case_runtime_alias_of_a_projection, case_forwarded_callable_keeps_its_algorithm_channel,
    case_dot_chain_continuation, case_invoking_slot_without_callable_is_not_an_algorithm,
    case_callback_element_is_one_argument, case_hunt_builtin_filter_count_predicate_per_item,
    case_builtin_call_assembly_respects_argument_roles, alternating, evens, mappedPending]

#guard sourceExamples.all agrees

/-- A breakpoint at every `map` or `filter` request of the sequence consumer or the binder. -/
def mapFilterStop : EvalCall → EvalState → Bool
  | .applyBuiltinCountedSequence .mapBuiltin .., _ => true
  | .applyBuiltinCountedSequence .filterBuiltin .., _ => true
  | .bindSequenceBuiltinArguments .mapBuiltin .., _ => true
  | .bindSequenceBuiltinArguments .filterBuiltin .., _ => true
  | _, _ => false

-- Each source example REACHES such a request: a breakpoint there stops its replay. So `source_mapFilter_entry`, which
-- says that every such request meets `suppliedCallback`, is not vacuous on them.
#guard sourceExamples.all fun expr => openRunStops expr mapFilterStop == some true

/-! ## Forged requests stop the replay -/

/-- From the state `s` the arguments were supplied in: the replay stops; the frozen evaluator fails dividing by zero (it
    ran the callback over every item, `reciprocal` at `2` among them), and the current one completes with a stage. -/
def separates (c : EvalCall) (s : EvalState) (isStage : c.Ret → Bool) : Bool :=
  ((openBreakAt handBuiltStop 4096 c).runState s).1.isIncomplete &&
    match ((historicalEvalFuel 4096 c).runState s).1, ((evalFuel 4096 c).runState s).1 with
    | .error (.withContext _ .divByZero), .ok out => isStage out
    | _, _ => false

-- Both forged maps have two known input positions. Their successful current replies carry two deferred positions.
private def mappedStage : CountedResult → Bool
  | (.listValue [.deferred _, .deferred _], 1) => true
  | _ => false

-- `map` with a callback without a cell: the collection request it issues is outside the source domain, so no theorem
-- about source requests covers it.
#guard
  match (supply ordinary).runState {} with
  | (.ok coll, s) =>
    let c : EvalCall := .applyBuiltinCounted .mapBuiltin [coll, handBuilt reciprocal] EvalCtx.empty []
    !callbackSupplyDomain c && separates c s mappedStage
  | _ => false

-- `map` under forged two-callback metadata, every cell supplied: the request stops at its entry.
#guard
  match (do pure [← supply ordinary, ← supplyCallback reciprocal, ← supplyCallback reciprocal] : EvalM _).runState {} with
  | (.ok args, s) =>
    let c : EvalCall := .applyBuiltinCountedSequence .mapBuiltin Forged.twoCallbacks args EvalCtx.empty []
    !callbackSupplyDomain c && handBuiltStop c s && separates c s mappedStage
  | _ => false

/-! ## Axiom footprints -/

/-- info: 'KatLang.SuppliedCallbackCells.bind_suppliedCell' depends on axioms: [propext, Quot.sound] -/
#guard_msgs (whitespace := lax) in #print axioms KatLang.SuppliedCallbackCells.bind_suppliedCell

/-- info: 'KatLang.SuppliedCallbackCells.historicalEvalStep_eq_on' depends on axioms: [propext, Classical.choice, Quot.sound] -/
#guard_msgs (whitespace := lax) in #print axioms KatLang.SuppliedCallbackCells.historicalEvalStep_eq_on

/-- info: 'KatLang.SuppliedCallbackCells.publicRun_agree' depends on axioms: [propext, Classical.choice, Quot.sound] -/
#guard_msgs (whitespace := lax) in #print axioms KatLang.SuppliedCallbackCells.publicRun_agree

/-- info: 'KatLang.SuppliedCallbackCellsGuards.agrees_iff' depends on axioms: [propext, Classical.choice, Quot.sound] -/
#guard_msgs (whitespace := lax) in #print axioms agrees_iff

/-- info: 'KatLang.SuppliedCallbackCells.Forged.consumers_differ' depends on axioms: [propext, Quot.sound] -/
#guard_msgs (whitespace := lax) in #print axioms KatLang.SuppliedCallbackCells.Forged.consumers_differ

/-- info: 'KatLang.SuppliedCallbackCells.EmptyPending.filter_handBuilt' depends on axioms: [propext] -/
#guard_msgs (whitespace := lax) in #print axioms KatLang.SuppliedCallbackCells.EmptyPending.filter_handBuilt

end KatLang.SuppliedCallbackCellsGuards
