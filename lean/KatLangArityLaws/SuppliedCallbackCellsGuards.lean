import KatLangArityLaws.SuppliedCallbackCells
import CoreTests.Common
import LanguageSpecCases

open KatLang KatLang.EvaluatorCore

/-!
# Guards: supplied callback cells survive binding (ledger E-33)

Runs of the compiled evaluator for `SuppliedCallbackCells.lean`.

* THE BINDER (`bindSequenceBuiltinArguments`, production) over supplied cells: `map` and `filter` over an ordinary and
  over a pending collection carry the callback's OWN cell (`[.needAlgorithm c]`), `reduce` its step cell beside the
  deferred start, `take` its count as a whole number; every such request is in the domain (`callbackSupplyDomain`).
* AN EMPTY PENDING STAGE (a supplied `.pendingList []`), from the production evaluator: the
  outcome is the empty pending list; `map` allocates no cell and `filter` one (its Ready source). Counting the stage
  gives 0 and leaves the callback's cell suspended and unprojected: no callback is demanded (`alwaysFails` would fail).
* SOURCE EXAMPLES: fourteen generated corpus programs and three hand-constructed elaborated trees with `map` and `filter` — callbacks written as blocks, named, a runtime alias of
  a projection, forwarded through a parameter, a value where a callback belongs (`map([1, 2], 5)`, `.map(7)`); `map`
  called through an alias (`M = map`); over ranges, empty collections and pending lists (filter, map, filter, take in
  one chain; a pipeline built in one call and read in another); dot chains; failures — never stop the replay with
  `handBuiltStop` (`openRunStops … = some false`). That holds for every program the observation accepts
  (`openRunStops_handBuilt`, `staysInDomain_iff`), so these runs check the compiled evaluator on instances of the theorem.
  Each example reaches a `map` or `filter` request of the sequence consumer or the binder (a breakpoint there stops
  its replay), so `source_mapFilter_entry` is not vacuous on them.
* A FORGED REQUEST stops it: `map` under forged two-callback metadata with every cell supplied. The evaluator builds its
  stage over the first callback cell.
-/

namespace KatLang.SuppliedCallbackCellsGuards

open KatLang.SuppliedCallbackCells KatLang.BreakpointReplay

/-! ## Arguments -/

/-- `F(x) = 10 / (2 - x)`: `10` at `1`, a division by zero at `2`. -/
def reciprocal : Algorithm := alg ["x"] [] [] [.binary .div (.num 10) (.binary .sub (.num 2) (.param "x"))]

def keepAll : Algorithm := alg ["x"] [] [] [.boolLiteral true]

/-- `G(x) = 1 / 0`: fails whenever it is used. -/
def alwaysFails : Algorithm := alg ["x"] [] [] [.binary .div (.num 1) (.num 0)]

def add : Algorithm := alg ["a", "b"] [] [] [.binary .add (.param "a") (.param "b")]

/-- A value supplied in a fresh Ready cell. -/
def supply (v : Result) : EvalM ResolvedArgumentAlgorithm := do
  pure { need := (← allocateNeed (.ready (v, 1))) }

/-- A callback supplied in a fresh cell holding its written block: an argument as the evaluator's bodies build it. -/
def supplyCallback (f : Algorithm) : EvalM ResolvedArgumentAlgorithm := do
  pure { need := (← allocateNeed (.expression (.algorithmExpr f) EvalCtx.empty [])) }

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
  match c with
  | .needAlgorithm a => a == arg.need
  | _ => false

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
      | some [c, .deferred item] => sameCell c step && item.need == start.need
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

/-! ## An empty pending stage: cells, and no callback demand -/

/-- Builds `b`'s stage over a supplied `.pendingList []` with the callback `G` supplied in a cell, then counts it: the
    stage, the cells building it allocated, the count, and whether the callback's cell is still suspended and
    unprojected. -/
def emptyPending (b : Builtin) : Option (Result × Nat × Result × Bool) :=
  let run : EvalM (Result × Nat × Result × Bool) := do
    let coll ← supply (.pendingList [])
    let callback ← supplyCallback alwaysFails
    let before := (← get).needs.size
    let stage := (← applyBuiltinCounted b [coll, callback] EvalCtx.empty []).1
    let allocated := (← get).needs.size - before
    let count := (← applyBuiltinCounted .countBuiltin [← supply stage] EvalCtx.empty []).1
    let untouched := match (← get).needs[callback.need]? with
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

-- `map` allocates nothing, `filter` its Ready source.
#guard [(Builtin.mapBuiltin, 0), (.filterBuiltin, 1)].all fun (b, cells) =>
  match emptyPending b with
  | some (stage, allocated, count, untouched) =>
    isEmptyPending stage && allocated == cells && isAtom 0 count && untouched
  | none => false

/-! ## Source examples on the domain -/

-- A positive but insufficient fuel from a nonempty heap: the run and the replay with the domain's breakpoint are both
-- incomplete, with the same final state (`handReplay_eq_fuel` covers exhaustion).
#guard
  match (supply ordinary).runState {} with
  | (.ok _, s) =>
    let c := openRunCall (alg [] [] [] [.num 7])
    let current := (evalFuel 1 c).runState s
    callbackSupplyDomain c && current.1.isIncomplete &&
      reprStr ((openBreakAt handBuiltStop 1 c).runState s) == reprStr current
  | _ => false

/-- The replay with `handBuiltStop` does not stop: the public run reaches no collection request outside the domain. -/
def staysInDomain (expr : KatLang.Expr) : Bool := openRunStops expr handBuiltStop == some false

/-- It holds on EXACTLY the programs the observation accepts (`openRunStops_handBuilt`). The guard below runs the
    compiled evaluator on instances. -/
theorem staysInDomain_iff (expr : KatLang.Expr) : staysInDomain expr = (openRunRoot? expr).isSome := by
  unfold staysInDomain
  rw [openRunStops_handBuilt]
  cases openRunRoot? expr <;> rfl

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

#guard sourceExamples.all staysInDomain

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

/-! ## A forged request stops the replay -/

-- The forged map has two known input positions: its stage carries two deferred positions.
private def mappedStage : CountedResult → Bool
  | (.listValue [.deferred _, .deferred _], 1) => true
  | _ => false

-- `map` under forged two-callback metadata, every cell supplied: the request stops at its entry, and the evaluator
-- builds the stage over the first callback cell.
#guard
  match (do pure [← supply ordinary, ← supplyCallback reciprocal, ← supplyCallback reciprocal] : EvalM _).runState {} with
  | (.ok args, s) =>
    let c : EvalCall := .applyBuiltinCountedSequence .mapBuiltin Forged.twoCallbacks args EvalCtx.empty []
    !callbackSupplyDomain c && handBuiltStop c s &&
      ((openBreakAt handBuiltStop 4096 c).runState s).1.isIncomplete &&
      match ((evalFuel 4096 c).runState s).1 with
      | .ok out => mappedStage out
      | _ => false
  | _ => false

/-! ## Axiom footprints -/

/-- info: 'KatLang.SuppliedCallbackCells.bind_suppliedCell' depends on axioms: [propext, Quot.sound] -/
#guard_msgs (whitespace := lax) in #print axioms KatLang.SuppliedCallbackCells.bind_suppliedCell

/-- info: 'KatLang.SuppliedCallbackCellsGuards.staysInDomain_iff' depends on axioms: [propext, Classical.choice, Quot.sound] -/
#guard_msgs (whitespace := lax) in #print axioms staysInDomain_iff

end KatLang.SuppliedCallbackCellsGuards
