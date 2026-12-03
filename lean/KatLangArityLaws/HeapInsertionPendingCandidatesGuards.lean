import KatLangArityLaws.HeapInsertionPendingCandidates

open KatLang KatLang.HeapInsertion

/-!
# Guards: the production binder under the heap insertion, pending-list exit (ledger E-18.11, E-33)

The witnesses of `HeapInsertionPendingCandidates.lean` § 7 show the cells a bound candidate denotes before and after
one inserted cell. Here the AUTHORITATIVE binder runs on both sides: `bindSequenceBuiltinArguments` (production,
`evalUnbounded`) on the call from a production state, and on the SHIFTED call (`shiftArgument`, `shiftCtx`,
`shiftValEnv`) from that state's plan-side embedding (`embed`). The state adds two cells to the witness heap: the
collection argument 3, a Ready cell holding the pending list over the candidate `(1, 2)`, and the control argument
4, a Ready `1` (the callback of `map` and `filter` is bound by its cell, never demanded; `take`'s count is demanded,
and its retained-collector probe passes over the Ready collection cell).

`insertedRun ι b table` decides the per-body insertion equation of this call on this state: the plan-side run is
production's outcome shifted by `table` and production's final state under the same insertion, and the relation
`HeapInsertion.Inserted` (`insertedB`) holds of the final states. With `shiftBound` it holds for `map`, `filter`
and `take` at every base; with `historicalShiftBound` it fails at bases 1 and 2, where a candidate cell is at or
above the base, and holds at base 3, where both are below. These are executable checks: the states are compared by
their printed form and the evaluator runs compiled. The universal statements are `bind_pending_shift`,
`bind_pending_inserted` and `bindStep_pending_historical_ne`.
-/

namespace KatLang.HeapInsertionPendingCandidatesGuards

open KatLang.HeapInsertionPendingCandidates.Witness

/-- An algorithm for the call items; the binder reads their cells, never this. -/
def anyAlg : Algorithm := .builtin .countBuiltin

/-- The witness heap with the collection argument (cell 3) and the control argument (cell 4). -/
def runState : EvalState :=
  { needs := (heap.push { suspension := .ready (.pendingList [candidate], 1) }).push
      { suspension := .ready (.atom 1, 1) } }

def args : List ResolvedArgumentAlgorithm :=
  [{ need? := some 3, algorithm := anyAlg }, { need? := some 4, algorithm := anyAlg }]

def metadataOf (b : Builtin) : SequenceBuiltinMetadata := (sequenceBuiltinMetadata? b).getD {}

def produced (b : Builtin) : Except Error BoundSequenceBuiltinArguments × EvalState :=
  (bindSequenceBuiltinArguments b (metadataOf b) args EvalCtx.empty []).runState runState

def planned (ι : Insertion) (b : Builtin) : Except Error BoundSequenceBuiltinArguments × EvalState :=
  (bindSequenceBuiltinArguments b (metadataOf b) (args.map (shiftArgument ι.site)) (shiftCtx ι.site EvalCtx.empty)
    (shiftValEnv ι.site [])).runState (embed ι runState)

/-- The per-body insertion equation of the binder's call on `runState` under `table`, and the relation at the final
    states. -/
def insertedRun (ι : Insertion) (b : Builtin)
    (table : Site → BoundSequenceBuiltinArguments → BoundSequenceBuiltinArguments) : Bool :=
  reprStr (planned ι b) == reprStr (shiftExcept (table ι.site) (produced b).1, embed ι (produced b).2) &&
    insertedB ι (planned ι b).2 (produced b).2

def lazyStages : List Builtin := [.mapBuiltin, .filterBuiltin, .takeBuiltin]

-- Production binds the pending alternative over the candidate `(1, 2)` for each lazy stage.
#guard lazyStages.all fun b =>
  match (produced b).1 with
  | .ok (.pendingCandidates [(1, 2)] _) => true
  | _ => false

-- The plan side binds the shifted candidates: `(2, 3)` at base 1, `(1, 3)` at base 2, `(1, 2)` at base 3.
#guard lazyStages.all fun b =>
  [(1, (2, 3)), (2, (1, 3)), (3, (1, 2))].all fun (base, shifted) =>
    match (planned (insertionAt base) b).1 with
    | .ok (.pendingCandidates [c] _) => c == shifted
    | _ => false

-- The current table satisfies the equation and the relation at every base.
#guard lazyStages.all fun b => [1, 2, 3].all fun base => insertedRun (insertionAt base) b shiftBound

-- The historical table refutes it where a candidate cell is at or above the base, and agrees below.
#guard lazyStages.all fun b => [1, 2].all fun base => !insertedRun (insertionAt base) b historicalShiftBound
#guard lazyStages.all fun b => insertedRun (insertionAt 3) b historicalShiftBound

end KatLang.HeapInsertionPendingCandidatesGuards
