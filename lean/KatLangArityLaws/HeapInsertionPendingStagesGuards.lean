import KatLangArityLaws.HeapInsertionPendingStages
import KatLangArityLaws.HeapInsertionPendingCandidatesGuards

open KatLang KatLang.HeapInsertion

/-!
# Guards: the consumer's pending exits under the heap insertion (ledger E-18.11, E-33)

`HeapInsertionPendingStages.lean` proves that the consumer `applyBuiltinCountedSequence`, after a pending binding, is
production's step with its value shifted and its final state embedded on the proved exits (`pendingStep_inserted`,
`consumer_pending_bodyInsertedAt`). These guards run the compiled evaluator on the witness of
`HeapInsertionPendingCandidatesGuards`: production cells 0–4 (the plan cell, the candidate's position cell 1 and
verdict cell 2, the collection argument 3 holding the pending list over `(1, 2)`, the control argument 4 holding `1`),
one inserted cell at bases 1, 2 and 3, plan cell 0.

* THE PRODUCTION CONSUMER (`applyBuiltinCountedSequence`, the binder included) on the call from the production state
  and on the shifted call from its embedding. `take` with count 1 allocates its limit 5, source 6, offset 7 and
  verdict 8 and returns the candidate `(1, 8)`; `map` allocates the position 5 and returns `(5, 2)`; `filter`
  allocates its source 5, offset 6 and verdict 7 and returns `(1, 7)`. The plan side returns each candidate shifted
  and ends in the embedding of production's state (`insertedStep`), at every base.
* `take`'s CONTROL OUTCOMES. A count 0 allocates nothing. With its declared metadata the binder validates the count
  before returning a pending binding. A direct call using `count`'s metadata binds no control, so the consumer's
  count read fails. With declared metadata, a synthetic binder answer (`answering`) exercises a refused count,
  another builtin's arity refusal, and a count of 2 over two candidates.
* THE HISTORICAL TABLE. When the plan side's binder request answers `historicalShiftBound`'s binding, the consumer's
  step equation fails for all three stages at bases 1 and 2, where a candidate cell is at or above the base, and holds
  at base 3.
* A CALLBACK WITHOUT A CELL (`handBuiltArgs`): `map` and `filter` give it ONE fresh cell and build the same stage over
  it, reading neither the pending list nor the callback. The equation and the relation hold at every base, as
  `pendingStep_inserted` proves for every control list. Until 2026-12-05 this call took an eager fallback that no
  theorem covered.

The states are compared by their printed form, as in `HeapInsertion.insertedB`.
-/

namespace KatLang.HeapInsertionPendingStagesGuards

open KatLang.HeapInsertionPendingStages
open KatLang.HeapInsertionPendingCandidates.Witness
open KatLang.HeapInsertionPendingCandidatesGuards (runState args metadataOf anyAlg lazyStages)

def producedStep (b : Builtin) (st : EvalState) (as : List ResolvedArgumentAlgorithm) :
    Except Error CountedResult × EvalState :=
  (applyBuiltinCountedSequence b (metadataOf b) as EvalCtx.empty []).runState st

def plannedStep (ι : Insertion) (b : Builtin) (st : EvalState) (as : List ResolvedArgumentAlgorithm) :
    Except Error CountedResult × EvalState :=
  (applyBuiltinCountedSequence b (metadataOf b) (as.map (shiftArgument ι.site)) (shiftCtx ι.site EvalCtx.empty)
    (shiftValEnv ι.site [])).runState (embed ι st)

/-- The per-body insertion equation of the consumer's call on `st`, and the relation at the final states. -/
def insertedStep (ι : Insertion) (b : Builtin) (st : EvalState) (as : List ResolvedArgumentAlgorithm) : Bool :=
  reprStr (plannedStep ι b st as) ==
      reprStr (shiftExcept (shiftCounted ι.site) (producedStep b st as).1, embed ι (producedStep b st as).2) &&
    insertedB ι (plannedStep ι b st as).2 (producedStep b st as).2

def bases : List Nat := [1, 2, 3]

/-! ## The production consumer on the witness -/

-- Production's values and heap sizes: `take` appends 2 + 2·1, `map` 1, `filter` 1 + 2·1 cells to the 5 cells.
#guard reprStr (producedStep .takeBuiltin runState args).1 == reprStr (Except.ok (Result.pendingList [(1, 8)], 1) : Except Error CountedResult)
#guard reprStr (producedStep .mapBuiltin runState args).1 == reprStr (Except.ok (Result.pendingList [(5, 2)], 1) : Except Error CountedResult)
#guard reprStr (producedStep .filterBuiltin runState args).1 == reprStr (Except.ok (Result.pendingList [(1, 7)], 1) : Except Error CountedResult)
#guard lazyStages.map (fun b => (producedStep b runState args).2.needs.size) == [6, 8, 9]

-- The plan side's candidate: every allocated cell moves past the inserted link (`take`'s verdict 8 ↦ 9, `map`'s
-- position 5 ↦ 6, `filter`'s verdict 7 ↦ 8); the source cells move only at or above the base.
#guard bases.all fun base =>
  let ι := insertionAt base
  let pos : Nat := if 1 < base then 1 else 2
  let ver : Nat := if 2 < base then 2 else 3
  reprStr (plannedStep ι .takeBuiltin runState args).1 == reprStr (Except.ok (Result.pendingList [(pos, 9)], 1) : Except Error CountedResult) &&
  reprStr (plannedStep ι .mapBuiltin runState args).1 == reprStr (Except.ok (Result.pendingList [(6, ver)], 1) : Except Error CountedResult) &&
  reprStr (plannedStep ι .filterBuiltin runState args).1 == reprStr (Except.ok (Result.pendingList [(pos, 8)], 1) : Except Error CountedResult)

-- The equation and the relation hold for `map`, `filter` and `take` at every base.
#guard lazyStages.all fun b => bases.all fun base => insertedStep (insertionAt base) b runState args

-- Insert at the end of the entry heap. The first allocation then lands exactly at the base on the production side.
#guard lazyStages.all fun b => insertedStep (insertionAt runState.needs.size) b runState args

/-! ## `take`'s control outcomes -/

/-- The witness with the control argument 4 holding `0`. -/
def zeroState : EvalState :=
  { needs := (heap.push { suspension := .ready (.pendingList [candidate], 1) }).push { suspension := .ready (.atom 0, 1) } }

-- A count 0 is the empty list at count one and allocates nothing, on both sides.
#guard reprStr (producedStep .takeBuiltin zeroState args).1 == reprStr (Except.ok (Result.listValue [], 1) : Except Error CountedResult)
#guard (producedStep .takeBuiltin zeroState args).2.needs.size == 5
#guard bases.all fun base => insertedStep (insertionAt base) .takeBuiltin zeroState args

-- The low-level call takes explicit metadata. The real binder can succeed and the subsequent count read fail.
#guard
  let md := metadataOf .countBuiltin
  let as := args.take 1
  match (bindSequenceBuiltinArguments .takeBuiltin md as EvalCtx.empty []).runState runState with
  | (.ok (.pendingCandidates [(1, 2)] []), s) =>
    match (expectPreparedSequenceBuiltinWholeNumberSuffixArg .takeBuiltin md.suffixArgs [] 0).runState s with
    | (.error e, _) =>
      reprStr ((applyBuiltinCountedSequence .takeBuiltin md as EvalCtx.empty []).runState runState) ==
        reprStr ((Except.error e : Except Error CountedResult), s)
    | _ => false
  | _ => false

/-- A recursive answer that binds `bound` for every binder request and is production elsewhere. -/
def answering (bound : BoundSequenceBuiltinArguments) : EvalRec := fun c =>
  match c with
  | .bindSequenceBuiltinArguments .. => (pure bound : EvalM BoundSequenceBuiltinArguments)
  | c => evalUnbounded c

def producedWith (b : Builtin) (bound : BoundSequenceBuiltinArguments) : Except Error CountedResult × EvalState :=
  (evalStep (answering bound) (.applyBuiltinCountedSequence b (metadataOf b) args EvalCtx.empty [])).runState runState

def plannedWith (ι : Insertion) (b : Builtin) (bound : BoundSequenceBuiltinArguments) :
    Except Error CountedResult × EvalState :=
  (evalStep (answering (shiftBound ι.site bound))
    (shiftCall ι.site (.applyBuiltinCountedSequence b (metadataOf b) args EvalCtx.empty []))).runState (embed ι runState)

def insertedWith (ι : Insertion) (b : Builtin) (bound : BoundSequenceBuiltinArguments) : Bool :=
  reprStr (plannedWith ι b bound) ==
    reprStr (shiftExcept (shiftCounted ι.site) (producedWith b bound).1, embed ι (producedWith b bound).2)

def isError (o : Except Error CountedResult) : Bool :=
  match o with
  | .error _ => true
  | .ok _ => false

/-- The pending bindings of the synthetic answers: no control (a refused count), count 2 over two candidates, and a
    pending binding for `count`. -/
def noControl : BoundSequenceBuiltinArguments := .pendingCandidates [candidate] []
def twoCandidates : BoundSequenceBuiltinArguments := .pendingCandidates [candidate, (3, 2)] [.wholeNumber 2]

-- A refused count read fails both sides alike and allocates nothing.
#guard isError (producedWith .takeBuiltin noControl).1 && (producedWith .takeBuiltin noControl).2.needs.size == 5
#guard bases.all fun base => insertedWith (insertionAt base) .takeBuiltin noControl

-- A positive count appends 2 + 2·2 cells and returns both candidates with fresh verdict cells.
#guard reprStr (producedWith .takeBuiltin twoCandidates).1 ==
  reprStr (Except.ok (Result.pendingList [(1, 8), (3, 10)], 1) : Except Error CountedResult)
#guard (producedWith .takeBuiltin twoCandidates).2.needs.size == 11
#guard bases.all fun base => insertedWith (insertionAt base) .takeBuiltin twoCandidates

-- Another builtin refuses a pending binding with the arity error, allocating nothing, on both sides.
#guard isError (producedWith .countBuiltin noControl).1 && (producedWith .countBuiltin noControl).2.needs.size == 5
#guard bases.all fun base => insertedWith (insertionAt base) .countBuiltin noControl

/-! ## The historical table refutes the step equation -/

/-- The plan side's consumer when its binder request answers the HISTORICAL table's binding. -/
def plannedHistorical (ι : Insertion) (b : Builtin) (bound : BoundSequenceBuiltinArguments) :
    Except Error CountedResult × EvalState :=
  (evalStep (answering (historicalShiftBound ι.site bound))
    (shiftCall ι.site (.applyBuiltinCountedSequence b (metadataOf b) args EvalCtx.empty []))).runState (embed ι runState)

def historicalAgrees (ι : Insertion) (b : Builtin) (bound : BoundSequenceBuiltinArguments) : Bool :=
  reprStr (plannedHistorical ι b bound) ==
    reprStr (shiftExcept (shiftCounted ι.site) (producedWith b bound).1, embed ι (producedWith b bound).2)

/-- One pending binding per lazy stage over the candidate `(1, 2)`: count 1 for `take`, the callback cell 4 for `map`
    and `filter`. -/
def stageBinding : Builtin → BoundSequenceBuiltinArguments
  | .takeBuiltin => .pendingCandidates [candidate] [.wholeNumber 1]
  | _ => .pendingCandidates [candidate] [.needAlgorithm 4]

-- The current table satisfies the equation at every base; the historical one fails where a candidate cell is at or
-- above the base (1 and 2) and agrees below it (3).
#guard lazyStages.all fun b => bases.all fun base => insertedWith (insertionAt base) b (stageBinding b)
#guard lazyStages.all fun b => [1, 2].all fun base => !historicalAgrees (insertionAt base) b (stageBinding b)
#guard lazyStages.all fun b => historicalAgrees (insertionAt 3) b (stageBinding b)

/-! ## A callback without a cell: the same stage over its own cell -/

/-- A Boolean predicate for `filter`. -/
def keepAll : Algorithm := alg ["x"] [] [] [.boolLiteral true]

/-- The control without a cell: the binder binds its algorithm, and the consumer gives it one fresh cell. -/
def handBuiltArgs (callback : Algorithm) : List ResolvedArgumentAlgorithm :=
  [{ need? := some 3, algorithm := anyAlg }, { need? := none, algorithm := callback }]

-- The binder binds the algorithm control.
#guard match (bindSequenceBuiltinArguments .mapBuiltin (metadataOf .mapBuiltin) (handBuiltArgs anyAlg) EvalCtx.empty []).runState runState |>.1 with
  | .ok (.pendingCandidates [(1, 2)] [.algorithm _]) => true
  | _ => false

-- `map` allocates the callback's cell 5 and the position 6 and returns `(6, 2)`; `filter` allocates the callback's cell
-- 5, its source 6, offset 7 and verdict 8 and returns `(1, 8)`. Neither reads a candidate or the callback.
#guard reprStr (producedStep .mapBuiltin runState (handBuiltArgs anyAlg)).1 ==
  reprStr (Except.ok (Result.pendingList [(6, 2)], 1) : Except Error CountedResult)
#guard (producedStep .mapBuiltin runState (handBuiltArgs anyAlg)).2.needs.size == 7
#guard reprStr (producedStep .filterBuiltin runState (handBuiltArgs keepAll)).1 ==
  reprStr (Except.ok (Result.pendingList [(1, 8)], 1) : Except Error CountedResult)
#guard (producedStep .filterBuiltin runState (handBuiltArgs keepAll)).2.needs.size == 9

-- The callback's cell holds the callback as a written block in the empty context, unprojected.
#guard reprStr (producedStep .mapBuiltin runState (handBuiltArgs anyAlg)).2.needs[5]? ==
  reprStr (some ({ suspension := .expression (.algorithmExpr anyAlg) EvalCtx.empty [], invocation := .stageCallback } : NeedCell))

-- The equation and the relation hold at every base.
#guard bases.all fun base =>
  insertedStep (insertionAt base) .mapBuiltin runState (handBuiltArgs anyAlg) &&
    insertedStep (insertionAt base) .filterBuiltin runState (handBuiltArgs keepAll)

example : PendingExit .takeBuiltin [] := .take _
example : PendingExit .mapBuiltin [.needAlgorithm 4] := .map _
example : PendingExit .mapBuiltin [.algorithm anyAlg] := .map _
example : PendingExit .filterBuiltin [] := pendingExit_total _ _

/-! ## Axiom footprints -/

/-- info: 'KatLang.HeapInsertionPendingStages.allocateNeedAs_inserted' depends on axioms: [propext, Classical.choice, Quot.sound] -/
#guard_msgs (whitespace := lax) in #print axioms KatLang.HeapInsertionPendingStages.allocateNeedAs_inserted

/-- info: 'KatLang.HeapInsertionPendingStages.pendingStep_inserted' depends on axioms: [propext, Classical.choice, Quot.sound] -/
#guard_msgs (whitespace := lax) in #print axioms KatLang.HeapInsertionPendingStages.pendingStep_inserted

/-- info: 'KatLang.HeapInsertionPendingStages.pendingStep_after_bind_inserted' depends on axioms: [propext, Classical.choice, Quot.sound] -/
#guard_msgs (whitespace := lax) in #print axioms KatLang.HeapInsertionPendingStages.pendingStep_after_bind_inserted

/-- info: 'KatLang.HeapInsertionPendingStages.consumer_pending_bodyInsertedAt' depends on axioms: [propext, Classical.choice, Quot.sound] -/
#guard_msgs (whitespace := lax) in #print axioms KatLang.HeapInsertionPendingStages.consumer_pending_bodyInsertedAt

/-- info: 'KatLang.HeapInsertionPendingStages.pendingExit_total' does not depend on any axioms -/
#guard_msgs (whitespace := lax) in #print axioms KatLang.HeapInsertionPendingStages.pendingExit_total

/-- info: 'KatLang.HeapInsertionPendingStages.stageCallback_inserted' depends on axioms: [propext, Classical.choice, Quot.sound] -/
#guard_msgs (whitespace := lax) in #print axioms KatLang.HeapInsertionPendingStages.stageCallback_inserted

/-- info: 'KatLang.HeapInsertionPendingStages.takeCandidates_appends' depends on axioms: [propext, Quot.sound] -/
#guard_msgs (whitespace := lax) in #print axioms KatLang.HeapInsertionPendingStages.takeCandidates_appends

end KatLang.HeapInsertionPendingStagesGuards
