import KatLangArityLaws.HeapInsertionConsumerExits
import KatLangArityLaws.HeapInsertionPendingStagesGuards

open KatLang KatLang.HeapInsertion
open KatLang.PlanAlgorithmBridge (Simulates)
open KatLang.PlanConservativity (Keeps)

/-!
# Guards: the consumer's exits under the heap insertion (ledger E-18.11, E-33)

`HeapInsertionConsumerExits.lean` proves that the consumer `applyBuiltinCountedSequence` simulates itself under the
insertion on every exit (`sim_consumer`, `consumer_bodyInsertedAt`). These guards run the compiled production
consumer, binder included, on a call from a production state and on the SHIFTED call from that state's embedding,
with one inserted cell at each base up to the entry heap's size (plan cell 0, `HeapInsertionPendingCandidates`'s
`insertionAt`). `insertedStep` decides the per-body insertion equation (the plan side's outcome is production's with
its value shifted, its final state production's embedded) and the relation `insertedB` at the final states.

* THE ORDINARY ALTERNATIVE. Lazy `map` and `filter` over a known list holding a position and a value: the position
  keeps its cell and the value gets a fresh Ready cell; a callback without a cell first gets its own cell; an empty
  collection allocates nothing. `contains` and `distinct` materialize a lazy item (three cells: source, empty path,
  application); `distinct` over call references keeps the shifted references apart. `first` and `last` demand one
  position, `take` returns a shifted position, and `skip` returns the suffix. `count` and the numeric builtins return
  numbers or lists of numbers.
* THE ARGUMENT VIEW: `count`, `first` and `last` over the view of a real call, whose supply is allocated on demand.
* THE RETAINED SLICE: `count`, `first`, `last` and `take` over a collector's shifted slice.
* THE BINDER'S FAILURE: the arity refusal, and a failing collection demand recorded in its cell.
* `reduce`: an empty collection, an initial control with a cell, and one without a cell (its Ready start).
* THE LIMIT OF THE PLAIN RELATION. When a position holds a lazy value, the MATERIALIZER's nested path names that
  position as data. At a base at or below it the plan side's path holds the shifted number while `embed` keeps
  production's, so the final states are not related although the outcomes agree. The consumer's own allocation (an
  empty path) is not the cause: the materializer is a recursive answer, which `BodyInserted` assumes, and whose
  relation is `HeapInsertionPrivatePaths.embedPaths`. `HeapInsertionPrivatePathsConsumerGuards` relates the same call's
  final states by `embedPaths` with the records born under the consumer.
* THE ADMISSIBILITY WITNESS (kernel). A domain of three-cell states meets every premise of
  `consumer_bodyInsertedAt` but `ConsumerAdmissible` (`w_frame`, `not_admissible`). Production's oracle answers every
  demand `1`; the plan side's answers `1` from the plan side of every state of the domain and `2` elsewhere, so both
  answer premises hold (`w_keeps`, `w_simulates`). `contains` then materializes its lazy item OUTSIDE the domain,
  where the answers differ: production finds the searched `1`, the plan side does not
  (`not_bodyInsertedAt_inadmissible`).

The states are compared by their printed form, as in `HeapInsertion.insertedB`.
-/

namespace KatLang.HeapInsertionConsumerExitsGuards

open KatLang.HeapInsertionConsumerExits
open KatLang.HeapInsertionPendingCandidates.Witness (planCell insertionAt)
open KatLang.HeapInsertionPendingStages (BodyInsertedAt embed_size)

open KatLang.HeapInsertionPendingCandidatesGuards (anyAlg metadataOf)
open KatLang.HeapInsertionPendingStagesGuards (producedStep plannedStep insertedStep)

/-- The binder's answer before insertion. -/
def producedBind (b : Builtin) (st : EvalState) (as : List ResolvedArgumentAlgorithm) :
    Except Error BoundSequenceBuiltinArguments :=
  ((bindSequenceBuiltinArguments b (metadataOf b) as EvalCtx.empty []).runState st).1

def plannedBind (ι : Insertion) (b : Builtin) (st : EvalState) (as : List ResolvedArgumentAlgorithm) :
    Except Error BoundSequenceBuiltinArguments :=
  ((bindSequenceBuiltinArguments b (metadataOf b) (as.map (shiftArgument ι.site)) (shiftCtx ι.site EvalCtx.empty)
    (shiftValEnv ι.site [])).runState (embed ι st)).1

def cellArgs (cells : List Nat) : List ResolvedArgumentAlgorithm :=
  cells.map fun c => { need? := some c, algorithm := anyAlg }

def ready (v : Result) : NeedCell := { suspension := .ready (v, Result.valueCount v) }

/-- A heap of the plan cell 0 and the given cells. -/
def heapOf (cells : List NeedCell) : EvalState := { needs := (planCell :: cells).toArray }

/-- With plan cell zero, every insertion base from one through the entry heap size satisfies the size bounds. -/
def insertionBases (st : EvalState) : List Nat := List.range' 1 st.needs.size

def okValue (v : Result) : String := reprStr (Except.ok (v, 1) : Except Error CountedResult)

/-! ## The ordinary alternative -/

/-- The position 1 (`7`), the collection 2 holding `[position 1, 5]`, a callback cell 3. -/
def itemsHeap : EvalState := heapOf [ready (.atom 7), ready (.listValue [.deferred 1, .atom 5]), ready (.atom 0)]

/-- The same collection with a callback WITHOUT a cell. -/
def handArgs : List ResolvedArgumentAlgorithm := [{ need? := some 2, algorithm := anyAlg }, { algorithm := anyAlg }]

-- `map`: the position's cell 1 is kept, the value 5 gets the Ready cell 5; the mapped cells are 4 and 6. On the plan
-- side every cell from 1 on moves up by one.
#guard reprStr (producedStep .mapBuiltin itemsHeap (cellArgs [2, 3])).1 ==
  okValue (.listValue [.deferred 4, .deferred 6])
#guard reprStr (plannedStep (insertionAt 1) .mapBuiltin itemsHeap (cellArgs [2, 3])).1 ==
  okValue (.listValue [.deferred 5, .deferred 7])
-- `filter`: the source 4, then per item its cell, marker and verdict: (1, 6) and (7, 9).
#guard reprStr (producedStep .filterBuiltin itemsHeap (cellArgs [2, 3])).1 == okValue (.pendingList [(1, 6), (7, 9)])
#guard (producedStep .filterBuiltin itemsHeap (cellArgs [2, 3])).2.needs.size == 10
-- A callback without a cell gets the cell 4 first.
#guard reprStr (producedStep .mapBuiltin itemsHeap handArgs).1 == okValue (.listValue [.deferred 5, .deferred 7])
#guard reprStr (producedStep .filterBuiltin itemsHeap handArgs).1 == okValue (.pendingList [(1, 7), (8, 10)])
#guard (insertionBases itemsHeap).all fun base => [Builtin.mapBuiltin, .filterBuiltin].all fun b =>
  insertedStep (insertionAt base) b itemsHeap (cellArgs [2, 3]) && insertedStep (insertionAt base) b itemsHeap handArgs

-- An empty collection is `[]` at once and allocates nothing.
def emptyHeap : EvalState := heapOf [ready (.listValue []), ready (.atom 0)]
#guard [Builtin.mapBuiltin, .filterBuiltin].all fun b =>
  reprStr (producedStep b emptyHeap (cellArgs [1, 2])).1 == okValue (.listValue []) &&
    (producedStep b emptyHeap (cellArgs [1, 2])).2.needs.size == 3 &&
    (insertionBases emptyHeap).all fun base => insertedStep (insertionAt base) b emptyHeap (cellArgs [1, 2])

/-- The position 1 (`7`), the collection 2 holding the lazy item `[position 1]` and `3`, the searched value 3. -/
def lazyHeap : EvalState :=
  heapOf [ready (.atom 7), ready (.listValue [.listValue [.deferred 1], .atom 3]), ready (.listValue [.atom 7])]

-- `contains` and `distinct` materialize the lazy item: source 4, empty path 5, application 6.
#guard reprStr (producedStep .containsBuiltin lazyHeap (cellArgs [2, 3])).1 == okValue (.bool true)
#guard (producedStep .containsBuiltin lazyHeap (cellArgs [2, 3])).2.needs.size == 7
#guard reprStr (producedStep .distinctBuiltin lazyHeap (cellArgs [2])).1 ==
  okValue (.listValue [.listValue [.atom 7], .atom 3])
#guard (insertionBases lazyHeap).all fun base =>
  insertedStep (insertionAt base) .containsBuiltin lazyHeap (cellArgs [2, 3]) &&
    insertedStep (insertionAt base) .distinctBuiltin lazyHeap (cellArgs [2])

-- `distinct` over call references: the shift keeps them apart (cell 2 becomes 3 at base 2).
def refHeap : EvalState := heapOf [ready (.listValue [.callRef 1, .callRef 2, .callRef 1]), ready (.atom 0)]
#guard reprStr (producedStep .distinctBuiltin refHeap (cellArgs [1])).1 == okValue (.listValue [.callRef 1, .callRef 2])
#guard reprStr (plannedStep (insertionAt 2) .distinctBuiltin refHeap (cellArgs [1])).1 ==
  okValue (.listValue [.callRef 1, .callRef 3])
#guard (insertionBases refHeap).all fun base => insertedStep (insertionAt base) .distinctBuiltin refHeap (cellArgs [1])

-- `first` and `last` demand one position.
def posHeap : EvalState := heapOf [ready (.atom 7), ready (.atom 8), ready (.listValue [.deferred 1, .deferred 2])]
#guard reprStr (producedStep .firstBuiltin posHeap (cellArgs [3])).1 == okValue (.atom 7)
#guard reprStr (producedStep .lastBuiltin posHeap (cellArgs [3])).1 == okValue (.atom 8)
#guard (insertionBases posHeap).all fun base => [Builtin.firstBuiltin, .lastBuiltin].all fun b =>
  insertedStep (insertionAt base) b posHeap (cellArgs [3])

-- `take` keeps the deferred position. Skipping two drops it and leaves the final item.
def takeHeap : EvalState := heapOf [ready (.atom 7), ready (.listValue [.deferred 1, .atom 5, .atom 9]), ready (.atom 2)]
#guard reprStr (producedStep .takeBuiltin takeHeap (cellArgs [2, 3])).1 == okValue (.listValue [.deferred 1, .atom 5])
#guard reprStr (plannedStep (insertionAt 1) .takeBuiltin takeHeap (cellArgs [2, 3])).1 ==
  okValue (.listValue [.deferred 2, .atom 5])
#guard reprStr (producedStep .skipBuiltin takeHeap (cellArgs [2, 3])).1 == okValue (.listValue [.atom 9])
#guard reprStr (producedStep .countBuiltin takeHeap (cellArgs [2])).1 == okValue (.atom 3)
#guard (insertionBases takeHeap).all fun base =>
  insertedStep (insertionAt base) .takeBuiltin takeHeap (cellArgs [2, 3]) &&
    insertedStep (insertionAt base) .skipBuiltin takeHeap (cellArgs [2, 3]) &&
    insertedStep (insertionAt base) .countBuiltin takeHeap (cellArgs [2])

def numHeap : EvalState := heapOf [ready (.listValue [.atom 4, .atom 3])]
def numeric : List Builtin := [.sumBuiltin, .minBuiltin, .maxBuiltin, .avgBuiltin, .orderBuiltin, .orderDescBuiltin]
#guard numeric.map (fun b => reprStr (producedStep b numHeap (cellArgs [1])).1) ==
  [okValue (.atom 7), okValue (.atom 3), okValue (.atom 4), okValue (.atom 3),
    okValue (.listValue [.atom 3, .atom 4]), okValue (.listValue [.atom 4, .atom 3])]
#guard (insertionBases numHeap).all fun base => numeric.all fun b => insertedStep (insertionAt base) b numHeap (cellArgs [1])

/-! ## The argument view -/

/-- `F(x, y)`, the call of cell 1, and the collection 2 holding its argument view. -/
def viewOwner : Algorithm := alg [] [] [publicProp "F" (alg ["x", "y"] [] [] [param "x"])] []
def viewHeap : EvalState :=
  heapOf [{ suspension := .expression (.call (resolve "F") [num 1, num 2]) { callStack := [viewOwner] } [] },
    ready (.argView 1)]

#guard reprStr (producedBind .countBuiltin viewHeap (cellArgs [2])) ==
  reprStr (Except.ok (.argumentView 1) : Except Error BoundSequenceBuiltinArguments)
#guard reprStr (plannedBind (insertionAt 1) .countBuiltin viewHeap (cellArgs [2])) ==
  reprStr (Except.ok (.argumentView 2) : Except Error BoundSequenceBuiltinArguments)
-- `count` prepares the supply (two cells) and demands no argument; `first` and `last` demand one.
#guard reprStr (producedStep .countBuiltin viewHeap (cellArgs [2])).1 == okValue (.atom 2)
#guard (producedStep .countBuiltin viewHeap (cellArgs [2])).2.needs.size == 5
#guard reprStr (producedStep .firstBuiltin viewHeap (cellArgs [2])).1 == okValue (.atom 1)
#guard reprStr (producedStep .lastBuiltin viewHeap (cellArgs [2])).1 == okValue (.atom 2)
#guard (insertionBases viewHeap).all fun base => [Builtin.countBuiltin, .firstBuiltin, .lastBuiltin].all fun b =>
  insertedStep (insertionAt base) b viewHeap (cellArgs [2])

/-! ## The retained slice -/

/-- Cells 1 and 2 (`10`, `20`), the collector 3 over them, the control 4 (`1`). -/
def sliceHeap : EvalState :=
  heapOf [ready (.atom 10), ready (.atom 20), { suspension := .collector [1, 2] }, ready (.atom 1)]

#guard reprStr (producedBind .takeBuiltin sliceHeap (cellArgs [3, 4])) ==
  reprStr (Except.ok (.retainedSlice [1, 2] [.wholeNumber 1]) : Except Error BoundSequenceBuiltinArguments)
#guard reprStr (plannedBind (insertionAt 2) .takeBuiltin sliceHeap (cellArgs [3, 4])) ==
  reprStr (Except.ok (.retainedSlice [1, 3] [.wholeNumber 1]) : Except Error BoundSequenceBuiltinArguments)
#guard reprStr (producedStep .countBuiltin sliceHeap (cellArgs [3])).1 == okValue (.atom 2)
#guard reprStr (producedStep .firstBuiltin sliceHeap (cellArgs [3])).1 == okValue (.atom 10)
#guard reprStr (producedStep .lastBuiltin sliceHeap (cellArgs [3])).1 == okValue (.atom 20)
#guard reprStr (producedStep .takeBuiltin sliceHeap (cellArgs [3, 4])).1 == okValue (.listValue [.atom 10])
#guard (insertionBases sliceHeap).all fun base =>
  [Builtin.countBuiltin, .firstBuiltin, .lastBuiltin].all (fun b => insertedStep (insertionAt base) b sliceHeap (cellArgs [3])) &&
    insertedStep (insertionAt base) .takeBuiltin sliceHeap (cellArgs [3, 4])

/-! ## The binder's failure -/

-- The arity refusal, nothing read; a failing collection demand, recorded in its cell on both sides.
def badHeap : EvalState := heapOf [{ suspension := .expression (resolve "nope") EvalCtx.empty [] }]
#guard reprStr (producedStep .countBuiltin takeHeap (cellArgs [2, 3])).1 ==
  reprStr (Except.error (Error.arityMismatch 1 2) : Except Error CountedResult)
#guard reprStr (producedStep .distinctBuiltin badHeap (cellArgs [1])).1 ==
  reprStr (Except.error (Error.unknownName "nope") : Except Error CountedResult)
#guard (insertionBases takeHeap).all fun base => insertedStep (insertionAt base) .countBuiltin takeHeap (cellArgs [2, 3])
#guard (insertionBases badHeap).all fun base => insertedStep (insertionAt base) .distinctBuiltin badHeap (cellArgs [1])
#guard match ((producedStep .distinctBuiltin badHeap (cellArgs [1])).2.needs[1]?).map NeedCell.state with
  | some (.completed (.error (.unknownName "nope"))) => true
  | _ => false

/-! ## `reduce` -/

/-- The collection 1 (`[1]`), the step 2 (`range`), the initial 3 (`3`), the empty collection 4. -/
def reduceHeap : EvalState :=
  heapOf [ready (.listValue [.atom 1]), { suspension := .expression (.algorithmExpr (.builtin .rangeBuiltin)) EvalCtx.empty [] },
    ready (.atom 3), ready (.listValue [])]

/-- The same with an initial control WITHOUT a cell. -/
def reduceHandArgs : List ResolvedArgumentAlgorithm :=
  [{ need? := some 1, algorithm := anyAlg }, { need? := some 2, algorithm := anyAlg }, { algorithm := alg [] [] [] [num 3] }]

-- `range(1, 3)` from the initial's cell; the empty collection's initial value; the Ready start of an initial without
-- a cell (one cell more).
#guard reprStr (producedStep .reduceBuiltin reduceHeap (cellArgs [1, 2, 3])).1 ==
  okValue (.listValue [.atom 1, .atom 2, .atom 3])
#guard (producedStep .reduceBuiltin reduceHeap (cellArgs [1, 2, 3])).2.needs.size == 9
#guard reprStr (producedStep .reduceBuiltin reduceHeap (cellArgs [4, 2, 3])).1 == okValue (.atom 3)
#guard reprStr (producedStep .reduceBuiltin reduceHeap reduceHandArgs).1 == okValue (.listValue [.atom 1, .atom 2, .atom 3])
#guard (producedStep .reduceBuiltin reduceHeap reduceHandArgs).2.needs.size == 10
#guard (insertionBases reduceHeap).all fun base =>
  insertedStep (insertionAt base) .reduceBuiltin reduceHeap (cellArgs [1, 2, 3]) &&
    insertedStep (insertionAt base) .reduceBuiltin reduceHeap (cellArgs [4, 2, 3]) &&
    insertedStep (insertionAt base) .reduceBuiltin reduceHeap reduceHandArgs

/-! ## The limit of the plain relation: a nested materialization path -/

/-- The position 1 holds the lazy `[position 2]`; the collection 3 holds `[[position 1]]`. -/
def nestedHeap : EvalState :=
  heapOf [ready (.listValue [.deferred 2]), ready (.atom 7), ready (.listValue [.listValue [.deferred 1]])]

-- The outcomes agree at every base; the final states are related only when the base lies above position 1, which
-- the materializer's nested path names as data.
#guard reprStr (producedStep .distinctBuiltin nestedHeap (cellArgs [3])).1 ==
  okValue (.listValue [.listValue [.listValue [.atom 7]]])
#guard (insertionBases nestedHeap).all fun base =>
  reprStr (plannedStep (insertionAt base) .distinctBuiltin nestedHeap (cellArgs [3])).1 ==
    reprStr (shiftExcept (shiftCounted (insertionAt base).site) (producedStep .distinctBuiltin nestedHeap (cellArgs [3])).1)
#guard !insertedStep (insertionAt 1) .distinctBuiltin nestedHeap (cellArgs [3])
#guard [2, 3, 4].all fun base => insertedStep (insertionAt base) .distinctBuiltin nestedHeap (cellArgs [3])

/-! ## The admissibility witness (kernel) -/

def wBound : BoundSequenceBuiltinArguments := .ordinary { items := [.listValue [.deferred 1]] } [.value (.atom 1)]

def wCall : EvalCall := .applyBuiltinCountedSequence .containsBuiltin (metadataOf .containsBuiltin) [] EvalCtx.empty []

def ι₁ : Insertion := insertionAt 1

/-- Production's oracle: the binder answers `wBound` (the lazy item `[position 1]`, the searched value `1`), every
    demand answers `1`, and every other request fails. -/
def recO : EvalRec := fun c =>
  match c with
  | .bindSequenceBuiltinArguments .. => (pure wBound : EvalM BoundSequenceBuiltinArguments)
  | .demandNeedRecursive _ => (pure (.atom 1, 1) : EvalM CountedResult)
  | _ => EvalM.error .badArity

/-- The plan side's oracle: the shifted binding; a demand answers `1` from a four-cell heap (the plan side of every
    state of the domain) and `2` from any other. -/
def recP : EvalRec := fun c =>
  match c with
  | .bindSequenceBuiltinArguments .. => (pure (shiftBound ι₁.site wBound) : EvalM BoundSequenceBuiltinArguments)
  | .demandNeedRecursive _ => (do
      let s ← get
      if s.needs.size = 4 then pure (.atom 1, 1) else pure (.atom 2, 1) : EvalM CountedResult)
  | _ => EvalM.error .badArity

/-- The domain: three cells, no callee record for the plan cell. -/
def W (s : EvalState) : Prop := s.needs.size = 3 ∧ (s.needs[0]?).bind NeedCell.callee = none

def w0 : EvalState := heapOf [ready (.atom 7), ready (.atom 0)]

/-- The domain implies the insertion frame. -/
theorem w_frame (s : EvalState) (h : W s) : Frame 1 0 s := ⟨by decide, by rw [h.1]; decide, h.2⟩

/-- The materialization leaves the domain: `ConsumerAdmissible` is the one premise that fails. -/
theorem not_admissible : ¬ ConsumerAdmissible W := fun h =>
  absurd (h.materialize w0 (.listValue [.deferred 1]) ⟨rfl, rfl⟩ rfl).1 (by decide)

/-- Production's oracle writes nothing. -/
theorem w_keeps (c : EvalCall) : Keeps W (recO c) := by
  intro s hs _
  cases c
  all_goals exact hs

/-- The two oracles meet `BodyInserted`'s premise from every state of the domain. -/
theorem w_simulates (c : EvalCall) :
    Simulates W (embed ι₁) (fun o₁ o₂ => o₂ = Except.map (shiftRet ι₁.site c) o₁) (recP (shiftCall ι₁.site c))
      (recO c) := by
  cases c
  case bindSequenceBuiltinArguments b md args ctx env =>
    intro s _
    exact ⟨⟨fun h => (nomatch h), fun h => (nomatch h)⟩, fun _ => ⟨rfl, rfl⟩⟩
  case demandNeedRecursive a =>
    intro s hs
    have hsize : (embed ι₁ s).needs.size = 4 := by
      rw [embed_size ι₁ s (by rw [hs.1]; decide), hs.1]; rfl
    have hrun : (recP (shiftCall ι₁.site (.demandNeedRecursive a))).runState (embed ι₁ s) =
        (.ok (.atom 1, 1), embed ι₁ s) := by
      show (get >>= fun st => if st.needs.size = 4 then pure (Result.atom 1, 1) else pure (Result.atom 2, 1) :
        EvalM CountedResult).runState (embed ι₁ s) = _
      rw [EvalM.bind_runState]
      show (if (embed ι₁ s).needs.size = 4 then pure (Result.atom 1, 1) else pure (Result.atom 2, 1) :
        EvalM CountedResult).runState (embed ι₁ s) = _
      rw [hsize]
      rfl
    rw [hrun]
    exact ⟨⟨fun h => (nomatch h), fun h => (nomatch h)⟩, fun _ => ⟨rfl, rfl⟩⟩
  all_goals exact (KatLang.HeapInsertionBinderExits.sim_error ι₁ _ .badArity).1

theorem prod_outcome : ((evalStep recO wCall).runState w0).1 = .ok (.bool true, 1) := by rfl

theorem plan_outcome : ((evalStep recP (shiftCall ι₁.site wCall)).runState (embed ι₁ w0)).1 = .ok (.bool false, 1) := by
  rfl

/-- **THE ADMISSIBILITY PREMISE CANNOT BE DROPPED.** Over this domain the consumer's fragment of `BodyInserted` fails
    at `contains`'s call, although every other premise of `consumer_bodyInsertedAt` holds. -/
theorem not_bodyInsertedAt_inadmissible : ¬ BodyInsertedAt (fun _ => True) W 1 1 0 wCall (fun _ _ => True) := by
  intro h
  have hrun := (h ι₁ rfl rfl rfl recP recO (fun c _ => w_keeps c) (fun c _ => w_simulates c) w0
    ⟨⟨rfl, rfl⟩, trivial⟩).2 (by rw [prod_outcome]; nofun)
  have e := hrun.1
  rw [prod_outcome, plan_outcome] at e
  nomatch e

/-! ## Axiom footprints -/

/-- info: 'KatLang.HeapInsertionConsumerExits.sim_consumer' depends on axioms: [propext, Classical.choice, Quot.sound] -/
#guard_msgs (whitespace := lax) in #print axioms KatLang.HeapInsertionConsumerExits.sim_consumer

/-- info: 'KatLang.HeapInsertionConsumerExits.consumer_bodyInsertedAt' depends on axioms: [propext, Classical.choice, Quot.sound] -/
#guard_msgs (whitespace := lax) in #print axioms KatLang.HeapInsertionConsumerExits.consumer_bodyInsertedAt

/-- info: 'KatLang.HeapInsertionConsumerExits.consumer_after_bind' depends on axioms: [propext, Classical.choice, Quot.sound] -/
#guard_msgs (whitespace := lax) in #print axioms KatLang.HeapInsertionConsumerExits.consumer_after_bind

/-- info: 'KatLang.HeapInsertionConsumerExits.shiftResult_injective' depends on axioms: [propext, Quot.sound] -/
#guard_msgs (whitespace := lax) in #print axioms KatLang.HeapInsertionConsumerExits.shiftResult_injective

/-- info: 'KatLang.HeapInsertionConsumerExitsGuards.not_bodyInsertedAt_inadmissible' depends on axioms: [propext, Classical.choice, Quot.sound] -/
#guard_msgs (whitespace := lax) in #print axioms KatLang.HeapInsertionConsumerExitsGuards.not_bodyInsertedAt_inadmissible

end KatLang.HeapInsertionConsumerExitsGuards
