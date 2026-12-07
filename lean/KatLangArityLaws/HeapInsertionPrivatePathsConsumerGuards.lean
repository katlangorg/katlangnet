import KatLangArityLaws.HeapInsertionPrivatePathsConsumer
import KatLangArityLaws.HeapInsertionConsumerExitsGuards

open KatLang KatLang.HeapInsertion KatLang.HeapInsertionPrivatePaths
open KatLang.HeapInsertionPrivatePathsBody (Stable Grows PathsFrame)

/-!
# Guards: a collection builtin's binder and consumer over private paths (ledger E-18.11, E-33)

`HeapInsertionPrivatePathsConsumer.consumer_after_bind_paths` composes the binder's body and the consumer of `contains`
and `distinct` over `embedPaths`, with the records the materializer allocates under the consumer. These guards run
the compiled production binder and consumer (`HeapInsertionPendingStagesGuards.producedStep`) on a call from a
production state, and on the SHIFTED call from that state's embedding (`plannedStep`), with one inserted cell at each
base up to the entry heap's size (plan cell 0, `HeapInsertionPendingCandidates.Witness.insertionAt`).

* THE BINDER (`binderInserted`). It binds the lazy item `[position 1]` as the ordinary alternative and allocates
  nothing. At every base the plan side's binding is production's shifted and its exit is `embed` of production's:
  the binder births no record. Its entry has no record, so `FixedRecords` holds there.
* THE NEGATIVE CONTROL. Over the record-free relation the consumer's exit is related only at bases above position 1
  (`HeapInsertionConsumerExitsGuards`, "the limit of the plain relation"; that guard stays there unchanged and is
  repeated here).
* THE NONEMPTY PRIVATE PATH. Production's `distinct` over `HeapInsertionConsumerExitsGuards.nestedHeap` allocates the
  top-level materialization's source 4, EMPTY path 5 and application 6. The application reads position 1, whose value
  `[position 2]` is lazy, and allocates the nested source 7, the path `[1]` at 8 and the application 9
  (`nestedRecords`). Both records hold their paths in production's final state and are born at or above the entry
  heap size. At base 1 the site moves position 1, so the nested path is not fixed, and the plan side's path cell 9
  holds `[2]`.
* THE COMPOSITION (`consumerInsertedPaths`). At every base the plan side's consumer answers production's value
  shifted, and its final state is `embedPaths` of production's with `nestedRecords`. At base 1 the nested record is
  the one that matters: with no record, or with the empty path alone, the states are not related; with the nested
  record alone they are.
* `contains` over the same nested item and a concrete searched value `[[7]]`: the records `[]` at 6 and `[1]` at 9, the
  same picture.
* THE ADMISSIBILITY PREMISE (kernel). The domain of `HeapInsertionConsumerExitsGuards.not_bodyInsertedAt_inadmissible`
  (three-cell states), with no record, is not `Stable` (`not_stable_inadmissible`). The composed theorem's
  admissibility premise excludes it.

The states are compared by their printed form, as in `HeapInsertion.insertedB` and
`HeapInsertionPrivatePaths.insertedPathsB`.
-/

namespace KatLang.HeapInsertionPrivatePathsConsumerGuards

open KatLang.HeapInsertionPrivatePathsConsumer
open KatLang.HeapInsertionConsumerExitsGuards (heapOf ready cellArgs nestedHeap insertionBases okValue W w0 ι₁)
open KatLang.HeapInsertionPendingCandidates.Witness (insertionAt)
open KatLang.HeapInsertionPendingCandidatesGuards (metadataOf)
open KatLang.HeapInsertionPendingStagesGuards (producedStep plannedStep insertedStep)
open KatLang.RecursiveMapWholeRead (pathValue)

/-- The binder's run before insertion. -/
def bindRun (b : Builtin) (st : EvalState) (as : List ResolvedArgumentAlgorithm) :
    Except Error BoundSequenceBuiltinArguments × EvalState :=
  (bindSequenceBuiltinArguments b (metadataOf b) as EvalCtx.empty []).runState st

/-- The binder's run on the shifted call from the embedding. -/
def plannedBindRun (ι : Insertion) (b : Builtin) (st : EvalState) (as : List ResolvedArgumentAlgorithm) :
    Except Error BoundSequenceBuiltinArguments × EvalState :=
  (bindSequenceBuiltinArguments b (metadataOf b) (as.map (shiftArgument ι.site)) (shiftCtx ι.site EvalCtx.empty)
    (shiftValEnv ι.site [])).runState (embed ι st)

/-- The binder at one base: its binding shifted, its exit related by `embed` (no record). -/
def binderInserted (ι : Insertion) (b : Builtin) (st : EvalState) (as : List ResolvedArgumentAlgorithm) : Bool :=
  reprStr (plannedBindRun ι b st as).1 == reprStr (Except.map (shiftBound ι.site) (bindRun b st as).1) &&
    insertedB ι (plannedBindRun ι b st as).2 (bindRun b st as).2

/-- The binder and the consumer at one base with the records `S`: the value shifted, the exit related by
    `embedPaths`. -/
def consumerInsertedPaths (ι : Insertion) (S : List PathCell) (b : Builtin) (st : EvalState)
    (as : List ResolvedArgumentAlgorithm) : Bool :=
  reprStr (plannedStep ι b st as).1 == reprStr (shiftExcept (shiftCounted ι.site) (producedStep b st as).1) &&
    insertedPathsB ι S (plannedStep ι b st as).2 (producedStep b st as).2

/-- The suspension of cell `a` of a state, printed. -/
def suspensionAt (st : EvalState) (a : Nat) : String := reprStr ((st.needs[a]?).map NeedCell.suspension)

/-! ## `distinct` over a nested lazy item -/

/-- The records production's `distinct` over `nestedHeap` allocates: the top-level EMPTY path at 5 and the nested path
    `[1]` at 8, which names position 1. -/
def nestedRecords : List PathCell := [⟨5, []⟩, ⟨8, [1]⟩]

def nestedProduced : Except Error CountedResult × EvalState := producedStep .distinctBuiltin nestedHeap (cellArgs [3])

-- The binder binds the lazy item `[position 1]` as the ordinary alternative and allocates nothing; at every base its
-- binding is shifted and its exit is related by `embed`.
#guard reprStr (bindRun .distinctBuiltin nestedHeap (cellArgs [3])).1 ==
  reprStr (Except.ok (.ordinary { items := [.listValue [.deferred 1]] } []) : Except Error BoundSequenceBuiltinArguments)
#guard (bindRun .distinctBuiltin nestedHeap (cellArgs [3])).2.needs.size == nestedHeap.needs.size
#guard (insertionBases nestedHeap).all fun base =>
  binderInserted (insertionAt base) .distinctBuiltin nestedHeap (cellArgs [3])
#guard (insertionBases nestedHeap).all fun base => decide (FixedRecords (insertionAt base) [])

-- THE NEGATIVE CONTROL: over `embed` the consumer's exit is related at bases 2–4 only.
#guard !insertedStep (insertionAt 1) .distinctBuiltin nestedHeap (cellArgs [3])
#guard [2, 3, 4].all fun base => insertedStep (insertionAt base) .distinctBuiltin nestedHeap (cellArgs [3])

-- The materializations' cells: source 4, empty path 5, application 6 over (4, 5); nested source 7, path `[1]` 8,
-- application 9 over (7, 8). The value is `[[[7]]]`.
#guard reprStr nestedProduced.1 == okValue (.listValue [.listValue [.listValue [.atom 7]]])
#guard nestedProduced.2.needs.size == 10
#guard suspensionAt nestedProduced.2 4 == reprStr (some (NeedSuspension.ready (.listValue [.deferred 1], 1)))
#guard suspensionAt nestedProduced.2 7 == reprStr (some (NeedSuspension.ready (.listValue [.deferred 2], 1)))
#guard match (nestedProduced.2.needs[6]?).map NeedCell.suspension, (nestedProduced.2.needs[9]?).map NeedCell.suspension with
  | some (.applied (.builtin .materializedBuiltin) [(4, none), (5, none)] _ _ _),
    some (.applied (.builtin .materializedBuiltin) [(7, none), (8, none)] _ _ _) => true
  | _, _ => false

-- THE NONEMPTY PRIVATE PATH: both records hold their paths in production's final state, both are born at or above
-- the entry heap size, the nested one is nonempty, and the site moves it at base 1 only.
#guard nestedRecords.all (pathCellB nestedProduced.2)
#guard nestedRecords.all fun r => nestedHeap.needs.size ≤ r.cell
#guard nestedRecords.any fun r => !r.visiting.isEmpty
#guard !decide (FixedRecords (insertionAt 1) nestedRecords)
#guard [2, 3, 4].all fun base => decide (FixedRecords (insertionAt base) nestedRecords)
-- At base 1 the plan side's nested path cell 9 holds `[2]`, production's cell 8 holds `[1]`.
#guard suspensionAt (plannedStep (insertionAt 1) .distinctBuiltin nestedHeap (cellArgs [3])).2 9 ==
  reprStr (some (NeedSuspension.ready (pathValue [2], 1)))
#guard suspensionAt nestedProduced.2 8 == reprStr (some (NeedSuspension.ready (pathValue [1], 1)))

-- THE COMPOSITION: at every base the value is shifted and the exit is `embedPaths` of production's with the records.
#guard (insertionBases nestedHeap).all fun base =>
  consumerInsertedPaths (insertionAt base) nestedRecords .distinctBuiltin nestedHeap (cellArgs [3])
-- At base 1 the nested record relates the states: no record or the empty path alone does not, the nested one alone does.
#guard !consumerInsertedPaths (insertionAt 1) [] .distinctBuiltin nestedHeap (cellArgs [3])
#guard !consumerInsertedPaths (insertionAt 1) [⟨5, []⟩] .distinctBuiltin nestedHeap (cellArgs [3])
#guard consumerInsertedPaths (insertionAt 1) [⟨8, [1]⟩] .distinctBuiltin nestedHeap (cellArgs [3])

/-! ## `contains` over the same nested item -/

/-- Position 1 holds the lazy `[position 2]`, position 2 holds `7`, the collection 3 holds `[[position 1]]` and the
    searched value 4 is the concrete `[[7]]`. -/
def containsHeap : EvalState :=
  heapOf [ready (.listValue [.deferred 2]), ready (.atom 7), ready (.listValue [.listValue [.deferred 1]]),
    ready (.listValue [.listValue [.atom 7]])]

/-- The top-level EMPTY path at 6 (source 5, application 7) and the nested path `[1]` at 9 (source 8, application 10).
    The searched value is concrete and allocates nothing. -/
def containsRecords : List PathCell := [⟨6, []⟩, ⟨9, [1]⟩]

def containsProduced : Except Error CountedResult × EvalState :=
  producedStep .containsBuiltin containsHeap (cellArgs [3, 4])

#guard reprStr containsProduced.1 == okValue (.bool true)
#guard containsProduced.2.needs.size == 11
#guard (insertionBases containsHeap).all fun base =>
  binderInserted (insertionAt base) .containsBuiltin containsHeap (cellArgs [3, 4])
#guard !insertedStep (insertionAt 1) .containsBuiltin containsHeap (cellArgs [3, 4])
#guard containsRecords.all (pathCellB containsProduced.2)
#guard containsRecords.all fun r => containsHeap.needs.size ≤ r.cell
#guard !decide (FixedRecords (insertionAt 1) containsRecords)
#guard (insertionBases containsHeap).all fun base =>
  consumerInsertedPaths (insertionAt base) containsRecords .containsBuiltin containsHeap (cellArgs [3, 4])
#guard !consumerInsertedPaths (insertionAt 1) [⟨6, []⟩] .containsBuiltin containsHeap (cellArgs [3, 4])

/-! ## The admissibility premise (kernel) -/

/-- A four-cell state above `w0`, framed at base 1. -/
def wider : EvalState := heapOf [ready (.atom 7), ready (.atom 0), ready (.atom 0)]

/-- **THE ADMISSIBILITY WITNESS'S DOMAIN IS NOT STABLE.** The three-cell domain `W` of
    `HeapInsertionConsumerExitsGuards.not_bodyInsertedAt_inadmissible`, with no record, does not survive a frame-keeping
    growth of the heap. The admissibility premise of `consumer_after_bind_paths`, `Stable`, therefore excludes it. -/
theorem not_stable_inadmissible : ¬ Stable ι₁ (fun S s => S = [] ∧ W s) := fun h => by
  have hstep := h.step [] w0 [] wider ⟨rfl, rfl, rfl⟩ ⟨by decide, fun _ h => nomatch h⟩ (Grows.refl _ _) (by decide)
  exact absurd hstep.2.1 (by decide)

/-! ## Axiom footprints -/

/-- info: 'KatLang.HeapInsertionPrivatePathsConsumer.pathSim_of_simOn_fixed' depends on axioms: [propext, Classical.choice, Quot.sound] -/
#guard_msgs (whitespace := lax) in #print axioms KatLang.HeapInsertionPrivatePathsConsumer.pathSim_of_simOn_fixed

/-- info: 'KatLang.HeapInsertionPrivatePathsConsumer.binder_pathSim' depends on axioms: [propext, Classical.choice, Quot.sound] -/
#guard_msgs (whitespace := lax) in #print axioms KatLang.HeapInsertionPrivatePathsConsumer.binder_pathSim

/-- info: 'KatLang.HeapInsertionPrivatePathsConsumer.consumer_after_bind_paths' depends on axioms: [propext, Classical.choice, Quot.sound] -/
#guard_msgs (whitespace := lax) in #print axioms KatLang.HeapInsertionPrivatePathsConsumer.consumer_after_bind_paths

/-- info: 'KatLang.HeapInsertionPrivatePathsConsumer.consumer_after_bind_paths_framed' depends on axioms: [propext, Classical.choice, Quot.sound] -/
#guard_msgs (whitespace := lax) in #print axioms KatLang.HeapInsertionPrivatePathsConsumer.consumer_after_bind_paths_framed

/-- info: 'KatLang.HeapInsertionPrivatePathsConsumer.binder_replyAt_production' depends on axioms: [propext, Classical.choice, Quot.sound] -/
#guard_msgs (whitespace := lax) in #print axioms KatLang.HeapInsertionPrivatePathsConsumer.binder_replyAt_production

/-- info: 'KatLang.HeapInsertionPrivatePathsConsumerGuards.not_stable_inadmissible' depends on axioms: [propext] -/
#guard_msgs (whitespace := lax) in #print axioms KatLang.HeapInsertionPrivatePathsConsumerGuards.not_stable_inadmissible

end KatLang.HeapInsertionPrivatePathsConsumerGuards
