import KatLangArityLaws.HeapInsertionConsumerExits
import KatLangArityLaws.HeapInsertionAllocationGuards

open KatLang KatLang.HeapInsertion
/-! A complete nested input needs no auxiliary heap records. Compare results and states for
every insertion site, including reference equality, retained slices, failed demands and folds. -/

namespace KatLang.HeapInsertionConsumerExitsGuards

open KatLang.HeapInsertionConsumerExits
open KatLang.HeapInsertionControls.Witness (planCell insertionAt)

open KatLang.HeapInsertionAllocationGuards (metadataOf)
open KatLang.HeapInsertionAllocationGuards (producedStep plannedStep insertedStep)

/-- The binder's answer before insertion. -/
def producedBind (b : Builtin) (st : EvalState) (as : List ResolvedArgumentAlgorithm) :
    EvalOutcome BoundSequenceBuiltinArguments :=
  ((bindSequenceBuiltinArguments b (metadataOf b) as EvalCtx.empty).runState st).1

def plannedBind (ι : Insertion) (b : Builtin) (st : EvalState) (as : List ResolvedArgumentAlgorithm) :
    EvalOutcome BoundSequenceBuiltinArguments :=
  ((bindSequenceBuiltinArguments b (metadataOf b) (as.map (shiftArgument ι.site)) (shiftCtx ι.site EvalCtx.empty)).runState (embed ι st)).1

def cellArgs (cells : List Nat) : List ResolvedArgumentAlgorithm :=
  cells.map fun c => { need := c }

def ready (v : Result) : NeedCell := { suspension := .ready (v, Result.valueCount v) }

/-- A heap of the plan cell 0 and the given cells. -/
def heapOf (cells : List NeedCell) : EvalState := { needs := (planCell :: cells).toArray }

/-- With plan cell zero, every insertion base from one through the entry heap size satisfies the size bounds. -/
def insertionBases (st : EvalState) : List Nat := List.range' 1 st.needs.size

def okValue (v : Result) : String := reprStr (EvalOutcome.ok (v, 1) : EvalOutcome CountedResult)

/-! ## The ordinary alternative -/

def itemsHeap : EvalState := heapOf [ready (.atom 7), ready (.listValue [.atom 7, .atom 5]),
  { suspension := .expression (.algorithmExpr (KatLang.alg ["x"] [] [] [.boolLiteral true])) EvalCtx.empty [] }]

#guard reprStr (producedStep .mapBuiltin itemsHeap (cellArgs [2, 3])).1 ==
  okValue (.listValue [.bool true, .bool true])
#guard reprStr (producedStep .filterBuiltin itemsHeap (cellArgs [2, 3])).1 ==
  okValue (.listValue [.atom 7, .atom 5])
#guard (insertionBases itemsHeap).all fun base => [Builtin.mapBuiltin, .filterBuiltin].all fun b =>
  insertedStep (insertionAt base) b itemsHeap (cellArgs [2, 3])

-- An empty collection is `[]` at once and allocates nothing.
def emptyHeap : EvalState := heapOf [ready (.listValue []), ready (.atom 0)]
#guard [Builtin.mapBuiltin, .filterBuiltin].all fun b =>
  reprStr (producedStep b emptyHeap (cellArgs [1, 2])).1 == okValue (.listValue []) &&
    (producedStep b emptyHeap (cellArgs [1, 2])).2.needs.size == 3 &&
    (insertionBases emptyHeap).all fun base => insertedStep (insertionAt base) b emptyHeap (cellArgs [1, 2])

/-- A completed nested item and a search value equal to it. -/
def nestedHeap : EvalState :=
  heapOf [ready (.atom 7), ready (.listValue [.listValue [.atom 7], .atom 3]), ready (.listValue [.atom 7])]

#guard reprStr (producedStep .containsBuiltin nestedHeap (cellArgs [2, 3])).1 == okValue (.bool true)
#guard (producedStep .containsBuiltin nestedHeap (cellArgs [2, 3])).2.needs.size == 4
#guard reprStr (producedStep .distinctBuiltin nestedHeap (cellArgs [2])).1 ==
  okValue (.listValue [.listValue [.atom 7], .atom 3])
#guard (insertionBases nestedHeap).all fun base =>
  insertedStep (insertionAt base) .containsBuiltin nestedHeap (cellArgs [2, 3]) &&
    insertedStep (insertionAt base) .distinctBuiltin nestedHeap (cellArgs [2])

-- `distinct` over call references: the shift keeps them apart (cell 2 becomes 3 at base 2).
def refHeap : EvalState := heapOf [ready (.listValue [.callRef 1, .callRef 2, .callRef 1]), ready (.atom 0)]
#guard reprStr (producedStep .distinctBuiltin refHeap (cellArgs [1])).1 == okValue (.listValue [.callRef 1, .callRef 2])
#guard reprStr (plannedStep (insertionAt 2) .distinctBuiltin refHeap (cellArgs [1])).1 ==
  okValue (.listValue [.callRef 1, .callRef 3])
#guard (insertionBases refHeap).all fun base => insertedStep (insertionAt base) .distinctBuiltin refHeap (cellArgs [1])

def posHeap : EvalState := heapOf [ready (.atom 7), ready (.atom 8), ready (.listValue [.atom 7, .atom 8])]
#guard reprStr (producedStep .firstBuiltin posHeap (cellArgs [3])).1 == okValue (.atom 7)
#guard reprStr (producedStep .lastBuiltin posHeap (cellArgs [3])).1 == okValue (.atom 8)
#guard (insertionBases posHeap).all fun base => [Builtin.firstBuiltin, .lastBuiltin].all fun b =>
  insertedStep (insertionAt base) b posHeap (cellArgs [3])

-- take preserves the reference. Skipping two drops it and leaves the final item.
def takeHeap : EvalState := heapOf [ready (.atom 7), ready (.listValue [.callRef 1, .atom 5, .atom 9]), ready (.atom 2)]
#guard reprStr (producedStep .takeBuiltin takeHeap (cellArgs [2, 3])).1 == okValue (.listValue [.callRef 1, .atom 5])
#guard reprStr (plannedStep (insertionAt 1) .takeBuiltin takeHeap (cellArgs [2, 3])).1 ==
  okValue (.listValue [.callRef 2, .atom 5])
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
  reprStr (EvalOutcome.ok (.argumentView 1) : EvalOutcome BoundSequenceBuiltinArguments)
#guard reprStr (plannedBind (insertionAt 1) .countBuiltin viewHeap (cellArgs [2])) ==
  reprStr (EvalOutcome.ok (.argumentView 2) : EvalOutcome BoundSequenceBuiltinArguments)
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
  reprStr (EvalOutcome.ok (.retainedSlice [1, 2] [.wholeNumber 1]) : EvalOutcome BoundSequenceBuiltinArguments)
#guard reprStr (plannedBind (insertionAt 2) .takeBuiltin sliceHeap (cellArgs [3, 4])) ==
  reprStr (EvalOutcome.ok (.retainedSlice [1, 3] [.wholeNumber 1]) : EvalOutcome BoundSequenceBuiltinArguments)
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
  reprStr (EvalOutcome.error (Error.arityMismatch 1 2) : EvalOutcome CountedResult)
#guard reprStr (producedStep .distinctBuiltin badHeap (cellArgs [1])).1 ==
  reprStr (EvalOutcome.error (Error.unknownName "nope") : EvalOutcome CountedResult)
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

-- One call to `range(1, 3)` allocates exactly the Ready item and accumulator. Empty input allocates neither.
#guard reprStr (producedStep .reduceBuiltin reduceHeap (cellArgs [1, 2, 3])).1 ==
  okValue (.listValue [.atom 1, .atom 2, .atom 3])
#guard (producedStep .reduceBuiltin reduceHeap (cellArgs [1, 2, 3])).2.needs.size ==
  reduceHeap.needs.size + 2
#guard reprStr (producedStep .reduceBuiltin reduceHeap (cellArgs [4, 2, 3])).1 == okValue (.atom 3)
#guard (producedStep .reduceBuiltin reduceHeap (cellArgs [4, 2, 3])).2.needs.size == reduceHeap.needs.size
#guard (insertionBases reduceHeap).all fun base =>
  insertedStep (insertionAt base) .reduceBuiltin reduceHeap (cellArgs [1, 2, 3]) &&
    insertedStep (insertionAt base) .reduceBuiltin reduceHeap (cellArgs [4, 2, 3])

/-! ## Axiom footprints -/

/-- info: 'KatLang.HeapInsertionConsumerExits.sim_consumer' depends on axioms: [propext, Classical.choice, Quot.sound] -/
#guard_msgs (whitespace := lax) in #print axioms KatLang.HeapInsertionConsumerExits.sim_consumer

/-- info: 'KatLang.HeapInsertionConsumerExits.consumer_bodyInsertedAt' depends on axioms: [propext, Classical.choice, Quot.sound] -/
#guard_msgs (whitespace := lax) in #print axioms KatLang.HeapInsertionConsumerExits.consumer_bodyInsertedAt

/-- info: 'KatLang.HeapInsertionConsumerExits.consumer_after_bind' depends on axioms: [propext, Classical.choice, Quot.sound] -/
#guard_msgs (whitespace := lax) in #print axioms KatLang.HeapInsertionConsumerExits.consumer_after_bind

/-- info: 'KatLang.HeapInsertionConsumerExits.shiftResult_injective' depends on axioms: [propext, Quot.sound] -/
#guard_msgs (whitespace := lax) in #print axioms KatLang.HeapInsertionConsumerExits.shiftResult_injective

end KatLang.HeapInsertionConsumerExitsGuards
