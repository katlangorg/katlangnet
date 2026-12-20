import KatLangArityLaws.HeapInsertionAllocation

open KatLang KatLang.HeapInsertion

namespace KatLang.HeapInsertionAllocationGuards

open KatLang.HeapInsertionAllocation
def metadataOf (b : Builtin) : SequenceBuiltinMetadata := (sequenceBuiltinMetadata? b).getD {}

def producedStep (b : Builtin) (st : EvalState) (as : List ResolvedArgumentAlgorithm) :
    EvalOutcome CountedResult × EvalState :=
  (applyBuiltinCountedSequence b (metadataOf b) as EvalCtx.empty []).runState st

def plannedStep (ι : Insertion) (b : Builtin) (st : EvalState) (as : List ResolvedArgumentAlgorithm) :
    EvalOutcome CountedResult × EvalState :=
  (applyBuiltinCountedSequence b (metadataOf b) (as.map (shiftArgument ι.site)) (shiftCtx ι.site EvalCtx.empty)
    (shiftValEnv ι.site [])).runState (embed ι st)

/-- The per-body insertion equation of the consumer's call on `st`, and the relation at the final states. -/
def insertedStep (ι : Insertion) (b : Builtin) (st : EvalState) (as : List ResolvedArgumentAlgorithm) : Bool :=
  reprStr (plannedStep ι b st as) ==
      reprStr (shiftOutcome (shiftCounted ι.site) (producedStep b st as).1, embed ι (producedStep b st as).2) &&
    insertedB ι (plannedStep ι b st as).2 (producedStep b st as).2

end KatLang.HeapInsertionAllocationGuards
