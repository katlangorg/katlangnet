import KatLangArityLaws.StageControlCheck
import CoreTests.Common

open KatLang KatLang.EvaluatorCore

/-!
# Guards: the stage control check (owner decision 2026-12-08, option 1; ledger E-33)

The rows of `dotnet/tests/KatLang.Tests/StageControlCheckTests.cs`, run on the compiled production evaluator. A `map`
or `filter` is built over controls its metadata does not describe, at the two hand-built seams:

* THROUGH THE BINDER, under hand-built metadata (`applyBuiltinCountedSequence`): metadata that declares no callback
  slot, and metadata whose one slot is a value or a whole-number value, each with the controls that metadata binds;
* STRAIGHT TO THE CONSUMER (`EvalBody.applyBuiltinCountedSequence` over an oracle that answers the binding request
  with production's own binding answer, its controls replaced, and every other request as production does): no
  control, two callback controls, a value control under the builtin's own metadata, a supplied callback cell
  under metadata that declares no callback slot, and wrong types in a further declared slot.

Over each input — `[1, 2]`, `[]`, the pending list `filter([1, 2], keepAll)`, and the pending list
`filter([1, 2], rejectAll)` after `count` has judged its candidates — building the stage is refused with the internal
metadata diagnostic, its text pinned, and the stage is never read. The refusal leaves the state exactly as the binding
left it: no position is read, no candidate judged, no cell allocated and no callback projected. It wins over an input
whose FIRST item fails (`map([1, 2], alwaysFails)`, `filter([1, 2], alwaysFails)`); the same input under a valid
control builds the stage, and only the first demand exposes that item's division by zero.

Valid controls keep the stage lazy: over a supplied callback cell a mapper that fails at the second item leaves the
first readable, a predicate is run only for the candidates whose verdict a read needs, an empty collection is `[]`
without the callback, and an alias without a cell keeps its stage context (callbacks without a cell:
`HandBuiltCallbackStagesGuards.lean`).

THE FROZEN CONSUMER (`StageControlCheck.uncheckedApplyBuiltinCountedSequence`, HEAD `aa0d9b85`) reproduces the
original Lean timing: it refused such controls when it built the stage too, EXCEPT over an empty ordinary
collection, where it returned `[]` before reading any control, for ONE supplied cell under any metadata, and when
only a further control had the wrong kind.
-/

namespace KatLang.StageControlCheckGuards

open KatLangTests (innermostIsDivByZero)

/-! ## The callbacks, the inputs and the runs -/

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

def idMapper : Algorithm := alg ["x"] [] [] [.param "x"]

/-- The callback a row gives `b` when its control is valid. -/
def callbackFor (b : Builtin) : Algorithm := if b == .mapBuiltin then reciprocal else positiveReciprocal

/-- A callback WITHOUT a cell: the direct-invocation seam. -/
def handBuilt (f : Algorithm) : ResolvedArgumentAlgorithm := { need? := none, algorithm := f }

/-- A value supplied in a fresh Ready cell. -/
def supply (v : Result) : EvalM ResolvedArgumentAlgorithm := do
  pure { need? := some (<- allocateNeed (.ready (v, 1))), algorithm := anyAlg }

/-- A supplied callback cell: `f`'s written block in the empty context, unprojected. -/
def callbackCellOf (f : Algorithm) : EvalM Nat :=
  allocateNeed (.expression (.algorithmExpr f) EvalCtx.empty [])

/-- Builds `b`'s stage over `v` with `f` without a cell. -/
def stage (b : Builtin) (v : Result) (f : Algorithm) : EvalM Result := do
  pure (<- applyBuiltinCounted b [<- supply v, handBuilt f] EvalCtx.empty []).1

/-- Reads `v` with `reader` (`first`, `last`, `count`). -/
def read (reader : Builtin) (v : Result) : EvalM Result := do
  pure (<- applyBuiltinCounted reader [<- supply v] EvalCtx.empty []).1

def oneTwo : Result := .listValue [.atom 1, .atom 2]

/-- The inputs every malformed row is built over. -/
inductive Source where
  | ordinary | empty | pending | pendingRejected
  deriving Repr, BEq

def Source.all : List Source := [.ordinary, .empty, .pending, .pendingRejected]

def Source.build : Source → EvalM Result
  | .ordinary => pure oneTwo
  | .empty => pure (.listValue [])
  | .pending => stage .filterBuiltin oneTwo keepAll
  | .pendingRejected => do
      let v ← stage .filterBuiltin oneTwo rejectAll
      let _ ← read .countBuiltin v
      pure v

/-- Inputs whose FIRST item fails when it is demanded: a mapped position, a candidate's verdict. -/
def failingSources : List (EvalM Result) := [stage .mapBuiltin oneTwo alwaysFails, stage .filterBuiltin oneTwo alwaysFails]

/-- The builtin's own metadata: ONE callback slot (`mapper`, `predicate`). -/
def ownMetadata (b : Builtin) : SequenceBuiltinMetadata := (sequenceBuiltinMetadata? b).getD {}

/-- The full text of the internal metadata diagnostic. -/
def diagnostic (b : Builtin) (detail : String) : String :=
  s!"internal sequence metadata for {if b == .mapBuiltin then "map" else "filter"} {detail}"

def slot (b : Builtin) : String := if b == .mapBuiltin then "mapper" else "predicate"

/-- The refusal: the internal metadata error with exactly this text, an arity wrapper. -/
def refusedWith {α : Type} (text : String) : Except Error α → Bool
  | .error (.withContext message .badArity) => message == text
  | _ => false

def isDivByZero {α : Type} : Except Error α → Bool
  | .error e => innermostIsDivByZero e
  | .ok _ => false

def isAtom (n : Int) : Except Error Result → Bool
  | .ok (.atom m) => m == n
  | _ => false

def built : Except Error Result → Bool
  | .ok (.listValue _) | .ok (.pendingList _) => true
  | _ => false

def builtCounted : Except Error CountedResult → Bool
  | .ok (.listValue _, _) | .ok (.pendingList _, _) => true
  | _ => false

def emptyList : Except Error CountedResult → Bool
  | .ok (.listValue [], _) => true
  | _ => false

/-- Each read's outcome, each read from the state the previous one ended in. -/
def readsFrom (v : Result) : List Builtin → EvalState → List (Except Error Result)
  | [], _ => []
  | r :: rs, s =>
    let (o, s') := (read r v).runState s
    o :: readsFrom v rs s'

/-! ## Through the binder, under hand-built metadata -/

inductive BinderShape where
  | noSlot | valueSlot | wholeNumberSlot
  deriving Repr, BEq

def BinderShape.all : List BinderShape := [.noSlot, .valueSlot, .wholeNumberSlot]

def BinderShape.metadata (b : Builtin) : BinderShape → SequenceBuiltinMetadata
  | .noSlot => { suffixArgs := [] }
  | .valueSlot => { suffixArgs := [{ name := slot b, kind := .value }] }
  | .wholeNumberSlot => { suffixArgs := [{ name := slot b, kind := .wholeNumber }] }

/-- The values supplied after the collection: the controls the metadata binds. -/
def BinderShape.supplied : BinderShape → List Result
  | .noSlot => []
  | .valueSlot => [.atom 7]
  | .wholeNumberSlot => [.atom 2]

def BinderShape.detail (b : Builtin) : BinderShape → String
  | .noSlot => "expected suffix argument 1 to have metadata kind algorithm"
  | .valueSlot => s!"expected suffix argument 1 ({slot b}) to have metadata kind algorithm, but found value"
  | .wholeNumberSlot =>
      s!"expected suffix argument 1 ({slot b}) to have metadata kind algorithm, but found whole-number value"

/-- Builds the input and supplies it with the shape's values. -/
def binderArgs (input : EvalM Result) (shape : BinderShape) : EvalM (List ResolvedArgumentAlgorithm) := do
  let v ← input
  let collection ← supply v
  let rest ← shape.supplied.mapM supply
  pure (collection :: rest)

/-- `b` through the binder under the shape's metadata: the construction's outcome, production's binding answer, the
    state production's binder alone leaves, and the state the construction ends in. -/
def binderRun (consumer : EvalRec → Builtin → SequenceBuiltinMetadata → List ResolvedArgumentAlgorithm → EvalCtx →
    ValEnv → EvalM CountedResult) (b : Builtin) (input : EvalM Result) (shape : BinderShape) :
    Option (Except Error CountedResult × Except Error BoundSequenceBuiltinArguments × String × String) :=
  match (binderArgs input shape).runState {} with
  | (.ok args, s) =>
    let md := shape.metadata b
    let (answer, bindState) := (bindSequenceBuiltinArguments b md args EvalCtx.empty []).runState s
    let (o, after) := (consumer (fun c => evalUnbounded c) b md args EvalCtx.empty []).runState s
    some (o, answer, reprStr bindState, reprStr after)
  | _ => none

/-- The production consumer, run as production runs a collection request. -/
def production : EvalRec → Builtin → SequenceBuiltinMetadata → List ResolvedArgumentAlgorithm → EvalCtx → ValEnv →
    EvalM CountedResult :=
  fun _ b md args ctx env => applyBuiltinCountedSequence b md args ctx env

/-- The frozen consumer over production's every other answer. -/
def frozen : EvalRec → Builtin → SequenceBuiltinMetadata → List ResolvedArgumentAlgorithm → EvalCtx → ValEnv →
    EvalM CountedResult :=
  StageControlCheck.uncheckedApplyBuiltinCountedSequence

-- Every shape, every input, both builtins: the construction is refused with the pinned diagnostic, and the state is
-- the one the binder alone leaves (nothing read, judged, allocated or projected after binding).
#guard [Builtin.mapBuiltin, .filterBuiltin].all fun b =>
  BinderShape.all.all fun shape =>
    Source.all.all fun src =>
      match binderRun production b src.build shape with
      | some (o, _, bindState, after) => refusedWith (diagnostic b (shape.detail b)) o && bindState == after
      | none => false

-- The pinned texts, spelled out.
#guard diagnostic .mapBuiltin (BinderShape.noSlot.detail .mapBuiltin) ==
  "internal sequence metadata for map expected suffix argument 1 to have metadata kind algorithm"
#guard diagnostic .filterBuiltin (BinderShape.valueSlot.detail .filterBuiltin) ==
  "internal sequence metadata for filter expected suffix argument 1 (predicate) to have metadata kind algorithm, but found value"
#guard diagnostic .mapBuiltin (BinderShape.wholeNumberSlot.detail .mapBuiltin) ==
  "internal sequence metadata for map expected suffix argument 1 (mapper) to have metadata kind algorithm, but found whole-number value"

-- The refusal wins over an input whose first item fails: the diagnostic, not the item's division by zero.
#guard [Builtin.mapBuiltin, .filterBuiltin].all fun b =>
  BinderShape.all.all fun shape =>
    failingSources.all fun input =>
      match binderRun production b input shape with
      | some (o, _, bindState, after) => refusedWith (diagnostic b (shape.detail b)) o && bindState == after
      | none => false

/-- Where the frozen consumer did not refuse: an EMPTY ordinary collection, or ONE supplied cell. -/
def frozenPassed : BoundSequenceBuiltinArguments → Bool
  | .ordinary _ [.needAlgorithm _] => true
  | .pendingCandidates _ [.needAlgorithm _] => true
  | .ordinary input _ => input.items.isEmpty
  | _ => false

def emptyOrdinary : Except Error BoundSequenceBuiltinArguments → Bool
  | .ok (.ordinary input _) => input.items.isEmpty
  | _ => false

-- The frozen consumer returned `[]` where the binding answer is an EMPTY ordinary collection, and refused every other
-- input at construction as well.
#guard [Builtin.mapBuiltin, .filterBuiltin].all fun b =>
  BinderShape.all.all fun shape =>
    Source.all.all fun src =>
      match binderRun frozen b src.build shape with
      | some (old, answer, _, _) =>
        if emptyOrdinary answer then emptyList old else refusedWith (diagnostic b (shape.detail b)) old
      | none => false

-- `[]` is such an answer under every shape: there the frozen consumer returned `[]`, and the current one refuses.
#guard [Builtin.mapBuiltin, .filterBuiltin].all fun b =>
  BinderShape.all.all fun shape =>
    match binderRun frozen b Source.empty.build shape, binderRun production b Source.empty.build shape with
    | some (old, answer, _, _), some (new, _, _, _) =>
      emptyOrdinary answer && emptyList old && refusedWith (diagnostic b (shape.detail b)) new
    | _, _ => false

/-! ## Straight to the consumer, with hand-built controls -/

inductive ConsumerShape where
  | missing | extra | value | cellUnderNoSlot | wrongFurther | eagerFurther
  deriving Repr, BEq

def ConsumerShape.all : List ConsumerShape := [.missing, .extra, .value, .cellUnderNoSlot, .wrongFurther, .eagerFurther]

def ConsumerShape.metadata (b : Builtin) : ConsumerShape → SequenceBuiltinMetadata
  | .cellUnderNoSlot => { suffixArgs := [] }
  | .wrongFurther => { suffixArgs := [{ name := slot b }, { name := "further", kind := .wholeNumber }] }
  | .eagerFurther => { suffixArgs := [{ name := slot b }, { name := "further", kind := .value, deferred := true }] }
  | _ => ownMetadata b

def ConsumerShape.controls (cell : Nat) : ConsumerShape → List PreparedSequenceBuiltinSuffixArg
  | .missing => []
  | .extra => [.needAlgorithm cell, .needAlgorithm cell]
  | .value => [.value (.atom 7)]
  | .cellUnderNoSlot => [.needAlgorithm cell]
  | .wrongFurther | .eagerFurther => [.needAlgorithm cell, .value (.atom 7)]

def ConsumerShape.detail (b : Builtin) : ConsumerShape → String
  | .value => s!"prepared suffix argument 1 ({slot b}) did not match metadata kind algorithm"
  | .wrongFurther => "prepared suffix argument 2 (further) did not match metadata kind whole-number value"
  | .eagerFurther => "prepared suffix argument 2 (further) did not match metadata kind value"
  | _ => "mismatched suffix arguments"

/-- Production's binding answer with its controls replaced. -/
def withControls (controls : List PreparedSequenceBuiltinSuffixArg) : BoundSequenceBuiltinArguments →
    BoundSequenceBuiltinArguments
  | .ordinary input _ => .ordinary input controls
  | .pendingCandidates candidates _ => .pendingCandidates candidates controls
  | other => other

/-- An oracle that answers the binding request with `bound` and every other request as production does. -/
def handBound (bound : BoundSequenceBuiltinArguments) : EvalRec := fun c =>
  match c with
  | .bindSequenceBuiltinArguments .. => (pure bound : EvalM BoundSequenceBuiltinArguments)
  | c' => evalUnbounded c'

/-- Builds the input, a supplied callback cell holding `b`'s valid callback, and production's binding answer under the
    builtin's own metadata; then gives the consumer that answer with the shape's controls. The construction's outcome,
    whether the frozen consumer was handed one supplied cell, the state before the consumer and the state after it. -/
def consumerRun (consumer : EvalRec → Builtin → SequenceBuiltinMetadata → List ResolvedArgumentAlgorithm → EvalCtx →
    ValEnv → EvalM CountedResult) (b : Builtin) (input : EvalM Result) (shape : ConsumerShape) :
    Option (Except Error CountedResult × BoundSequenceBuiltinArguments × String × String) :=
  let prepare : EvalM (List ResolvedArgumentAlgorithm × BoundSequenceBuiltinArguments × Nat) := do
    let v ← input
    let cell ← callbackCellOf (callbackFor b)
    let args := [← supply v, { need? := some cell, algorithm := anyAlg }]
    let bound ← bindSequenceBuiltinArguments b (ownMetadata b) args EvalCtx.empty []
    pure (args, bound, cell)
  match prepare.runState {} with
  | (.ok (args, bound, cell), s) =>
    let handed := withControls (shape.controls cell) bound
    let (o, after) := (consumer (handBound handed) b (shape.metadata b) args EvalCtx.empty []).runState s
    some (o, handed, reprStr s, reprStr after)
  | _ => none

/-- The current consumer. -/
def current : EvalRec → Builtin → SequenceBuiltinMetadata → List ResolvedArgumentAlgorithm → EvalCtx → ValEnv →
    EvalM CountedResult :=
  EvalBody.applyBuiltinCountedSequence

-- Every shape, every input, both builtins: refused with the pinned diagnostic, the state as the binding left it.
#guard [Builtin.mapBuiltin, .filterBuiltin].all fun b =>
  ConsumerShape.all.all fun shape =>
    Source.all.all fun src =>
      match consumerRun current b src.build shape with
      | some (o, _, before, after) => refusedWith (diagnostic b (shape.detail b)) o && before == after
      | none => false

-- The pinned texts, spelled out.
#guard diagnostic .mapBuiltin (ConsumerShape.missing.detail .mapBuiltin) ==
  "internal sequence metadata for map mismatched suffix arguments"
#guard diagnostic .filterBuiltin (ConsumerShape.value.detail .filterBuiltin) ==
  "internal sequence metadata for filter prepared suffix argument 1 (predicate) did not match metadata kind algorithm"

-- The refusal wins over an input whose first item fails.
#guard [Builtin.mapBuiltin, .filterBuiltin].all fun b =>
  ConsumerShape.all.all fun shape =>
    failingSources.all fun input =>
      match consumerRun current b input shape with
      | some (o, _, before, after) => refusedWith (diagnostic b (shape.detail b)) o && before == after
      | none => false

-- The frozen consumer skips the empty collection's controls, accepts a sole supplied callback under any metadata,
-- and checks only the first control when the count and callback slot are correct.
#guard [Builtin.mapBuiltin, .filterBuiltin].all fun b =>
  ConsumerShape.all.all fun shape =>
    Source.all.all fun src =>
      match consumerRun frozen b src.build shape with
      | some (o, handed, _, _) =>
        if frozenPassed handed || shape == .wrongFurther || shape == .eagerFurther then
          (match handed with
            | .ordinary input _ => if input.items.isEmpty then emptyList o else builtCounted o
            | _ => builtCounted o)
        else refusedWith (diagnostic b (shape.detail b)) o
      | none => false

-- Both exceptions are reached: the empty collection under every shape, and the supplied cell over `[1, 2]` and the
-- pending list.
#guard [Builtin.mapBuiltin, .filterBuiltin].all fun b =>
  ConsumerShape.all.all (fun shape =>
    match consumerRun frozen b Source.empty.build shape with
    | some (o, _, _, _) => emptyList o
    | none => false) &&
  [Source.ordinary, .pending].all fun src =>
    match consumerRun frozen b src.build .cellUnderNoSlot with
    | some (o, _, _, _) => builtCounted o
    | none => false

/-! ## Valid controls: the stage stays lazy -/

/-- Builds `b`'s stage over `v` with a supplied callback cell holding `f`, through production's binder. -/
def suppliedStage (b : Builtin) (v : Result) (f : Algorithm) : EvalM Result := do
  let cell ← callbackCellOf f
  pure (<- applyBuiltinCounted b [<- supply v, { need? := some cell, algorithm := anyAlg }] EvalCtx.empty []).1

/-- Builds the input and `b`'s stage over it with a supplied cell, then makes `reads` in order. -/
def suppliedScenario (b : Builtin) (input : EvalM Result) (f : Algorithm) (reads : List Builtin) :
    Except Error Result × List (Except Error Result) :=
  match (do suppliedStage b (<- input) f : EvalM Result).runState {} with
  | (.ok v, s) => (.ok v, readsFrom v reads s)
  | (.error e, _) => (.error e, [])

-- A mapper that fails at the second item: built; the first item is read; the second fails; the first stays readable.
#guard [Source.ordinary, .pending].all fun src =>
  let (stageOutcome, reads) := suppliedScenario .mapBuiltin src.build reciprocal [.firstBuiltin, .lastBuiltin, .firstBuiltin]
  built stageOutcome &&
    match reads with
    | [f, l, f'] => isAtom 10 f && isDivByZero l && isAtom 10 f'
    | _ => false

-- A predicate that fails at the second candidate: `first` judges only the first candidate; the second is judged
-- only when a read needs its verdict.
#guard [Source.ordinary, .pending].all fun src =>
  let (stageOutcome, reads) := suppliedScenario .filterBuiltin src.build positiveReciprocal
    [.firstBuiltin, .lastBuiltin, .firstBuiltin]
  built stageOutcome &&
    match reads with
    | [f, l, f'] => isAtom 1 f && isDivByZero l && isAtom 1 f'
    | _ => false

-- An empty collection with a valid control is `[]`; the callback cell stays as supplied, unprojected.
#guard [Builtin.mapBuiltin, .filterBuiltin].all fun b =>
  match (suppliedStage b (.listValue []) alwaysFails).runState {} with
  | (.ok (.listValue []), s) =>
    reprStr s.needs[0]? == reprStr (some ({ suspension := .expression (.algorithmExpr alwaysFails) EvalCtx.empty [] } : NeedCell))
  | _ => false

-- Under a valid control, an input whose first item fails builds the stage; the first demand exposes the failure.
#guard [Builtin.mapBuiltin, .filterBuiltin].all fun b =>
  failingSources.all fun input =>
    let (stageOutcome, reads) := suppliedScenario b input (if b == .mapBuiltin then idMapper else keepAll) [.firstBuiltin]
    built stageOutcome &&
      match reads with
      | [f] => isDivByZero f
      | _ => false

-- An alias without a cell keeps its stage context: it resolves when the stage invokes it.
#guard [Source.ordinary, .pending].all fun src =>
  [Builtin.mapBuiltin, .filterBuiltin].all fun b =>
    let build := do
      let v ← src.build
      let fn ← callbackCellOf (callbackFor b)
      pure (<- applyBuiltinCounted b [<- supply v, handBuilt (.alias none [] [] (.param "fn"))]
        { EvalCtx.empty with needEnv := [("fn", fn)] } []).1
    match build.runState {} with
    | (.ok v, s) =>
      match readsFrom v [.firstBuiltin, .lastBuiltin] s with
      | [first, last] => isAtom (if b == .mapBuiltin then 10 else 1) first && isDivByZero last
      | _ => false
    | _ => false

/-! ## Axiom footprints -/

/-- info: 'KatLang.StageControlCheck.current_refuses' depends on axioms: [propext, Classical.choice, Quot.sound] -/
#guard_msgs (whitespace := lax) in #print axioms KatLang.StageControlCheck.current_refuses

/-- info: 'KatLang.StageControlCheck.uncheckedApply_eq_current' depends on axioms: [propext, Classical.choice, Quot.sound] -/
#guard_msgs (whitespace := lax) in #print axioms KatLang.StageControlCheck.uncheckedApply_eq_current

/-- info: 'KatLang.StageControlCheck.Witness.steps_differ' depends on axioms: [propext, Classical.choice, Quot.sound] -/
#guard_msgs (whitespace := lax) in #print axioms KatLang.StageControlCheck.Witness.steps_differ

end KatLang.StageControlCheckGuards
