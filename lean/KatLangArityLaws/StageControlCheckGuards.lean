import KatLangArityLaws.StageControlCheck
import CoreTests.Common

open KatLang KatLang.EvaluatorCore

/-!
# Guards: the stage control check (owner decision 2026-12-08, option 1; ledger E-33)

Check malformed bindings before calling user code, over literal and filtered inputs.
A failing input never reaches the outer control check. Only an empty stage can skip projection.
-/

namespace KatLang.StageControlCheckGuards

open KatLangTests (innermostIsDivByZero)

/-! ## The callbacks, the inputs and the runs -/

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

/-- A value supplied in a fresh Ready cell. -/
def supply (v : Result) : EvalM ResolvedArgumentAlgorithm := do
  pure { need := (<- allocateNeed (.ready (v, 1))) }

/-- A supplied callback cell: `f`'s written block in the empty context, unprojected. -/
def callbackCellOf (f : Algorithm) : EvalM Nat :=
  allocateNeed (.expression (.algorithmExpr f) EvalCtx.empty [])

/-- Builds `b`'s stage over `v` with a supplied callback cell holding `f`, through production's binder. -/
def stage (b : Builtin) (v : Result) (f : Algorithm) : EvalM Result := do
  let cell ← callbackCellOf f
  pure (<- applyBuiltinCounted b [<- supply v, { need := cell }] EvalCtx.empty []).1

/-- Reads `v` with `reader` (`first`, `last`, `count`). -/
def read (reader : Builtin) (v : Result) : EvalM Result := do
  pure (<- applyBuiltinCounted reader [<- supply v] EvalCtx.empty []).1

def oneTwo : Result := .listValue [.atom 1, .atom 2]

/-- The inputs every malformed row is built over. -/
inductive Source where
  | ordinary | empty | filtered | filteredRejected
  deriving Repr, BEq

def Source.all : List Source := [.ordinary, .empty, .filtered, .filteredRejected]

def Source.build : Source → EvalM Result
  | .ordinary => pure oneTwo
  | .empty => pure (.listValue [])
  | .filtered => stage .filterBuiltin oneTwo keepAll
  | .filteredRejected => do
      let v ← stage .filterBuiltin oneTwo rejectAll
      let _ ← read .countBuiltin v
      pure v

/-- Failing upstream stages. -/
def failingSources : List (EvalM Result) := [stage .mapBuiltin oneTwo alwaysFails, stage .filterBuiltin oneTwo alwaysFails]

/-- The builtin's own metadata: ONE callback slot (`mapper`, `predicate`). -/
def ownMetadata (b : Builtin) : SequenceBuiltinMetadata := (sequenceBuiltinMetadata? b).getD {}

/-- The full text of the internal metadata diagnostic. -/
def diagnostic (b : Builtin) (detail : String) : String :=
  s!"internal sequence metadata for {if b == .mapBuiltin then "map" else "filter"} {detail}"

def slot (b : Builtin) : String := if b == .mapBuiltin then "mapper" else "predicate"

/-- The refusal: the internal metadata error with exactly this text, an arity wrapper. -/
def refusedWith {α : Type} (text : String) : EvalOutcome α → Bool
  | .error (.withContext message .badArity) => message == text
  | _ => false

def isDivByZero {α : Type} : EvalOutcome α → Bool
  | .error e => innermostIsDivByZero e
  | _ => false

def isAtom (n : Int) : EvalOutcome Result → Bool
  | .ok (.atom m) => m == n
  | _ => false

def built : EvalOutcome Result → Bool
  | .ok (.listValue _) => true
  | _ => false

/-- Each read's outcome, each read from the state the previous one ended in. -/
def readsFrom (v : Result) : List Builtin → EvalState → List (EvalOutcome Result)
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

/-- `b` through the binder under the shape's metadata, as production runs a collection request: the construction's
    outcome, the state production's binder alone leaves, and the state the construction ends in. -/
def binderRun (b : Builtin) (input : EvalM Result) (shape : BinderShape) :
    Option (EvalOutcome CountedResult × String × String) :=
  match (binderArgs input shape).runState {} with
  | (.ok args, s) =>
    let md := shape.metadata b
    let (_, bindState) := (bindSequenceBuiltinArguments b md args EvalCtx.empty).runState s
    let (o, after) := (applyBuiltinCountedSequence b md args EvalCtx.empty []).runState s
    some (o, reprStr bindState, reprStr after)
  | _ => none

-- Every shape, every input, both builtins: the construction is refused with the pinned diagnostic, and the state is
-- the one the binder alone leaves (nothing read, judged, allocated or projected after binding).
#guard [Builtin.mapBuiltin, .filterBuiltin].all fun b =>
  BinderShape.all.all fun shape =>
    Source.all.all fun src =>
      match binderRun b src.build shape with
      | some (o, bindState, after) => refusedWith (diagnostic b (shape.detail b)) o && bindState == after
      | none => false

-- The pinned texts, spelled out.
#guard diagnostic .mapBuiltin (BinderShape.noSlot.detail .mapBuiltin) ==
  "internal sequence metadata for map expected suffix argument 1 to have metadata kind algorithm"
#guard diagnostic .filterBuiltin (BinderShape.valueSlot.detail .filterBuiltin) ==
  "internal sequence metadata for filter expected suffix argument 1 (predicate) to have metadata kind algorithm, but found value"
#guard diagnostic .mapBuiltin (BinderShape.wholeNumberSlot.detail .mapBuiltin) ==
  "internal sequence metadata for map expected suffix argument 1 (mapper) to have metadata kind algorithm, but found whole-number value"

-- The input must finish before the outer binding.
#guard [Builtin.mapBuiltin, .filterBuiltin].all fun b =>
  BinderShape.all.all fun shape =>
    failingSources.all fun input => (binderRun b input shape).isNone && isDivByZero (input.runState {}).1

/-! ## Straight to the consumer, with hand-built controls -/

inductive ConsumerShape where
  | missing | extra | value | cellUnderNoSlot | wrongFurther | algorithmForValue
  deriving Repr, BEq

def ConsumerShape.all : List ConsumerShape := [.missing, .extra, .value, .cellUnderNoSlot, .wrongFurther, .algorithmForValue]

def ConsumerShape.metadata (b : Builtin) : ConsumerShape → SequenceBuiltinMetadata
  | .cellUnderNoSlot => { suffixArgs := [] }
  | .wrongFurther => { suffixArgs := [{ name := slot b }, { name := "further", kind := .wholeNumber }] }
  | .algorithmForValue => { suffixArgs := [{ name := slot b }, { name := "further", kind := .value }] }
  | _ => ownMetadata b

def ConsumerShape.controls (cell : Nat) : ConsumerShape → List PreparedSequenceBuiltinSuffixArg
  | .missing => []
  | .extra => [.needAlgorithm cell, .needAlgorithm cell]
  | .value => [.value (.atom 7)]
  | .cellUnderNoSlot => [.needAlgorithm cell]
  | .wrongFurther => [.needAlgorithm cell, .value (.atom 7)]
  | .algorithmForValue => [.needAlgorithm cell, .needAlgorithm cell]

def ConsumerShape.detail (b : Builtin) : ConsumerShape → String
  | .value => s!"prepared suffix argument 1 ({slot b}) did not match metadata kind algorithm"
  | .wrongFurther => "prepared suffix argument 2 (further) did not match metadata kind whole-number value"
  | .algorithmForValue => "prepared suffix argument 2 (further) did not match metadata kind value"
  | _ => "mismatched suffix arguments"

/-- Production's binding answer with its controls replaced. -/
def withControls (controls : List PreparedSequenceBuiltinSuffixArg) : BoundSequenceBuiltinArguments →
    BoundSequenceBuiltinArguments
  | .ordinary input _ => .ordinary input controls
  | other => other

/-- An oracle that answers the binding request with `bound` and every other request as production does. -/
def handBound (bound : BoundSequenceBuiltinArguments) : EvalRec := fun c =>
  match c with
  | .bindSequenceBuiltinArguments .. => (pure bound : EvalM BoundSequenceBuiltinArguments)
  | c' => evalUnbounded c'

/-- Builds the input, a supplied callback cell holding `b`'s valid callback, and production's binding answer under the
    builtin's own metadata; then gives the consumer that answer with the shape's controls. The construction's outcome,
    the state before the consumer and the state after it. -/
def consumerRun (b : Builtin) (input : EvalM Result) (shape : ConsumerShape) :
    Option (EvalOutcome CountedResult × String × String) :=
  let prepare : EvalM (List ResolvedArgumentAlgorithm × BoundSequenceBuiltinArguments × Nat) := do
    let v ← input
    let cell ← callbackCellOf (callbackFor b)
    let args := [← supply v, { need := cell }]
    let bound ← bindSequenceBuiltinArguments b (ownMetadata b) args EvalCtx.empty
    pure (args, bound, cell)
  match prepare.runState {} with
  | (.ok (args, bound, cell), s) =>
    let handed := withControls (shape.controls cell) bound
    let (o, after) := (EvalBody.applyBuiltinCountedSequence (handBound handed) b (shape.metadata b) args EvalCtx.empty
      []).runState s
    some (o, reprStr s, reprStr after)
  | _ => none

-- Every shape, every input, both builtins: refused with the pinned diagnostic, the state as the binding left it.
#guard [Builtin.mapBuiltin, .filterBuiltin].all fun b =>
  ConsumerShape.all.all fun shape =>
    Source.all.all fun src =>
      match consumerRun b src.build shape with
      | some (o, before, after) => refusedWith (diagnostic b (shape.detail b)) o && before == after
      | none => false

-- The pinned texts, spelled out.
#guard diagnostic .mapBuiltin (ConsumerShape.missing.detail .mapBuiltin) ==
  "internal sequence metadata for map mismatched suffix arguments"
#guard diagnostic .filterBuiltin (ConsumerShape.value.detail .filterBuiltin) ==
  "internal sequence metadata for filter prepared suffix argument 1 (predicate) did not match metadata kind algorithm"

#guard [Builtin.mapBuiltin, .filterBuiltin].all fun b =>
  ConsumerShape.all.all fun shape =>
    failingSources.all fun input => (consumerRun b input shape).isNone && isDivByZero (input.runState {}).1

/-! ## Valid controls -/

/-- Builds the input and `b`'s stage over it with a supplied cell, then makes `reads` in order. -/
def suppliedScenario (b : Builtin) (input : EvalM Result) (f : Algorithm) (reads : List Builtin) :
    EvalOutcome Result × List (EvalOutcome Result) :=
  match (do stage b (<- input) f : EvalM Result).runState {} with
  | (.ok v, s) => (.ok v, readsFrom v reads s)
  | (.error e, _) => (.error e, [])
  | (.incomplete, _) => (.incomplete, [])

-- Even a first-only reader cannot consume a failed stage.
#guard [Source.ordinary, .filtered].all fun src =>
  [Builtin.mapBuiltin, .filterBuiltin].all fun b =>
    let (output, reads) := suppliedScenario b src.build (callbackFor b) [.firstBuiltin, .lastBuiltin]
    isDivByZero output && reads.isEmpty

-- An empty collection with a valid control is `[]`; the callback cell stays as supplied, unprojected.
#guard [Builtin.mapBuiltin, .filterBuiltin].all fun b =>
  match (stage b (.listValue []) alwaysFails).runState {} with
  | (.ok (.listValue []), s) =>
    reprStr s.needs[0]? == reprStr (some ({ suspension := .expression (.algorithmExpr alwaysFails) EvalCtx.empty [] } : NeedCell))
  | _ => false

-- An input failure also precedes a valid outer stage.
#guard [Builtin.mapBuiltin, .filterBuiltin].all fun b =>
  failingSources.all fun input =>
    let (stageOutcome, reads) := suppliedScenario b input (if b == .mapBuiltin then idMapper else keepAll) [.firstBuiltin]
    isDivByZero stageOutcome && reads.isEmpty

/-! ## Axiom footprints -/

/-- info: 'KatLang.StageControlCheck.current_refuses' depends on axioms: [propext, Classical.choice, Quot.sound] -/
#guard_msgs (whitespace := lax) in #print axioms KatLang.StageControlCheck.current_refuses

end KatLang.StageControlCheckGuards
