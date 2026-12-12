import KatLangArityLaws.BodyAdmission

open KatLang KatLang.BodyAdmission

/-!
# The ONE body admission and the bare builtin refusal, executed at production

Executable witnesses beside the kernel theorems of `BodyAdmission.lean`, over the PRODUCTION body
readers — `evalAlgOutputPreparedCore`, `evalExplicitSequenceValueItems`, `evalAlgOutputSlots`,
`whileVerdictSlots` — each run from `EvalState.empty` in the prelude context. A refusal is observed
as its exact outcome (error kind, payload and context) together with the WHOLE exit state; a
success as its exact output shape and the number of lexical activations the one body entry
recorded. The actual `tick()` invocation is the control beside the bare builtin refusal.
-/

namespace KatLang.BodyAdmissionGuards

def ctx0 : EvalCtx := { callStack := [preludeAlg] }

/-- One production run from the empty state. -/
def run {α : Type} (m : EvalM α) : Except Error α × EvalState := m.runState EvalState.empty

/-- The four production readers of one body: each one's outcome AND exit state, rendered exactly. -/
def readers (a : Algorithm) : List String :=
  [reprStr (run (evalAlgOutputPreparedCore a ctx0 [])),
   reprStr (run (evalExplicitSequenceValueItems a ctx0 [])),
   reprStr (run (evalAlgOutputSlots a ctx0 [])),
   reprStr (run (whileVerdictSlots a ctx0 []))]

/-- Every reader fails with exactly `e` and leaves the entry state unchanged: nothing was entered,
    read, recorded or published. (An error renders the same whatever the reader's result type.) -/
def refusedAtEntry (a : Algorithm) (e : Error) : Bool :=
  readers a == List.replicate 4 (reprStr ((Except.error e : Except Error Unit), EvalState.empty))

/-! ## 1. The admission (host-built bodies) -/

def noOutput : Algorithm := alg [] [] [] []
/-- A clause family read as a value. -/
def family : Algorithm := .conditional none [] [⟨.litInt 0, alg [] [] [] [.num 0]⟩]

-- Every reader refuses alike, from the entry state.
#guard refusedAtEntry noOutput (.missingOutput .own)
#guard refusedAtEntry family (.noMatchingBranch "conditional")

/-! ## 2. The bare builtin refusal -/

-- A bare `tick` requires invocation: the exact refusal, the state (its counter included) unchanged.
#guard refusedAtEntry (.builtin .tickBuiltin)
  (.illegalInEval "`tick` is a builtin operation that runs only when it is invoked: write `tick()`.")
-- Builtins requiring arguments keep their empty call's arity error, payload and context.
#guard refusedAtEntry (.builtin .countBuiltin) (.withContext "expected 1 arguments" (.arityMismatch 1 0))
#guard refusedAtEntry (.builtin .ifBuiltin) (builtinArityError .ifBuiltin 0)
#guard refusedAtEntry (.builtin .mapBuiltin) (builtinArityError .mapBuiltin 0)
-- An internal pipeline builtin, reachable only in a host-built tree.
#guard refusedAtEntry (.builtin .mappedBuiltin) (builtinArityError .mappedBuiltin 0)
-- The whole builtin universe (`allBuiltins_complete`): the refusal, from the entry state.
#guard allBuiltins.all fun b => refusedAtEntry (.builtin b) (bareBuiltinError b)

-- From a LATER entry state: one `tick()` already ran; the bare read leaves the counter at 1.
#guard reprStr (run (do let _ ← runTick; evalAlgOutputPreparedCore (.builtin .tickBuiltin) ctx0 [])).1 ==
  reprStr ((Except.error (bareBuiltinError .tickBuiltin) : Except Error Unit))
#guard (run (do let _ ← runTick; evalAlgOutputPreparedCore (.builtin .tickBuiltin) ctx0 [])).2.tickCounter == 1
-- CONTROL: the actual invocation is the builtin dispatch, which runs the primitive.
#guard (run (applyBuiltinCounted .tickBuiltin [] ctx0 [])).2.tickCounter == 1

/-! ## 3. Successful entry and both output shapes -/

def twoRows : Algorithm := alg [] [] [] [.num 1, .num 2]
def captureRow : Algorithm := alg [] [] [] [.capture [.num 1, .num 2]]
def spreadRow : Algorithm := alg [] [] [] [.sequenceSpread (.capture [.num 1, .num 2])]
def flagBody (flag : Bool) : Algorithm := alg [] [] [] [.num 1, .boolLiteral flag]
def paramBody : Algorithm := alg ["x"] [] [] [.num 1, .boolLiteral true]

/-- The output reader: the combined counted value and the written output slots. -/
def preparedIs (a : Algorithm) (value : Result) (emitted : Nat) (slots : List Result) : Bool :=
  match (run (evalAlgOutputPreparedCore a ctx0 [])).1 with
  | .ok p => p.counted.1 == value && p.counted.2 == emitted && p.outputSlots == slots
  | .error _ => false

/-- A slot reader: the slot list. -/
def slotsIs (read : Algorithm → EvalCtx → ValEnv → EvalM (List Result)) (a : Algorithm)
    (slots : List Result) : Bool :=
  match (run (read a ctx0 [])).1 with
  | .ok xs => xs == slots
  | .error _ => false

def seq12 : Result := .sequenceValue [.atom 1, .atom 2]

-- Two rows: two emitted values, two slots; a captured row: ONE value and ONE slot; a spread row
-- supplies its items.
#guard preparedIs twoRows seq12 2 [.atom 1, .atom 2]
#guard preparedIs captureRow seq12 1 [seq12]
#guard preparedIs spreadRow seq12 2 [.atom 1, .atom 2]
#guard slotsIs evalExplicitSequenceValueItems twoRows [.atom 1, .atom 2]
#guard slotsIs evalExplicitSequenceValueItems captureRow [seq12]
#guard slotsIs evalExplicitSequenceValueItems spreadRow [.atom 1, .atom 2]
#guard slotsIs evalAlgOutputSlots twoRows [.atom 1, .atom 2]
#guard slotsIs evalAlgOutputSlots captureRow [seq12]
#guard slotsIs evalAlgOutputSlots spreadRow [.atom 1, .atom 2]
-- The `while` round reader: a true flag is the next state, a false flag stops.
#guard (run (whileVerdictSlots (flagBody true) ctx0 [])).1 matches .ok (some [.atom 1])
#guard (run (whileVerdictSlots (flagBody false) ctx0 [])).1 matches .ok none

-- The parameterized body records one lexical activation in each reader.
#guard [(run (evalAlgOutputPreparedCore paramBody ctx0 [])).2.lexicalActivations.size,
        (run (evalExplicitSequenceValueItems paramBody ctx0 [])).2.lexicalActivations.size,
        (run (evalAlgOutputSlots paramBody ctx0 [])).2.lexicalActivations.size,
        (run (whileVerdictSlots paramBody ctx0 [])).2.lexicalActivations.size] == [1, 1, 1, 1]
#guard (run (evalAlgOutputPreparedCore twoRows ctx0 [])).2.lexicalActivations.size == 0
#guard preparedIs paramBody (.sequenceValue [.atom 1, .bool true]) 2 [.atom 1, .bool true]
#guard (run (whileVerdictSlots paramBody ctx0 [])).1 matches .ok (some [.atom 1])

end KatLang.BodyAdmissionGuards
