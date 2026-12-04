import KatLangArityLaws.BodyAdmissionDecision
import KatLangArityLaws.BodyAdmissionGuards

open KatLang KatLang.BodyAdmission KatLang.BodyAdmissionDecision KatLang.BodyAdmissionGuards

/-!
# The pure body admission, executed

Executable witnesses beside the kernel theorems of `BodyAdmissionDecision.lean`, reusing the fixtures,
the prelude context `ctx0` and the production runner `run` of `BodyAdmissionGuards.lean`. The DECISION
`ActivatedBody.admissionError?` is rendered exactly. The lifted entry point and the frozen former
admission (`legacyCheck`) run from the empty state and from a LATER entry state (one `tick()` already
counted), alone and followed by a state-changing continuation, and are compared outcome and exit
state. The production readers, a property read and the fuel core then show where the check happens.
The order, continuation, binding and fuel pins each have a local negative control that the same
observation tells apart: a decision with the missing-output refusal first, a continuation run before
the admission, an admission hoisted before a property read's binding, and an admitted body at the same
fuel.
-/

namespace KatLang.BodyAdmissionDecisionGuards

/-- The decision, rendered. -/
def decision (a : Algorithm) : String := reprStr (ActivatedBody.admissionError? a)

def refusal (e : Error) : String := reprStr (some e)

def admitted : String := reprStr (none : Option Error)

def dupProps : List PropDef :=
  [privateProp "P" (alg [] [] [] [.num 1]), privateProp "P" (alg [] [] [] [.num 2])]

/-- A flat multi-binder clause family (the compatibility core): read as a value, its call arity. -/
def flatFamily : Algorithm :=
  .conditional none [] [⟨.sequenceValue [.bind "x", .bind "y"], alg [] [] [] [.num 0]⟩]

/-- Host-built aliases, with a duplicate property and without one. -/
def dupAlias : Algorithm := .alias none [] dupProps (.num 3)
def plainAlias : Algorithm := .alias none [] [] (.num 3)

/-- A body with written output and two distinct properties. -/
def distinctProps : Algorithm :=
  alg [] [] [privateProp "P" (alg [] [] [] [.num 1]), privateProp "Q" (alg [] [] [] [.num 2])] [.num 3]

/-- The refused fixtures. -/
def refused : List Algorithm := [dupNoOutput, noOutput, dupWithOutput, family, flatFamily, dupAlias]

/-- The admitted fixtures. -/
def admittedBodies : List Algorithm :=
  [distinctProps, twoRows, captureRow, spreadRow, flagBody true, flagBody false, paramBody, plainAlias]

/-- Bodies used to compare the two admissions, including every builtin. -/
def fixtures : List Algorithm := refused ++ admittedBodies ++ allBuiltins.map .builtin

/-! ## 1. The decision and its order -/

-- First a duplicate property: with or without written output, and on an alias.
#guard decision dupNoOutput == refusal (.duplicateProperty "P")
#guard decision dupWithOutput == refusal (.duplicateProperty "P")
#guard decision dupAlias == refusal (.duplicateProperty "P")
-- Then a clause family read as a value: `noMatchingBranch`, or its flat core's call arity.
#guard decision family == refusal (.noMatchingBranch "conditional")
#guard decision flatFamily == refusal (.arityMismatch 2 0)
-- Then a user body without written output.
#guard decision noOutput == refusal (.missingOutput .own)
-- Successful admissions.
#guard admittedBodies.all fun a => decision a == admitted
-- The decision admits every builtin: no reader asks it, the bare builtin refusal comes first.
#guard allBuiltins.all fun b => decision (.builtin b) == admitted

/-- NEGATIVE CONTROL (never a production path): the missing-output refusal FIRST. -/
def missingOutputFirstDecision (a : Algorithm) : Option Error :=
  match a with
  | .mk _ _ _ _ [] _ => some (Error.missingOutput .own)
  | _ => ActivatedBody.admissionError? a

-- The precedence fixture is the one body on which that order differs.
#guard reprStr (missingOutputFirstDecision dupNoOutput) == refusal (.missingOutput .own)
#guard (fixtures.filter fun a => reprStr (missingOutputFirstDecision a) != decision a).length == 1
-- The conditional refusal first or last decides every fixture the same way (`conditionalFirst_eq`).
#guard fixtures.all fun a => reprStr (conditionalFirst a) == decision a
#guard fixtures.all fun a => reprStr (conditionalLast a) == decision a

/-! ## 2. The lifted entry point, old and new -/

/-- A LATER entry state: one `tick()` already counted. -/
def later : EvalState := (run runTick).2

#guard later.tickCounter == 1

/-- One admission's run from `s`: outcome and exit state, rendered. -/
def runFrom (m : EvalM Unit) (s : EvalState) : String := reprStr (m.runState s)

/-- What the decision promises from `s`: its refusal, or success, with the state unchanged. -/
def promised (a : Algorithm) (s : EvalState) : String :=
  reprStr ((match ActivatedBody.admissionError? a with
    | some e => (Except.error e : Except Error Unit)
    | none => .ok ()), s)

#guard fixtures.all fun a => runFrom (ActivatedBody.check a) EvalState.empty == promised a EvalState.empty
#guard fixtures.all fun a => runFrom (ActivatedBody.check a) later == promised a later
-- Old/new: the frozen former admission, from both entry states.
#guard fixtures.all fun a =>
  runFrom (legacyCheck a) EvalState.empty == runFrom (ActivatedBody.check a) EvalState.empty
#guard fixtures.all fun a => runFrom (legacyCheck a) later == runFrom (ActivatedBody.check a) later

/-- Run the admission followed by `tick()` from the supplied entry state. -/
def thenTick (chk : Algorithm → EvalM Unit) (a : Algorithm) (s : EvalState) : String :=
  reprStr ((chk a >>= fun _ => runTick).runState s)

#guard [EvalState.empty, later].all fun s =>
  fixtures.all fun a => thenTick legacyCheck a s == thenTick ActivatedBody.check a s
-- The continuation runs exactly when the body is admitted.
#guard refused.all fun a => ((ActivatedBody.check a >>= fun _ => runTick).runState later).2.tickCounter == 1
#guard admittedBodies.all fun a =>
  ((ActivatedBody.check a >>= fun _ => runTick).runState later).2.tickCounter == 2
-- NEGATIVE CONTROL: the continuation run BEFORE the admission leaves another exit state.
#guard reprStr ((runTick >>= fun _ => ActivatedBody.check dupNoOutput).runState later) !=
  thenTick ActivatedBody.check dupNoOutput later

/-! ## 3. Where the check happens -/

/-- The four production readers from entry state `s`, rendered. -/
def readersFrom (a : Algorithm) (s : EvalState) : List String :=
  [reprStr ((evalAlgOutputPreparedCore a ctx0 []).runState s),
   reprStr ((evalExplicitSequenceValueItems a ctx0 []).runState s),
   reprStr ((evalAlgOutputSlots a ctx0 []).runState s),
   reprStr ((whileVerdictSlots a ctx0 []).runState s)]

/-- Every reader fails with the decision's refusal and leaves the entry state `s` unchanged. -/
def refusedFrom (a : Algorithm) (s : EvalState) : Bool :=
  match ActivatedBody.admissionError? a with
  | some e => readersFrom a s == List.replicate 4 (reprStr ((Except.error e : Except Error Unit), s))
  | none => false

-- ENTRY: a refused body, from the later entry state too.
#guard refused.all fun a => refusedFrom a later
-- A successful entry from the later state: one activation recorded, the counter kept, the rows read.
#guard ((evalAlgOutputPreparedCore paramBody ctx0 []).runState later).2.lexicalActivations.size == 1
#guard ((evalAlgOutputPreparedCore paramBody ctx0 []).runState later).2.tickCounter == 1
#guard ((evalAlgOutputSlots paramBody ctx0 []).runState later).1 matches .ok [.atom 1, .bool true]
#guard ((whileVerdictSlots paramBody ctx0 []).runState later).1 matches .ok (some [.atom 1])
-- The legacy readers of `BodyAdmission.lean` agree on this module's fixtures.
#guard [flatFamily, dupAlias, plainAlias, distinctProps].all fun a => legacyReaders a == readers a

/-- Run the property-demand body with production answers for its recursive requests. -/
def propertyRead (a : Algorithm) (s : EvalState) : Except Error CountedResult × EvalState :=
  (EvalBody.evalPropertyDemandCounted evalUnbounded a ctx0 []).runState s

/-- Owners whose properties duplicate: with a required parameter, and collecting-only. -/
def dupParamOwner : Algorithm := alg ["x"] [] dupProps [.num 1]
def dupCollectOwner : Algorithm :=
  algWithParameters [{ name := "xs", kind := .collecting }] [] dupProps [.num 1]
def collectOwner : Algorithm := algWithParameters [{ name := "xs", kind := .collecting }] [] [] [.num 1]

-- A parameterless owner: the refusal from the entry state, before its declaring context is read.
#guard reprStr (propertyRead dupWithOutput later) ==
  reprStr ((Except.error (Error.duplicateProperty "P") : Except Error Unit), later)
-- DEMAND FIRST. A required parameter: the binder rejects the empty supply with its arity error,
-- although the decision refuses the body.
#guard decision dupParamOwner == refusal (.duplicateProperty "P")
#guard (propertyRead dupParamOwner later).1 matches .error (.arityMismatch 1 0)
-- Collecting-only: the binding of the empty supply allocates `xs`'s cell and mints the bound
-- context, THEN the refusal — from the state that binding left.
#guard reprStr (propertyRead dupCollectOwner later).1 ==
  reprStr ((Except.error (Error.duplicateProperty "P") : Except Error Unit))
#guard (propertyRead dupCollectOwner later).2.nextBindingContext == later.nextBindingContext + 1
#guard (propertyRead dupCollectOwner later).2.needs.size == later.needs.size + 1
-- A successful read of the same shape: the same binding, then the entry and its row.
#guard (propertyRead collectOwner later).1 matches .ok (.atom 1, _)
#guard (propertyRead collectOwner later).2.nextBindingContext == later.nextBindingContext + 1

/-- NEGATIVE CONTROL (never a production path): the admission hoisted BEFORE a property read's
    binding. -/
def hoistedRead (a : Algorithm) (s : EvalState) : Except Error CountedResult × EvalState :=
  (do ActivatedBody.check a; EvalBody.evalPropertyDemandCounted evalUnbounded a ctx0 []).runState s

-- It reports the duplicate where the read reports the binder's arity error …
#guard reprStr (hoistedRead dupParamOwner later).1 != reprStr (propertyRead dupParamOwner later).1
-- … and keeps the state that the read's binding advances.
#guard (hoistedRead dupCollectOwner later).2.nextBindingContext == later.nextBindingContext
#guard (hoistedRead dupCollectOwner later).2.needs.size == later.needs.size
#guard reprStr (hoistedRead dupCollectOwner later) != reprStr (propertyRead dupCollectOwner later)

/-- The four readers at fuel `n`, from entry state `s`, rendered. -/
def readersAtFuel (n : Nat) (a : Algorithm) (s : EvalState) : List String :=
  [reprStr ((evalFuel n (.evalAlgOutputPreparedCore a ctx0 [])).runState s),
   reprStr ((evalFuel n (.evalExplicitSequenceValueItems a ctx0 [])).runState s),
   reprStr ((evalFuel n (.evalAlgOutputSlots a ctx0 [])).runState s),
   reprStr ((evalFuel n (.whileVerdictSlots a ctx0 [])).runState s)]

-- FUEL. At fuel 1 — none left for a child request — a refused body is already the refusal, from
-- the entry state.
#guard refused.all fun a =>
  match ActivatedBody.admissionError? a with
  | some e => readersAtFuel 1 a later == List.replicate 4 (reprStr ((Except.error e : Except Error Unit), later))
  | none => false
-- At fuel 0 nothing is asked: the request is incomplete.
#guard readersAtFuel 0 dupNoOutput later ==
  List.replicate 4 (reprStr ((Except.error Error.fuelExhausted : Except Error Unit), EvalState.empty))
-- CONTROL: an admitted body at fuel 1 needs its rows, a child request, so it is incomplete; at
-- production it completes.
#guard readersAtFuel 1 twoRows later ==
  List.replicate 4 (reprStr ((Except.error Error.fuelExhausted : Except Error Unit), EvalState.empty))
#guard ((evalAlgOutputPreparedCore twoRows ctx0 []).runState later).1 matches .ok _

end KatLang.BodyAdmissionDecisionGuards
