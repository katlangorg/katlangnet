import KatLangArityLaws.DeclarationStructureAdmission

open KatLang KatLang.ValidationFrame KatLang.DeclarationStructureAdmission KatLang.FormerDeclarationRules

/-!
# E-6: the admission checks refuse every internal pipeline step

The owner decision of 2026-12-08 (option 4) extends the refusal of the internal materializer to the
other three internal pipeline steps and applies the rule to the algorithm-level check as well. Right
after the declaration identity rules, `viewAdmittingCheckProgramAdmission` and `viewAdmittingCheckAlgorithmAdmission` in
`lean/KatLang.lean` refuse a tree that holds, anywhere and whether called or not, a builtin the
evaluator allocates for a lazy stage (`internalStepViolation?`, `Expr.holdsBuiltin`). The rule checks the
materializer first (`AdmissionViolation.internalMaterializer`, the refusal the program check already
made), then the map element step (`internalMapElement`), the filter verdict step
(`internalFilterVerdict`) and the take verdict step (`internalTakeVerdict`). Each step is scanned over
the whole tree, matching the builtin and never a name. The host provenance check, the alias declaration
rules, the declaration identity rules, the walk, the incoming check, identification and the evaluator's
own applications of the four builtins are unchanged.

This module is the FROZEN LAYER of that change:

* **The former definitions** (§ 1): `viewAdmittingCheckAlgorithmAdmission`, `viewAdmittingValidateExplicitParamOutputInvariant`,
  `viewAdmittingCheckProgramAdmission`, `viewAdmittingValidateExplicitParamOutputInvariantExpr`, `viewAdmittingWithAdmittedProgram` and
  `viewAdmittingRunResultM` as they stood at `0ab794db`, verbatim except for the `stepAdmitting` names of the
  definitions and of the calls between them. The checks they call are unchanged and not copied. The
  materializer scan the former program check calls, `Expr.holdsInternalMaterializer`, is now the builtin
  scan `Expr.holdsBuiltin` at the materializer: the same function, by its definition.
* **The current checks over the former ones** (§ 2), for EVERY program and algorithm: the current check
  returns the internal step violation exactly when the host provenance check, the alias declaration
  field rule and the declaration identity rules are clean and the tree holds an internal step
  (`stepRefusal?`), and is the former check on every other tree
  (`checkProgramAdmission_eq_stepAdmitting`, `stepAdmittingCheckProgramAdmission_eq`,
  `checkAlgorithmAdmission_eq_stepAdmitting`, `validateAlgorithm_runState_stepAdmitting`). The exact
  refusals are `checkProgramAdmission_internalStep` and `checkAlgorithmAdmission_internalStep`, and the
  rule's violation names the first step it finds in its order (`internalStepViolation?_some`,
  `internalStepViolation?_eq_none_iff`). On a program the materializer case is no change: the former
  program check refused it with the same violation (`stepAdmittingCheckProgramAdmission_internalMaterializer`).
  The former algorithm-level check refused none of the four.
* **The entry, the prefix and the public run** (§ 3): the former entry returns its check's translated
  outcome and its entry state (`stepAdmittingValidate_runState`), and the former prefix splits over the
  former admission of the received program for every run it starts
  (`stepAdmittingWithAdmittedProgram_runState`). From every entry state, the current prefix and public
  run return the internal step error and that state when the new diagnostic applies to a received
  program with no activated host level (`receivedStepRefusal?`). Otherwise they agree with the former
  computations (`withAdmittedProgram_runState_stepAdmitting`, `runResultM_runState_stepAdmitting`);
  outside that diagnostic's domain they are equal computations (`stepAdmittingValidate_eq`,
  `stepAdmittingWithAdmittedProgram_eq`, `stepAdmittingRunResultM_eq`).
* **The witnesses** (§ 4): a program root that holds one internal step as its private member `S`,
  never called, and returns `7` (`Witness.program`). The former program check admitted it for the map
  element, filter verdict and take verdict steps, and the former algorithm-level check admitted all
  four; the current checks refuse each with its violation, which the kernel checks
  (`Witness.programs_differ`, `Witness.algorithms_differ`). The former public run evaluated each of the
  three to `7`; the current one refuses each with the step's message from every entry state
  (`Witness.refused`). The former outcome is checked by compiled evaluation (`#guard`).

`IdentityCoherenceAdmission`, the frozen layer of the change before this one, states its check, entry,
prefix and run theorems over the definitions of § 1. The kernel checks the equalities; that the frozen
copies are the `0ab794db` source text is a source comparison.

The owner decision of 2026-12-08 on declaration structure (option 4) then added the declaration
structure rules to both admission checks, after this rule (`DeclarationStructureAdmission`). The nine
theorems of §§ 2–3 that related the copies of § 1 to the current checks, entries, prefix and run are
stated over that module's frozen copies, with the same meaning as before:
`checkProgramAdmission_eq_stepAdmitting`, `stepAdmittingCheckProgramAdmission_eq`,
`checkAlgorithmAdmission_eq_stepAdmitting`, `validateAlgorithm_runState_stepAdmitting`,
`stepAdmittingValidate_eq`, `withAdmittedProgram_runState_stepAdmitting`,
`stepAdmittingWithAdmittedProgram_eq`, `stepAdmittingRunResultM_eq` and
`runResultM_runState_stepAdmitting` name `structureTrustingCheckProgramAdmission`,
`structureTrustingCheckAlgorithmAdmission`, `structureTrustingValidateAlgorithm`,
`structureTrustingValidateExplicitParamOutputInvariantExpr`, `structureTrustingWithAdmittedProgram` and
`structureTrustingRunResultM`. That module states the checks, entries, prefix and run before the
duplicate name rule (owner decision of 2026-12-10, option A-1) over those copies for every program and
algorithm, and `DuplicateNameAdmission` states the current ones over its own copies. The exact refusals
`checkProgramAdmission_internalStep` and `checkAlgorithmAdmission_internalStep`, which the declaration
structure rules and the duplicate name rule leave true, and the witnesses (§ 4) are stated over the
current definitions.
-/

/-! Since the owner decision of 2026-12-10, option B-2, the check this module calls current is the
check of `70429f81`, kept as `viewAdmittingCheckProgramAdmission` with its entries, prefix and run
(`FormerDeclarationRules` § 3): the one declaration rule replaced six of its rules, and no statement
here relates the two. -/

namespace KatLang.InternalStepAdmission

/-! ## 1. The former definitions (`lean/KatLang.lean` at `0ab794db`) -/

/-- The former admission check of an algorithm tree. -/
def stepAdmittingCheckAlgorithmAdmission (a : Algorithm) (name : Ident := "conditional") : Except AdmissionViolation Unit := do
  if let some violation := hostProvenanceViolation? (.algorithmExpr a) then
    .error violation
  if let some violation := aliasDeclarationFieldViolation? (.algorithmExpr a) then
    .error violation
  if let some violation := declarationIdentityViolation? (.algorithmExpr a) then
    .error violation
  validateAlgorithmTree a name [] a.aliasCount

/-- The former algorithm admission entry. -/
def stepAdmittingValidateAlgorithm (a : Algorithm) (name : Ident := "conditional") : EvalM Unit :=
  monadLift ((stepAdmittingCheckAlgorithmAdmission a name).mapError AdmissionViolation.toError)

/-- The former `viewAdmittingCheckProgramAdmission`. -/
def stepAdmittingCheckProgramAdmission (e : Expr) : Except AdmissionViolation Unit := do
  if let some violation := hostProvenanceViolation? e then
    .error violation
  if let some violation := aliasDeclarationFieldViolation? e then
    .error violation
  if let some violation := declarationIdentityViolation? e then
    .error violation
  if e.holdsInternalMaterializer then
    .error .internalMaterializer
  validateExprTree e [] e.aliasCount

/-- The former `viewAdmittingValidateExplicitParamOutputInvariantExpr`. -/
def stepAdmittingValidateExplicitParamOutputInvariantExpr (e : Expr) : EvalM Unit :=
  monadLift ((stepAdmittingCheckProgramAdmission e).mapError AdmissionViolation.toError)

/-- The former `viewAdmittingWithAdmittedProgram`. -/
def stepAdmittingWithAdmittedProgram {α : Type} (e : Expr) (run : Expr → EvalM α) : EvalM α := do
  validateIncomingProgram e
  let e := (identifyPropertyExpr e).run' 0
  stepAdmittingValidateExplicitParamOutputInvariantExpr e
  run e

/-- The former `viewAdmittingRunResultM`. -/
def stepAdmittingRunResultM (e : Expr) (rootRows : RootRowInputs := []) : EvalM Result :=
  stepAdmittingWithAdmittedProgram e fun e => do
    let ctx := { callStack := [preludeAlg] }
    match e with
    | .algorithmExpr a =>
        let wired := wireToCaller ctx a
        -- The program root is demanded for its value with nothing supplied, so the
        -- ONE zero-supply rule decides: a root that accepts an empty supply (no
        -- parameter, or a collecting-only host-built root) binds it through the
        -- shared demand funnel (`evalProgramOutput`), while a root whose parameter
        -- list still REQUIRES a supplied argument has unresolved implicit parameters,
        -- reported where its rows require them (`missingRootInputs`, Q-42).
        if Algorithm.acceptsZeroSuppliedArguments wired then
          exportRunValue (<- evalRunValue e ctx [])
        else
          missingRootInputs wired rootRows ctx
    | _ => exportRunValue (<- evalRunValue e ctx [])

/-! ## 2. The current checks over the former ones -/

/-- A tree passes the internal step rule exactly when it holds none of the four steps. -/
theorem internalStepViolation?_eq_none_iff (e : Expr) :
    internalStepViolation? e = none ↔
      e.holdsInternalMaterializer = false ∧ e.holdsBuiltin .mappedBuiltin = false ∧
        e.holdsBuiltin .keptBuiltin = false ∧ e.holdsBuiltin .takenBuiltin = false := by
  unfold internalStepViolation?
  cases e.holdsInternalMaterializer <;> cases e.holdsBuiltin .mappedBuiltin <;>
    cases e.holdsBuiltin .keptBuiltin <;> cases e.holdsBuiltin .takenBuiltin <;> simp

/-- The rule's violation is the first step the tree holds, in the rule's order: the materializer, the
    map element step, the filter verdict step, the take verdict step. -/
theorem internalStepViolation?_some {e : Expr} {v : AdmissionViolation} (h : internalStepViolation? e = some v) :
    (e.holdsInternalMaterializer = true ∧ v = .internalMaterializer) ∨
      (e.holdsInternalMaterializer = false ∧ e.holdsBuiltin .mappedBuiltin = true ∧ v = .internalMapElement) ∨
      (e.holdsInternalMaterializer = false ∧ e.holdsBuiltin .mappedBuiltin = false ∧
        e.holdsBuiltin .keptBuiltin = true ∧ v = .internalFilterVerdict) ∨
      (e.holdsInternalMaterializer = false ∧ e.holdsBuiltin .mappedBuiltin = false ∧
        e.holdsBuiltin .keptBuiltin = false ∧ e.holdsBuiltin .takenBuiltin = true ∧ v = .internalTakeVerdict) := by
  unfold internalStepViolation? at h
  revert h
  cases e.holdsInternalMaterializer <;> cases e.holdsBuiltin .mappedBuiltin <;>
    cases e.holdsBuiltin .keptBuiltin <;> cases e.holdsBuiltin .takenBuiltin <;>
    simp only [Bool.false_eq_true, ↓reduceIte, reduceCtorEq, Option.some.injEq, false_implies] <;>
    intro h <;> subst h <;> simp

/-- The new diagnostic, where it takes precedence: the internal step violation of a tree whose host
    provenance check, alias declaration field rule and declaration identity rules are clean. On a
    program its materializer case is the former check's refusal (`stepAdmittingCheckProgramAdmission_internalMaterializer`). -/
def stepRefusal? (e : Expr) : Option AdmissionViolation :=
  if (hostProvenanceViolation? e).isSome then none
  else if (aliasDeclarationFieldViolation? e).isSome then none
  else if (declarationIdentityViolation? e).isSome then none
  else internalStepViolation? e

/-- A tree that holds no internal step rules out the new diagnostic. -/
theorem stepRefusal?_eq_none {e : Expr} (h : internalStepViolation? e = none) : stepRefusal? e = none := by
  unfold stepRefusal?
  simp only [h, ite_self]

/-- The new diagnostic is the internal step violation of a tree whose earlier rules are clean. -/
theorem stepRefusal?_some {e : Expr} {v : AdmissionViolation} (h : stepRefusal? e = some v) :
    hostProvenanceViolation? e = none ∧ aliasDeclarationFieldViolation? e = none ∧
      declarationIdentityViolation? e = none ∧ internalStepViolation? e = some v := by
  unfold stepRefusal? at h
  cases hv : hostProvenanceViolation? e with
  | some w => rw [hv] at h; cases h
  | none =>
    cases hf : aliasDeclarationFieldViolation? e with
    | some w => rw [hv, hf] at h; cases h
    | none =>
      cases hd : declarationIdentityViolation? e with
      | some w => rw [hv, hf, hd] at h; cases h
      | none =>
        rw [hv, hf, hd] at h
        simp only [Option.isSome_none, Bool.false_eq_true, ↓reduceIte] at h
        exact ⟨rfl, rfl, rfl, h⟩

/-- For every program, the check before the declaration structure rules (`DeclarationStructureAdmission`)
    returns the internal step violation when it takes precedence and the former outcome otherwise. -/
theorem checkProgramAdmission_eq_stepAdmitting (e : Expr) :
    structureTrustingCheckProgramAdmission e =
      match stepRefusal? e with
      | some v => .error v
      | none => stepAdmittingCheckProgramAdmission e := by
  unfold structureTrustingCheckProgramAdmission stepAdmittingCheckProgramAdmission stepRefusal? internalStepViolation?
  cases hostProvenanceViolation? e <;> cases aliasDeclarationFieldViolation? e <;>
    cases declarationIdentityViolation? e <;> cases e.holdsInternalMaterializer <;>
    cases e.holdsBuiltin .mappedBuiltin <;> cases e.holdsBuiltin .keptBuiltin <;>
    cases e.holdsBuiltin .takenBuiltin <;> rfl

/-- Outside the internal step rule's domain the two program checks have the same outcome. -/
theorem stepAdmittingCheckProgramAdmission_eq {e : Expr} (h : stepRefusal? e = none) :
    stepAdmittingCheckProgramAdmission e = structureTrustingCheckProgramAdmission e := by
  rw [checkProgramAdmission_eq_stepAdmitting, h]

/-- On a program the materializer is no new refusal: where the new diagnostic is the materializer, the
    former check refused the program with it too. The two program checks differ only on the map
    element, filter verdict and take verdict steps. -/
theorem stepAdmittingCheckProgramAdmission_internalMaterializer {e : Expr}
    (h : stepRefusal? e = some .internalMaterializer) :
    stepAdmittingCheckProgramAdmission e = .error .internalMaterializer := by
  obtain ⟨hv, hf, hd, hs⟩ := stepRefusal?_some h
  have hm : e.holdsInternalMaterializer = true := by
    rcases internalStepViolation?_some hs with ⟨hm, _⟩ | ⟨_, _, hc⟩ | ⟨_, _, _, hc⟩ | ⟨_, _, _, _, hc⟩
    · exact hm
    all_goals cases hc
  unfold stepAdmittingCheckProgramAdmission
  rw [hv, hf, hd, hm]
  rfl

/-- **THE EXACT REFUSAL.** With a clean host provenance check, a clean alias declaration field rule and
    coherent declaration identities, a program that holds an internal step is refused with the rule's
    violation, before the walk. -/
theorem checkProgramAdmission_internalStep {e : Expr} {v : AdmissionViolation}
    (hv : hostProvenanceViolation? e = none) (hf : aliasDeclarationFieldViolation? e = none)
    (hd : declarationIdentityViolation? e = none) (h : internalStepViolation? e = some v) :
    viewAdmittingCheckProgramAdmission e = .error v := by
  unfold viewAdmittingCheckProgramAdmission
  rw [hv, hf, hd, h]
  rfl

/-- The algorithm-level check before the declaration structure rules adds the same refusal, the
    materializer included. -/
theorem checkAlgorithmAdmission_eq_stepAdmitting (a : Algorithm) (name : Ident) :
    structureTrustingCheckAlgorithmAdmission a name =
      match stepRefusal? (.algorithmExpr a) with
      | some v => .error v
      | none => stepAdmittingCheckAlgorithmAdmission a name := by
  unfold structureTrustingCheckAlgorithmAdmission stepAdmittingCheckAlgorithmAdmission stepRefusal?
  cases hostProvenanceViolation? (.algorithmExpr a) <;> cases aliasDeclarationFieldViolation? (.algorithmExpr a) <;>
    cases declarationIdentityViolation? (.algorithmExpr a) <;> cases internalStepViolation? (.algorithmExpr a) <;> rfl

/-- **THE EXACT ALGORITHM-LEVEL REFUSAL.** The algorithm-level check refuses an algorithm that holds an
    internal step with the rule's violation, under the same conditions. -/
theorem checkAlgorithmAdmission_internalStep {a : Algorithm} {v : AdmissionViolation} (name : Ident)
    (hv : hostProvenanceViolation? (.algorithmExpr a) = none)
    (hf : aliasDeclarationFieldViolation? (.algorithmExpr a) = none)
    (hd : declarationIdentityViolation? (.algorithmExpr a) = none)
    (h : internalStepViolation? (.algorithmExpr a) = some v) :
    viewAdmittingCheckAlgorithmAdmission a name = .error v := by
  unfold viewAdmittingCheckAlgorithmAdmission
  rw [hv, hf, hd, h]
  rfl

/-- The former algorithm entry returned its check's translated outcome and its entry state. -/
theorem stepAdmittingValidateAlgorithm_runState (a : Algorithm) (name : Ident) (s : EvalState) :
    (stepAdmittingValidateAlgorithm a name).runState s =
      ((stepAdmittingCheckAlgorithmAdmission a name).mapError AdmissionViolation.toError, s) :=
  lift_runState _ _

/-- The algorithm entry before the declaration structure rules returns exactly the translated check and
    the original state. -/
theorem validateAlgorithm_runState_stepAdmitting (a : Algorithm) (name : Ident) (s : EvalState) :
    (structureTrustingValidateAlgorithm a name).runState s =
      match stepRefusal? (.algorithmExpr a) with
      | some v => (.error v.toError, s)
      | none => (stepAdmittingValidateAlgorithm a name).runState s := by
  rw [structureTrustingValidateAlgorithm_runState, checkAlgorithmAdmission_eq_stepAdmitting]
  cases stepRefusal? (.algorithmExpr a) with
  | none => exact (lift_runState _ _).symm
  | some _ => rfl

/-! ## 3. The entry, the prefix and the public run -/

/-- The former entry returned its check's translated outcome and its entry state. -/
theorem stepAdmittingValidate_runState (e : Expr) (s : EvalState) :
    (stepAdmittingValidateExplicitParamOutputInvariantExpr e).runState s =
      ((stepAdmittingCheckProgramAdmission e).mapError AdmissionViolation.toError, s) :=
  lift_runState _ _

/-- Outside the internal step rule's domain the two entries are equal. -/
theorem stepAdmittingValidate_eq {e : Expr} (h : stepRefusal? e = none) :
    stepAdmittingValidateExplicitParamOutputInvariantExpr e =
      structureTrustingValidateExplicitParamOutputInvariantExpr e := by
  unfold stepAdmittingValidateExplicitParamOutputInvariantExpr structureTrustingValidateExplicitParamOutputInvariantExpr
  rw [stepAdmittingCheckProgramAdmission_eq h]

/-- The former admission of a received program: the incoming check of the tree as received, then the
    former public admission check of the identified tree. -/
def stepAdmittingAdmitReceived (e : Expr) : Except AdmissionViolation Unit := do
  checkIncomingProgram e
  stepAdmittingCheckProgramAdmission ((identifyPropertyExpr e).run' 0)

theorem stepAdmittingAdmitReceived_of_clean {e : Expr} (h : e.holdsActivatedHostLevel = false) :
    stepAdmittingAdmitReceived e = stepAdmittingCheckProgramAdmission ((identifyPropertyExpr e).run' 0) := by
  unfold stepAdmittingAdmitReceived checkIncomingProgram
  rw [h]
  rfl

theorem stepAdmittingAdmitReceived_of_activated {e : Expr} (h : e.holdsActivatedHostLevel = true) :
    stepAdmittingAdmitReceived e = .error .hostMisplaced := by
  unfold stepAdmittingAdmitReceived checkIncomingProgram
  rw [h]
  rfl

/-- The former prefix applied the incoming entry to the program as received and the former entry to
    the identified program, then passed it on. -/
theorem stepAdmittingWithAdmittedProgram_split {α : Type} (e : Expr) (run : Expr → EvalM α) :
    stepAdmittingWithAdmittedProgram e run =
      validateIncomingProgram e >>= fun _ =>
        stepAdmittingValidateExplicitParamOutputInvariantExpr ((identifyPropertyExpr e).run' 0) >>= fun _ =>
          run ((identifyPropertyExpr e).run' 0) := rfl

/-- The former prefix over the former admission of the received program, for every run it starts and
    every entry state. -/
theorem stepAdmittingWithAdmittedProgram_runState {α : Type} (e : Expr) (run : Expr → EvalM α) (s : EvalState) :
    (stepAdmittingWithAdmittedProgram e run).runState s =
      match stepAdmittingAdmitReceived e with
      | .ok () => (run ((identifyPropertyExpr e).run' 0)).runState s
      | .error v => (.error v.toError, s) := by
  rw [stepAdmittingWithAdmittedProgram_split, EvalM.bind_runState, validateIncoming_runState]
  unfold stepAdmittingAdmitReceived
  cases checkIncomingProgram e with
  | error v => rfl
  | ok u =>
    cases u
    show (stepAdmittingValidateExplicitParamOutputInvariantExpr _ >>= _).runState s = _
    rw [EvalM.bind_runState, stepAdmittingValidate_runState]
    cases stepAdmittingCheckProgramAdmission ((identifyPropertyExpr e).run' 0) <;> rfl

/-- The new diagnostic of a received program: none when the incoming check refuses it (both prefixes
    then report the misplaced token), and otherwise that of its identified tree. -/
def receivedStepRefusal? (e : Expr) : Option AdmissionViolation :=
  match e.holdsActivatedHostLevel with
  | true => none
  | false => stepRefusal? ((identifyPropertyExpr e).run' 0)

/-- For every continuation and entry state, an internal step violation of a received program with no
    activated host level returns its error and the entry state. In every other case the two prefixes
    agree. -/
theorem withAdmittedProgram_runState_stepAdmitting {α : Type} (e : Expr) (run : Expr → EvalM α) (s : EvalState) :
    (structureTrustingWithAdmittedProgram e run).runState s =
      match receivedStepRefusal? e with
      | some v => (.error v.toError, s)
      | none => (stepAdmittingWithAdmittedProgram e run).runState s := by
  rw [structureTrustingWithAdmittedProgram_runState, stepAdmittingWithAdmittedProgram_runState]
  unfold receivedStepRefusal?
  cases h : e.holdsActivatedHostLevel with
  | true =>
    rw [structureTrustingAdmitReceived_of_activated h, stepAdmittingAdmitReceived_of_activated h]
  | false =>
    rw [structureTrustingAdmitReceived_of_clean h, stepAdmittingAdmitReceived_of_clean h,
      checkProgramAdmission_eq_stepAdmitting]
    cases stepRefusal? ((identifyPropertyExpr e).run' 0) <;> rfl

/-- The two prefixes are equal outside the internal step rule's domain on the received program. -/
theorem stepAdmittingWithAdmittedProgram_eq {α : Type} (e : Expr) (run : Expr → EvalM α)
    (h : receivedStepRefusal? e = none) :
    stepAdmittingWithAdmittedProgram e run = structureTrustingWithAdmittedProgram e run :=
  EvalM.ext fun s => by rw [withAdmittedProgram_runState_stepAdmitting, h]

/-- For every root-row input the two public runs are equal computations outside the internal step
    rule's domain on the received program. -/
theorem stepAdmittingRunResultM_eq (e : Expr) (rootRows : RootRowInputs)
    (h : receivedStepRefusal? e = none) :
    stepAdmittingRunResultM e rootRows = structureTrustingRunResultM e rootRows := by
  unfold stepAdmittingRunResultM structureTrustingRunResultM
  rw [stepAdmittingWithAdmittedProgram_eq _ _ h]
  -- The two runs now differ only in their `match` auxiliaries, one per definition.
  rfl

/-- For every program, root-row input and entry state, an internal step violation of a received program
    with no activated host level yields its error and the entry state. In every other case the public
    runs agree. -/
theorem runResultM_runState_stepAdmitting (e : Expr) (rootRows : RootRowInputs) (s : EvalState) :
    (structureTrustingRunResultM e rootRows).runState s =
      match receivedStepRefusal? e with
      | some v => (.error v.toError, s)
      | none => (stepAdmittingRunResultM e rootRows).runState s := by
  cases h : receivedStepRefusal? e with
  | none => rw [stepAdmittingRunResultM_eq e rootRows h]
  | some v =>
    unfold structureTrustingRunResultM
    rw [withAdmittedProgram_runState_stepAdmitting, h]

/-! ## 4. The witnesses -/

namespace Witness

/-- A program root that holds the builtin `b` as its private member `S`, never called, and returns
    `7`. -/
def root (b : Builtin) : Algorithm :=
  .mk none [] [] [{ name := "S", alg := .builtin b, isPublic := false }] [.num 7]

/-- The program of `root b`. -/
def program (b : Builtin) : Expr := .algorithmExpr (root b)

private theorem ok_of_toBool {ε : Type} {x : Except ε Unit} (h : x.toBool = true) : x = .ok () := by
  cases x with
  | ok u => rfl
  | error e => cases h

/-- The former program check admitted the witnesses that hold the map element, filter verdict and take
    verdict steps; the current one refuses each with its violation. The kernel evaluates both checks. -/
theorem programs_differ :
    (stepAdmittingCheckProgramAdmission (program .mappedBuiltin) = .ok () ∧
      viewAdmittingCheckProgramAdmission (program .mappedBuiltin) = .error .internalMapElement) ∧
    (stepAdmittingCheckProgramAdmission (program .keptBuiltin) = .ok () ∧
      viewAdmittingCheckProgramAdmission (program .keptBuiltin) = .error .internalFilterVerdict) ∧
    (stepAdmittingCheckProgramAdmission (program .takenBuiltin) = .ok () ∧
      viewAdmittingCheckProgramAdmission (program .takenBuiltin) = .error .internalTakeVerdict) :=
  ⟨⟨ok_of_toBool (by decide +kernel),
      checkProgramAdmission_internalStep (by decide +kernel) (by decide +kernel) (by decide +kernel)
        (by decide +kernel)⟩,
    ⟨ok_of_toBool (by decide +kernel),
      checkProgramAdmission_internalStep (by decide +kernel) (by decide +kernel) (by decide +kernel)
        (by decide +kernel)⟩,
    ⟨ok_of_toBool (by decide +kernel),
      checkProgramAdmission_internalStep (by decide +kernel) (by decide +kernel) (by decide +kernel)
        (by decide +kernel)⟩⟩

/-- The former algorithm-level check admitted all four witnesses; the current one refuses each with its
    violation, the materializer included. -/
theorem algorithms_differ :
    (stepAdmittingCheckAlgorithmAdmission (root .materializedBuiltin) = .ok () ∧
      viewAdmittingCheckAlgorithmAdmission (root .materializedBuiltin) = .error .internalMaterializer) ∧
    (stepAdmittingCheckAlgorithmAdmission (root .mappedBuiltin) = .ok () ∧
      viewAdmittingCheckAlgorithmAdmission (root .mappedBuiltin) = .error .internalMapElement) ∧
    (stepAdmittingCheckAlgorithmAdmission (root .keptBuiltin) = .ok () ∧
      viewAdmittingCheckAlgorithmAdmission (root .keptBuiltin) = .error .internalFilterVerdict) ∧
    (stepAdmittingCheckAlgorithmAdmission (root .takenBuiltin) = .ok () ∧
      viewAdmittingCheckAlgorithmAdmission (root .takenBuiltin) = .error .internalTakeVerdict) :=
  ⟨⟨ok_of_toBool (by decide +kernel),
      checkAlgorithmAdmission_internalStep _ (by decide +kernel) (by decide +kernel) (by decide +kernel)
        (by decide +kernel)⟩,
    ⟨ok_of_toBool (by decide +kernel),
      checkAlgorithmAdmission_internalStep _ (by decide +kernel) (by decide +kernel) (by decide +kernel)
        (by decide +kernel)⟩,
    ⟨ok_of_toBool (by decide +kernel),
      checkAlgorithmAdmission_internalStep _ (by decide +kernel) (by decide +kernel) (by decide +kernel)
        (by decide +kernel)⟩,
    ⟨ok_of_toBool (by decide +kernel),
      checkAlgorithmAdmission_internalStep _ (by decide +kernel) (by decide +kernel) (by decide +kernel)
        (by decide +kernel)⟩⟩

/-- **THE REFUSAL.** From every entry state the current public run refuses each of the three witnesses
    with its step's message and returns that state, for every root-row input. -/
theorem refused (rootRows : RootRowInputs) (s : EvalState) :
    (viewAdmittingRunResultM (program .mappedBuiltin) rootRows).runState s =
      (.error (.illegalInEval internalMapElementMessage), s) ∧
    (viewAdmittingRunResultM (program .keptBuiltin) rootRows).runState s =
      (.error (.illegalInEval internalFilterVerdictMessage), s) ∧
    (viewAdmittingRunResultM (program .takenBuiltin) rootRows).runState s =
      (.error (.illegalInEval internalTakeVerdictMessage), s) := by
  have mapped : receivedStepRefusal? (program .mappedBuiltin) = some .internalMapElement := by decide +kernel
  have kept : receivedStepRefusal? (program .keptBuiltin) = some .internalFilterVerdict := by decide +kernel
  have taken : receivedStepRefusal? (program .takenBuiltin) = some .internalTakeVerdict := by decide +kernel
  -- The declaration structure rules and the duplicate name rule come after the internal step rule, so
  -- they leave each witness to it.
  have later (b : Builtin) (hb : internalStepViolation? ((identifyPropertyExpr (program b)).run' 0) ≠ none) :
      (viewAdmittingRunResultM (program b) rootRows).runState s = (structureTrustingRunResultM (program b) rootRows).runState s := by
    obtain ⟨v, hv⟩ := Option.ne_none_iff_exists'.mp hb
    have hn : DuplicateNameAdmission.receivedDuplicateRefusal? (program b) = none := by
      unfold DuplicateNameAdmission.receivedDuplicateRefusal?
      split
      · rfl
      · unfold DuplicateNameAdmission.duplicateRefusal?
        simp only [hv, Option.isSome_some, ↓reduceIte, ite_self]
    have hs : receivedStructureRefusal? (program b) = none := by
      unfold receivedStructureRefusal?
      split
      · rfl
      · unfold structureRefusal?
        simp only [hv, Option.isSome_some, ↓reduceIte, ite_self]
    rw [DuplicateNameAdmission.runResultM_runState_duplicateAdmitting, hn]
    show (DuplicateNameAdmission.duplicateAdmittingRunResultM (program b) rootRows).runState s = _
    rw [runResultM_runState_structureTrusting, hs]
  refine ⟨?_, ?_, ?_⟩
  · rw [later _ (by decide +kernel), runResultM_runState_stepAdmitting, mapped]; rfl
  · rw [later _ (by decide +kernel), runResultM_runState_stepAdmitting, kept]; rfl
  · rw [later _ (by decide +kernel), runResultM_runState_stepAdmitting, taken]; rfl

/-- The neutral value of a run. -/
def observe (run : EvalM Result) : String :=
  match run.runState EvalState.empty with
  | (.ok r, _) => reprStr r
  | (.error err, _) => reprStr err

-- The former public run evaluated each witness to `7`; the current run refuses each with its step's
-- message. The materializer witness was refused by both runs.
#guard [Builtin.mappedBuiltin, .keptBuiltin, .takenBuiltin].all fun b =>
  observe (stepAdmittingRunResultM (program b)) == reprStr (Result.atom 7)
#guard observe (viewAdmittingRunResultM (program .mappedBuiltin)) == reprStr (Error.illegalInEval internalMapElementMessage)
#guard observe (viewAdmittingRunResultM (program .keptBuiltin)) == reprStr (Error.illegalInEval internalFilterVerdictMessage)
#guard observe (viewAdmittingRunResultM (program .takenBuiltin)) == reprStr (Error.illegalInEval internalTakeVerdictMessage)
#guard observe (stepAdmittingRunResultM (program .materializedBuiltin)) ==
  reprStr (Error.illegalInEval internalMaterializerMessage)
#guard observe (viewAdmittingRunResultM (program .materializedBuiltin)) ==
  reprStr (Error.illegalInEval internalMaterializerMessage)

end Witness

/-! ## 5. Axioms -/

/-- info: 'KatLang.InternalStepAdmission.checkProgramAdmission_eq_stepAdmitting' depends on axioms: [propext, Quot.sound] -/
#guard_msgs (whitespace := lax) in
#print axioms checkProgramAdmission_eq_stepAdmitting

/-- info: 'KatLang.InternalStepAdmission.runResultM_runState_stepAdmitting' depends on axioms: [propext, Classical.choice, Quot.sound] -/
#guard_msgs (whitespace := lax) in
#print axioms runResultM_runState_stepAdmitting

/-- info: 'KatLang.InternalStepAdmission.stepAdmittingRunResultM_eq' depends on axioms: [propext, Classical.choice, Quot.sound] -/
#guard_msgs (whitespace := lax) in
#print axioms stepAdmittingRunResultM_eq

/-- info: 'KatLang.InternalStepAdmission.Witness.programs_differ' depends on axioms: [propext, Quot.sound] -/
#guard_msgs (whitespace := lax) in
#print axioms Witness.programs_differ

/-- info: 'KatLang.InternalStepAdmission.Witness.refused' depends on axioms: [propext, Classical.choice, Quot.sound] -/
#guard_msgs (whitespace := lax) in
#print axioms Witness.refused

end KatLang.InternalStepAdmission
