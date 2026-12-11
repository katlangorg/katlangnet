import KatLangArityLaws.AliasFieldAdmission

open KatLang KatLang.ValidationFrame KatLang.AliasFieldAdmission KatLang.FormerDeclarationRules

/-!
# E-6: the public admission check refuses the internal materializer

Option 2 adds one refusal to the public admission check of
`lean/KatLang.lean`: `viewAdmittingCheckProgramAdmission` refuses a program that holds the internal materializer
`materializedBuiltin` anywhere (`Expr.holdsInternalMaterializer`) with
`AdmissionViolation.internalMaterializer`, after the host provenance check and before the walk. The
scan matches the builtin, never a name, so an ordinary declaration named `M` is admitted, while a host
binding `M = materializedBuiltin` is refused whether or not anything calls it. The algorithm-level
check `viewAdmittingCheckAlgorithmAdmission`, which no runner calls, is unchanged, and so are the evaluator's own
materializations (`materializeVia`), which allocate their applications after admission.

This module is the FROZEN LAYER of that change:

* **The former definitions** (§ 1): `viewAdmittingCheckProgramAdmission`, `viewAdmittingValidateExplicitParamOutputInvariantExpr`,
  `viewAdmittingWithAdmittedProgram` and `viewAdmittingRunResultM` as they stood at `a02e20c7`, verbatim except for the
  `historical` names of the definitions and of the calls between them.
* **The current check over the former one** (§ 2), for EVERY program: the current check refuses with
  `internalMaterializer` exactly a program whose host provenance is clean and that holds the
  materializer (`newlyRefused`), and is the former check on every other program
  (`checkProgramAdmission_eq_historical`, `historicalCheckProgramAdmission_eq`,
  `checkProgramAdmission_internalMaterializer`).
* **The entry, the prefix and the public run** (§ 3): the former entry returns its check's translated
  outcome and its entry state (`historicalValidate_runState`), and so does the former prefix for every
  run it starts (`historicalWithAdmittedProgram_runState`). From every entry state the current prefix
  and public run return the materializer error and that state when the new diagnostic applies to
  the identified tree. Otherwise they agree with the former computations (`withAdmittedProgram_runState_historical`,
  `runResultM_runState_historical`); outside that diagnostic's domain they are
  equal computations (`historicalValidate_eq`, `historicalWithAdmittedProgram_eq`,
  `historicalRunResultM_eq`).
* **The witness** (§ 4): the raw host call `M([tick()], [3])` with `M` bound to the internal
  materializer is admitted by the former check and refused by the current one (`Witness.checks_differ`).

`TypedAdmission` and `PureAdmission`, the frozen layers of the changes before this one, state their
public-entry and run theorems over the copies of § 1. The kernel checks the equalities; that the
frozen copies are the `a02e20c7` source text is a source comparison.

The current check, entry, prefix and run of §§ 2–4 are the definitions as they stood before the
owner decision of 2026-12-07 (option 2), which made the public admission check apply the alias
declaration field rule (`aliasDeclarationFieldViolation?`) before the materializer refusal:
`AliasFieldAdmission`'s frozen copies `targetOnlyCheckProgramAdmission`,
`targetOnlyValidateExplicitParamOutputInvariantExpr`, `targetOnlyWithAdmittedProgram` and
`targetOnlyRunResultM`. That module proves them equal to the current definitions where the field rule
does not apply (`targetOnlyCheckProgramAdmission_eq`, `targetOnlyValidate_eq`,
`targetOnlyWithAdmittedProgram_eq`, `targetOnlyRunResultM_eq`) and states the current check and run
over them for every program (`checkProgramAdmission_eq_targetOnly`, `runResultM_runState_targetOnly`). Its
prefix and run statements name the prefix and run as they stood before the incoming check of the owner
decision of 2026-12-07 (option 2) on activated host levels (`HostActivationAdmission`), which equal the
current ones on every program that holds no activated host level.
-/

/-! Since the owner decision of 2026-12-10, option B-2, the check this module calls current is the
check of `70429f81`, kept as `viewAdmittingCheckProgramAdmission` with its entries, prefix and run
(`FormerDeclarationRules` § 3): the one declaration rule replaced six of its rules, and no statement
here relates the two. -/

namespace KatLang.MaterializerAdmission

/-! ## 1. The former definitions (`lean/KatLang.lean` at `a02e20c7`) -/

/-- The former `viewAdmittingCheckProgramAdmission`. -/
def historicalCheckProgramAdmission (e : Expr) : Except AdmissionViolation Unit := do
  if let some violation := hostProvenanceViolation? e then
    .error violation
  validateExprTree e [] e.aliasCount

/-- The former `viewAdmittingValidateExplicitParamOutputInvariantExpr`. -/
def historicalValidateExplicitParamOutputInvariantExpr (e : Expr) : EvalM Unit :=
  monadLift ((historicalCheckProgramAdmission e).mapError AdmissionViolation.toError)

/-- The former `viewAdmittingWithAdmittedProgram`. -/
def historicalWithAdmittedProgram {α : Type} (e : Expr) (run : Expr → EvalM α) : EvalM α := do
  let e := (identifyPropertyExpr e).run' 0
  historicalValidateExplicitParamOutputInvariantExpr e
  run e

/-- The former `viewAdmittingRunResultM`. -/
def historicalRunResultM (e : Expr) (rootRows : RootRowInputs := []) : EvalM Result :=
  historicalWithAdmittedProgram e fun e => do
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

/-! ## 2. The current check over the former one -/

/-- Whether the new materializer diagnostic takes precedence. The former semantic walk could accept
    this tree or refuse it for a different violation. -/
def newlyRefused (e : Expr) : Bool :=
  (hostProvenanceViolation? e).isNone && e.holdsInternalMaterializer

/-- The absence of the builtin rules out the materializer diagnostic. -/
theorem newlyRefused_eq_false {e : Expr} (h : e.holdsInternalMaterializer = false) : newlyRefused e = false := by
  unfold newlyRefused; rw [h, Bool.and_false]

/-- For every program, the current check returns the materializer violation when it takes
    precedence and the former outcome otherwise. -/
theorem checkProgramAdmission_eq_historical (e : Expr) :
    targetOnlyCheckProgramAdmission e =
      if newlyRefused e then .error .internalMaterializer else historicalCheckProgramAdmission e := by
  unfold targetOnlyCheckProgramAdmission historicalCheckProgramAdmission newlyRefused
  cases hostProvenanceViolation? e <;> cases e.holdsInternalMaterializer <;> rfl

/-- Outside the materializer diagnostic's domain the two checks have the same outcome. -/
theorem historicalCheckProgramAdmission_eq {e : Expr} (h : newlyRefused e = false) :
    historicalCheckProgramAdmission e = targetOnlyCheckProgramAdmission e := by
  rw [checkProgramAdmission_eq_historical, h]; rfl

/-- **THE EXACT REFUSAL.** With a clean host provenance check, a program that holds the internal
    materializer is refused with `internalMaterializer`, before the walk. -/
theorem checkProgramAdmission_internalMaterializer {e : Expr} (hv : hostProvenanceViolation? e = none)
    (h : e.holdsInternalMaterializer = true) : targetOnlyCheckProgramAdmission e = .error .internalMaterializer := by
  rw [checkProgramAdmission_eq_historical]
  unfold newlyRefused
  rw [hv, h]; rfl

/-! ## 3. The entry, the prefix and the public run -/

/-- The former entry returned its check's translated outcome and its entry state. -/
theorem historicalValidate_runState (e : Expr) (s : EvalState) :
    (historicalValidateExplicitParamOutputInvariantExpr e).runState s =
      ((historicalCheckProgramAdmission e).mapError AdmissionViolation.toError, s) :=
  lift_runState _ _

/-- Outside the materializer diagnostic's domain the two entries are equal. -/
theorem historicalValidate_eq {e : Expr} (h : newlyRefused e = false) :
    historicalValidateExplicitParamOutputInvariantExpr e = targetOnlyValidateExplicitParamOutputInvariantExpr e := by
  unfold historicalValidateExplicitParamOutputInvariantExpr targetOnlyValidateExplicitParamOutputInvariantExpr
  rw [historicalCheckProgramAdmission_eq h]

/-- The former prefix applied the former entry to the identified program, then passed it on. -/
theorem historicalWithAdmittedProgram_split {α : Type} (e : Expr) (run : Expr → EvalM α) :
    historicalWithAdmittedProgram e run =
      historicalValidateExplicitParamOutputInvariantExpr ((identifyPropertyExpr e).run' 0) >>= fun _ =>
        run ((identifyPropertyExpr e).run' 0) := rfl

/-- The former prefix over its check, for every run it starts and every entry state. -/
theorem historicalWithAdmittedProgram_runState {α : Type} (e : Expr) (run : Expr → EvalM α) (s : EvalState) :
    (historicalWithAdmittedProgram e run).runState s =
      match historicalCheckProgramAdmission ((identifyPropertyExpr e).run' 0) with
      | .ok () => (run ((identifyPropertyExpr e).run' 0)).runState s
      | .error v => (.error v.toError, s) := by
  rw [historicalWithAdmittedProgram_split, EvalM.bind_runState, historicalValidate_runState]
  cases historicalCheckProgramAdmission ((identifyPropertyExpr e).run' 0) <;> rfl

/-- For every continuation and entry state, a materializer violation on the identified tree returns
    its error and the entry state. In every other case the two prefixes agree. -/
theorem withAdmittedProgram_runState_historical {α : Type} (e : Expr) (run : Expr → EvalM α) (s : EvalState) :
    (targetOnlyWithAdmittedProgram e run).runState s =
      if newlyRefused ((identifyPropertyExpr e).run' 0) then (.error (.illegalInEval internalMaterializerMessage), s)
      else (historicalWithAdmittedProgram e run).runState s := by
  rw [targetOnlyWithAdmittedProgram_runState, historicalWithAdmittedProgram_runState,
    checkProgramAdmission_eq_historical]
  cases newlyRefused ((identifyPropertyExpr e).run' 0) <;> rfl

/-- The two prefixes are equal outside the materializer diagnostic's domain on the identified tree. -/
theorem historicalWithAdmittedProgram_eq {α : Type} (e : Expr) (run : Expr → EvalM α)
    (h : newlyRefused ((identifyPropertyExpr e).run' 0) = false) :
    historicalWithAdmittedProgram e run = targetOnlyWithAdmittedProgram e run := by
  rw [historicalWithAdmittedProgram_split, targetOnlyWithAdmittedProgram_split, historicalValidate_eq h]

/-- For every root-row input the two public runs are equal computations outside the materializer
    diagnostic's domain on the identified tree. -/
theorem historicalRunResultM_eq (e : Expr) (rootRows : RootRowInputs)
    (h : newlyRefused ((identifyPropertyExpr e).run' 0) = false) :
    historicalRunResultM e rootRows = targetOnlyRunResultM e rootRows := by
  unfold historicalRunResultM targetOnlyRunResultM
  rw [historicalWithAdmittedProgram_eq _ _ h]
  -- The two runs now differ only in their `match` auxiliaries, one per definition.
  rfl

/-- For every program, root-row input and entry state, a materializer violation on the identified
    tree yields its error and the entry state. In every other case the public runs agree. -/
theorem runResultM_runState_historical (e : Expr) (rootRows : RootRowInputs) (s : EvalState) :
    (targetOnlyRunResultM e rootRows).runState s =
      if newlyRefused ((identifyPropertyExpr e).run' 0) then (.error (.illegalInEval internalMaterializerMessage), s)
      else (historicalRunResultM e rootRows).runState s := by
  cases h : newlyRefused ((identifyPropertyExpr e).run' 0)
  · rw [historicalRunResultM_eq e rootRows h]; rfl
  · unfold targetOnlyRunResultM
    rw [withAdmittedProgram_runState_historical, h]; rfl

/-! ## 4. The witness -/

namespace Witness

/-- `M([tick()], [3])` with `M` bound to the internal materializer: the raw host call whose second
    argument is DATA the materializer would read as its path. -/
def program : Expr :=
  .algorithmExpr (.mk none [] [] [{ name := "M", alg := .builtin .materializedBuiltin, isPublic := false }]
    [.call (.resolve "M") [.listLiteral [.call (.resolve "tick") []], .listLiteral [.num 3]]])

private theorem ok_of_toBool {ε : Type} {x : Except ε Unit} (h : x.toBool = true) : x = .ok () := by
  cases x with
  | ok u => rfl
  | error e => cases h

/-- The former check admitted the witness; the current one refuses it with `internalMaterializer`.
    The kernel evaluates the former check, the host provenance check and the scan on the witness. -/
theorem checks_differ :
    historicalCheckProgramAdmission program = .ok () ∧
      targetOnlyCheckProgramAdmission program = .error .internalMaterializer :=
  ⟨ok_of_toBool (by decide +kernel),
    checkProgramAdmission_internalMaterializer (by decide +kernel) (by decide +kernel)⟩

end Witness

/-! ## 5. Axioms -/

/-- info: 'KatLang.MaterializerAdmission.checkProgramAdmission_eq_historical' depends on axioms: [propext, Quot.sound] -/
#guard_msgs (whitespace := lax) in
#print axioms checkProgramAdmission_eq_historical

/-- info: 'KatLang.MaterializerAdmission.runResultM_runState_historical' depends on axioms: [propext, Classical.choice, Quot.sound] -/
#guard_msgs (whitespace := lax) in
#print axioms runResultM_runState_historical

/-- info: 'KatLang.MaterializerAdmission.historicalRunResultM_eq' depends on axioms: [propext, Classical.choice, Quot.sound] -/
#guard_msgs (whitespace := lax) in
#print axioms historicalRunResultM_eq

/-- info: 'KatLang.MaterializerAdmission.Witness.checks_differ' depends on axioms: [propext, Quot.sound] -/
#guard_msgs (whitespace := lax) in
#print axioms Witness.checks_differ

end KatLang.MaterializerAdmission
