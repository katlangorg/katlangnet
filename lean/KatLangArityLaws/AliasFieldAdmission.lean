import KatLangArityLaws.HostActivationAdmission

open KatLang KatLang.ValidationFrame KatLang.HostActivationAdmission KatLang.IdentityCoherenceAdmission KatLang.FormerDeclarationRules

/-!
# E-6: the public admission check applies the alias declaration field rule

The owner decision of 2026-12-07 (option 2) adds one refusal to the public admission check of
`lean/KatLang.lean`: within one declaring scope, two aliases of one declaration identity with one
written target must also agree on their kind (`reference`), their own `open` targets and their own
declarations (`aliasDeclarationFieldViolation?`, FWD-03). `viewAdmittingCheckProgramAdmission` applies the rule
right after the host provenance check, whose written-target rule therefore reports a target conflict
first, and before the refusal of the internal materializer and the walk. The algorithm-level
admission check applies the same field rule before its walk.

This module is the FROZEN LAYER of that change:

* **The former definitions** (§ 1): `viewAdmittingCheckAlgorithmAdmission`, `viewAdmittingValidateExplicitParamOutputInvariant`,
  `viewAdmittingCheckProgramAdmission`, `viewAdmittingValidateExplicitParamOutputInvariantExpr`,
  `viewAdmittingWithAdmittedProgram` and `viewAdmittingRunResultM` as they stood at `2f18f721`, verbatim except for the
  `targetOnly` names of the definitions and of the calls between them.
* **The current check over the former one** (§ 2), for EVERY program: the current check returns the
  field rule's violation exactly when the host provenance check is clean and the rule refuses
  (`fieldRefusal?`), and is the former check on every other program
  (`checkProgramAdmission_eq_targetOnly`, `targetOnlyCheckProgramAdmission_eq`,
  `checkProgramAdmission_fieldConflict`, `fieldRefusal?_eq_none`).
* **The entry, the prefix and the public run** (§ 3): the former entry returns its check's translated
  outcome and its entry state (`targetOnlyValidate_runState`), and so does the former prefix for every
  run it starts (`targetOnlyWithAdmittedProgram_runState`). From every entry state the current prefix
  and public run return the field rule's error and that state when the new diagnostic applies to the
  identified tree. Otherwise they agree with the former computations
  (`withAdmittedProgram_runState_targetOnly`, `runResultM_runState_targetOnly`); outside that
  diagnostic's domain they are equal computations (`targetOnlyValidate_eq`,
  `targetOnlyWithAdmittedProgram_eq`, `targetOnlyRunResultM_eq`).
* **The witness** (§ 4): a host-built level holding a transparent reference `A` and a structural
  forwarding carrier `B` of one declaration with the written target `G` is admitted by the former
  check and refused by the current one. The witness is checked by compiled evaluation (`#guard`):
  the written-target agreement compares `reprStr` text, which the kernel does not reduce.

`MaterializerAdmission`, the frozen layer of the change before this one, states its theorems over the
copies of § 1. The kernel checks the equalities; that the frozen copies are the `2f18f721` source
text is a source comparison.

The current prefix and public run of § 3 are the definitions as they stood before the owner decision
of 2026-12-07 (option 2) on activated host levels, which made the prefix check the program as
received before identification: `HostActivationAdmission`'s frozen copies
`identifiedOnlyWithAdmittedProgram` and `identifiedOnlyRunResultM`. That module proves them equal to
the current definitions on every program that holds no activated host level
(`identifiedOnlyWithAdmittedProgram_eq`, `identifiedOnlyRunResultM_eq`) and states the current prefix
and run over them for every program (`withAdmittedProgram_runState_identifiedOnly`,
`runResultM_runState_identifiedOnly`).

The checks and entries of § 2 and § 3 are the definitions as they stood before the owner decision of
2026-12-07 (option D), which added the declaration identity rules to the public admission check:
`IdentityCoherenceAdmission`'s frozen copies `identityTrustingCheckProgramAdmission`,
`identityTrustingCheckAlgorithmAdmission`, `identityTrustingValidateAlgorithm` and
`identityTrustingValidateExplicitParamOutputInvariantExpr`, which `HostActivationAdmission`'s former
prefix calls. That module states the current check, entry, prefix and run over them for every
program (`checkProgramAdmission_eq_identityTrusting`, `checkAlgorithmAdmission_eq_identityTrusting`,
`validateAlgorithm_runState_identityTrusting`, `withAdmittedProgram_runState_identityTrusting`,
`runResultM_runState_identityTrusting`). The exact refusal `checkProgramAdmission_fieldConflict` and
the witness (§ 4) are stated over the current check and run: the field rule still precedes the
declaration identity rules.
-/

/-! Since the owner decision of 2026-12-10, option B-2, the check this module calls current is the
check of `70429f81`, kept as `viewAdmittingCheckProgramAdmission` with its entries, prefix and run
(`FormerDeclarationRules` § 3): the one declaration rule replaced six of its rules, and no statement
here relates the two. -/

namespace KatLang.AliasFieldAdmission

/-! ## 1. The former definitions (`lean/KatLang.lean` at `2f18f721`) -/

/-- The former admission check of an algorithm tree. -/
def targetOnlyCheckAlgorithmAdmission (a : Algorithm) (name : Ident := "conditional") : Except AdmissionViolation Unit := do
  if let some violation := hostProvenanceViolation? (.algorithmExpr a) then
    .error violation
  validateAlgorithmTree a name [] a.aliasCount

/-- The former algorithm admission entry. -/
def targetOnlyValidateAlgorithm (a : Algorithm) (name : Ident := "conditional") : EvalM Unit :=
  monadLift ((targetOnlyCheckAlgorithmAdmission a name).mapError AdmissionViolation.toError)

/-- The former `viewAdmittingCheckProgramAdmission`. -/
def targetOnlyCheckProgramAdmission (e : Expr) : Except AdmissionViolation Unit := do
  if let some violation := hostProvenanceViolation? e then
    .error violation
  if e.holdsInternalMaterializer then
    .error .internalMaterializer
  validateExprTree e [] e.aliasCount

/-- The former `viewAdmittingValidateExplicitParamOutputInvariantExpr`. -/
def targetOnlyValidateExplicitParamOutputInvariantExpr (e : Expr) : EvalM Unit :=
  monadLift ((targetOnlyCheckProgramAdmission e).mapError AdmissionViolation.toError)

/-- The former `viewAdmittingWithAdmittedProgram`. -/
def targetOnlyWithAdmittedProgram {α : Type} (e : Expr) (run : Expr → EvalM α) : EvalM α := do
  let e := (identifyPropertyExpr e).run' 0
  targetOnlyValidateExplicitParamOutputInvariantExpr e
  run e

/-- The former `viewAdmittingRunResultM`. -/
def targetOnlyRunResultM (e : Expr) (rootRows : RootRowInputs := []) : EvalM Result :=
  targetOnlyWithAdmittedProgram e fun e => do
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

/-- The new diagnostic, where it takes precedence: the field rule's violation of a program whose
    host provenance check is clean. The former check could accept this tree or refuse it for a
    later violation (the internal materializer, the walk). -/
def fieldRefusal? (e : Expr) : Option AdmissionViolation :=
  if (hostProvenanceViolation? e).isSome then none else aliasDeclarationFieldViolation? e

/-- No field conflict rules out the new diagnostic. -/
theorem fieldRefusal?_eq_none {e : Expr} (h : aliasDeclarationFieldConflictExpr? e = none) :
    fieldRefusal? e = none := by
  unfold fieldRefusal? aliasDeclarationFieldViolation?
  rw [h]; split <;> rfl

/-- The new diagnostic is always a field conflict, reported with its alias's target. -/
theorem fieldRefusal?_some {e : Expr} {v : AdmissionViolation} (h : fieldRefusal? e = some v) :
    hostProvenanceViolation? e = none ∧ ∃ target field,
      aliasDeclarationFieldConflictExpr? e = some (target, field) ∧
        v = .aliasDeclarationFieldConflict (aliasDeclarationTargetName target) field := by
  unfold fieldRefusal? aliasDeclarationFieldViolation? at h
  cases hv : hostProvenanceViolation? e with
  | some w => rw [hv] at h; cases h
  | none =>
    rw [hv] at h
    cases hc : aliasDeclarationFieldConflictExpr? e with
    | none => rw [hc] at h; cases h
    | some pair =>
      rw [hc] at h
      cases h
      exact ⟨rfl, pair.1, pair.2, rfl, rfl⟩

/-- For every program, the current check returns the field rule's violation when it takes
    precedence and the former outcome otherwise. -/
theorem checkProgramAdmission_eq_targetOnly (e : Expr) :
    identityTrustingCheckProgramAdmission e =
      match fieldRefusal? e with
      | some v => .error v
      | none => targetOnlyCheckProgramAdmission e := by
  unfold identityTrustingCheckProgramAdmission targetOnlyCheckProgramAdmission fieldRefusal?
  cases hostProvenanceViolation? e <;> cases aliasDeclarationFieldViolation? e <;> rfl

/-- Outside the field rule's domain the two checks have the same outcome. -/
theorem targetOnlyCheckProgramAdmission_eq {e : Expr} (h : fieldRefusal? e = none) :
    targetOnlyCheckProgramAdmission e = identityTrustingCheckProgramAdmission e := by
  rw [checkProgramAdmission_eq_targetOnly, h]

/-- The algorithm-level check adds exactly the same field refusal. -/
theorem checkAlgorithmAdmission_eq_targetOnly (a : Algorithm) (name : Ident) :
    identityTrustingCheckAlgorithmAdmission a name =
      match fieldRefusal? (.algorithmExpr a) with
      | some v => .error v
      | none => targetOnlyCheckAlgorithmAdmission a name := by
  unfold identityTrustingCheckAlgorithmAdmission targetOnlyCheckAlgorithmAdmission fieldRefusal?
  cases hostProvenanceViolation? (.algorithmExpr a) <;> cases aliasDeclarationFieldViolation? (.algorithmExpr a) <;> rfl

/-- The algorithm entry returns exactly the translated check and the original state. -/
theorem validateAlgorithm_runState_targetOnly (a : Algorithm) (name : Ident) (s : EvalState) :
    (identityTrustingValidateAlgorithm a name).runState s =
      match fieldRefusal? (.algorithmExpr a) with
      | some v => (.error v.toError, s)
      | none => (targetOnlyValidateAlgorithm a name).runState s := by
  rw [identityTrustingValidateAlgorithm_runState, checkAlgorithmAdmission_eq_targetOnly]
  cases fieldRefusal? (.algorithmExpr a) with
  | none => exact (lift_runState _ _).symm
  | some _ => rfl

/-- **THE EXACT REFUSAL.** With a clean host provenance check, a program whose field rule refuses is
    refused with that violation, before the materializer refusal and the walk. -/
theorem checkProgramAdmission_fieldConflict {e : Expr} {v : AdmissionViolation}
    (hv : hostProvenanceViolation? e = none) (h : aliasDeclarationFieldViolation? e = some v) :
    viewAdmittingCheckProgramAdmission e = .error v := by
  unfold viewAdmittingCheckProgramAdmission
  rw [hv, h]
  rfl

/-! ## 3. The entry, the prefix and the public run -/

/-- The former entry returned its check's translated outcome and its entry state. -/
theorem targetOnlyValidate_runState (e : Expr) (s : EvalState) :
    (targetOnlyValidateExplicitParamOutputInvariantExpr e).runState s =
      ((targetOnlyCheckProgramAdmission e).mapError AdmissionViolation.toError, s) :=
  lift_runState _ _

/-- Outside the field rule's domain the two entries are equal. -/
theorem targetOnlyValidate_eq {e : Expr} (h : fieldRefusal? e = none) :
    targetOnlyValidateExplicitParamOutputInvariantExpr e = identityTrustingValidateExplicitParamOutputInvariantExpr e := by
  unfold targetOnlyValidateExplicitParamOutputInvariantExpr identityTrustingValidateExplicitParamOutputInvariantExpr
  rw [targetOnlyCheckProgramAdmission_eq h]

/-- The former prefix applied the former entry to the identified program, then passed it on. -/
theorem targetOnlyWithAdmittedProgram_split {α : Type} (e : Expr) (run : Expr → EvalM α) :
    targetOnlyWithAdmittedProgram e run =
      targetOnlyValidateExplicitParamOutputInvariantExpr ((identifyPropertyExpr e).run' 0) >>= fun _ =>
        run ((identifyPropertyExpr e).run' 0) := rfl

/-- The former prefix over its check, for every run it starts and every entry state. -/
theorem targetOnlyWithAdmittedProgram_runState {α : Type} (e : Expr) (run : Expr → EvalM α) (s : EvalState) :
    (targetOnlyWithAdmittedProgram e run).runState s =
      match targetOnlyCheckProgramAdmission ((identifyPropertyExpr e).run' 0) with
      | .ok () => (run ((identifyPropertyExpr e).run' 0)).runState s
      | .error v => (.error v.toError, s) := by
  rw [targetOnlyWithAdmittedProgram_split, EvalM.bind_runState, targetOnlyValidate_runState]
  cases targetOnlyCheckProgramAdmission ((identifyPropertyExpr e).run' 0) <;> rfl

/-- For every continuation and entry state, a field rule violation on the identified tree returns
    its error and the entry state. In every other case the two prefixes agree. -/
theorem withAdmittedProgram_runState_targetOnly {α : Type} (e : Expr) (run : Expr → EvalM α) (s : EvalState) :
    (identifiedOnlyWithAdmittedProgram e run).runState s =
      match fieldRefusal? ((identifyPropertyExpr e).run' 0) with
      | some v => (.error v.toError, s)
      | none => (targetOnlyWithAdmittedProgram e run).runState s := by
  rw [identifiedOnlyWithAdmittedProgram_runState, targetOnlyWithAdmittedProgram_runState,
    checkProgramAdmission_eq_targetOnly]
  cases fieldRefusal? ((identifyPropertyExpr e).run' 0) <;> rfl

/-- The two prefixes are equal outside the field rule's domain on the identified tree. -/
theorem targetOnlyWithAdmittedProgram_eq {α : Type} (e : Expr) (run : Expr → EvalM α)
    (h : fieldRefusal? ((identifyPropertyExpr e).run' 0) = none) :
    targetOnlyWithAdmittedProgram e run = identifiedOnlyWithAdmittedProgram e run := by
  rw [targetOnlyWithAdmittedProgram_split, identifiedOnlyWithAdmittedProgram_split, targetOnlyValidate_eq h]

/-- For every root-row input the two public runs are equal computations outside the field rule's
    domain on the identified tree. -/
theorem targetOnlyRunResultM_eq (e : Expr) (rootRows : RootRowInputs)
    (h : fieldRefusal? ((identifyPropertyExpr e).run' 0) = none) :
    targetOnlyRunResultM e rootRows = identifiedOnlyRunResultM e rootRows := by
  unfold targetOnlyRunResultM identifiedOnlyRunResultM
  rw [targetOnlyWithAdmittedProgram_eq _ _ h]
  -- The two runs now differ only in their `match` auxiliaries, one per definition.
  rfl

/-- For every program, root-row input and entry state, a field rule violation on the identified
    tree yields its error and the entry state. In every other case the public runs agree. -/
theorem runResultM_runState_targetOnly (e : Expr) (rootRows : RootRowInputs) (s : EvalState) :
    (identifiedOnlyRunResultM e rootRows).runState s =
      match fieldRefusal? ((identifyPropertyExpr e).run' 0) with
      | some v => (.error v.toError, s)
      | none => (targetOnlyRunResultM e rootRows).runState s := by
  cases h : fieldRefusal? ((identifyPropertyExpr e).run' 0) with
  | none => rw [targetOnlyRunResultM_eq e rootRows h]
  | some v =>
    unfold identifiedOnlyRunResultM
    rw [withAdmittedProgram_runState_targetOnly, h]

/-! ## 4. The witness -/

namespace Witness

/-- The shared target `G`, whose public member is `X = 1`. -/
def target : Algorithm :=
  .mk none [] [] [{ name := "X", alg := .mk none [] [] [] [.num 1], isPublic := true }] [.num 0]

/-- The transparent reference `A = G` of declaration 7: `A.X` reads `X` among `G`'s members. -/
def reference : Algorithm := .alias none [] [] (.resolve "G") (some (.shared 7))

/-- The same declaration with the same written target, switched into a structural forwarding
    carrier: `B.X` reads `X` among the carrier's own declarations, and it has none. -/
def carrier : Algorithm := .alias none [] [] (.resolve "G") (some (.shared 7)) false

/-- One declaring level holding `G`, `A` and `B`, reading `A.X` and `B.X`. -/
def program : Expr :=
  .algorithmExpr (.mk none [] []
    [{ name := "G", alg := target, isPublic := false }, { name := "A", alg := reference, isPublic := false },
      { name := "B", alg := carrier, isPublic := false }]
    [.dotMember (.resolve "A") "X" (.resolve "X") none, .dotMember (.resolve "B") "X" (.resolve "X") none])

/-- The identified witness, which both checks are given. -/
def identified : Expr := (identifyPropertyExpr program).run' 0

-- The former check admitted the witness; the current one refuses it, the first occurrence
-- being the transparent reference.
#guard reprStr (targetOnlyCheckProgramAdmission identified) == reprStr (Except.ok () : Except AdmissionViolation Unit)
#guard reprStr (viewAdmittingCheckProgramAdmission identified) ==
  reprStr (Except.error (.aliasDeclarationFieldConflict "G" (.kind true)) : Except AdmissionViolation Unit)
#guard reprStr (fieldRefusal? identified) ==
  reprStr (some (AdmissionViolation.aliasDeclarationFieldConflict "G" (.kind true)))
#guard match identified with
  | .algorithmExpr a =>
      (targetOnlyCheckAlgorithmAdmission a).isOk &&
      reprStr (viewAdmittingCheckAlgorithmAdmission a) ==
        reprStr (Except.error (.aliasDeclarationFieldConflict "G" (.kind true)) : Except AdmissionViolation Unit)
  | _ => false

-- The former run evaluated it and failed in the carrier's member read; the current run refuses it
-- at admission with the field rule's diagnostic.
#guard match (targetOnlyRunResultM program).run EvalState.empty with
  | .error err => ((reprStr err).splitOn "unknownName \"X\"").length > 1
  | .ok _ => false
#guard reprStr (runResult program) ==
  reprStr (Except.error (.illegalInEval (aliasDeclarationFieldConflictMessage "G" (.kind true))) : Except Error Result)

end Witness

/-! ## 5. Axioms -/

/-- info: 'KatLang.AliasFieldAdmission.checkProgramAdmission_eq_targetOnly' depends on axioms: [propext, Quot.sound] -/
#guard_msgs (whitespace := lax) in
#print axioms checkProgramAdmission_eq_targetOnly

/-- info: 'KatLang.AliasFieldAdmission.runResultM_runState_targetOnly' depends on axioms: [propext, Classical.choice, Quot.sound] -/
#guard_msgs (whitespace := lax) in
#print axioms runResultM_runState_targetOnly

/-- info: 'KatLang.AliasFieldAdmission.targetOnlyRunResultM_eq' depends on axioms: [propext, Classical.choice, Quot.sound] -/
#guard_msgs (whitespace := lax) in
#print axioms targetOnlyRunResultM_eq

/-- info: 'KatLang.AliasFieldAdmission.fieldRefusal?_some' depends on axioms: [propext, Quot.sound] -/
#guard_msgs (whitespace := lax) in
#print axioms fieldRefusal?_some

end KatLang.AliasFieldAdmission
