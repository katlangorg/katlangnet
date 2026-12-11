import KatLangArityLaws.DuplicateNameAdmission

open KatLang KatLang.ValidationFrame KatLang.DuplicateNameAdmission KatLang.FormerDeclarationRules

/-!
# E-6: the public admission check applies the declaration structure rules

The owner decision of 2026-12-08 (option 4) adds one step to the public admission check of
`lean/KatLang.lean`: right after the internal step rule, `viewAdmittingCheckProgramAdmission` and
`viewAdmittingCheckAlgorithmAdmission` refuse a tree whose written declaration structure disagrees with its
declaration identities (`declarationStructureViolation?`). First THE OWNER VIEW OPEN RULE: an owner view
identifies one ordered list of written `open` targets, so two occurrences of one owner declaration whose
open lists are distinguishably different must carry distinct view tokens (`ownerOpensViolation?`,
`AdmissionViolation.ownerOpensConflict`). Then THE ALGORITHM BODY RULE: one standalone algorithm
declaration identifies one written body, its kind and its parameter patterns and output rows or its
branches (`algorithmBodyViolation?`, `AdmissionViolation.algorithmBodyConflict`). Both compare written
data; neither evaluates anything. The host provenance check, the alias declaration rules, the
declaration identity rules, the internal step rule, the walk, the incoming check and identification are
unchanged.

This module is the FROZEN LAYER of that change:

* **The former definitions** (§ 1): `viewAdmittingCheckAlgorithmAdmission`, `viewAdmittingValidateExplicitParamOutputInvariant`,
  `viewAdmittingCheckProgramAdmission`, `viewAdmittingValidateExplicitParamOutputInvariantExpr`, `viewAdmittingWithAdmittedProgram` and
  `viewAdmittingRunResultM` as they stood at `a2bd9e1c`, verbatim except for the `structureTrusting` names of the
  definitions and of the calls between them. The checks they call are unchanged and not copied.
* **The current checks over the former ones** (§ 2), for EVERY program and algorithm: the current check
  returns the declaration structure violation exactly when the host provenance check, the alias
  declaration field rule, the declaration identity rules and the internal step rule are clean and a
  declaration structure rule refuses (`structureRefusal?`), and is the former check on every other tree
  (`checkProgramAdmission_eq_structureTrusting`, `structureTrustingCheckProgramAdmission_eq`,
  `checkAlgorithmAdmission_eq_structureTrusting`, `validateAlgorithm_runState_structureTrusting`). The
  exact refusals are `checkProgramAdmission_declarationStructure` and
  `checkAlgorithmAdmission_declarationStructure`; the violation is the owner view open conflict when
  that rule refuses and otherwise the algorithm body conflict with the first differing part
  (`declarationStructureViolation?_some`, `structureRefusal?_some`, `structureRefusal?_eq_none`).
* **The entry, the prefix and the public run** (§ 3): the former entry returns its check's translated
  outcome and its entry state (`structureTrustingValidate_runState`), and the former prefix splits over
  the former admission of the received program for every run it starts
  (`structureTrustingWithAdmittedProgram_runState`). From every entry state, the current prefix and
  public run return the declaration structure error and that state when the new diagnostic applies to a
  received program with no activated host level (`receivedStructureRefusal?`). Otherwise they agree with
  the former computations (`withAdmittedProgram_runState_structureTrusting`,
  `runResultM_runState_structureTrusting`); outside that diagnostic's domain they are equal computations
  (`structureTrustingValidate_eq`, `structureTrustingWithAdmittedProgram_eq`,
  `structureTrustingRunResultM_eq`).
* **The witnesses** (§ 4), checked by compiled evaluation (`#guard`): the rules compare `reprStr` text,
  which the kernel does not reduce. The open list witness (`opensProgram`) has two views `G`
  and `H` of one owner declaration that read `X` through `L` (10) and through `R` (20); the body witness
  (`bodyProgram`) has an algorithm returning 10 and one returning 20. The former run returned `(10, 20)`
  for every witness, whatever its identities said. The current run keeps `(10, 20)` for distinct view
  tokens and for fresh declarations and `(10, 10)` for one body under one declaration. It refuses, from
  the entry state, a view token or an unmarked declaration that presents two open lists and a
  declaration that holds two bodies; the former admission check admitted both.

`InternalStepAdmission`, the frozen layer of the change before this one, states its check, entry,
prefix and run theorems over the definitions of § 1. The kernel checks the equalities; that the frozen
copies are the `a2bd9e1c` source text is a source comparison.

The owner decision of 2026-12-10 (option A-1) then added the duplicate name rule to both admission
checks, after these rules (`DuplicateNameAdmission`). The nine theorems of §§ 2–3 that related the
copies of § 1 to the current checks, entries, prefix and run are stated over that module's frozen
copies, with the same meaning as before: `checkProgramAdmission_eq_structureTrusting`,
`structureTrustingCheckProgramAdmission_eq`, `checkAlgorithmAdmission_eq_structureTrusting`,
`validateAlgorithm_runState_structureTrusting`, `structureTrustingValidate_eq`,
`withAdmittedProgram_runState_structureTrusting`, `structureTrustingWithAdmittedProgram_eq`,
`structureTrustingRunResultM_eq` and `runResultM_runState_structureTrusting` name
`duplicateAdmittingCheckProgramAdmission`, `duplicateAdmittingCheckAlgorithmAdmission`,
`duplicateAdmittingValidateAlgorithm`, `duplicateAdmittingValidateExplicitParamOutputInvariantExpr`,
`duplicateAdmittingWithAdmittedProgram` and `duplicateAdmittingRunResultM`. That module states the
current checks, entries, prefix and run over those copies for every program and algorithm. The exact
refusals `checkProgramAdmission_declarationStructure` and `checkAlgorithmAdmission_declarationStructure`,
which the duplicate name rule leaves true, and the witnesses (§ 4), whose trees declare each name once
per level, are stated over the current definitions.
-/

/-! Since the owner decision of 2026-12-10, option B-2, the check this module calls current is the
check of `70429f81`, kept as `viewAdmittingCheckProgramAdmission` with its entries, prefix and run
(`FormerDeclarationRules` § 3): the one declaration rule replaced six of its rules, and no statement
here relates the two. -/

namespace KatLang.DeclarationStructureAdmission

/-! ## 1. The former definitions (`lean/KatLang.lean` at `a2bd9e1c`) -/

/-- The former admission check of an algorithm tree. -/
def structureTrustingCheckAlgorithmAdmission (a : Algorithm) (name : Ident := "conditional") : Except AdmissionViolation Unit := do
  if let some violation := hostProvenanceViolation? (.algorithmExpr a) then
    .error violation
  if let some violation := aliasDeclarationFieldViolation? (.algorithmExpr a) then
    .error violation
  if let some violation := declarationIdentityViolation? (.algorithmExpr a) then
    .error violation
  if let some violation := internalStepViolation? (.algorithmExpr a) then
    .error violation
  validateAlgorithmTree a name [] a.aliasCount

/-- The former algorithm admission entry. -/
def structureTrustingValidateAlgorithm (a : Algorithm) (name : Ident := "conditional") : EvalM Unit :=
  monadLift ((structureTrustingCheckAlgorithmAdmission a name).mapError AdmissionViolation.toError)

/-- The former `viewAdmittingCheckProgramAdmission`. -/
def structureTrustingCheckProgramAdmission (e : Expr) : Except AdmissionViolation Unit := do
  if let some violation := hostProvenanceViolation? e then
    .error violation
  if let some violation := aliasDeclarationFieldViolation? e then
    .error violation
  if let some violation := declarationIdentityViolation? e then
    .error violation
  if let some violation := internalStepViolation? e then
    .error violation
  validateExprTree e [] e.aliasCount

/-- The former `viewAdmittingValidateExplicitParamOutputInvariantExpr`. -/
def structureTrustingValidateExplicitParamOutputInvariantExpr (e : Expr) : EvalM Unit :=
  monadLift ((structureTrustingCheckProgramAdmission e).mapError AdmissionViolation.toError)

/-- The former `viewAdmittingWithAdmittedProgram`. -/
def structureTrustingWithAdmittedProgram {α : Type} (e : Expr) (run : Expr → EvalM α) : EvalM α := do
  validateIncomingProgram e
  let e := (identifyPropertyExpr e).run' 0
  structureTrustingValidateExplicitParamOutputInvariantExpr e
  run e

/-- The former `viewAdmittingRunResultM`. -/
def structureTrustingRunResultM (e : Expr) (rootRows : RootRowInputs := []) : EvalM Result :=
  structureTrustingWithAdmittedProgram e fun e => do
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

/-- The rules' violation is the owner view open conflict, with the owner declaration, when the owner
    view open rule refuses, and otherwise the algorithm body conflict, with the first part of the body
    that differs. -/
theorem declarationStructureViolation?_some {e : Expr} {v : AdmissionViolation}
    (h : declarationStructureViolation? e = some v) :
    (∃ owner, ownerOpensConflictIn? (structureOccurrencesExpr e) = some owner ∧
        v = .ownerOpensConflict owner.label) ∨
      (ownerOpensConflictIn? (structureOccurrencesExpr e) = none ∧ ∃ field,
        algorithmBodyConflictIn? (structureOccurrencesExpr e) = some field ∧
          v = .algorithmBodyConflict field) := by
  unfold declarationStructureViolation? ownerOpensViolation? algorithmBodyViolation? at h
  cases ho : ownerOpensConflictIn? (structureOccurrencesExpr e) with
  | some owner =>
    rw [ho] at h
    cases h
    exact Or.inl ⟨owner, rfl, rfl⟩
  | none =>
    rw [ho] at h
    cases hb : algorithmBodyConflictIn? (structureOccurrencesExpr e) with
    | none => rw [hb] at h; cases h
    | some field =>
      rw [hb] at h
      cases h
      exact Or.inr ⟨rfl, field, rfl, rfl⟩

/-- The new diagnostic, where it takes precedence: the declaration structure violation of a tree whose
    host provenance check, alias declaration field rule, declaration identity rules and internal step
    rule are clean. The former check could accept this tree or refuse it in the walk. -/
def structureRefusal? (e : Expr) : Option AdmissionViolation :=
  if (hostProvenanceViolation? e).isSome then none
  else if (aliasDeclarationFieldViolation? e).isSome then none
  else if (declarationIdentityViolation? e).isSome then none
  else if (internalStepViolation? e).isSome then none
  else declarationStructureViolation? e

/-- A tree that breaks no declaration structure rule rules out the new diagnostic. -/
theorem structureRefusal?_eq_none {e : Expr} (h : declarationStructureViolation? e = none) :
    structureRefusal? e = none := by
  unfold structureRefusal?
  simp only [h, ite_self]

/-- The new diagnostic is the declaration structure violation of a tree whose earlier rules are clean. -/
theorem structureRefusal?_some {e : Expr} {v : AdmissionViolation} (h : structureRefusal? e = some v) :
    hostProvenanceViolation? e = none ∧ aliasDeclarationFieldViolation? e = none ∧
      declarationIdentityViolation? e = none ∧ internalStepViolation? e = none ∧
      declarationStructureViolation? e = some v := by
  unfold structureRefusal? at h
  cases hv : hostProvenanceViolation? e with
  | some w => rw [hv] at h; cases h
  | none =>
    cases hf : aliasDeclarationFieldViolation? e with
    | some w => rw [hv, hf] at h; cases h
    | none =>
      cases hd : declarationIdentityViolation? e with
      | some w => rw [hv, hf, hd] at h; cases h
      | none =>
        cases hs : internalStepViolation? e with
        | some w => rw [hv, hf, hd, hs] at h; cases h
        | none =>
          rw [hv, hf, hd, hs] at h
          simp only [Option.isSome_none, Bool.false_eq_true, ↓reduceIte] at h
          exact ⟨rfl, rfl, rfl, rfl, h⟩

/-- For every program, the check before the duplicate name rule (`DuplicateNameAdmission`) returns the
    declaration structure violation when it takes precedence and the former outcome otherwise. -/
theorem checkProgramAdmission_eq_structureTrusting (e : Expr) :
    duplicateAdmittingCheckProgramAdmission e =
      match structureRefusal? e with
      | some v => .error v
      | none => structureTrustingCheckProgramAdmission e := by
  unfold duplicateAdmittingCheckProgramAdmission structureTrustingCheckProgramAdmission structureRefusal?
  cases hostProvenanceViolation? e <;> cases aliasDeclarationFieldViolation? e <;>
    cases declarationIdentityViolation? e <;> cases internalStepViolation? e <;>
    cases declarationStructureViolation? e <;> rfl

/-- Outside the declaration structure rules' domain the two program checks have the same outcome. -/
theorem structureTrustingCheckProgramAdmission_eq {e : Expr} (h : structureRefusal? e = none) :
    structureTrustingCheckProgramAdmission e = duplicateAdmittingCheckProgramAdmission e := by
  rw [checkProgramAdmission_eq_structureTrusting, h]

/-- **THE EXACT REFUSAL.** With a clean host provenance check, a clean alias declaration field rule,
    coherent declaration identities and no internal step, a program that breaks a declaration structure
    rule is refused with that rule's violation, before the walk. -/
theorem checkProgramAdmission_declarationStructure {e : Expr} {v : AdmissionViolation}
    (hv : hostProvenanceViolation? e = none) (hf : aliasDeclarationFieldViolation? e = none)
    (hd : declarationIdentityViolation? e = none) (hs : internalStepViolation? e = none)
    (h : declarationStructureViolation? e = some v) :
    viewAdmittingCheckProgramAdmission e = .error v := by
  unfold viewAdmittingCheckProgramAdmission
  rw [hv, hf, hd, hs, h]; rfl

/-- The algorithm-level check before the duplicate name rule adds the same refusal. -/
theorem checkAlgorithmAdmission_eq_structureTrusting (a : Algorithm) (name : Ident) :
    duplicateAdmittingCheckAlgorithmAdmission a name =
      match structureRefusal? (.algorithmExpr a) with
      | some v => .error v
      | none => structureTrustingCheckAlgorithmAdmission a name := by
  unfold duplicateAdmittingCheckAlgorithmAdmission structureTrustingCheckAlgorithmAdmission structureRefusal?
  cases hostProvenanceViolation? (.algorithmExpr a) <;> cases aliasDeclarationFieldViolation? (.algorithmExpr a) <;>
    cases declarationIdentityViolation? (.algorithmExpr a) <;> cases internalStepViolation? (.algorithmExpr a) <;>
    cases declarationStructureViolation? (.algorithmExpr a) <;> rfl

/-- **THE EXACT ALGORITHM-LEVEL REFUSAL.** The algorithm-level check refuses an algorithm that breaks a
    declaration structure rule with that rule's violation, under the same conditions. -/
theorem checkAlgorithmAdmission_declarationStructure {a : Algorithm} {v : AdmissionViolation} (name : Ident)
    (hv : hostProvenanceViolation? (.algorithmExpr a) = none)
    (hf : aliasDeclarationFieldViolation? (.algorithmExpr a) = none)
    (hd : declarationIdentityViolation? (.algorithmExpr a) = none)
    (hs : internalStepViolation? (.algorithmExpr a) = none)
    (h : declarationStructureViolation? (.algorithmExpr a) = some v) :
    viewAdmittingCheckAlgorithmAdmission a name = .error v := by
  unfold viewAdmittingCheckAlgorithmAdmission
  rw [hv, hf, hd, hs, h]; rfl

/-- The former algorithm entry returned its check's translated outcome and its entry state. -/
theorem structureTrustingValidateAlgorithm_runState (a : Algorithm) (name : Ident) (s : EvalState) :
    (structureTrustingValidateAlgorithm a name).runState s =
      ((structureTrustingCheckAlgorithmAdmission a name).mapError AdmissionViolation.toError, s) :=
  lift_runState _ _

/-- The algorithm entry before the duplicate name rule returns exactly the translated check and the
    original state. -/
theorem validateAlgorithm_runState_structureTrusting (a : Algorithm) (name : Ident) (s : EvalState) :
    (duplicateAdmittingValidateAlgorithm a name).runState s =
      match structureRefusal? (.algorithmExpr a) with
      | some v => (.error v.toError, s)
      | none => (structureTrustingValidateAlgorithm a name).runState s := by
  rw [duplicateAdmittingValidateAlgorithm_runState, checkAlgorithmAdmission_eq_structureTrusting]
  cases structureRefusal? (.algorithmExpr a) with
  | none => exact (lift_runState _ _).symm
  | some _ => rfl

/-! ## 3. The entry, the prefix and the public run -/

/-- The former entry returned its check's translated outcome and its entry state. -/
theorem structureTrustingValidate_runState (e : Expr) (s : EvalState) :
    (structureTrustingValidateExplicitParamOutputInvariantExpr e).runState s =
      ((structureTrustingCheckProgramAdmission e).mapError AdmissionViolation.toError, s) :=
  lift_runState _ _

/-- Outside the declaration structure rules' domain the two entries are equal. -/
theorem structureTrustingValidate_eq {e : Expr} (h : structureRefusal? e = none) :
    structureTrustingValidateExplicitParamOutputInvariantExpr e =
      duplicateAdmittingValidateExplicitParamOutputInvariantExpr e := by
  unfold structureTrustingValidateExplicitParamOutputInvariantExpr duplicateAdmittingValidateExplicitParamOutputInvariantExpr
  rw [structureTrustingCheckProgramAdmission_eq h]

/-- The former admission of a received program: the incoming check of the tree as received, then the
    former public admission check of the identified tree. -/
def structureTrustingAdmitReceived (e : Expr) : Except AdmissionViolation Unit := do
  checkIncomingProgram e
  structureTrustingCheckProgramAdmission ((identifyPropertyExpr e).run' 0)

theorem structureTrustingAdmitReceived_of_clean {e : Expr} (h : e.holdsActivatedHostLevel = false) :
    structureTrustingAdmitReceived e = structureTrustingCheckProgramAdmission ((identifyPropertyExpr e).run' 0) := by
  unfold structureTrustingAdmitReceived checkIncomingProgram
  rw [h]
  rfl

theorem structureTrustingAdmitReceived_of_activated {e : Expr} (h : e.holdsActivatedHostLevel = true) :
    structureTrustingAdmitReceived e = .error .hostMisplaced := by
  unfold structureTrustingAdmitReceived checkIncomingProgram
  rw [h]
  rfl

/-- The former prefix applied the incoming entry to the program as received and the former entry to
    the identified program, then passed it on. -/
theorem structureTrustingWithAdmittedProgram_split {α : Type} (e : Expr) (run : Expr → EvalM α) :
    structureTrustingWithAdmittedProgram e run =
      validateIncomingProgram e >>= fun _ =>
        structureTrustingValidateExplicitParamOutputInvariantExpr ((identifyPropertyExpr e).run' 0) >>= fun _ =>
          run ((identifyPropertyExpr e).run' 0) := rfl

/-- The former prefix over the former admission of the received program, for every run it starts and
    every entry state. -/
theorem structureTrustingWithAdmittedProgram_runState {α : Type} (e : Expr) (run : Expr → EvalM α)
    (s : EvalState) :
    (structureTrustingWithAdmittedProgram e run).runState s =
      match structureTrustingAdmitReceived e with
      | .ok () => (run ((identifyPropertyExpr e).run' 0)).runState s
      | .error v => (.error v.toError, s) := by
  rw [structureTrustingWithAdmittedProgram_split, EvalM.bind_runState, validateIncoming_runState]
  unfold structureTrustingAdmitReceived
  cases checkIncomingProgram e with
  | error v => rfl
  | ok u =>
    cases u
    show (structureTrustingValidateExplicitParamOutputInvariantExpr _ >>= _).runState s = _
    rw [EvalM.bind_runState, structureTrustingValidate_runState]
    cases structureTrustingCheckProgramAdmission ((identifyPropertyExpr e).run' 0) <;> rfl

/-- The new diagnostic of a received program: none when the incoming check refuses it (both prefixes
    then report the misplaced token), and otherwise that of its identified tree. -/
def receivedStructureRefusal? (e : Expr) : Option AdmissionViolation :=
  match e.holdsActivatedHostLevel with
  | true => none
  | false => structureRefusal? ((identifyPropertyExpr e).run' 0)

/-- For every continuation and entry state, a declaration structure violation of a received program
    with no activated host level returns its error and the entry state. In every other case the two
    prefixes agree. -/
theorem withAdmittedProgram_runState_structureTrusting {α : Type} (e : Expr) (run : Expr → EvalM α)
    (s : EvalState) :
    (duplicateAdmittingWithAdmittedProgram e run).runState s =
      match receivedStructureRefusal? e with
      | some v => (.error v.toError, s)
      | none => (structureTrustingWithAdmittedProgram e run).runState s := by
  rw [duplicateAdmittingWithAdmittedProgram_runState, structureTrustingWithAdmittedProgram_runState]
  unfold receivedStructureRefusal?
  cases h : e.holdsActivatedHostLevel with
  | true =>
    rw [duplicateAdmittingAdmitReceived_of_activated h, structureTrustingAdmitReceived_of_activated h]
  | false =>
    rw [duplicateAdmittingAdmitReceived_of_clean h, structureTrustingAdmitReceived_of_clean h,
      checkProgramAdmission_eq_structureTrusting]
    cases structureRefusal? ((identifyPropertyExpr e).run' 0) <;> rfl

/-- The two prefixes are equal outside the declaration structure rules' domain on the received
    program. -/
theorem structureTrustingWithAdmittedProgram_eq {α : Type} (e : Expr) (run : Expr → EvalM α)
    (h : receivedStructureRefusal? e = none) :
    structureTrustingWithAdmittedProgram e run = duplicateAdmittingWithAdmittedProgram e run :=
  EvalM.ext fun s => by rw [withAdmittedProgram_runState_structureTrusting, h]

/-- For every root-row input the two public runs are equal computations outside the declaration
    structure rules' domain on the received program. -/
theorem structureTrustingRunResultM_eq (e : Expr) (rootRows : RootRowInputs)
    (h : receivedStructureRefusal? e = none) :
    structureTrustingRunResultM e rootRows = duplicateAdmittingRunResultM e rootRows := by
  unfold structureTrustingRunResultM duplicateAdmittingRunResultM
  rw [structureTrustingWithAdmittedProgram_eq _ _ h]
  -- The two runs now differ only in their `match` auxiliaries, one per definition.
  rfl

/-- For every program, root-row input and entry state, a declaration structure violation of a received
    program with no activated host level yields its error and the entry state. In every other case the
    public runs agree. -/
theorem runResultM_runState_structureTrusting (e : Expr) (rootRows : RootRowInputs) (s : EvalState) :
    (duplicateAdmittingRunResultM e rootRows).runState s =
      match receivedStructureRefusal? e with
      | some v => (.error v.toError, s)
      | none => (structureTrustingRunResultM e rootRows).runState s := by
  cases h : receivedStructureRefusal? e with
  | none => rw [structureTrustingRunResultM_eq e rootRows h]
  | some v =>
    unfold duplicateAdmittingRunResultM
    rw [withAdmittedProgram_runState_structureTrusting, h]

/-! ## 4. The witnesses -/

namespace Witness

/-- The library level `{ X = n }`: one public property and no rows. -/
def library (n : Int) : Algorithm :=
  .mk none [] [] [{ name := "X", alg := .mk none [] [] [] [.num n], isPublic := true }] []

/-- A view of the owner declaration `identity` that opens the property `target` and returns `X`. -/
def view (target : Ident) (identity : PropertyIdentity) : Algorithm :=
  .mk none [] [.resolve target] [] [.resolve "X"] (some identity)

/-- THE OPEN LIST WITNESS: `L = { X = 10 }`, `R = { X = 20 }`, a view `G` of the owner that opens `L`
    and a view `H` of the owner that opens `R`, the declaration identities `first` and `second`, and the
    rows `G` and `H`. -/
def opensProgram (first second : PropertyIdentity) : Expr :=
  .algorithmExpr (.mk none [] []
    [{ name := "L", alg := library 10, isPublic := true },
     { name := "R", alg := library 20, isPublic := true },
     { name := "G", alg := view "L" first, isPublic := true },
     { name := "H", alg := view "R" second, isPublic := true }]
    [.resolve "G", .resolve "H"])

/-- An algorithm of the declaration `identity` that returns `n`. -/
def returning (n : Int) (identity : PropertyIdentity) : Algorithm :=
  .mk none [] [] [] [.num n] (some identity)

/-- THE BODY WITNESS: the algorithm `A` returning `first` and the algorithm `B` returning `second`, their
    declaration identities `a` and `b`, and the rows `A` and `B`. -/
def bodyProgram (first second : Int) (a b : PropertyIdentity) : Expr :=
  .algorithmExpr (.mk none [] []
    [{ name := "A", alg := returning first a, isPublic := true },
     { name := "B", alg := returning second b, isPublic := true }]
    [.resolve "A", .resolve "B"])

/-- The neutral value of a run. -/
def observe (run : EvalM Result) : String :=
  match run.runState EvalState.empty with
  | (.ok r, _) => reprStr r
  | (.error err, _) => reprStr err

/-- The run's state is the entry state: nothing was looked up, evaluated or published. -/
def leavesEmpty (run : EvalM Result) : Bool :=
  match run.runState EvalState.empty with
  | (_, s) => reprStr s == reprStr EvalState.empty

def tenTwenty : String := reprStr (Result.sequenceValue [.atom 10, .atom 20])
def tenTen : String := reprStr (Result.sequenceValue [.atom 10, .atom 10])
def refusal (v : AdmissionViolation) : String := reprStr v.toError

-- DISTINCT VIEWS: `G` and `H` carry distinct view tokens of one owner declaration. Both runs read X
-- through L and through R, `(10, 20)`.
#guard observe (structureTrustingRunResultM (opensProgram (.sharedView 5 1) (.sharedView 5 2))) == tenTwenty
#guard observe (viewAdmittingRunResultM (opensProgram (.sharedView 5 1) (.sharedView 5 2))) == tenTwenty
-- ONE VIEW TOKEN FOR TWO OPEN LISTS: the second view token replaced by the first. The former run read
-- both views as written, `(10, 20)`; the current run refuses the owner before any lookup.
#guard observe (structureTrustingRunResultM (opensProgram (.sharedView 5 1) (.sharedView 5 1))) == tenTwenty
#guard observe (viewAdmittingRunResultM (opensProgram (.sharedView 5 1) (.sharedView 5 1))) ==
  refusal (.ownerOpensConflict "sharedView 5 1")
#guard leavesEmpty (viewAdmittingRunResultM (opensProgram (.sharedView 5 1) (.sharedView 5 1)))
-- THE UNMARKED DECLARATION: both views without a view token are one view of `shared 5`.
#guard observe (structureTrustingRunResultM (opensProgram (.shared 5) (.shared 5))) == tenTwenty
#guard observe (viewAdmittingRunResultM (opensProgram (.shared 5) (.shared 5))) == refusal (.ownerOpensConflict "shared 5")
#guard leavesEmpty (viewAdmittingRunResultM (opensProgram (.shared 5) (.shared 5)))
-- An unmarked occurrence is a view of every marked one: it must agree with each.
#guard observe (viewAdmittingRunResultM (opensProgram (.sharedView 5 1) (.shared 5))) == refusal (.ownerOpensConflict "shared 5")
-- THE BODY WITNESS: `B` keeps `A`'s declaration and returns 20. The former run returned `(10, 20)`; the
-- current run refuses it before evaluation. Fresh declarations give `(10, 20)`, and a repeated body
-- under one declaration is admitted, `(10, 10)`.
#guard observe (structureTrustingRunResultM (bodyProgram 10 20 (.shared 7) (.shared 7))) == tenTwenty
#guard observe (viewAdmittingRunResultM (bodyProgram 10 20 (.shared 7) (.shared 7))) == refusal (.algorithmBodyConflict .output)
#guard leavesEmpty (viewAdmittingRunResultM (bodyProgram 10 20 (.shared 7) (.shared 7)))
#guard observe (structureTrustingRunResultM (bodyProgram 10 20 (.shared 7) (.shared 8))) == tenTwenty
#guard observe (viewAdmittingRunResultM (bodyProgram 10 20 (.shared 7) (.shared 8))) == tenTwenty
#guard observe (structureTrustingRunResultM (bodyProgram 10 10 (.shared 7) (.shared 7))) == tenTen
#guard observe (viewAdmittingRunResultM (bodyProgram 10 10 (.shared 7) (.shared 7))) == tenTen
-- A view token does not separate bodies: two views of one declaration hold one written body.
#guard observe (viewAdmittingRunResultM (bodyProgram 10 20 (.sharedView 7 1) (.sharedView 7 2))) ==
  refusal (.algorithmBodyConflict .output)

/-- Whether an admission check refuses with `v`. -/
def refusedBy (check : Except AdmissionViolation Unit) (v : AdmissionViolation) : Bool :=
  match check with
  | .error w => w == v
  | .ok _ => false

/-- Whether an admission check admits. -/
def admittedBy (check : Except AdmissionViolation Unit) : Bool :=
  match check with
  | .ok _ => true
  | .error _ => false

-- The admission checks themselves, without a run: the current check refuses the conflicting witnesses
-- and the former one admitted them.
#guard refusedBy (viewAdmittingCheckProgramAdmission (opensProgram (.sharedView 5 1) (.sharedView 5 1)))
  (.ownerOpensConflict "sharedView 5 1")
#guard admittedBy (structureTrustingCheckProgramAdmission (opensProgram (.sharedView 5 1) (.sharedView 5 1)))
#guard refusedBy (viewAdmittingCheckProgramAdmission (bodyProgram 10 20 (.shared 7) (.shared 7))) (.algorithmBodyConflict .output)
#guard admittedBy (structureTrustingCheckProgramAdmission (bodyProgram 10 20 (.shared 7) (.shared 7)))

end Witness

/-! ## 5. Axioms -/

/-- info: 'KatLang.DeclarationStructureAdmission.checkProgramAdmission_eq_structureTrusting' depends on axioms: [propext, Quot.sound] -/
#guard_msgs (whitespace := lax) in
#print axioms checkProgramAdmission_eq_structureTrusting

/-- info: 'KatLang.DeclarationStructureAdmission.runResultM_runState_structureTrusting' depends on axioms: [propext, Classical.choice, Quot.sound] -/
#guard_msgs (whitespace := lax) in
#print axioms runResultM_runState_structureTrusting

/-- info: 'KatLang.DeclarationStructureAdmission.structureTrustingRunResultM_eq' depends on axioms: [propext, Classical.choice, Quot.sound] -/
#guard_msgs (whitespace := lax) in
#print axioms structureTrustingRunResultM_eq

end KatLang.DeclarationStructureAdmission
