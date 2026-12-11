import KatLangArityLaws.FormerDeclarationRules

open KatLang KatLang.ValidationFrame KatLang.FormerDeclarationRules

/-!
# E-6: the public admission check applies the duplicate name rule

The owner decision of 2026-12-10 (option A-1) adds one step to the public admission check of
`lean/KatLang.lean`: right after the declaration structure rules, `viewAdmittingCheckProgramAdmission` and
`viewAdmittingCheckAlgorithmAdmission` refuse a tree in which any declaration level declares a name more than once
(`duplicateNameViolation?`, `AdmissionViolation.duplicateProperty`, the structured error
`Error.duplicateProperty`). The levels are every algorithm and every host-supplied parent scope of the
tree in the order of the owner view rule's traversal (`ownerViewOccurrencesExpr`), whether or not a run
would read them; the reported name is the first repeated name of the first such level. The rule compares
names and evaluates nothing. The host provenance check, the alias declaration rules, the declaration
identity rules, the internal step rule, the declaration structure rules, the walk, the incoming check
and identification are unchanged.

This module is the FROZEN LAYER of that change:

* **The former definitions** (§ 1): `viewAdmittingCheckAlgorithmAdmission`, `viewAdmittingValidateExplicitParamOutputInvariant`,
  `viewAdmittingCheckProgramAdmission`, `viewAdmittingValidateExplicitParamOutputInvariantExpr`, `viewAdmittingWithAdmittedProgram` and
  `viewAdmittingRunResultM` as they stood at `cae2d26c`, verbatim except for the `duplicateAdmitting` names of the
  definitions and of the calls between them. The checks they call are unchanged and not copied.
* **The current checks over the former ones** (§ 2), for EVERY program and algorithm: the current check
  returns the duplicate name violation exactly when the host provenance check, the alias declaration
  field rule, the declaration identity rules, the internal step rule and the declaration structure
  rules are clean and the duplicate name rule refuses (`duplicateRefusal?`), and is the former check on
  every other tree (`checkProgramAdmission_eq_duplicateAdmitting`,
  `duplicateAdmittingCheckProgramAdmission_eq`, `checkAlgorithmAdmission_eq_duplicateAdmitting`,
  `validateAlgorithm_runState_duplicateAdmitting`). The exact refusals are
  `checkProgramAdmission_duplicateName` and `checkAlgorithmAdmission_duplicateName`; the violation
  names a level of the tree and that level's first repeated name (`duplicateNameViolation?_some`), and
  the rule passes exactly the trees whose every level declares each name once
  (`duplicateNameViolation?_eq_none_iff`). A program the current check admits has no such level
  (`duplicateNameViolation?_of_admitted`).
* **The entry, the prefix and the public run** (§ 3): the former entry returns its check's translated
  outcome and its entry state (`duplicateAdmittingValidate_runState`), and the former prefix splits over
  the former admission of the received program for every run it starts
  (`duplicateAdmittingWithAdmittedProgram_runState`). From every entry state, the current prefix and
  public run return the duplicate name error and that state when the new diagnostic applies to a
  received program with no activated host level (`receivedDuplicateRefusal?`). Otherwise they agree with
  the former computations (`withAdmittedProgram_runState_duplicateAdmitting`,
  `runResultM_runState_duplicateAdmitting`); outside that diagnostic's domain they are equal
  computations (`duplicateAdmittingValidate_eq`, `duplicateAdmittingWithAdmittedProgram_eq`,
  `duplicateAdmittingRunResultM_eq`).
* **The witnesses** (§ 4), checked by compiled evaluation (`#guard`). A level that declares `D` twice and
  that no row reads (`unread`), a clause body no call selects (`family`), an alias's own declarations
  (`aliasOwn`), a host-supplied parent level (`hostLevel`, `shadowedHostLevel`) and an opened provider
  (`openedProvider`): the former run returned a value for each and the current run refuses each from
  the entry state. A row that fails before the duplicate is read (`(1 / 0), Mid.D`): the former run
  reported the division, the current run the duplicate. The order against the neighbouring admission
  rules is pinned once: an algorithm body conflict is reported before a duplicate, and a duplicate
  before a violation of the walk. Trees that declare each name once per level run as before: the same
  name in two levels, and the clauses of one clause group.

`DeclarationStructureAdmission`, the frozen layer of the change before this one, states its check,
entry, prefix and run theorems over the definitions of § 1. The kernel checks the equalities; that the
frozen copies are the `cae2d26c` source text is a source comparison.

The lookups of the evaluator keep the duplicate verdicts the earlier route rules gave them
(`ActivatedBody.admissionError?`, `parentPropertyDuplicate?`, `memberDuplicate?`,
`openTargetHeadDuplicate?`), because the proof layers of ledger rows E-27, E-29, E-30, E-34 and E-39
state them. That no admitted program reaches one is not proved here: it needs the invariant that every
level a run reaches is a level of the admitted tree or of the prelude, which this module does not
state.
-/

/-! Since the owner decision of 2026-12-10, option B-2, the check this module calls current is the
check of `70429f81`, kept as `viewAdmittingCheckProgramAdmission` with its entries, prefix and run
(`FormerDeclarationRules` § 3): the one declaration rule replaced six of its rules, and no statement
here relates the two. -/

namespace KatLang.DuplicateNameAdmission

/-! ## 1. The former definitions (`lean/KatLang.lean` at `cae2d26c`) -/

/-- The former admission check of an algorithm tree. -/
def duplicateAdmittingCheckAlgorithmAdmission (a : Algorithm) (name : Ident := "conditional") : Except AdmissionViolation Unit := do
  if let some violation := hostProvenanceViolation? (.algorithmExpr a) then
    .error violation
  if let some violation := aliasDeclarationFieldViolation? (.algorithmExpr a) then
    .error violation
  if let some violation := declarationIdentityViolation? (.algorithmExpr a) then
    .error violation
  if let some violation := internalStepViolation? (.algorithmExpr a) then
    .error violation
  if let some violation := declarationStructureViolation? (.algorithmExpr a) then
    .error violation
  validateAlgorithmTree a name [] a.aliasCount

/-- The former algorithm admission entry. -/
def duplicateAdmittingValidateAlgorithm (a : Algorithm) (name : Ident := "conditional") : EvalM Unit :=
  monadLift ((duplicateAdmittingCheckAlgorithmAdmission a name).mapError AdmissionViolation.toError)

/-- The former `viewAdmittingCheckProgramAdmission`. -/
def duplicateAdmittingCheckProgramAdmission (e : Expr) : Except AdmissionViolation Unit := do
  if let some violation := hostProvenanceViolation? e then
    .error violation
  if let some violation := aliasDeclarationFieldViolation? e then
    .error violation
  if let some violation := declarationIdentityViolation? e then
    .error violation
  if let some violation := internalStepViolation? e then
    .error violation
  if let some violation := declarationStructureViolation? e then
    .error violation
  validateExprTree e [] e.aliasCount

/-- The former `viewAdmittingValidateExplicitParamOutputInvariantExpr`. -/
def duplicateAdmittingValidateExplicitParamOutputInvariantExpr (e : Expr) : EvalM Unit :=
  monadLift ((duplicateAdmittingCheckProgramAdmission e).mapError AdmissionViolation.toError)

/-- The former `viewAdmittingWithAdmittedProgram`. -/
def duplicateAdmittingWithAdmittedProgram {α : Type} (e : Expr) (run : Expr → EvalM α) : EvalM α := do
  validateIncomingProgram e
  let e := (identifyPropertyExpr e).run' 0
  duplicateAdmittingValidateExplicitParamOutputInvariantExpr e
  run e

/-- The former `viewAdmittingRunResultM`. -/
def duplicateAdmittingRunResultM (e : Expr) (rootRows : RootRowInputs := []) : EvalM Result :=
  duplicateAdmittingWithAdmittedProgram e fun e => do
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

/-- The rule's violation names a declaration level of the tree and that level's first repeated name. -/
theorem duplicateNameViolation?_some {e : Expr} {v : AdmissionViolation}
    (h : duplicateNameViolation? e = some v) :
    ∃ level ∈ ownerViewOccurrencesExpr e none, ∃ name,
      Algorithm.findDuplicatePropName.firstDuplicateName (level.props.map (·.name)) = some name ∧
        v = .duplicateProperty name := by
  unfold duplicateNameViolation? at h
  obtain ⟨level, hmem, hlevel⟩ := List.exists_of_findSome?_eq_some h
  cases hn : Algorithm.findDuplicatePropName.firstDuplicateName (level.props.map (·.name)) with
  | none => rw [hn] at hlevel; cases hlevel
  | some name =>
    rw [hn] at hlevel
    exact ⟨level, hmem, name, hn, (Option.some.inj hlevel).symm⟩

/-- The rule passes exactly the trees whose every declaration level declares each name once. -/
theorem duplicateNameViolation?_eq_none_iff (e : Expr) :
    duplicateNameViolation? e = none ↔
      ∀ level ∈ ownerViewOccurrencesExpr e none,
        Algorithm.findDuplicatePropName.firstDuplicateName (level.props.map (·.name)) = none := by
  unfold duplicateNameViolation?
  rw [List.findSome?_eq_none_iff]
  constructor
  · intro h level hmem
    have hlevel := h level hmem
    cases hn : Algorithm.findDuplicatePropName.firstDuplicateName (level.props.map (·.name)) with
    | none => rfl
    | some name => rw [hn] at hlevel; cases hlevel
  · intro h level hmem
    rw [h level hmem]
    rfl

/-- The new diagnostic, where it takes precedence: the duplicate name violation of a tree whose host
    provenance check, alias declaration field rule, declaration identity rules, internal step rule and
    declaration structure rules are clean. The former check could accept this tree or refuse it in the
    walk. -/
def duplicateRefusal? (e : Expr) : Option AdmissionViolation :=
  if (hostProvenanceViolation? e).isSome then none
  else if (aliasDeclarationFieldViolation? e).isSome then none
  else if (declarationIdentityViolation? e).isSome then none
  else if (internalStepViolation? e).isSome then none
  else if (declarationStructureViolation? e).isSome then none
  else duplicateNameViolation? e

/-- A tree whose every level declares each name once rules out the new diagnostic. -/
theorem duplicateRefusal?_eq_none {e : Expr} (h : duplicateNameViolation? e = none) :
    duplicateRefusal? e = none := by
  unfold duplicateRefusal?
  simp only [h, ite_self]

/-- The new diagnostic is the duplicate name violation of a tree whose earlier rules are clean. -/
theorem duplicateRefusal?_some {e : Expr} {v : AdmissionViolation} (h : duplicateRefusal? e = some v) :
    hostProvenanceViolation? e = none ∧ aliasDeclarationFieldViolation? e = none ∧
      declarationIdentityViolation? e = none ∧ internalStepViolation? e = none ∧
      declarationStructureViolation? e = none ∧ duplicateNameViolation? e = some v := by
  unfold duplicateRefusal? at h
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
          cases ht : declarationStructureViolation? e with
          | some w => rw [hv, hf, hd, hs, ht] at h; cases h
          | none =>
            rw [hv, hf, hd, hs, ht] at h
            simp only [Option.isSome_none, Bool.false_eq_true, ↓reduceIte] at h
            exact ⟨rfl, rfl, rfl, rfl, rfl, h⟩

/-- For every program, the current check returns the duplicate name violation when it takes precedence
    and the former outcome otherwise. -/
theorem checkProgramAdmission_eq_duplicateAdmitting (e : Expr) :
    viewAdmittingCheckProgramAdmission e =
      match duplicateRefusal? e with
      | some v => .error v
      | none => duplicateAdmittingCheckProgramAdmission e := by
  unfold viewAdmittingCheckProgramAdmission duplicateAdmittingCheckProgramAdmission duplicateRefusal?
  cases hostProvenanceViolation? e <;> cases aliasDeclarationFieldViolation? e <;>
    cases declarationIdentityViolation? e <;> cases internalStepViolation? e <;>
    cases declarationStructureViolation? e <;> cases duplicateNameViolation? e <;> rfl

/-- Outside the duplicate name rule's domain the two program checks have the same outcome. -/
theorem duplicateAdmittingCheckProgramAdmission_eq {e : Expr} (h : duplicateRefusal? e = none) :
    duplicateAdmittingCheckProgramAdmission e = viewAdmittingCheckProgramAdmission e := by
  rw [checkProgramAdmission_eq_duplicateAdmitting, h]

/-- **THE EXACT REFUSAL.** With a clean host provenance check, a clean alias declaration field rule,
    coherent declaration identities, no internal step and a coherent declaration structure, a program
    in which a level declares a name more than once is refused with the rule's violation, before the
    walk. -/
theorem checkProgramAdmission_duplicateName {e : Expr} {v : AdmissionViolation}
    (hv : hostProvenanceViolation? e = none) (hf : aliasDeclarationFieldViolation? e = none)
    (hd : declarationIdentityViolation? e = none) (hs : internalStepViolation? e = none)
    (ht : declarationStructureViolation? e = none) (h : duplicateNameViolation? e = some v) :
    viewAdmittingCheckProgramAdmission e = .error v := by
  unfold viewAdmittingCheckProgramAdmission
  rw [hv, hf, hd, hs, ht, h]; rfl

/-- **AN ADMITTED PROGRAM DECLARES EACH NAME ONCE PER LEVEL.** A program the current check admits
    passes the duplicate name rule, whatever the other rules say. -/
theorem duplicateNameViolation?_of_admitted {e : Expr} (h : viewAdmittingCheckProgramAdmission e = .ok ()) :
    duplicateNameViolation? e = none := by
  cases hn : duplicateNameViolation? e with
  | none => rfl
  | some v =>
    rw [checkProgramAdmission_eq_duplicateAdmitting] at h
    unfold duplicateRefusal? duplicateAdmittingCheckProgramAdmission at h
    rw [hn] at h
    revert h
    cases hostProvenanceViolation? e <;> cases aliasDeclarationFieldViolation? e <;>
      cases declarationIdentityViolation? e <;> cases internalStepViolation? e <;>
      cases declarationStructureViolation? e <;> intro h <;> cases h

/-- The algorithm-level check adds the same refusal. -/
theorem checkAlgorithmAdmission_eq_duplicateAdmitting (a : Algorithm) (name : Ident) :
    viewAdmittingCheckAlgorithmAdmission a name =
      match duplicateRefusal? (.algorithmExpr a) with
      | some v => .error v
      | none => duplicateAdmittingCheckAlgorithmAdmission a name := by
  unfold viewAdmittingCheckAlgorithmAdmission duplicateAdmittingCheckAlgorithmAdmission duplicateRefusal?
  cases hostProvenanceViolation? (.algorithmExpr a) <;> cases aliasDeclarationFieldViolation? (.algorithmExpr a) <;>
    cases declarationIdentityViolation? (.algorithmExpr a) <;> cases internalStepViolation? (.algorithmExpr a) <;>
    cases declarationStructureViolation? (.algorithmExpr a) <;> cases duplicateNameViolation? (.algorithmExpr a) <;> rfl

/-- **THE EXACT ALGORITHM-LEVEL REFUSAL.** The algorithm-level check refuses an algorithm in which a
    level declares a name more than once with the rule's violation, under the same conditions. -/
theorem checkAlgorithmAdmission_duplicateName {a : Algorithm} {v : AdmissionViolation} (name : Ident)
    (hv : hostProvenanceViolation? (.algorithmExpr a) = none)
    (hf : aliasDeclarationFieldViolation? (.algorithmExpr a) = none)
    (hd : declarationIdentityViolation? (.algorithmExpr a) = none)
    (hs : internalStepViolation? (.algorithmExpr a) = none)
    (ht : declarationStructureViolation? (.algorithmExpr a) = none)
    (h : duplicateNameViolation? (.algorithmExpr a) = some v) :
    viewAdmittingCheckAlgorithmAdmission a name = .error v := by
  unfold viewAdmittingCheckAlgorithmAdmission
  rw [hv, hf, hd, hs, ht, h]; rfl

/-- The former algorithm entry returned its check's translated outcome and its entry state. -/
theorem duplicateAdmittingValidateAlgorithm_runState (a : Algorithm) (name : Ident) (s : EvalState) :
    (duplicateAdmittingValidateAlgorithm a name).runState s =
      ((duplicateAdmittingCheckAlgorithmAdmission a name).mapError AdmissionViolation.toError, s) :=
  lift_runState _ _

/-- The algorithm entry returns exactly the translated check and the original state. -/
theorem validateAlgorithm_runState_duplicateAdmitting (a : Algorithm) (name : Ident) (s : EvalState) :
    (viewAdmittingValidateExplicitParamOutputInvariant a name).runState s =
      match duplicateRefusal? (.algorithmExpr a) with
      | some v => (.error v.toError, s)
      | none => (duplicateAdmittingValidateAlgorithm a name).runState s := by
  rw [viewAdmittingValidateAlgorithm_runState, checkAlgorithmAdmission_eq_duplicateAdmitting]
  cases duplicateRefusal? (.algorithmExpr a) with
  | none => exact (lift_runState _ _).symm
  | some _ => rfl

/-! ## 3. The entry, the prefix and the public run -/

/-- The former entry returned its check's translated outcome and its entry state. -/
theorem duplicateAdmittingValidate_runState (e : Expr) (s : EvalState) :
    (duplicateAdmittingValidateExplicitParamOutputInvariantExpr e).runState s =
      ((duplicateAdmittingCheckProgramAdmission e).mapError AdmissionViolation.toError, s) :=
  lift_runState _ _

/-- Outside the duplicate name rule's domain the two entries are equal. -/
theorem duplicateAdmittingValidate_eq {e : Expr} (h : duplicateRefusal? e = none) :
    duplicateAdmittingValidateExplicitParamOutputInvariantExpr e = viewAdmittingValidateExplicitParamOutputInvariantExpr e := by
  unfold duplicateAdmittingValidateExplicitParamOutputInvariantExpr viewAdmittingValidateExplicitParamOutputInvariantExpr
  rw [duplicateAdmittingCheckProgramAdmission_eq h]

/-- The former admission of a received program: the incoming check of the tree as received, then the
    former public admission check of the identified tree. -/
def duplicateAdmittingAdmitReceived (e : Expr) : Except AdmissionViolation Unit := do
  checkIncomingProgram e
  duplicateAdmittingCheckProgramAdmission ((identifyPropertyExpr e).run' 0)

theorem duplicateAdmittingAdmitReceived_of_clean {e : Expr} (h : e.holdsActivatedHostLevel = false) :
    duplicateAdmittingAdmitReceived e = duplicateAdmittingCheckProgramAdmission ((identifyPropertyExpr e).run' 0) := by
  unfold duplicateAdmittingAdmitReceived checkIncomingProgram
  rw [h]
  rfl

theorem duplicateAdmittingAdmitReceived_of_activated {e : Expr} (h : e.holdsActivatedHostLevel = true) :
    duplicateAdmittingAdmitReceived e = .error .hostMisplaced := by
  unfold duplicateAdmittingAdmitReceived checkIncomingProgram
  rw [h]
  rfl

/-- The former prefix applied the incoming entry to the program as received and the former entry to
    the identified program, then passed it on. -/
theorem duplicateAdmittingWithAdmittedProgram_split {α : Type} (e : Expr) (run : Expr → EvalM α) :
    duplicateAdmittingWithAdmittedProgram e run =
      validateIncomingProgram e >>= fun _ =>
        duplicateAdmittingValidateExplicitParamOutputInvariantExpr ((identifyPropertyExpr e).run' 0) >>= fun _ =>
          run ((identifyPropertyExpr e).run' 0) := rfl

/-- The former prefix over the former admission of the received program, for every run it starts and
    every entry state. -/
theorem duplicateAdmittingWithAdmittedProgram_runState {α : Type} (e : Expr) (run : Expr → EvalM α)
    (s : EvalState) :
    (duplicateAdmittingWithAdmittedProgram e run).runState s =
      match duplicateAdmittingAdmitReceived e with
      | .ok () => (run ((identifyPropertyExpr e).run' 0)).runState s
      | .error v => (.error v.toError, s) := by
  rw [duplicateAdmittingWithAdmittedProgram_split, EvalM.bind_runState, validateIncoming_runState]
  unfold duplicateAdmittingAdmitReceived
  cases checkIncomingProgram e with
  | error v => rfl
  | ok u =>
    cases u
    show (duplicateAdmittingValidateExplicitParamOutputInvariantExpr _ >>= _).runState s = _
    rw [EvalM.bind_runState, duplicateAdmittingValidate_runState]
    cases duplicateAdmittingCheckProgramAdmission ((identifyPropertyExpr e).run' 0) <;> rfl

/-- The new diagnostic of a received program: none when the incoming check refuses it (both prefixes
    then report the misplaced token), and otherwise that of its identified tree. -/
def receivedDuplicateRefusal? (e : Expr) : Option AdmissionViolation :=
  match e.holdsActivatedHostLevel with
  | true => none
  | false => duplicateRefusal? ((identifyPropertyExpr e).run' 0)

/-- For every continuation and entry state, a duplicate name violation of a received program with no
    activated host level returns its error and the entry state. In every other case the two prefixes
    agree. -/
theorem withAdmittedProgram_runState_duplicateAdmitting {α : Type} (e : Expr) (run : Expr → EvalM α)
    (s : EvalState) :
    (viewAdmittingWithAdmittedProgram e run).runState s =
      match receivedDuplicateRefusal? e with
      | some v => (.error v.toError, s)
      | none => (duplicateAdmittingWithAdmittedProgram e run).runState s := by
  rw [viewAdmittingWithAdmittedProgram_runState, duplicateAdmittingWithAdmittedProgram_runState]
  unfold receivedDuplicateRefusal?
  cases h : e.holdsActivatedHostLevel with
  | true =>
    rw [viewAdmittingAdmitReceived_of_activated h, duplicateAdmittingAdmitReceived_of_activated h]
  | false =>
    rw [viewAdmittingAdmitReceived_of_clean h, duplicateAdmittingAdmitReceived_of_clean h,
      checkProgramAdmission_eq_duplicateAdmitting]
    cases duplicateRefusal? ((identifyPropertyExpr e).run' 0) <;> rfl

/-- The two prefixes are equal outside the duplicate name rule's domain on the received program. -/
theorem duplicateAdmittingWithAdmittedProgram_eq {α : Type} (e : Expr) (run : Expr → EvalM α)
    (h : receivedDuplicateRefusal? e = none) :
    duplicateAdmittingWithAdmittedProgram e run = viewAdmittingWithAdmittedProgram e run :=
  EvalM.ext fun s => by rw [withAdmittedProgram_runState_duplicateAdmitting, h]

/-- For every root-row input the two public runs are equal computations outside the duplicate name
    rule's domain on the received program. -/
theorem duplicateAdmittingRunResultM_eq (e : Expr) (rootRows : RootRowInputs)
    (h : receivedDuplicateRefusal? e = none) :
    duplicateAdmittingRunResultM e rootRows = viewAdmittingRunResultM e rootRows := by
  unfold duplicateAdmittingRunResultM viewAdmittingRunResultM
  rw [duplicateAdmittingWithAdmittedProgram_eq _ _ h]
  -- The two runs now differ only in their `match` auxiliaries, one per definition.
  rfl

/-- For every program, root-row input and entry state, a duplicate name violation of a received program
    with no activated host level yields its error and the entry state. In every other case the public
    runs agree. -/
theorem runResultM_runState_duplicateAdmitting (e : Expr) (rootRows : RootRowInputs) (s : EvalState) :
    (viewAdmittingRunResultM e rootRows).runState s =
      match receivedDuplicateRefusal? e with
      | some v => (.error v.toError, s)
      | none => (duplicateAdmittingRunResultM e rootRows).runState s := by
  cases h : receivedDuplicateRefusal? e with
  | none => rw [duplicateAdmittingRunResultM_eq e rootRows h]
  | some v =>
    unfold viewAdmittingRunResultM
    rw [withAdmittedProgram_runState_duplicateAdmitting, h]

/-! ## 4. The witnesses -/

namespace Witness

/-- An algorithm that returns `n`. -/
def returning (n : Int) : Algorithm := .mk none [] [] [] [.num n]

/-- A declaration of `name` returning `n`. -/
def decl (name : Ident) (n : Int) (isPublic : Bool := true) : PropDef :=
  { name := name, alg := returning n, isPublic := isPublic }

/-- The level `{ D = 1 / D = 2 / 0 }`, with the visibility of each declaration. -/
def twoD (firstPublic secondPublic : Bool) : Algorithm :=
  .mk none [] [] [decl "D" 1 firstPublic, decl "D" 2 secondPublic] [.num 0]

/-- A program root over the declarations `props` and the rows `rows`. -/
def program (props : List PropDef) (rows : List Expr) : Expr :=
  .algorithmExpr (.mk none [] [] props rows)

/-- THE UNREAD LEVEL (review A-U1): `Mid = { D = 1 / D = 2 / 0 }` and the row `5`. Nothing reads `Mid`. -/
def unread (firstPublic secondPublic : Bool) : Expr :=
  program [{ name := "Mid", alg := twoD firstPublic secondPublic, isPublic := true }] [.num 5]

/-- A ROW THAT FAILS FIRST (review A-U11): the rows `(1 / 0)` and `Mid.D` over two `D`. -/
def failingRowFirst : Expr :=
  program [{ name := "Mid", alg := twoD true true, isPublic := true }]
    [.binary .div (.num 1) (.num 0), .dotCall (.resolve "Mid") "D" none]

/-- The root opens a block whose written parent is the host-supplied level `props`, and returns the
    block's public `Run`, whose rows are `rows`; `members` are the block's other declarations. -/
def openedThrough (props : List PropDef) (rows : List Expr) (members : List PropDef := []) : Expr :=
  .algorithmExpr (.mk none []
    [.algorithmExpr (.mk (some (.mk none [] [] props [] [] none none)) [] []
      ({ name := "Run", alg := .mk none [] [] [] rows, isPublic := true } :: members) [])]
    [] [.resolve "Run"])

/-- A HOST-SUPPLIED PARENT LEVEL (review A-U6): the level declares `W`, `V = 5` and `W` again; a child
    reads `V`. -/
def hostLevel : Expr := openedThrough [decl "W" 1, decl "V" 5, decl "W" 2] [.resolve "V"]

/-- A SHADOWED HOST LEVEL (review A-U14): the level declares `V` twice and the child reads its own
    `V = 7`. -/
def shadowedHostLevel : Expr := openedThrough [decl "V" 1, decl "V" 2] [.resolve "V"] [decl "V" 7]

/-- A CLAUSE FAMILY (review A-U10): `Fam(0) = 1` and `Fam(n) = { D = 1 / D = 2 / n }`, called with
    `arg`. -/
def family (arg : Int) : Expr :=
  program [{ name := "Fam", isPublic := true, alg := .conditional none [] [
    ⟨.litInt 0, returning 1⟩,
    ⟨.bind "n", .mk none [] [] [decl "D" 1, decl "D" 2] [.param "n"]⟩] }]
    [.call (.resolve "Fam") [.num arg]]

/-- A CLAUSE GROUP IS ONE DECLARATION: `F(0) = 1` and `F(n) = n` are the two clauses of the one
    property `F`, called with `arg`. -/
def clauseGroup (arg : Int) : Expr :=
  program [{ name := "F", isPublic := true, alg := .conditional none [] [
    ⟨.litInt 0, returning 1⟩,
    ⟨.bind "n", .mk none [] [] [] [.param "n"]⟩] }]
    [.call (.resolve "F") [.num arg]]

/-- AN ALIAS'S OWN DECLARATIONS (review A-U13): `A = T` declares its own `X` twice; nothing reads it. -/
def aliasOwn (transparent : Bool) : Expr :=
  program
    [decl "T" 9,
     { name := "A", alg := .alias none [] [decl "X" 1, decl "X" 2] (.resolve "T") none transparent, isPublic := true }]
    [.num 5]

/-- AN OPENED PROVIDER (review A-U7, A-U7p, A-U7q): `Mid` declares `ds`, and `Inner = { open Mid / D }`
    reads `D` through the open. -/
def openedProvider (ds : List PropDef) : Expr :=
  program
    [{ name := "Mid", isPublic := true, alg := .mk none [] [] ds [.num 0] },
     { name := "Inner", isPublic := true, alg := .mk none [] [.resolve "Mid"] [] [.resolve "D"] }]
    [.resolve "Inner"]

/-- ONE NAME IN TWO LEVELS: the root declares `D = 7` and `Mid = { D = 1 / 0 }`, and reads `D` and
    `Mid.D`. No level declares a name twice. -/
def oneNameTwoLevels : Expr :=
  program
    [decl "D" 7,
     { name := "Mid", alg := .mk none [] [] [decl "D" 1] [.num 0], isPublic := true }]
    [.resolve "D", .dotCall (.resolve "Mid") "D" none]

/-- THE FIRST REPEATED NAME OF A LEVEL: `A`, `B`, `B`, `A`. `B` is the first declaration that an earlier
    declaration of the level already has. -/
def firstRepeated : Expr :=
  program [decl "A" 1, decl "B" 2, decl "B" 3, decl "A" 4] [.num 5]

/-- THE FIRST LEVEL: `First = { X = 1 / X = 2 / 0 }` before `Second = { Y = 1 / Y = 2 / 0 }`. -/
def firstLevel : Expr :=
  program
    [{ name := "First", alg := .mk none [] [] [decl "X" 1, decl "X" 2] [.num 0], isPublic := true },
     { name := "Second", alg := .mk none [] [] [decl "Y" 1, decl "Y" 2] [.num 0], isPublic := true }]
    [.num 5]

/-- A DECLARED LEVEL BEFORE THE PARENT LEVEL: the root's written parent declares `W` twice and the
    root's `Mid` declares `D` twice. The traversal reaches a level's declarations before its parent. -/
def declaredBeforeParent : Expr :=
  .algorithmExpr (.mk
    (some (.mk none [] [] [decl "W" 1, decl "W" 2] [] [] none none))
    [] [] [{ name := "Mid", alg := twoD true true, isPublic := true }] [.num 5])

/-- AN EARLIER RULE FIRST: `A` and `B` hold different bodies under one declaration identity (the
    algorithm body rule) and `Mid` declares `D` twice. -/
def bodyConflictAndDuplicate : Expr :=
  program
    [{ name := "A", alg := .mk none [] [] [] [.num 10] (some (.shared 7)), isPublic := true },
     { name := "B", alg := .mk none [] [] [] [.num 20] (some (.shared 7)), isPublic := true },
     { name := "Mid", alg := twoD true true, isPublic := true }]
    [.num 5]

/-- THE WALK AFTER: `F` has a written parameter and no output (a violation of the walk) and `Mid`
    declares `D` twice. -/
def walkViolationAndDuplicate : Expr :=
  program
    [{ name := "F", alg := .mk none (Algorithm.normalParameters ["x"]) [] [] [], isPublic := true },
     { name := "Mid", alg := twoD true true, isPublic := true }]
    [.num 5]

/-- The neutral value of a run. -/
def observe (run : EvalM Result) : String :=
  match run.runState EvalState.empty with
  | (.ok r, _) => reprStr r
  | (.error err, _) => reprStr err

/-- The run's state is the entry state: nothing was looked up, evaluated or published. -/
def leavesEmpty (run : EvalM Result) : Bool :=
  match run.runState EvalState.empty with
  | (_, s) => reprStr s == reprStr EvalState.empty

def five : String := reprStr (Result.atom 5)
def duplicate (name : Ident) : String := reprStr (Error.duplicateProperty name)

-- THE UNREAD LEVEL, in every visibility of its two declarations: the former run returned `5`; the
-- current run refuses the tree with the repeated name, from the entry state. Visibility takes no part.
#guard [(true, true), (true, false), (false, true), (false, false)].all fun (first, second) =>
  observe (duplicateAdmittingRunResultM (unread first second)) == five &&
    observe (viewAdmittingRunResultM (unread first second)) == duplicate "D" &&
    leavesEmpty (viewAdmittingRunResultM (unread first second))
-- A ROW THAT FAILS FIRST: the former run reported the division of its first row; the current run
-- reports the duplicate, before any row.
#guard observe (duplicateAdmittingRunResultM failingRowFirst) == reprStr Error.divByZero
#guard observe (viewAdmittingRunResultM failingRowFirst) == duplicate "D"
#guard leavesEmpty (viewAdmittingRunResultM failingRowFirst)
-- A HOST-SUPPLIED PARENT LEVEL: the former run read `V` beside the two `W`, `5`, and the child's own `V`
-- before the level's two, `7`.
#guard observe (duplicateAdmittingRunResultM hostLevel) == five
#guard observe (viewAdmittingRunResultM hostLevel) == duplicate "W"
#guard leavesEmpty (viewAdmittingRunResultM hostLevel)
#guard observe (duplicateAdmittingRunResultM shadowedHostLevel) == reprStr (Result.atom 7)
#guard observe (viewAdmittingRunResultM shadowedHostLevel) == duplicate "V"
-- A CLAUSE BODY NO CALL SELECTS: the former run of `Fam(0)` returned `1` and refused only `Fam(7)`, which
-- enters the body; the current run refuses the tree whatever the call.
#guard observe (duplicateAdmittingRunResultM (family 0)) == reprStr (Result.atom 1)
#guard observe (duplicateAdmittingRunResultM (family 7)) ==
  reprStr (Error.withContext "while evaluating call to Fam" (Error.duplicateProperty "D"))
#guard [0, 7].all fun arg => observe (viewAdmittingRunResultM (family arg)) == duplicate "D" && leavesEmpty (viewAdmittingRunResultM (family arg))
-- A CLAUSE GROUP is one declaration of its name: `F(0)` is `1` and `F(7)` is `7`, as before.
#guard [(0, 1), (7, 7)].all fun (arg, value) =>
  observe (duplicateAdmittingRunResultM (clauseGroup arg)) == reprStr (Result.atom value) &&
    observe (viewAdmittingRunResultM (clauseGroup arg)) == reprStr (Result.atom value)
-- AN ALIAS'S OWN DECLARATIONS, of a transparent reference and of a carrier: the former run returned `5`.
#guard [true, false].all fun transparent =>
  observe (duplicateAdmittingRunResultM (aliasOwn transparent)) == five &&
    observe (viewAdmittingRunResultM (aliasOwn transparent)) == duplicate "X" && leavesEmpty (viewAdmittingRunResultM (aliasOwn transparent))
-- AN OPENED PROVIDER: the former run read the provider's first public `D`, so the value followed the
-- declaration order and the visibilities. The current run refuses each tree.
#guard observe (duplicateAdmittingRunResultM (openedProvider [decl "D" 1, decl "D" 2])) == reprStr (Result.atom 1)
#guard observe (duplicateAdmittingRunResultM (openedProvider [decl "D" 2, decl "D" 1])) == reprStr (Result.atom 2)
#guard observe (duplicateAdmittingRunResultM (openedProvider [decl "D" 1 false, decl "D" 2])) == reprStr (Result.atom 2)
#guard observe (duplicateAdmittingRunResultM (openedProvider [decl "D" 1, decl "D" 2 false])) == reprStr (Result.atom 1)
#guard [[decl "D" 1, decl "D" 2], [decl "D" 2, decl "D" 1], [decl "D" 1 false, decl "D" 2],
    [decl "D" 1, decl "D" 2 false]].all fun ds =>
  observe (viewAdmittingRunResultM (openedProvider ds)) == duplicate "D" && leavesEmpty (viewAdmittingRunResultM (openedProvider ds))
-- ONE NAME IN TWO LEVELS is no duplicate: both runs return `(7, 1)`.
#guard observe (duplicateAdmittingRunResultM oneNameTwoLevels) == reprStr (Result.sequenceValue [.atom 7, .atom 1])
#guard observe (viewAdmittingRunResultM oneNameTwoLevels) == reprStr (Result.sequenceValue [.atom 7, .atom 1])
-- THE REPORTED NAME: the first repeated name of the first level in traversal order, a declared level
-- before the parent level.
#guard observe (viewAdmittingRunResultM firstRepeated) == duplicate "B"
#guard observe (viewAdmittingRunResultM firstLevel) == duplicate "X"
#guard observe (viewAdmittingRunResultM declaredBeforeParent) == duplicate "D"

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

-- The admission checks themselves, without a run: the current check refuses the unread level and the
-- former one admitted it; the algorithm-level check refuses it too.
#guard refusedBy (viewAdmittingCheckProgramAdmission (unread true true)) (.duplicateProperty "D")
#guard admittedBy (duplicateAdmittingCheckProgramAdmission (unread true true))
#guard refusedBy (viewAdmittingCheckAlgorithmAdmission (twoD true false)) (.duplicateProperty "D")
#guard admittedBy (duplicateAdmittingCheckAlgorithmAdmission (twoD true false))
-- THE ORDER AGAINST THE NEIGHBOURING RULES, pinned once. The declaration structure rules come first: a
-- tree that breaks the algorithm body rule and declares a name twice reports the body conflict.
#guard refusedBy (viewAdmittingCheckProgramAdmission bodyConflictAndDuplicate) (.algorithmBodyConflict .output)
#guard refusedBy (duplicateAdmittingCheckProgramAdmission bodyConflictAndDuplicate) (.algorithmBodyConflict .output)
-- The walk comes after: the former check refused this tree in the walk; the current one reports the
-- duplicate.
#guard refusedBy (duplicateAdmittingCheckProgramAdmission walkViolationAndDuplicate) .explicitParamsRequireOutput
#guard refusedBy (viewAdmittingCheckProgramAdmission walkViolationAndDuplicate) (.duplicateProperty "D")
-- The prelude declares each name once.
#guard preludeAlg.findDuplicatePropName == none

-- WIDE LEVELS. Compiled code decides a level's repeated name through the sorted test
-- (`Algorithm.firstDuplicateName_eq_sorted`), which answers what the ordered scan answers.

/-- The names `P0`, …, `P(n-1)`. -/
def wideNames (n : Nat) : List Ident := (List.range n).map fun i => s!"P{i}"

/-- A level that declares `names`, one declaration each. -/
def wideLevel (names : List Ident) : Algorithm :=
  .mk none [] [] (names.map fun name => decl name 0) [.num 0]

/-- `Mid = <wideLevel names>` and the row `5`: nothing reads `Mid`. -/
def unreadWide (names : List Ident) : Expr :=
  program [{ name := "Mid", alg := wideLevel names, isPublic := true }] [.num 5]

-- An unread level of 2,000 names is admitted when no name repeats, and refused for its first repeated
-- name wherever the repeat stands — first, in the middle, last — and for the earlier of two repeats.
#guard admittedBy (viewAdmittingCheckProgramAdmission (unreadWide (wideNames 2000)))
#guard observe (viewAdmittingRunResultM (unreadWide (wideNames 2000))) == five
#guard refusedBy (viewAdmittingCheckProgramAdmission (unreadWide ("P7" :: wideNames 2000))) (.duplicateProperty "P7")
#guard refusedBy (viewAdmittingCheckProgramAdmission (unreadWide (wideNames 1000 ++ ["P3"] ++ (wideNames 2000).drop 1000)))
  (.duplicateProperty "P3")
#guard refusedBy (viewAdmittingCheckProgramAdmission (unreadWide (wideNames 2000 ++ ["P1999"]))) (.duplicateProperty "P1999")
#guard refusedBy (viewAdmittingCheckProgramAdmission (unreadWide (wideNames 2000 ++ ["P5", "P4"]))) (.duplicateProperty "P5")
-- The sorted test agrees with the ordered scan at every position of one repeat. The body admission's
-- question (`Algorithm.findDuplicatePropName`) was compiled before the theorem and runs the ordered
-- scan itself.
#guard (List.range 41).all fun position =>
  let names := (wideNames 40).take position ++ ["P9"] ++ (wideNames 40).drop position
  Algorithm.firstDuplicateNameSorted names == (wideLevel names).findDuplicatePropName
#guard Algorithm.firstDuplicateNameSorted (wideNames 40) == (wideLevel (wideNames 40)).findDuplicatePropName

end Witness

/-! ## 5. Axioms -/

/-- info: 'KatLang.DuplicateNameAdmission.checkProgramAdmission_eq_duplicateAdmitting' depends on axioms: [propext, Quot.sound] -/
#guard_msgs (whitespace := lax) in
#print axioms checkProgramAdmission_eq_duplicateAdmitting

/-- info: 'KatLang.DuplicateNameAdmission.runResultM_runState_duplicateAdmitting' depends on axioms: [propext, Classical.choice, Quot.sound] -/
#guard_msgs (whitespace := lax) in
#print axioms runResultM_runState_duplicateAdmitting

/-- info: 'KatLang.DuplicateNameAdmission.duplicateAdmittingRunResultM_eq' depends on axioms: [propext, Classical.choice, Quot.sound] -/
#guard_msgs (whitespace := lax) in
#print axioms duplicateAdmittingRunResultM_eq

/-- info: 'KatLang.Algorithm.firstDuplicateName_eq_sorted' depends on axioms: [propext, Classical.choice, Quot.sound] -/
#guard_msgs (whitespace := lax) in
#print axioms Algorithm.firstDuplicateName_eq_sorted

end KatLang.DuplicateNameAdmission
