import KatLangArityLaws.InternalStepAdmission

open KatLang KatLang.ValidationFrame KatLang.InternalStepAdmission KatLang.FormerDeclarationRules

/-!
# E-6: the public admission check applies the declaration identity rules

The owner decision of 2026-12-07 (option D) adds one step to the public admission check of
`lean/KatLang.lean`: right after the alias declaration field rule, `viewAdmittingCheckProgramAdmission` and
`viewAdmittingCheckAlgorithmAdmission` refuse a program whose explicit declaration identities are incoherent
(`declarationIdentityViolation?`). First THE PROPERTY IDENTITY RULE: one shared property identity must
denote one property definition (`propertyIdentityViolation?`, `AdmissionViolation.propertyIdentityConflict`).
Then THE OWNER VIEW RULE: different ordered property lists of one owner declaration must carry
distinct view tokens (`ownerViewViolation?`, `AdmissionViolation.ownerViewConflict`). Both compare
declaration data; neither evaluates a property. The host provenance check, the alias declaration rules,
the refusal of the internal materializer, the walk, the incoming check and identification are unchanged.

This module is the FROZEN LAYER of that change:

* **The former definitions** (§ 1): `viewAdmittingCheckAlgorithmAdmission`, `viewAdmittingValidateExplicitParamOutputInvariant`,
  `viewAdmittingCheckProgramAdmission`, `viewAdmittingValidateExplicitParamOutputInvariantExpr`, `viewAdmittingWithAdmittedProgram` and
  `viewAdmittingRunResultM` as they stood at `99b3aa48`, verbatim except for the `identityTrusting` names of the
  definitions and of the calls between them. The checks they call are unchanged and not copied.
* **The current check over the former one** (§ 2), for EVERY program: the current check returns the
  declaration identity violation exactly when the host provenance check and the alias declaration
  field rule are clean and a declaration identity rule refuses (`identityRefusal?`), and is the
  former check on every other program (`checkProgramAdmission_eq_identityTrusting`,
  `identityTrustingCheckProgramAdmission_eq`, `checkProgramAdmission_declarationIdentity`,
  `identityRefusal?_eq_none`, `identityRefusal?_some`); the algorithm-level check and entry add the
  same refusal (`checkAlgorithmAdmission_eq_identityTrusting`,
  `validateAlgorithm_runState_identityTrusting`).
* **The entry, the prefix and the public run** (§ 3): the former entry returns its check's translated
  outcome and its entry state (`identityTrustingValidate_runState`), and the former prefix splits over
  the former admission of the received program for every run it starts
  (`identityTrustingWithAdmittedProgram_runState`). From every entry state the current prefix and
  public run return the declaration identity error and that state when the new diagnostic applies to
  a received program with no activated host level (`receivedIdentityRefusal?`). Otherwise they agree
  with the former computations (`withAdmittedProgram_runState_identityTrusting`,
  `runResultM_runState_identityTrusting`); outside that diagnostic's domain they are equal
  computations (`identityTrustingValidate_eq`, `identityTrustingWithAdmittedProgram_eq`,
  `identityTrustingRunResultM_eq`).
* **The witness** (§ 4): the unmarked permutation of
  `docs/design/experiments/alias-scope-identity/ScopeIdentity.lean`. Two owner views `L` and `M` of one
  declaration give their slots the same property identities while the slots' alias declarations change
  places. The former check admitted it and the former run read ONE binding cell for both reads,
  `(10, 10)`; the current check refuses it with the property identity conflict. The witness is checked
  by compiled evaluation (`#guard`): the alias declaration rules compare `reprStr` text, which the
  kernel does not reduce.

`HostActivationAdmission`, the frozen layer of the change before this one, defines its former prefix
over the entry of § 1 and states its prefix and run theorems over the definitions of § 1. The kernel
checks the equalities; that the frozen copies are the `99b3aa48` source text is a source comparison.

The owner decision of 2026-12-08 (option 4) then added the internal step rule to both admission checks
(`InternalStepAdmission`). The nine theorems of §§ 2–3 that related the copies of § 1 to the current
checks, entries, prefix and run are stated over that module's frozen copies, with the same meaning as
before: `checkProgramAdmission_eq_identityTrusting`, `identityTrustingCheckProgramAdmission_eq`,
`checkAlgorithmAdmission_eq_identityTrusting`, `validateAlgorithm_runState_identityTrusting`,
`identityTrustingValidate_eq`, `withAdmittedProgram_runState_identityTrusting`,
`identityTrustingWithAdmittedProgram_eq`, `identityTrustingRunResultM_eq` and
`runResultM_runState_identityTrusting` name `stepAdmittingCheckProgramAdmission`,
`stepAdmittingCheckAlgorithmAdmission`, `stepAdmittingValidateAlgorithm`,
`stepAdmittingValidateExplicitParamOutputInvariantExpr`, `stepAdmittingWithAdmittedProgram` and
`stepAdmittingRunResultM`. That module states the checks, entries, prefix and run after it over those
copies for every program and algorithm: since the declaration structure rules (the owner decision of
2026-12-08 on declaration structure, option 4) those of `DeclarationStructureAdmission`, which states
the ones before the duplicate name rule (owner decision of 2026-12-10, option A-1) over its own copies;
`DuplicateNameAdmission` states the current ones over its own. The exact refusal
`checkProgramAdmission_declarationIdentity`, which the internal step rule, the declaration structure
rules and the duplicate name rule leave true, and the witness (§ 4) are stated over the current
definitions.
-/

/-! Since the owner decision of 2026-12-10, option B-2, the check this module calls current is the
check of `70429f81`, kept as `viewAdmittingCheckProgramAdmission` with its entries, prefix and run
(`FormerDeclarationRules` § 3): the one declaration rule replaced six of its rules, and no statement
here relates the two. -/

namespace KatLang.IdentityCoherenceAdmission

/-! ## 1. The former definitions (`lean/KatLang.lean` at `99b3aa48`) -/

/-- The former admission check of an algorithm tree. -/
def identityTrustingCheckAlgorithmAdmission (a : Algorithm) (name : Ident := "conditional") : Except AdmissionViolation Unit := do
  if let some violation := hostProvenanceViolation? (.algorithmExpr a) then
    .error violation
  if let some violation := aliasDeclarationFieldViolation? (.algorithmExpr a) then
    .error violation
  validateAlgorithmTree a name [] a.aliasCount

/-- The former algorithm admission entry. -/
def identityTrustingValidateAlgorithm (a : Algorithm) (name : Ident := "conditional") : EvalM Unit :=
  monadLift ((identityTrustingCheckAlgorithmAdmission a name).mapError AdmissionViolation.toError)

/-- The former `viewAdmittingCheckProgramAdmission`. -/
def identityTrustingCheckProgramAdmission (e : Expr) : Except AdmissionViolation Unit := do
  if let some violation := hostProvenanceViolation? e then
    .error violation
  if let some violation := aliasDeclarationFieldViolation? e then
    .error violation
  if e.holdsInternalMaterializer then
    .error .internalMaterializer
  validateExprTree e [] e.aliasCount

/-- The former `viewAdmittingValidateExplicitParamOutputInvariantExpr`. -/
def identityTrustingValidateExplicitParamOutputInvariantExpr (e : Expr) : EvalM Unit :=
  monadLift ((identityTrustingCheckProgramAdmission e).mapError AdmissionViolation.toError)

/-- The former `viewAdmittingWithAdmittedProgram`. -/
def identityTrustingWithAdmittedProgram {α : Type} (e : Expr) (run : Expr → EvalM α) : EvalM α := do
  validateIncomingProgram e
  let e := (identifyPropertyExpr e).run' 0
  identityTrustingValidateExplicitParamOutputInvariantExpr e
  run e

/-- The former `viewAdmittingRunResultM`. -/
def identityTrustingRunResultM (e : Expr) (rootRows : RootRowInputs := []) : EvalM Result :=
  identityTrustingWithAdmittedProgram e fun e => do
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

/-- The new diagnostic, where it takes precedence: the declaration identity violation of a program
    whose host provenance check and alias declaration field rule are clean. The former check could
    accept this tree or refuse it for a later violation (the internal materializer, the walk). -/
def identityRefusal? (e : Expr) : Option AdmissionViolation :=
  if (hostProvenanceViolation? e).isSome then none
  else if (aliasDeclarationFieldViolation? e).isSome then none
  else declarationIdentityViolation? e

/-- No declaration identity violation rules out the new diagnostic. -/
theorem identityRefusal?_eq_none {e : Expr} (h : declarationIdentityViolation? e = none) :
    identityRefusal? e = none := by
  unfold identityRefusal?
  rw [h]; split <;> (try split) <;> rfl

/-- The new diagnostic is always a declaration identity violation: the property identity conflict
    when the property identity rule refuses, and otherwise the owner view conflict. -/
theorem identityRefusal?_some {e : Expr} {v : AdmissionViolation} (h : identityRefusal? e = some v) :
    hostProvenanceViolation? e = none ∧ aliasDeclarationFieldViolation? e = none ∧
      declarationIdentityViolation? e = some v ∧
      ((∃ identity first second, propertyIdentityConflictExpr? e = some (identity, first, second) ∧
          v = .propertyIdentityConflict identity first.name second.name) ∨
        (propertyIdentityConflictExpr? e = none ∧ ∃ owner first second,
          ownerViewConflictExpr? e = some (owner, first, second) ∧ v = .ownerViewConflict owner.label)) := by
  unfold identityRefusal? at h
  cases hv : hostProvenanceViolation? e with
  | some w => rw [hv] at h; cases h
  | none =>
    cases hf : aliasDeclarationFieldViolation? e with
    | some w => rw [hv, hf] at h; cases h
    | none =>
      rw [hv, hf] at h
      simp only [Option.isSome_none, Bool.false_eq_true, ↓reduceIte] at h
      refine ⟨rfl, rfl, h, ?_⟩
      unfold declarationIdentityViolation? propertyIdentityViolation? ownerViewViolation? at h
      cases hp : propertyIdentityConflictExpr? e with
      | some triple =>
        rw [hp] at h
        obtain ⟨identity, first, second⟩ := triple
        cases h
        exact Or.inl ⟨identity, first, second, rfl, rfl⟩
      | none =>
        rw [hp] at h
        cases ho : ownerViewConflictExpr? e with
        | none => rw [ho] at h; cases h
        | some triple =>
          rw [ho] at h
          obtain ⟨owner, first, second⟩ := triple
          cases h
          exact Or.inr ⟨rfl, owner, first, second, rfl, rfl⟩

/-- For every program, the check before the internal step rule (`InternalStepAdmission`) returns the
    declaration identity violation when it takes precedence and the former outcome otherwise. -/
theorem checkProgramAdmission_eq_identityTrusting (e : Expr) :
    stepAdmittingCheckProgramAdmission e =
      match identityRefusal? e with
      | some v => .error v
      | none => identityTrustingCheckProgramAdmission e := by
  unfold stepAdmittingCheckProgramAdmission identityTrustingCheckProgramAdmission identityRefusal?
  cases hostProvenanceViolation? e <;> cases aliasDeclarationFieldViolation? e <;>
    cases declarationIdentityViolation? e <;> rfl

/-- Outside the declaration identity rules' domain the two checks have the same outcome. -/
theorem identityTrustingCheckProgramAdmission_eq {e : Expr} (h : identityRefusal? e = none) :
    identityTrustingCheckProgramAdmission e = stepAdmittingCheckProgramAdmission e := by
  rw [checkProgramAdmission_eq_identityTrusting, h]

/-- The algorithm-level check before the internal step rule adds exactly the same declaration identity
    refusal. -/
theorem checkAlgorithmAdmission_eq_identityTrusting (a : Algorithm) (name : Ident) :
    stepAdmittingCheckAlgorithmAdmission a name =
      match identityRefusal? (.algorithmExpr a) with
      | some v => .error v
      | none => identityTrustingCheckAlgorithmAdmission a name := by
  unfold stepAdmittingCheckAlgorithmAdmission identityTrustingCheckAlgorithmAdmission identityRefusal?
  cases hostProvenanceViolation? (.algorithmExpr a) <;> cases aliasDeclarationFieldViolation? (.algorithmExpr a) <;>
    cases declarationIdentityViolation? (.algorithmExpr a) <;> rfl

/-- The former algorithm entry returned its check's translated outcome and its entry state. -/
theorem identityTrustingValidateAlgorithm_runState (a : Algorithm) (name : Ident) (s : EvalState) :
    (identityTrustingValidateAlgorithm a name).runState s =
      ((identityTrustingCheckAlgorithmAdmission a name).mapError AdmissionViolation.toError, s) :=
  lift_runState _ _

/-- The algorithm entry before the internal step rule returns exactly the translated check and the
    original state. -/
theorem validateAlgorithm_runState_identityTrusting (a : Algorithm) (name : Ident) (s : EvalState) :
    (stepAdmittingValidateAlgorithm a name).runState s =
      match identityRefusal? (.algorithmExpr a) with
      | some v => (.error v.toError, s)
      | none => (identityTrustingValidateAlgorithm a name).runState s := by
  rw [stepAdmittingValidateAlgorithm_runState, checkAlgorithmAdmission_eq_identityTrusting]
  cases identityRefusal? (.algorithmExpr a) with
  | none => exact (lift_runState _ _).symm
  | some _ => rfl

/-- **THE EXACT REFUSAL.** With a clean host provenance check and a clean alias declaration field
    rule, a program whose declaration identity rules refuse is refused with that violation, before
    the internal step rule and the walk. -/
theorem checkProgramAdmission_declarationIdentity {e : Expr} {v : AdmissionViolation}
    (hv : hostProvenanceViolation? e = none) (hf : aliasDeclarationFieldViolation? e = none)
    (h : declarationIdentityViolation? e = some v) :
    viewAdmittingCheckProgramAdmission e = .error v := by
  unfold viewAdmittingCheckProgramAdmission
  rw [hv, hf, h]; rfl

/-! ## 3. The entry, the prefix and the public run -/

/-- The former entry returned its check's translated outcome and its entry state. -/
theorem identityTrustingValidate_runState (e : Expr) (s : EvalState) :
    (identityTrustingValidateExplicitParamOutputInvariantExpr e).runState s =
      ((identityTrustingCheckProgramAdmission e).mapError AdmissionViolation.toError, s) :=
  lift_runState _ _

/-- Outside the declaration identity rules' domain the former entry and the entry before the internal
    step rule are equal. -/
theorem identityTrustingValidate_eq {e : Expr} (h : identityRefusal? e = none) :
    identityTrustingValidateExplicitParamOutputInvariantExpr e =
      stepAdmittingValidateExplicitParamOutputInvariantExpr e := by
  unfold identityTrustingValidateExplicitParamOutputInvariantExpr stepAdmittingValidateExplicitParamOutputInvariantExpr
  rw [identityTrustingCheckProgramAdmission_eq h]

/-- The former admission of a received program: the incoming check of the tree as received, then the
    former public admission check of the identified tree. -/
def identityTrustingAdmitReceived (e : Expr) : Except AdmissionViolation Unit := do
  checkIncomingProgram e
  identityTrustingCheckProgramAdmission ((identifyPropertyExpr e).run' 0)

theorem identityTrustingAdmitReceived_of_clean {e : Expr} (h : e.holdsActivatedHostLevel = false) :
    identityTrustingAdmitReceived e = identityTrustingCheckProgramAdmission ((identifyPropertyExpr e).run' 0) := by
  unfold identityTrustingAdmitReceived checkIncomingProgram
  rw [h]
  rfl

theorem identityTrustingAdmitReceived_of_activated {e : Expr} (h : e.holdsActivatedHostLevel = true) :
    identityTrustingAdmitReceived e = .error .hostMisplaced := by
  unfold identityTrustingAdmitReceived checkIncomingProgram
  rw [h]
  rfl

/-- The former prefix applied the incoming entry to the program as received and the former entry to
    the identified program, then passed it on. -/
theorem identityTrustingWithAdmittedProgram_split {α : Type} (e : Expr) (run : Expr → EvalM α) :
    identityTrustingWithAdmittedProgram e run =
      validateIncomingProgram e >>= fun _ =>
        identityTrustingValidateExplicitParamOutputInvariantExpr ((identifyPropertyExpr e).run' 0) >>= fun _ =>
          run ((identifyPropertyExpr e).run' 0) := rfl

/-- The former prefix over the former admission of the received program, for every run it starts and
    every entry state. -/
theorem identityTrustingWithAdmittedProgram_runState {α : Type} (e : Expr) (run : Expr → EvalM α) (s : EvalState) :
    (identityTrustingWithAdmittedProgram e run).runState s =
      match identityTrustingAdmitReceived e with
      | .ok () => (run ((identifyPropertyExpr e).run' 0)).runState s
      | .error v => (.error v.toError, s) := by
  rw [identityTrustingWithAdmittedProgram_split, EvalM.bind_runState, validateIncoming_runState]
  unfold identityTrustingAdmitReceived
  cases checkIncomingProgram e with
  | error v => rfl
  | ok u =>
    cases u
    show (identityTrustingValidateExplicitParamOutputInvariantExpr _ >>= _).runState s = _
    rw [EvalM.bind_runState, identityTrustingValidate_runState]
    cases identityTrustingCheckProgramAdmission ((identifyPropertyExpr e).run' 0) <;> rfl

/-- The new diagnostic of a received program: none when the incoming check refuses it (both prefixes
    then report the misplaced token), and otherwise that of its identified tree. -/
def receivedIdentityRefusal? (e : Expr) : Option AdmissionViolation :=
  match e.holdsActivatedHostLevel with
  | true => none
  | false => identityRefusal? ((identifyPropertyExpr e).run' 0)

/-- For every continuation and entry state, a declaration identity violation of a received program
    with no activated host level makes the prefix before the internal step rule return its error and
    the entry state. In every other case the two prefixes agree. -/
theorem withAdmittedProgram_runState_identityTrusting {α : Type} (e : Expr) (run : Expr → EvalM α) (s : EvalState) :
    (stepAdmittingWithAdmittedProgram e run).runState s =
      match receivedIdentityRefusal? e with
      | some v => (.error v.toError, s)
      | none => (identityTrustingWithAdmittedProgram e run).runState s := by
  rw [stepAdmittingWithAdmittedProgram_runState, identityTrustingWithAdmittedProgram_runState]
  unfold receivedIdentityRefusal?
  cases h : e.holdsActivatedHostLevel with
  | true =>
    rw [stepAdmittingAdmitReceived_of_activated h, identityTrustingAdmitReceived_of_activated h]
  | false =>
    rw [stepAdmittingAdmitReceived_of_clean h, identityTrustingAdmitReceived_of_clean h,
      checkProgramAdmission_eq_identityTrusting]
    cases identityRefusal? ((identifyPropertyExpr e).run' 0) <;> rfl

/-- The two prefixes are equal outside the declaration identity rules' domain on the received
    program. -/
theorem identityTrustingWithAdmittedProgram_eq {α : Type} (e : Expr) (run : Expr → EvalM α)
    (h : receivedIdentityRefusal? e = none) :
    identityTrustingWithAdmittedProgram e run = stepAdmittingWithAdmittedProgram e run :=
  EvalM.ext fun s => by rw [withAdmittedProgram_runState_identityTrusting, h]

/-- For every root-row input the two public runs are equal computations outside the declaration
    identity rules' domain on the received program. -/
theorem identityTrustingRunResultM_eq (e : Expr) (rootRows : RootRowInputs)
    (h : receivedIdentityRefusal? e = none) :
    identityTrustingRunResultM e rootRows = stepAdmittingRunResultM e rootRows := by
  unfold identityTrustingRunResultM stepAdmittingRunResultM
  rw [identityTrustingWithAdmittedProgram_eq _ _ h]
  -- The two runs now differ only in their `match` auxiliaries, one per definition.
  rfl

/-- For every program, root-row input and entry state, a declaration identity violation of a received
    program with no activated host level makes the public run before the internal step rule yield its
    error and the entry state. In every other case the public runs agree. -/
theorem runResultM_runState_identityTrusting (e : Expr) (rootRows : RootRowInputs) (s : EvalState) :
    (stepAdmittingRunResultM e rootRows).runState s =
      match receivedIdentityRefusal? e with
      | some v => (.error v.toError, s)
      | none => (identityTrustingRunResultM e rootRows).runState s := by
  cases h : receivedIdentityRefusal? e with
  | none => rw [identityTrustingRunResultM_eq e rootRows h]
  | some v =>
    unfold stepAdmittingRunResultM
    rw [withAdmittedProgram_runState_identityTrusting, h]

/-! ## 4. The witness -/

namespace Witness

/-- The runtime alias row of `ScopeIdentity.lean`: `Pick(tick()).Algorithm`. Its first establishment
    selects `Ten`, a second one `Hun`. -/
def row : Expr := .dotCall (.call (.resolve "Pick") [.call (.resolve "tick") []]) "Algorithm" none

/-- The alias of declaration `declaration` over that row. -/
def aliasOf (declaration : Nat) : Algorithm := .alias none [] [] row (some (.shared declaration))

/-- An owner view of declaration `owner`: slot `A` (exported) holds alias `first`, slot `B`
    (local-only on `k`) holds alias `second`, under the slot identities `a` and `b`. -/
def view (first second : Nat) (owner : PropertyIdentity) (a b : Option PropertyIdentity) : Algorithm :=
  (alg [] []
    [{ privateProp "A" (aliasOf first) with identity := a },
     { privateLocalProp "B" (.localCapturedAncestorParams ["k"]) (aliasOf second) with identity := b }]
    [.num 0]).withDeclarationId (some owner)

def library : List PropDef :=
  [ privateProp "Cap" (algWithParameters [{ name := "r", kind := .metaRef }] [] [] [.param "r"]),
    privateProp "Ten" (alg ["x"] [] [] [.binary .mul (.param "x") (.num 10)]),
    privateProp "Hun" (alg ["x"] [] [] [.binary .mul (.param "x") (.num 100)]),
    privateProp "Pick" (alg ["n"] [] [] [.call (.resolve "if")
      [.comparison (.param "n") [{ op := .eq, operand := .num 1 }],
       .call (.resolve "Cap") [.call (.resolve "Ten") [.num 0]],
       .call (.resolve "Cap") [.call (.resolve "Hun") [.num 0]]]]) ]

/-- `F(k) = { L = l; M = m; L.A(1), M.B(1) }`, `F(0)`. -/
def program : Expr :=
  .algorithmExpr (alg [] [] (library ++ [privateProp "F" (alg ["k"] []
    [privateProp "L" (view 7 8 (.shared 20) (some (.shared 10)) (some (.shared 11))),
     privateProp "M" (view 8 7 (.shared 20) (some (.shared 10)) (some (.shared 11)))]
    [.dotCall (.resolve "L") "A" (some [.num 1]), .dotCall (.resolve "M") "B" (some [.num 1])])])
    [.call (.resolve "F") [.num 0]])

/-- The identified witness, which both checks are given. -/
def identified : Expr := (identifyPropertyExpr program).run' 0

/-- The neutral value of a run and the number of binding cells it recorded. -/
def observe (run : EvalM Result) : String × Nat :=
  match run.runState EvalState.empty with
  | (.ok (.sequenceValue [.atom a, .atom b]), state) => (s!"({a}, {b})", state.aliasCells.length)
  | (.ok _, state) => ("other", state.aliasCells.length)
  | (.error err, state) => (reprStr err, state.aliasCells.length)

-- The former check admitted the witness; the current one refuses it with the property identity
-- conflict of slot identity 10, which both views give to `A`.
#guard reprStr (identityTrustingCheckProgramAdmission identified) ==
  reprStr (Except.ok () : Except AdmissionViolation Unit)
#guard reprStr (viewAdmittingCheckProgramAdmission identified) ==
  reprStr (Except.error (.propertyIdentityConflict 10 "A" "A") : Except AdmissionViolation Unit)
#guard reprStr (identityRefusal? identified) ==
  reprStr (some (AdmissionViolation.propertyIdentityConflict 10 "A" "A"))
#guard match identified with
  | .algorithmExpr a =>
      (identityTrustingCheckAlgorithmAdmission a).isOk &&
      reprStr (viewAdmittingCheckAlgorithmAdmission a) ==
        reprStr (Except.error (.propertyIdentityConflict 10 "A" "A") : Except AdmissionViolation Unit)
  | _ => false

-- The former run evaluated it and read one binding cell for both reads, `(10, 10)`; the current run
-- refuses it at admission with the property identity diagnostic and records no cell.
#guard observe (identityTrustingRunResultM program) == ("(10, 10)", 1)
#guard observe (viewAdmittingRunResultM program) ==
  (reprStr (Error.illegalInEval (propertyIdentityConflictMessage 10 "A" "A")), 0)

end Witness

/-! ## 5. Axioms -/

/-- info: 'KatLang.IdentityCoherenceAdmission.checkProgramAdmission_eq_identityTrusting' depends on axioms: [propext, Quot.sound] -/
#guard_msgs (whitespace := lax) in
#print axioms checkProgramAdmission_eq_identityTrusting

/-- info: 'KatLang.IdentityCoherenceAdmission.runResultM_runState_identityTrusting' depends on axioms: [propext, Classical.choice, Quot.sound] -/
#guard_msgs (whitespace := lax) in
#print axioms runResultM_runState_identityTrusting

/-- info: 'KatLang.IdentityCoherenceAdmission.identityTrustingRunResultM_eq' depends on axioms: [propext, Classical.choice, Quot.sound] -/
#guard_msgs (whitespace := lax) in
#print axioms identityTrustingRunResultM_eq

/-- info: 'KatLang.IdentityCoherenceAdmission.identityRefusal?_some' depends on axioms: [propext, Quot.sound] -/
#guard_msgs (whitespace := lax) in
#print axioms identityRefusal?_some

end KatLang.IdentityCoherenceAdmission
