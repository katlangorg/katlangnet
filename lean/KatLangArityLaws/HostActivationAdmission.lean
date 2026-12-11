import KatLangArityLaws.IdentityCoherenceAdmission

open KatLang KatLang.ValidationFrame KatLang.IdentityCoherenceAdmission KatLang.FormerDeclarationRules

/-!
# E-6: the public run refuses an activated host level as received

The owner decision of 2026-12-07 (option 2) adds one check to the admission prefix
`viewAdmittingWithAdmittedProgram` of `lean/KatLang.lean`, which `viewAdmittingRunResultM` and the counted runners of the test
corpora share. Before identification, the prefix checks the program AS RECEIVED
(`validateIncomingProgram`, pure `checkIncomingProgram`): a host level — a scope level whose identity
slot holds a host-scope token, `PropertyIdentity.host` — that also carries a runtime activation is
refused with `AdmissionViolation.hostMisplaced` (`Expr.holdsActivatedHostLevel`). Identification
(`identifyPropertyScope`) gives every scope level no activation, so the public admission check of
the identified tree never saw that combination: the former public run admitted such a tree, or
refused it for a violation of the identified tree, while the raw check `viewAdmittingCheckProgramAdmission`, given
the tree as received, already refused it as misplaced. The raw check, the algorithm-level check
`viewAdmittingCheckAlgorithmAdmission`, identification and the checks of the identified tree are unchanged, and a
level that carries an activation and no host token is still admitted.

This module is the FROZEN LAYER of that change:

* **The former definitions** (§ 1): `viewAdmittingWithAdmittedProgram` and `viewAdmittingRunResultM` as they stood at
  `9c1d57a3`, verbatim except for the `identifiedOnly` names of the definitions and of the call
  between them. The checks they call are unchanged and not copied.
* **The prefix and the public run over the former ones** (§ 2), for EVERY program, continuation,
  root-row input and entry state: a program that holds an activated host level yields the
  `hostMisplaced` error and the entry state, and on every other program the current and former
  computations agree (`withAdmittedProgram_runState_identifiedOnly`,
  `runResultM_runState_identifiedOnly`) and are equal computations
  (`identifiedOnlyWithAdmittedProgram_eq`, `identifiedOnlyRunResultM_eq`). The former prefix split
  over the public admission check of the identified tree alone
  (`identifiedOnlyWithAdmittedProgram_runState`).
* **The witness** (§ 3): the block whose body is `1` under the host level of token `4` that carries
  the activation `3`. The former public run admitted it and returned `1`; the current one refuses it
  from every entry state with the misplaced-token error and that state (`Witness.refused`). The
  former outcome is checked by compiled evaluation (`#guard`): the host provenance check compares
  `reprStr` text, which the kernel does not reduce.

THE CHANGE OF THE CONTRACT. On a program that holds an activated host level, the former public run
applied the public admission check to the identified tree, so it admitted the program and ran it
on that tree, or refused it with that tree's first violation (another misplaced or an incoherent host
token, an alias declaration or field conflict, the internal materializer, a walk violation); the
current run refuses it with `hostMisplaced` before identification. On every other program nothing
changed. The public C# scope exposes no activation setter. Friend tests can assign runtime state, but the
Lean encoder rejects a scope with an owner or activation before assigning a host token. Every host
level the encoder emits has no activation.

`AliasFieldAdmission`, the frozen layer of the change before this one, states its prefix and run
theorems over the copies of § 1. The kernel checks the equalities; that the frozen copies are the
`9c1d57a3` source text is a source comparison.

The owner decision of 2026-12-07 (option D) then added the declaration identity rules to the public
admission check (`IdentityCoherenceAdmission`). The former prefix of § 1 calls the entry it called
before that change, `IdentityCoherenceAdmission`'s frozen copy
`identityTrustingValidateExplicitParamOutputInvariantExpr`, and the prefix and run theorems of § 2
are stated over that module's frozen copies `identityTrustingWithAdmittedProgram` and
`identityTrustingRunResultM`, with the same meaning as before. That module states the prefix and run
before the internal step rule over those copies for every program
(`withAdmittedProgram_runState_identityTrusting`, `runResultM_runState_identityTrusting`), and
`InternalStepAdmission` states the prefix and run before the declaration structure rules over those
(the internal step rule: `withAdmittedProgram_runState_stepAdmitting`, `runResultM_runState_stepAdmitting`),
and `DeclarationStructureAdmission` states the prefix and run before the duplicate name rule over those
(the declaration structure rules: `withAdmittedProgram_runState_structureTrusting`,
`runResultM_runState_structureTrusting`); both rules are owner decisions of 2026-12-08 (each its option
4). `DuplicateNameAdmission` states the current prefix and run over its own copies (the duplicate name
rule, owner decision of 2026-12-10, option A-1: `withAdmittedProgram_runState_duplicateAdmitting`,
`runResultM_runState_duplicateAdmitting`). The refusal of the witness (§ 3) is stated over the current
public run.
-/

/-! Since the owner decision of 2026-12-10, option B-2, the check this module calls current is the
check of `70429f81`, kept as `viewAdmittingCheckProgramAdmission` with its entries, prefix and run
(`FormerDeclarationRules` § 3): the one declaration rule replaced six of its rules, and no statement
here relates the two. -/

namespace KatLang.HostActivationAdmission

/-! ## 1. The former definitions (`lean/KatLang.lean` at `9c1d57a3`) -/

/-- The former `viewAdmittingWithAdmittedProgram`. Its entry is the one it called before the declaration identity
    rules (`IdentityCoherenceAdmission`). -/
def identifiedOnlyWithAdmittedProgram {α : Type} (e : Expr) (run : Expr → EvalM α) : EvalM α := do
  let e := (identifyPropertyExpr e).run' 0
  identityTrustingValidateExplicitParamOutputInvariantExpr e
  run e

/-- The former `viewAdmittingRunResultM`. -/
def identifiedOnlyRunResultM (e : Expr) (rootRows : RootRowInputs := []) : EvalM Result :=
  identifiedOnlyWithAdmittedProgram e fun e => do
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

/-! ## 2. The prefix and the public run over the former ones -/

/-- The former prefix applied the public admission entry to the identified program, then passed it
    on. -/
theorem identifiedOnlyWithAdmittedProgram_split {α : Type} (e : Expr) (run : Expr → EvalM α) :
    identifiedOnlyWithAdmittedProgram e run =
      identityTrustingValidateExplicitParamOutputInvariantExpr ((identifyPropertyExpr e).run' 0) >>= fun _ =>
        run ((identifyPropertyExpr e).run' 0) := rfl

/-- The former prefix over the public admission check of the identified tree, for every run it
    starts and every entry state. -/
theorem identifiedOnlyWithAdmittedProgram_runState {α : Type} (e : Expr) (run : Expr → EvalM α) (s : EvalState) :
    (identifiedOnlyWithAdmittedProgram e run).runState s =
      match identityTrustingCheckProgramAdmission ((identifyPropertyExpr e).run' 0) with
      | .ok () => (run ((identifyPropertyExpr e).run' 0)).runState s
      | .error v => (.error v.toError, s) := by
  rw [identifiedOnlyWithAdmittedProgram_split, EvalM.bind_runState, identityTrustingValidate_runState]
  cases identityTrustingCheckProgramAdmission ((identifyPropertyExpr e).run' 0) <;> rfl

/-- **THE CHANGE OF THE PREFIX.** For every continuation and entry state, a program that holds an
    activated host level yields the misplaced-token error and the entry state, before identification.
    On every other program the two prefixes agree. -/
theorem withAdmittedProgram_runState_identifiedOnly {α : Type} (e : Expr) (run : Expr → EvalM α) (s : EvalState) :
    (identityTrustingWithAdmittedProgram e run).runState s =
      match e.holdsActivatedHostLevel with
      | true => (.error AdmissionViolation.hostMisplaced.toError, s)
      | false => (identifiedOnlyWithAdmittedProgram e run).runState s := by
  rw [identityTrustingWithAdmittedProgram_runState, identifiedOnlyWithAdmittedProgram_runState]
  cases h : e.holdsActivatedHostLevel with
  | true => rw [identityTrustingAdmitReceived_of_activated h]
  | false => rw [identityTrustingAdmitReceived_of_clean h]; rfl

/-- The two prefixes are equal on every program that holds no activated host level. -/
theorem identifiedOnlyWithAdmittedProgram_eq {α : Type} (e : Expr) (run : Expr → EvalM α)
    (h : e.holdsActivatedHostLevel = false) :
    identifiedOnlyWithAdmittedProgram e run = identityTrustingWithAdmittedProgram e run :=
  EvalM.ext fun s => by rw [withAdmittedProgram_runState_identifiedOnly, h]

/-- For every root-row input the two public runs are equal computations on every program that holds
    no activated host level. -/
theorem identifiedOnlyRunResultM_eq (e : Expr) (rootRows : RootRowInputs)
    (h : e.holdsActivatedHostLevel = false) :
    identifiedOnlyRunResultM e rootRows = identityTrustingRunResultM e rootRows := by
  unfold identifiedOnlyRunResultM identityTrustingRunResultM
  rw [identifiedOnlyWithAdmittedProgram_eq _ _ h]
  -- The two runs now differ only in their `match` auxiliaries, one per definition.
  rfl

/-- **THE CHANGE OF THE PUBLIC RUN.** For every program, root-row input and entry state, a program
    that holds an activated host level yields the misplaced-token error and the entry state. On every
    other program the public runs agree. -/
theorem runResultM_runState_identifiedOnly (e : Expr) (rootRows : RootRowInputs) (s : EvalState) :
    (identityTrustingRunResultM e rootRows).runState s =
      match e.holdsActivatedHostLevel with
      | true => (.error AdmissionViolation.hostMisplaced.toError, s)
      | false => (identifiedOnlyRunResultM e rootRows).runState s := by
  cases h : e.holdsActivatedHostLevel with
  | false => rw [identifiedOnlyRunResultM_eq e rootRows h]
  | true =>
    unfold identityTrustingRunResultM
    rw [withAdmittedProgram_runState_identifiedOnly, h]

/-! ## 3. The witness -/

namespace Witness

/-- The block whose body is `1` under the host level of token `4` that carries the activation `3`
    (`ValidationFrameGuards.hostWithActivation`). -/
def program : Expr :=
  .algorithmExpr (.mk (some (.mk none [] [] [] [] [] (some 3) (some (.host 4)))) [] [] [] [.num 1])

/-- The same block under the host level of token `4` with no activation. -/
def hostOnly : Expr :=
  .algorithmExpr (.mk (some (.mk none [] [] [] [] [] none (some (.host 4)))) [] [] [] [.num 1])

/-- The received witness holds an activated host level; the host-token-only level does not. -/
theorem holds : program.holdsActivatedHostLevel = true ∧ hostOnly.holdsActivatedHostLevel = false :=
  ⟨by decide +kernel, by decide +kernel⟩

/-- **THE REFUSAL.** From every entry state the current public run refuses the witness with the
    misplaced-token error and returns that state, for every root-row input. -/
theorem refused (rootRows : RootRowInputs) (s : EvalState) :
    (viewAdmittingRunResultM program rootRows).runState s = (.error (.illegalInEval hostIdentityMisplacedMessage), s) := by
  have hn : DuplicateNameAdmission.receivedDuplicateRefusal? program = none := by
    unfold DuplicateNameAdmission.receivedDuplicateRefusal?
    rw [holds.1]
  have hd : DeclarationStructureAdmission.receivedStructureRefusal? program = none := by
    unfold DeclarationStructureAdmission.receivedStructureRefusal?
    rw [holds.1]
  have hs : InternalStepAdmission.receivedStepRefusal? program = none := by
    unfold InternalStepAdmission.receivedStepRefusal?
    rw [holds.1]
  have h : receivedIdentityRefusal? program = none := by
    unfold receivedIdentityRefusal?
    rw [holds.1]
  rw [DuplicateNameAdmission.runResultM_runState_duplicateAdmitting, hn]
  show (DuplicateNameAdmission.duplicateAdmittingRunResultM program rootRows).runState s = _
  rw [DeclarationStructureAdmission.runResultM_runState_structureTrusting, hd]
  show (DeclarationStructureAdmission.structureTrustingRunResultM program rootRows).runState s = _
  rw [InternalStepAdmission.runResultM_runState_stepAdmitting, hs]
  show (InternalStepAdmission.stepAdmittingRunResultM program rootRows).runState s = _
  rw [runResultM_runState_identityTrusting, h]
  show (identityTrustingRunResultM program rootRows).runState s = _
  rw [runResultM_runState_identifiedOnly, holds.1]
  rfl

-- The raw check refuses the received witness as misplaced. Identification clears its activation, so
-- the identified tree holds no activated host level and the public admission check accepts it.
#guard reprStr (viewAdmittingCheckProgramAdmission program) ==
  reprStr (Except.error .hostMisplaced : Except AdmissionViolation Unit)
#guard !((identifyPropertyExpr program).run' 0).holdsActivatedHostLevel
#guard reprStr (viewAdmittingCheckProgramAdmission ((identifyPropertyExpr program).run' 0)) ==
  reprStr (Except.ok () : Except AdmissionViolation Unit)

-- The former public run admitted the witness and returned `1`, as both runs do for the host level
-- without its activation; the current run refuses the witness.
#guard match (identifiedOnlyRunResultM program).run EvalState.empty with
  | .ok (r, _) => reprStr r == reprStr (Result.atom 1)
  | .error _ => false
#guard reprStr (runResult hostOnly) == reprStr (Except.ok (Result.atom 1) : Except Error Result)
#guard match (identifiedOnlyRunResultM hostOnly).run EvalState.empty with
  | .ok (r, _) => reprStr r == reprStr (Result.atom 1)
  | .error _ => false
#guard reprStr (runResult program) ==
  reprStr (Except.error (.illegalInEval hostIdentityMisplacedMessage) : Except Error Result)

end Witness

/-! ## 4. Axioms -/

/-- info: 'KatLang.HostActivationAdmission.withAdmittedProgram_runState_identifiedOnly' depends on axioms: [propext, Quot.sound] -/
#guard_msgs (whitespace := lax) in
#print axioms withAdmittedProgram_runState_identifiedOnly

/-- info: 'KatLang.HostActivationAdmission.runResultM_runState_identifiedOnly' depends on axioms: [propext, Classical.choice, Quot.sound] -/
#guard_msgs (whitespace := lax) in
#print axioms runResultM_runState_identifiedOnly

/-- info: 'KatLang.HostActivationAdmission.identifiedOnlyRunResultM_eq' depends on axioms: [propext, Classical.choice, Quot.sound] -/
#guard_msgs (whitespace := lax) in
#print axioms identifiedOnlyRunResultM_eq

/-- info: 'KatLang.HostActivationAdmission.Witness.refused' depends on axioms: [propext, Classical.choice, Quot.sound] -/
#guard_msgs (whitespace := lax) in
#print axioms Witness.refused

end KatLang.HostActivationAdmission
