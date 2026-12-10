import KatLangArityLaws.ValidationFrame

open KatLang KatLang.EvaluatorCore KatLang.ValidationFrame

/-!
# E-6 Tier 3: the admitted set of the pre-evaluation validation

E-6 Tier 2 (`ValidationFrame`) proved WHAT the validation does to a run — it returns its entry
state, fails only with a `ValidatorError`, never yields the incomplete outcome, and its outcome does
not depend on the entry state. This module states WHICH trees it accepts.

* **The admitted set** (§ 2): `AdmittedAlgorithm` / `AdmittedScope` / `AdmittedExpr`, a
  declarative, monad-free and state-free predicate over the WHOLE tree the validator walks:
  every algorithm node satisfies its node conditions (no singleton sequence pattern, at most one
  collecting capture per level, no repeated name over a collector, no invalid `meta` parameter,
  explicit parameters only with output, no collecting binder directly among a clause family's
  call arguments (Q-47), uniform clause-family arities, an alias target that is either a static
  path or a runtime alias row, and no static alias cycle), with the static chain and alias count
  the validator uses at that node, and every child the validator visits — opens, properties, output rows,
  branch bodies, alias targets, host-built parent scopes and their members, every
  subexpression — is admitted in turn. `Admitted e` adds the HOST-LEAN-O6 provenance check,
  which ends with the FWD-03 alias declaration rule (§ 5), the FWD-03 alias declaration field rule
  (§ 5, `aliasDeclarationFieldViolation?`), the declaration identity rules (§ 5,
  `declarationIdentityViolation?`) and the absence of every internal pipeline step anywhere in
  the tree (`internalStepViolation?`, owner decision of 2026-12-08, option 4: the materializer, the
  map element, filter verdict and take verdict steps; `public_refused_internalMaterializer`,
  `public_refused_internalStep`), then the declaration structure rules (`declarationStructureViolation?`,
  the owner decision of 2026-12-08 on declaration structure, its option 4: an owner view presents one
  ordered list of written `open` targets, and a standalone algorithm declaration one written body;
  `public_refused_declarationStructure`, `public_refused_ownerOpens`, `public_refused_algorithmBody`),
  then the duplicate name rule (`duplicateNameViolation?`, owner decision of 2026-12-10, option A-1: no
  declaration level of the tree declares a name more than once; `public_refused_duplicateName`).
  `AdmittedRoot` adds the same conditions to an algorithm tree.
* **The characterization** (§ 3): `validate_ok_iff` — the validation of `e` returns `ok` (from
  ANY entry state) exactly when `Admitted e`; `validate_error_iff` — it fails, with a validator
  error and the state unchanged, exactly when `¬ Admitted e`. The validation is the lift of the
  pure public admission check, translated by `AdmissionViolation.toError`
  (`ValidationFrame.validate_runState`), and the translation keeps success (`ok_mapError`), so both
  read the pure characterization `checkProgramAdmission_ok_iff`. The tree-level forms are the pure
  walk's `validateAlgorithmTree_passes`, `validateScopeTree_passes`, `validateExprTree_passes`
  (success of the `Except AdmissionViolation Unit` walk); the algorithm-level entry
  `validateAlgorithm_ok_iff`, over `checkAlgorithmAdmission_ok_iff`.
* **The public run** (§ 4): `runResultM e rootRows` first checks the program AS RECEIVED — a host
  level that carries an activation is refused with the misplaced-token error
  (`public_refused_incoming`, owner decision of 2026-12-07, option 2) — and then validates the
  IDENTIFIED tree `(identifyPropertyExpr e).run' 0`, whatever root-row input facts it is given
  (Q-42: the facts take no part in admission). The received program is admitted
  (`AdmittedReceived`) when it holds no activated host level and its identified tree is in the
  admitted set. If it is not admitted the public run refuses at once with a validator error and its
  entry state (`public_refused_received`; `public_refused` for an identified tree outside the
  admitted set); if it is, the public run IS the root step (`public_admitted`). Admission says
  nothing about a missing root input: that is a failure of the root step, raised where the rows
  require it (`missingRootInputsWith`), never a refusal. In pure form (`public_split_pure`,
  production's instance of `ValidationFrame.runResultWith_split_pure`): the public run is the root
  step from the ENTRY state when `admitReceived` accepts the program, and the error of its first
  violation with the entry state when it refuses it; on a program with no activated host level that
  is the public admission check of the identified tree alone (`public_split_clean`).
  `public_refused_received` and `public_admitted` read it with the pure characterization
  (`admitReceived_ok_iff_admitted`) and the translation's error set
  (`AdmissionViolation.validatorError`). The outcome-form incompletion corollary: the public outcome
  is incomplete exactly when the received program is admitted and the root step is incomplete
  (`public_incomplete_iff_root`), from `EvalState.empty` in fuel form
  (`public_incomplete_from_empty`). This relates outcomes only, through
  `PublicRunBridge.Incomplete`; it does not say whether a public incomplete outcome may or should
  occur (Constitution Q-82, open).
* **The alias declaration rule** (§ 5, FWD-03): the host-provenance check splits into the
  host-token scan and the alias declaration rule (`hostProvenanceViolation_none_iff`); a reported
  conflict is never spurious (`aliasDeclarationConflictIn_sound`); a conflicting identified tree is
  refused at admission with the entry state (`public_refused_aliasDeclaration`, exact form
  `public_refused_aliasDeclaration_exact`). The field rule (owner decision of 2026-12-07, option 2)
  scans the same occurrences (`aliasFieldOccurrencesExpr_toOccurrence`), never refuses spuriously
  (`aliasDeclarationFieldConflictIn_sound`) and refuses at admission with the entry state
  (`public_refused_aliasDeclarationField`, exact form `public_refused_aliasDeclarationField_exact`).
  The declaration identity rules (owner decision of 2026-12-07, option D) follow: a property identity
  or owner view refusal is never spurious (`propertyIdentityConflictIn_sound`,
  `ownerViewConflictIn_sound`), and such a tree is refused at admission with the entry state
  (`public_refused_declarationIdentity`, `public_refused_propertyIdentity`, `public_refused_ownerView`;
  exact forms `public_refused_propertyIdentity_exact`, `public_refused_ownerView_exact`).
  The exact forms, `public_refused_internalMaterializer` and `public_refused_internalStep` read a
  received program that holds no activated host level, which the incoming check refuses first.

What is NOT re-expressed: the node conditions are the validator's own total executable checks
(`Algorithm.hasSingletonSequencePattern`, `staticAliasCycle`, `hostProvenanceViolation?`, …), named
as such, not restated in a second vocabulary; and the admitted set is a set of IDENTIFIED trees —
how identification moves a source tree into or out of it is not characterized here.
-/

namespace KatLang.AdmittedSet

/-! ## 1. Pure success

The validation walk is pure (`Except AdmissionViolation Unit`), so the admitted-set proofs below
read success of pure steps: a step followed by a continuation succeeds exactly when both do, with
no state to thread. The lemmas hold for every error type. -/

theorem ok_pure {ε : Type} : ((pure () : Except ε PUnit) = .ok ()) ↔ True := ⟨fun _ => trivial, fun _ => rfl⟩

theorem ok_error {ε : Type} {e : ε} : ((Except.error e : Except ε PUnit) = .ok ()) ↔ False :=
  ⟨fun h => (nomatch h), False.elim⟩

/-- A failed check fails its whole continuation, unvisited (used top-down, `↓`). -/
theorem ok_error_bind {ε α : Type} {e : ε} {k : α → Except ε PUnit} :
    ((Except.error e >>= k) = .ok ()) ↔ False :=
  ⟨fun h => (nomatch h), False.elim⟩

theorem ok_ite {ε : Type} {c : Prop} [Decidable c] {m m' : Except ε PUnit} :
    ((if c then m else m') = .ok ()) ↔ (c → m = .ok ()) ∧ (¬ c → m' = .ok ()) := by
  by_cases hc : c <;> simp [hc]

/-- A step followed by a continuation succeeds exactly when both succeed. -/
theorem ok_bind {ε : Type} {m : Except ε PUnit} {k : PUnit → Except ε PUnit} :
    ((m >>= k) = .ok ()) ↔ m = .ok () ∧ k () = .ok () := by
  cases m with
  | ok u => exact ⟨fun h => ⟨rfl, h⟩, fun h => h.2⟩
  | error e => exact ⟨fun h => (nomatch h), fun h => (nomatch h.1)⟩

/-- A `for` loop succeeds exactly when every iteration succeeds. -/
theorem ok_forIn {ε α : Type} (l : List α) (g : α → Except ε PUnit) :
    ((forIn l PUnit.unit fun x (_ : PUnit) => do g x; pure (ForInStep.yield PUnit.unit)) = .ok ()) ↔
      ∀ x ∈ l, g x = .ok () := by
  induction l with
  | nil =>
    constructor
    · intro _ _ h; cases h
    · intro _; rfl
  | cons x xs ih =>
    rw [List.forIn_cons]
    cases hx : g x with
    | ok u =>
      constructor
      · intro h y hy
        rcases List.mem_cons.1 hy with rfl | hy
        · exact hx
        · exact (ih.1 h) y hy
      · intro h
        exact ih.2 (fun y hy => h y (List.mem_cons_of_mem _ hy))
    | error e =>
      constructor
      · intro h; cases h
      · intro h
        have hgx := h x List.mem_cons_self
        rw [hx] at hgx; cases hgx

/-- An `attach`ed `forM` succeeds exactly when every element succeeds. -/
theorem ok_forM_attach {ε α : Type} (l : List α) (f : {x // x ∈ l} → Except ε PUnit) :
    (l.attach.forM f = .ok ()) ↔ ∀ x (hx : x ∈ l), f ⟨x, hx⟩ = .ok () := by
  suffices h : ∀ (l' : List {x // x ∈ l}), (l'.forM f = .ok () ↔ ∀ y ∈ l', f y = .ok ()) by
    rw [h]; exact ⟨fun h x hx => h ⟨x, hx⟩ (List.mem_attach _ _), fun h y _ => h y.1 y.2⟩
  intro l'
  induction l' with
  | nil => exact ⟨fun _ _ h => (nomatch h), fun _ => rfl⟩
  | cons y ys ih =>
    rw [List.forM_eq_forM, List.forM_cons, ok_bind, ← List.forM_eq_forM, ih]
    simp only [List.mem_cons, forall_eq_or_imp]

/-- A translated outcome succeeds exactly when the outcome does: the translation of the admission
    boundary (`AdmissionViolation.toError`) neither admits nor refuses anything. -/
theorem ok_mapError {ε ε' : Type} (f : ε → ε') (x : Except ε PUnit) : (x.mapError f = .ok ()) ↔ x = .ok () := by
  cases x with
  | ok u => exact ⟨fun _ => rfl, fun _ => rfl⟩
  | error e => exact ⟨fun h => (nomatch h), fun h => (nomatch h)⟩

/-- The clause-family arity check succeeds exactly when both arity scans find no mismatch. -/
theorem ok_branchArities (name : Ident) (a : Algorithm) :
    (validateConditionalBranchArities name a = .ok ()) ↔
      a.validateBranchArities = none ∧ a.validateBranchOutputArities = none := by
  unfold validateConditionalBranchArities
  split
  · next h => simp only [h, reduceCtorEq, false_and]
  · next h =>
    split
    · next h2 => simp only [h2, reduceCtorEq, and_false]
    · next h2 => simp only [ok_pure, h, h2, and_self]

/-! ## 2. The admitted set -/

mutual
/-- **AN ADMITTED ALGORITHM TREE** `a`, labelled `name` (the nearest enclosing property name, for
    clause-family diagnostics), in the static scope chain `chain` (outermost first), against the
    whole tree's alias count `aliases`. A loaded module root restarts the chain (Q-31 H-P). -/
def AdmittedAlgorithm (a : Algorithm) (name : Ident) (chain : List Algorithm) (aliases : Nat) : Prop :=
  let chain := if a.isModuleRoot then [] else chain
  let inner := chain ++ [a]
  a.hasSingletonSequencePattern = false ∧ a.hasMultipleCollectingCaptures = false ∧
  match a with
  | .mk parent? parameters op pr out _ =>
      ParameterPattern.signatureViolation? parameters ≠ some .repeatedNameIncludesCollecting ∧
      ParameterPattern.metaViolation? parameters = none ∧
      (parameters = [] ∨ out ≠ []) ∧
      (∀ e ∈ op, AdmittedExpr e inner aliases) ∧
      (∀ p ∈ pr, AdmittedAlgorithm p.alg p.name inner aliases) ∧
      (∀ e ∈ out, AdmittedExpr e inner aliases) ∧
      (match parent? with | none => True | some s => AdmittedScope s aliases)
  | .builtin _ => True
  | .conditional parent? op branches _ =>
      a.hasFamilyDirectCollector = false ∧ a.hasFamilyRepeatedNameIncludingCollecting = false ∧
      a.validateBranchArities = none ∧ a.validateBranchOutputArities = none ∧
      (∀ e ∈ op, AdmittedExpr e inner aliases) ∧
      (∀ b ∈ branches, AdmittedAlgorithm b.body name inner aliases) ∧
      (match parent? with | none => True | some s => AdmittedScope s aliases)
  | .alias parent? op pr target _ _ =>
      (target.isStaticAliasPath || target.isRuntimeAliasRow) = true ∧
      staticAliasCycle aliases chain a = false ∧
      (∀ e ∈ op, AdmittedExpr e inner aliases) ∧
      (∀ p ∈ pr, AdmittedAlgorithm p.alg p.name inner aliases) ∧
      AdmittedExpr target inner aliases ∧
      (match parent? with | none => True | some s => AdmittedScope s aliases)
termination_by sizeOf a
decreasing_by validation_decreasing

/-- **AN ADMITTED HOST-BUILT PARENT SCOPE**: its opens and property algorithms, in the scope's
    own static chain (`ScopeCtx.staticChain`), and its own parent. This structural predicate skips
    the scope's `output` and `branches`. The separate host-provenance scan visits both fields. -/
def AdmittedScope (s : ScopeCtx) (aliases : Nat) : Prop :=
  match s with
  | .mk parent? _ op pr _ _ _ _ =>
      (∀ e ∈ op, AdmittedExpr e s.staticChain aliases) ∧
      (∀ p ∈ pr, AdmittedAlgorithm p.alg p.name s.staticChain aliases) ∧
      (match parent? with | none => True | some outer => AdmittedScope outer aliases)
termination_by sizeOf s
decreasing_by validation_decreasing

/-- **AN ADMITTED EXPRESSION**: every block in it is admitted (labelled `conditional`), every
    subexpression is admitted — dot-call fallbacks and arguments included. -/
def AdmittedExpr (e : Expr) (chain : List Algorithm) (aliases : Nat) : Prop :=
  match e with
  | .unary _ operand | .sequenceSpread operand => AdmittedExpr operand chain aliases
  | .binary _ left right | .sequenceConstruct left right =>
      AdmittedExpr left chain aliases ∧ AdmittedExpr right chain aliases
  | .comparison first links =>
      AdmittedExpr first chain aliases ∧ ∀ link ∈ links, AdmittedExpr link.operand chain aliases
  | .index target items | .call target items =>
      AdmittedExpr target chain aliases ∧ ∀ item ∈ items, AdmittedExpr item chain aliases
  | .listLiteral items | .capture items => ∀ item ∈ items, AdmittedExpr item chain aliases
  | .algorithmExpr alg => AdmittedAlgorithm alg "conditional" chain aliases
  | .dotMember target _ fallback args? =>
      AdmittedExpr target chain aliases ∧ AdmittedExpr fallback chain aliases ∧
      (match args? with | none => True | some args => ∀ arg ∈ args, AdmittedExpr arg chain aliases)
  | _ => True
termination_by sizeOf e
decreasing_by validation_decreasing
end

/-- **THE ADMITTED SET** of the pre-evaluation validation: a program tree whose host provenance is
    coherent (HOST-LEAN-O6, `hostProvenanceViolation?`), whose aliases of one declaration in one
    declaring scope agree on their declaration fields (`aliasDeclarationFieldViolation?`, FWD-03
    option 2), whose explicit declaration identities are coherent (`declarationIdentityViolation?`,
    owner decision of 2026-12-07, option D), that holds no internal pipeline step (`internalStepViolation?`,
    owner decision of 2026-12-08, option 4: no materializer, map element, filter verdict or take
    verdict step), whose declaration structure agrees with its declaration identities
    (`declarationStructureViolation?`, the owner decision of 2026-12-08 on declaration structure, option 4),
    in which no declaration level declares a name more than once (`duplicateNameViolation?`, owner
    decision of 2026-12-10, option A-1)
    and that is admitted at the root, with the empty static chain and the tree's own alias count. The
    conjuncts follow the order of the check (`checkProgramAdmission`). -/
def Admitted (e : Expr) : Prop :=
  hostProvenanceViolation? e = none ∧ aliasDeclarationFieldViolation? e = none ∧
    declarationIdentityViolation? e = none ∧ internalStepViolation? e = none ∧
    declarationStructureViolation? e = none ∧ duplicateNameViolation? e = none ∧
    AdmittedExpr e [] e.aliasCount

/-- The admitted set of one algorithm tree (`validateExplicitParamOutputInvariant`): the conditions of
    `Admitted` in the order of its check (`checkAlgorithmAdmission`), the internal step rule, the
    declaration structure rules and the duplicate name rule included, over the algorithm's own walk. -/
def AdmittedRoot (a : Algorithm) (name : Ident) : Prop :=
  hostProvenanceViolation? (.algorithmExpr a) = none ∧ aliasDeclarationFieldViolation? (.algorithmExpr a) = none ∧
    declarationIdentityViolation? (.algorithmExpr a) = none ∧ internalStepViolation? (.algorithmExpr a) = none ∧
    declarationStructureViolation? (.algorithmExpr a) = none ∧ duplicateNameViolation? (.algorithmExpr a) = none ∧
    AdmittedAlgorithm a name [] a.aliasCount

/-! ## 3. The characterization -/

/-- Discharge a side condition of the admitted-set rewriting: a member, a size bound. -/
macro "adm_disch" : tactic => `(tactic| first
  | assumption
  | (validation_decreasing; done))

/- The proofs below rewrite the pure walk's `do` block into Prop, top-down: a check that fails
   closes its continuation unvisited (`↓ok_error_bind`; the `do` elaboration duplicates each
   continuation per `if`), a step splits off (`ok_bind`), a loop becomes a membership quantifier
   (`ok_forIn`, `ok_forM_attach`), and a recursive call on a proper subterm is the induction
   hypothesis, guarded by its size (`ihE`/`ihA`/`ihS`). What remains is propositional over the
   node checks (`grind`). -/
mutual
theorem validateScopeTree_passes (s : ScopeCtx) (aliases : Nat) :
    validateScopeTree s aliases = .ok () ↔ AdmittedScope s aliases := by
  have ihE := fun (x : Expr) (_ : sizeOf x < sizeOf s) c a => validateExprTree_passes x c a
  have ihA := fun (x : Algorithm) (_ : sizeOf x < sizeOf s) n c a => validateAlgorithmTree_passes x n c a
  have ihS := fun (x : ScopeCtx) (_ : sizeOf x < sizeOf s) a => validateScopeTree_passes x a
  rw [validateScopeTree.eq_def, AdmittedScope.eq_def]
  cases s with
  | mk parent? ps op pr out bs act id =>
  cases parent? <;> dsimp only <;>
  simp (config := { contextual := true }) (disch := adm_disch) only [ok_bind, ok_forIn,
    ok_pure, ihE, ihA, ihS]
termination_by sizeOf s
decreasing_by all_goals (simp_wf; assumption)

theorem validateAlgorithmTree_passes (a : Algorithm) (name : Ident) (chain : List Algorithm) (aliases : Nat) :
    validateAlgorithmTree a name chain aliases = .ok () ↔ AdmittedAlgorithm a name chain aliases := by
  have ihE := fun (x : Expr) (_ : sizeOf x < sizeOf a) c a => validateExprTree_passes x c a
  have ihA := fun (x : Algorithm) (_ : sizeOf x < sizeOf a) n c a => validateAlgorithmTree_passes x n c a
  have ihS := fun (x : ScopeCtx) (_ : sizeOf x < sizeOf a) a => validateScopeTree_passes x a
  rw [validateAlgorithmTree.eq_def, AdmittedAlgorithm.eq_def]
  dsimp only
  generalize (if a.isModuleRoot = true then ([] : List Algorithm) else chain) = ch
  cases a with
  | builtin b =>
    dsimp only; simp only [↓ok_ite, ↓ok_error_bind, ok_pure]
    grind
  | mk p ps op pr out id =>
    cases p <;> dsimp only <;> simp only [↓ok_ite, ↓ok_error_bind] <;> split
    all_goals simp (config := { contextual := true }) (disch := adm_disch) only [↓ok_ite,
      ↓ok_error_bind, ok_bind, ok_forIn, ok_pure, ihE, ihA, ihS]
    all_goals (cases hsv : ParameterPattern.signatureViolation? ps <;> simp_all <;> grind)
  | conditional p op bs id =>
    cases p <;> dsimp only <;> simp only [↓ok_ite, ↓ok_error_bind]
    all_goals simp (config := { contextual := true }) (disch := adm_disch) only [
      ok_bind, ok_forIn, ok_pure, ok_branchArities, ihE, ihA, ihS]
    all_goals (simp_all <;> grind)
  | alias p op pr t id r =>
    cases p <;> dsimp only <;> simp only [↓ok_ite, ↓ok_error_bind]
    all_goals simp (config := { contextual := true }) (disch := adm_disch) only [
      ok_bind, ok_forIn, ok_pure, ihE, ihA, ihS]
    all_goals (simp_all <;> grind)
termination_by sizeOf a
decreasing_by all_goals (simp_wf; assumption)

theorem validateExprTree_passes (e : Expr) (chain : List Algorithm) (aliases : Nat) :
    validateExprTree e chain aliases = .ok () ↔ AdmittedExpr e chain aliases := by
  have ihE := fun (x : Expr) (_ : sizeOf x < sizeOf e) c a => validateExprTree_passes x c a
  have ihA := fun (x : Algorithm) (_ : sizeOf x < sizeOf e) n c a => validateAlgorithmTree_passes x n c a
  rw [validateExprTree.eq_def, AdmittedExpr.eq_def]
  cases e
  all_goals (try cases ‹Option (List Expr)›)
  all_goals dsimp only
  all_goals simp (config := { contextual := true }) (disch := adm_disch) only [ok_bind, ok_forM_attach,
      ok_pure, ihE, ihA]
termination_by sizeOf e
decreasing_by all_goals (simp_wf; assumption)
end

/-- **THE PURE CHARACTERIZATION.** The public admission check of `e` succeeds exactly when `e` is
    in the admitted set. -/
theorem checkProgramAdmission_ok_iff (e : Expr) : checkProgramAdmission e = .ok () ↔ Admitted e := by
  unfold checkProgramAdmission Admitted
  cases hv : hostProvenanceViolation? e with
  | some violation =>
    dsimp only
    simp only [ok_error_bind, reduceCtorEq, false_and]
  | none =>
    dsimp only
    cases hf : aliasDeclarationFieldViolation? e with
    | some violation =>
      dsimp only
      simp only [ok_error_bind, reduceCtorEq, false_and, and_false]
    | none =>
      dsimp only
      cases hd : declarationIdentityViolation? e with
      | some violation =>
        dsimp only
        simp only [ok_error_bind, reduceCtorEq, false_and, and_false]
      | none =>
        dsimp only
        cases hs : internalStepViolation? e with
        | some violation =>
          dsimp only
          simp only [ok_error_bind, reduceCtorEq, false_and, and_false]
        | none =>
          dsimp only
          cases hstructure : declarationStructureViolation? e with
          | some violation =>
            dsimp only
            simp only [ok_error_bind, reduceCtorEq, false_and, and_false]
          | none =>
            dsimp only
            cases hduplicate : duplicateNameViolation? e with
            | some violation =>
              dsimp only
              simp only [ok_error_bind, reduceCtorEq, false_and, and_false]
            | none =>
              dsimp only
              simp only [true_and]
              exact validateExprTree_passes e [] e.aliasCount

/-- The admission check of one algorithm tree succeeds exactly on `AdmittedRoot`. -/
theorem checkAlgorithmAdmission_ok_iff (a : Algorithm) (name : Ident) :
    checkAlgorithmAdmission a name = .ok () ↔ AdmittedRoot a name := by
  unfold checkAlgorithmAdmission AdmittedRoot
  cases hostProvenanceViolation? (.algorithmExpr a) <;> cases aliasDeclarationFieldViolation? (.algorithmExpr a) <;>
    cases declarationIdentityViolation? (.algorithmExpr a) <;> cases internalStepViolation? (.algorithmExpr a) <;>
    cases declarationStructureViolation? (.algorithmExpr a) <;> cases duplicateNameViolation? (.algorithmExpr a) <;>
    simp [ok_error_bind, validateAlgorithmTree_passes]

/-- **THE ADMITTED-SET THEOREM.** From any entry state, the pre-evaluation validation of `e`
    returns `ok` exactly when `e` is in the admitted set. -/
theorem validate_ok_iff (e : Expr) (s : EvalState) :
    ((validateExplicitParamOutputInvariantExpr e).runState s).1 = .ok () ↔ Admitted e := by
  rw [validate_runState]
  exact (ok_mapError _ _).trans (checkProgramAdmission_ok_iff e)

/-- Its complement: the validation fails — with a validator error, leaving the state unchanged —
    exactly outside the admitted set. -/
theorem validate_error_iff (e : Expr) (s : EvalState) :
    (∃ err, (validateExplicitParamOutputInvariantExpr e).runState s = (.error err, s) ∧ ValidatorError err) ↔
      ¬ Admitted e := by
  rw [validate_runState, ← checkProgramAdmission_ok_iff]
  cases hc : checkProgramAdmission e with
  | ok u => cases u; exact ⟨fun ⟨_, he, _⟩ => (nomatch he), fun hno => absurd rfl hno⟩
  | error v => exact ⟨fun _ hok => (nomatch hok), fun _ => ⟨v.toError, rfl, v.validatorError⟩⟩

/-- The algorithm-level validation (`validateExplicitParamOutputInvariant`) passes exactly on
    `AdmittedRoot`. -/
theorem validateAlgorithm_ok_iff (a : Algorithm) (name : Ident) (s : EvalState) :
    ((validateExplicitParamOutputInvariant a name).runState s).1 = .ok () ↔ AdmittedRoot a name := by
  rw [validateAlgorithm_runState]
  exact (ok_mapError _ _).trans (checkAlgorithmAdmission_ok_iff a name)

/-! ## 4. The public run over the admitted set -/

open KatLang.PublicRunBridge

/-- The tree the public run validates and evaluates. -/
abbrev identified (e : Expr) : Expr := (identifyPropertyExpr e).run' 0

/-- **THE ADMISSION OF A RECEIVED PROGRAM.** The public run admits `e` when the program as received
    holds no activated host level (the incoming check, owner decision of 2026-12-07, option 2) and
    its identified tree is in the admitted set. -/
def AdmittedReceived (e : Expr) : Prop := e.holdsActivatedHostLevel = false ∧ Admitted (identified e)

/-- The pure admission of a received program succeeds exactly on `AdmittedReceived`. -/
theorem admitReceived_ok_iff_admitted (e : Expr) : admitReceived e = .ok () ↔ AdmittedReceived e := by
  rw [admitReceived_ok_iff, checkProgramAdmission_ok_iff]
  exact Iff.rfl

/-- **THE PUBLIC RUN OVER THE PURE CHECK.** The admission of the received program (`admitReceived`:
    the incoming check of the tree as received, then the public admission check of the identified
    tree) decides without reading the state: if it accepts, the public run is the root step from the
    ENTRY state; if it refuses, the public run returns the error of its first violation
    (`AdmissionViolation.toError`) and the entry state. For every program and root-row input. -/
theorem public_split_pure (e : Expr) (rootRows : RootRowInputs) (s : EvalState) :
    (runResultM e rootRows).runState s =
      match admitReceived e with
      | .ok () => (rootRun evalUnbounded (identified e) rootRows).runState s
      | .error v => (.error v.toError, s) := by
  rw [runResultM_is_production]
  exact runResultWith_split_pure evalUnbounded e rootRows s

/-- On a program that holds no activated host level, the public admission check of the identified
    tree alone decides the public run. -/
theorem public_split_clean (e : Expr) (rootRows : RootRowInputs) (s : EvalState)
    (incoming : e.holdsActivatedHostLevel = false) :
    (runResultM e rootRows).runState s =
      match checkProgramAdmission (identified e) with
      | .ok () => (rootRun evalUnbounded (identified e) rootRows).runState s
      | .error v => (.error v.toError, s) := by
  rw [public_split_pure, admitReceived_of_clean incoming]

/-- **AN ACTIVATED HOST LEVEL IS REFUSED AS RECEIVED.** A program that holds a host level carrying
    an activation is refused before identification with the misplaced-token error and the entry
    state, whatever its identified tree, for every root-row input: nothing is evaluated. -/
theorem public_refused_incoming (e : Expr) (rootRows : RootRowInputs) (s : EvalState)
    (h : e.holdsActivatedHostLevel = true) :
    (runResultM e rootRows).runState s = (.error (.illegalInEval hostIdentityMisplacedMessage), s) := by
  rw [public_split_pure, admitReceived_of_activated h]
  rfl

/-- **A REFUSED PUBLIC RUN, EXACTLY.** Outside `AdmittedReceived` the public run fails with a
    validator error and returns its entry state: nothing is evaluated. -/
theorem public_refused_received (e : Expr) (rootRows : RootRowInputs) (s : EvalState) (h : ¬ AdmittedReceived e) :
    ∃ err, (runResultM e rootRows).runState s = (.error err, s) ∧ ValidatorError err := by
  rw [public_split_pure]
  cases hc : admitReceived e with
  | ok u => cases u; exact absurd ((admitReceived_ok_iff_admitted _).1 hc) h
  | error v => exact ⟨v.toError, rfl, v.validatorError⟩

/-- **A REFUSED PUBLIC RUN.** Outside the admitted set the public run fails with a validator
    error and returns its entry state: nothing is evaluated. -/
theorem public_refused (e : Expr) (rootRows : RootRowInputs) (s : EvalState) (h : ¬ Admitted (identified e)) :
    ∃ err, (runResultM e rootRows).runState s = (.error err, s) ∧ ValidatorError err :=
  public_refused_received e rootRows s fun hr => h hr.2

/-- **AN ADMITTED PUBLIC RUN** takes the root step from the entry state. The zero-supply gate
    can report a missing input before any evaluator call (`missingRootInputsWith`). -/
theorem public_admitted (e : Expr) (rootRows : RootRowInputs) (s : EvalState) (h : AdmittedReceived e) :
    (runResultM e rootRows).runState s = (rootRun evalUnbounded (identified e) rootRows).runState s := by
  rw [public_split_pure, (admitReceived_ok_iff_admitted _).2 h]

/-- **PUBLIC INCOMPLETION, OUTCOME FORM.** From any entry state, the public outcome is the
    incomplete one exactly when the received program is admitted and the root step's outcome is
    incomplete: admission contributes no incompletion (`validate_never_incomplete`) and hands the
    root step the entry state itself. A statement about outcomes only (`Incomplete`); it neither
    excludes nor endorses a public incomplete outcome (Q-82, open). -/
theorem public_incomplete_iff_root (e : Expr) (rootRows : RootRowInputs) (s : EvalState) :
    Incomplete ((runResultM e rootRows).runState s).1 ↔
      AdmittedReceived e ∧ Incomplete ((rootRun evalUnbounded (identified e) rootRows).runState s).1 := by
  by_cases h : AdmittedReceived e
  · rw [public_admitted e rootRows s h]; exact ⟨fun hi => ⟨h, hi⟩, fun hi => hi.2⟩
  · obtain ⟨err, hr, herr⟩ := public_refused_received e rootRows s h
    rw [hr]
    exact ⟨fun hi => absurd hi (by unfold Incomplete; intro he; cases he; exact herr.ne_fuelExhausted rfl),
      fun hi => absurd hi.1 h⟩

/-- **PUBLIC INCOMPLETION FROM `EvalState.empty`.** The public run from the empty state is
    incomplete exactly when the received program is admitted and the root step over the total core
    is incomplete at EVERY fuel from the empty state. -/
theorem public_incomplete_from_empty (e : Expr) (rootRows : RootRowInputs) :
    Incomplete ((runResultM e rootRows).runState EvalState.empty).1 ↔
      AdmittedReceived e ∧
        ∀ n, Incomplete ((rootRun (evalFuel n) (identified e) rootRows).runState EvalState.empty).1 := by
  rw [public_incomplete_iff]
  by_cases h : AdmittedReceived e
  · have hsplit : ∀ n, (runResultWith (evalFuel n) e rootRows).runState EvalState.empty =
        (rootRun (evalFuel n) (identified e) rootRows).runState EvalState.empty := fun n => by
      rw [runResultWith_split_pure, (admitReceived_ok_iff_admitted _).2 h]
    simp only [hsplit]
    exact ⟨fun hi => ⟨h, hi⟩, fun hi => hi.2⟩
  · cases hc : admitReceived e with
    | ok u => cases u; exact absurd ((admitReceived_ok_iff_admitted _).1 hc) h
    | error v =>
      have hsplit : ∀ n, (runResultWith (evalFuel n) e rootRows).runState EvalState.empty =
          (.error v.toError, EvalState.empty) := fun n => by
        rw [runResultWith_split_pure, hc]
      simp only [hsplit]
      exact ⟨fun hi => absurd (hi 0) (by
          unfold Incomplete; intro he
          exact v.toError_ne_fuelExhausted (Except.error.inj he)),
        fun hi => absurd hi.1 h⟩

/-! ## 5. The alias declaration rule (FWD-03, owner decision of 2026-12-04)

The host-provenance check ends with the alias declaration rule (`aliasDeclarationViolation?`):
a declaring level holding two aliases of one declaration identity whose written targets disagree
is refused. `hostProvenanceViolation_none_iff` splits the clean check into the host-token scan and
the rule; `hostProvenanceViolation_tokens_clean` — with a clean token scan, the check IS the rule.
`aliasDeclarationConflictIn_sound` — a refusal is never spurious: the two reported targets disagree
and belong to two aliases of the level that carry one declaration identity (no spelling, source
position or target alone makes a conflict). `public_refused_aliasDeclaration` and its exact form —
a conflicting identified tree is refused at admission with the entry state, before evaluation or
publication. The converse of soundness (a disagreeing pair in one declaring context is found, and
which pair the scan reports) is `AliasDeclarationConverse`; the guards of `ValidationFrameGuards`
and `CoreTests/AliasDeclarationIdentity` exercise the rule executably. -/

/-- A reported pair comes from one binding in the scanned occurrences. The first occurrence
    can already be in the prefix the scan remembered. -/
theorem aliasDeclarationConflictGo_sound {seen l : List AliasDeclarationOccurrence}
    {f t : Expr} (h : aliasDeclarationConflictIn?.go seen l = some (f, t)) :
    aliasTargetsAgree f t = false ∧ ∃ a ∈ seen ++ l, ∃ b ∈ l,
      a.sameBinding b = true ∧ a.target = f ∧ b.target = t := by
  induction l generalizing seen with
  | nil => simp [aliasDeclarationConflictIn?.go] at h
  | cons b rest ih =>
    cases hf : seen.find? (fun a => a.sameBinding b) with
    | none =>
      simp only [aliasDeclarationConflictIn?.go, hf] at h
      obtain ⟨hne, x, hx, y, hy, heq⟩ := ih h
      refine ⟨hne, x, ?_, y, List.mem_cons_of_mem _ hy, heq⟩
      simp only [List.mem_append, List.mem_cons] at hx ⊢
      rcases hx with (he | hseen) | hrest
      · exact Or.inr (Or.inl he)
      · exact Or.inl hseen
      · exact Or.inr (Or.inr hrest)
    | some a =>
      simp only [aliasDeclarationConflictIn?.go, hf] at h
      split at h
      · obtain ⟨hne, x, hx, y, hy, heq⟩ := ih h
        refine ⟨hne, x, ?_, y, List.mem_cons_of_mem _ hy, heq⟩
        simp only [List.mem_append, List.mem_cons] at hx ⊢
        exact hx.elim Or.inl (fun hrest => Or.inr (Or.inr hrest))
      · next hne =>
        cases h
        have agreed := List.find?_some hf
        exact ⟨by simpa using hne, a, List.mem_append_left _ (List.mem_of_find?_eq_some hf),
          b, List.mem_cons_self .., agreed, rfl, rfl⟩

/-- Both targets belong to input occurrences of one declaration in the same declaring context,
    as judged by the evaluator's callable identity relation. -/
theorem aliasDeclarationConflictIn_sound {l : List AliasDeclarationOccurrence} {f t : Expr}
    (h : aliasDeclarationConflictIn? l = some (f, t)) :
    aliasTargetsAgree f t = false ∧ ∃ a ∈ l, ∃ b ∈ l,
      a.sameBinding b = true ∧ a.target = f ∧ b.target = t := by
  simpa using aliasDeclarationConflictGo_sound h

/-- The host-provenance check passes exactly when the host-token scan is clean and no declaring
    level holds an alias declaration conflict. -/
theorem hostProvenanceViolation_none_iff (e : Expr) :
    hostProvenanceViolation? e = none ↔
      ((scanHostProvenanceExpr e).run {}).2.misplaced = false ∧
      ((scanHostProvenanceExpr e).run {}).2.conflict = none ∧
      aliasDeclarationConflictExpr? e = none := by
  unfold hostProvenanceViolation? aliasDeclarationViolation?
  generalize ((scanHostProvenanceExpr e).run {}).2 = scan
  obtain ⟨levels, misplaced, conflict⟩ := scan
  cases misplaced <;> cases conflict <;> simp

/-- With a clean host-token scan, the host-provenance check is the alias declaration rule: a host
    token violation outranks an alias declaration conflict. -/
theorem hostProvenanceViolation_tokens_clean (e : Expr)
    (hm : ((scanHostProvenanceExpr e).run {}).2.misplaced = false)
    (hc : ((scanHostProvenanceExpr e).run {}).2.conflict = none) :
    hostProvenanceViolation? e = aliasDeclarationViolation? e := by
  unfold hostProvenanceViolation?
  simp only [hm, hc]
  rfl

/-- **A CONFLICTING ALIAS DECLARATION IS REFUSED AT ADMISSION.** If a declaring level of the
    identified tree holds an alias declaration conflict, the public run fails with a validator error
    and returns its entry state: nothing is evaluated or published. -/
theorem public_refused_aliasDeclaration (e : Expr) (rootRows : RootRowInputs) (s : EvalState)
    (h : aliasDeclarationConflictExpr? (identified e) ≠ none) :
    ∃ err, (runResultM e rootRows).runState s = (.error err, s) ∧ ValidatorError err :=
  public_refused e rootRows s fun ⟨hv, _⟩ => h ((hostProvenanceViolation_none_iff _).1 hv).2.2

/-- The refusal's exact error: for a received program with no activated host level (`incoming`) and a
    clean host-token scan, the alias declaration conflict found first, reported with its earlier and
    its conflicting target, before any walk violation. -/
theorem public_refused_aliasDeclaration_exact (e : Expr) (rootRows : RootRowInputs) (s : EvalState)
    (first second : Expr)
    (incoming : e.holdsActivatedHostLevel = false)
    (hm : ((scanHostProvenanceExpr (identified e)).run {}).2.misplaced = false)
    (hc : ((scanHostProvenanceExpr (identified e)).run {}).2.conflict = none)
    (h : aliasDeclarationConflictExpr? (identified e) = some (first, second)) :
    (runResultM e rootRows).runState s =
      (.error (.illegalInEval (aliasDeclarationConflictMessage (aliasDeclarationTargetName first) (aliasDeclarationTargetName second))), s) := by
  rw [public_split_clean e rootRows s incoming]
  have hv : hostProvenanceViolation? (identified e) =
      some (.aliasDeclarationConflict (aliasDeclarationTargetName first) (aliasDeclarationTargetName second)) := by
    rw [hostProvenanceViolation_tokens_clean _ hm hc]
    unfold aliasDeclarationViolation?
    rw [h]; rfl
  unfold checkProgramAdmission
  rw [hv]
  rfl

/-- **A HELD INTERNAL PIPELINE STEP IS REFUSED** (owner decision of 2026-12-08, option 4). For a
    received program with no activated host level, a clean host provenance check, a clean alias
    declaration field rule and coherent declaration identities, an identified tree that holds an
    internal pipeline step — called or not — is refused at admission, before the walk, with the error
    of the internal step rule's violation (`internalStepViolation?`) and the entry state, for every
    root-row input: nothing is evaluated. -/
theorem public_refused_internalStep (e : Expr) (rootRows : RootRowInputs) (s : EvalState) {v : AdmissionViolation}
    (incoming : e.holdsActivatedHostLevel = false)
    (hv : hostProvenanceViolation? (identified e) = none)
    (hf : aliasDeclarationFieldViolation? (identified e) = none)
    (hd : declarationIdentityViolation? (identified e) = none)
    (h : internalStepViolation? (identified e) = some v) :
    (runResultM e rootRows).runState s = (.error v.toError, s) := by
  rw [public_split_clean e rootRows s incoming]
  unfold checkProgramAdmission
  rw [hv, hf, hd, h]
  rfl

/-- **A HELD INTERNAL MATERIALIZER IS REFUSED**. For a received program with no activated host level,
    a clean host provenance check, a clean alias declaration field rule and coherent declaration
    identities, an identified tree that holds the internal materializer
    (`Expr.holdsInternalMaterializer`) is refused at admission, before the walk, with the exact
    error of `AdmissionViolation.internalMaterializer` and the entry state, for every root-row input:
    nothing is evaluated. The internal step rule reads the materializer first, whatever other step
    the tree holds. -/
theorem public_refused_internalMaterializer (e : Expr) (rootRows : RootRowInputs) (s : EvalState)
    (incoming : e.holdsActivatedHostLevel = false)
    (hv : hostProvenanceViolation? (identified e) = none)
    (hf : aliasDeclarationFieldViolation? (identified e) = none)
    (hd : declarationIdentityViolation? (identified e) = none)
    (h : (identified e).holdsInternalMaterializer = true) :
    (runResultM e rootRows).runState s = (.error (.illegalInEval internalMaterializerMessage), s) := by
  have hs : internalStepViolation? (identified e) = some .internalMaterializer := by
    unfold internalStepViolation?
    rw [h]
    rfl
  exact public_refused_internalStep e rootRows s incoming hv hf hd hs

/-- **A DECLARATION STRUCTURE CONFLICT IS REFUSED** (the owner decision of 2026-12-08 on declaration
    structure, option 4). For a received program with no activated host level whose identified tree
    passes the host provenance check, the alias declaration field rule, the declaration identity rules and
    the internal step rule, a declaration structure violation of that tree is refused at admission, before
    the walk, with the violation's error and the entry state, for every root-row input: nothing is looked
    up, evaluated or published. -/
theorem public_refused_declarationStructure (e : Expr) (rootRows : RootRowInputs) (s : EvalState)
    {v : AdmissionViolation}
    (incoming : e.holdsActivatedHostLevel = false)
    (hv : hostProvenanceViolation? (identified e) = none)
    (hf : aliasDeclarationFieldViolation? (identified e) = none)
    (hd : declarationIdentityViolation? (identified e) = none)
    (hs : internalStepViolation? (identified e) = none)
    (h : declarationStructureViolation? (identified e) = some v) :
    (runResultM e rootRows).runState s = (.error v.toError, s) := by
  rw [public_split_clean e rootRows s incoming]
  unfold checkProgramAdmission
  rw [hv, hf, hd, hs, h]
  rfl

/-- **ONE VIEW, TWO OPEN LISTS.** Under the conditions of `public_refused_declarationStructure`, an
    owner view open conflict (`ownerOpensViolation?`) is refused with its error and the entry state;
    it is reported before any algorithm body conflict. -/
theorem public_refused_ownerOpens (e : Expr) (rootRows : RootRowInputs) (s : EvalState) {v : AdmissionViolation}
    (incoming : e.holdsActivatedHostLevel = false)
    (hv : hostProvenanceViolation? (identified e) = none)
    (hf : aliasDeclarationFieldViolation? (identified e) = none)
    (hd : declarationIdentityViolation? (identified e) = none)
    (hs : internalStepViolation? (identified e) = none)
    (h : ownerOpensViolation? (identified e) = some v) :
    (runResultM e rootRows).runState s = (.error v.toError, s) :=
  public_refused_declarationStructure e rootRows s incoming hv hf hd hs (by unfold declarationStructureViolation?; rw [h])

/-- **ONE DECLARATION, TWO BODIES.** Under the conditions of `public_refused_declarationStructure`, a
    tree with no owner view open conflict whose algorithm body rule reports a conflict
    (`algorithmBodyViolation?`) is refused with its error and the entry state. -/
theorem public_refused_algorithmBody (e : Expr) (rootRows : RootRowInputs) (s : EvalState) {v : AdmissionViolation}
    (incoming : e.holdsActivatedHostLevel = false)
    (hv : hostProvenanceViolation? (identified e) = none)
    (hf : aliasDeclarationFieldViolation? (identified e) = none)
    (hd : declarationIdentityViolation? (identified e) = none)
    (hs : internalStepViolation? (identified e) = none)
    (ho : ownerOpensViolation? (identified e) = none)
    (h : algorithmBodyViolation? (identified e) = some v) :
    (runResultM e rootRows).runState s = (.error v.toError, s) :=
  public_refused_declarationStructure e rootRows s incoming hv hf hd hs (by unfold declarationStructureViolation?; rw [ho, h])

/-- **A NAME DECLARED TWICE IS REFUSED** (owner decision of 2026-12-10, option A-1). For a received
    program with no activated host level whose identified tree passes the host provenance check, the
    alias declaration field rule, the declaration identity rules, the internal step rule and the
    declaration structure rules, a duplicate name violation of that tree (`duplicateNameViolation?`: a
    declaration level, read or not, that declares a name more than once) is refused at admission, before
    the walk, with the violation's error and the entry state, for every root-row input: nothing is
    looked up, evaluated or published. -/
theorem public_refused_duplicateName (e : Expr) (rootRows : RootRowInputs) (s : EvalState)
    {v : AdmissionViolation}
    (incoming : e.holdsActivatedHostLevel = false)
    (hv : hostProvenanceViolation? (identified e) = none)
    (hf : aliasDeclarationFieldViolation? (identified e) = none)
    (hd : declarationIdentityViolation? (identified e) = none)
    (hs : internalStepViolation? (identified e) = none)
    (ht : declarationStructureViolation? (identified e) = none)
    (h : duplicateNameViolation? (identified e) = some v) :
    (runResultM e rootRows).runState s = (.error v.toError, s) := by
  rw [public_split_clean e rootRows s incoming]
  unfold checkProgramAdmission
  rw [hv, hf, hd, hs, ht, h]
  rfl

/-! ### The alias declaration field rule (FWD-03, owner decision of 2026-12-07, option 2)

Aliases of one declaration in one declaring scope that agree on their written target must also
agree on their kind, their own `open` targets and their own declarations
(`aliasDeclarationFieldViolation?`). The public admission check applies the rule right after the
host provenance check. `aliasFieldOccurrencesExpr_toOccurrence` — the rule scans exactly the occurrences
the written-target rule scans, in its order and under its declaring scopes, so the two rules read one
binding relation; `aliasDeclarationFieldConflictIn_sound` — a refusal is never spurious: the
reported field differs between two occurrences of one binding, the later of which carries the
reported target; `public_refused_aliasDeclarationField` and its exact form — such a tree is refused at
admission with the entry state, before the materializer refusal and the walk. -/

theorem aliasFieldOccurrencesExpr_toOccurrence (e : Expr) (parent : ScopeCtx) (openHead : Bool) :
    (aliasFieldOccurrencesExpr e parent openHead).map AliasFieldOccurrence.toOccurrence =
      aliasOccurrencesExpr e parent openHead := rfl

theorem aliasFieldOccurrencesAlgorithm_toOccurrence (a : Algorithm) (parent : ScopeCtx) (openHead : Bool) :
    (aliasFieldOccurrencesAlgorithm a parent openHead).map AliasFieldOccurrence.toOccurrence =
      aliasOccurrencesAlgorithm a parent openHead := rfl

theorem aliasFieldOccurrencesScope_toOccurrence (s : ScopeCtx) :
    (aliasFieldOccurrencesScope s).map AliasFieldOccurrence.toOccurrence = aliasOccurrencesScope s := rfl

/-- A reported field conflict comes from two occurrences of one binding in the scanned occurrences
    that differ in the reported field; the later one carries the reported target. The earlier one
    can already be in the prefix the scan remembered. -/
theorem aliasDeclarationFieldConflictGo_sound {seen l : List AliasFieldOccurrence}
    {t : Expr} {field : AliasDeclarationField}
    (h : aliasDeclarationFieldConflictIn?.go seen l = some (t, field)) :
    ∃ a ∈ seen ++ l, ∃ b ∈ l,
      a.sameBinding b = true ∧ aliasFieldDifference? a b = some field ∧ b.target = t := by
  induction l generalizing seen with
  | nil => simp [aliasDeclarationFieldConflictIn?.go] at h
  | cons b rest ih =>
    cases hf : seen.find? (fun a => a.sameBinding b) with
    | none =>
      simp only [aliasDeclarationFieldConflictIn?.go, hf] at h
      obtain ⟨x, hx, y, hy, heq⟩ := ih h
      refine ⟨x, ?_, y, List.mem_cons_of_mem _ hy, heq⟩
      simp only [List.mem_append, List.mem_cons] at hx ⊢
      rcases hx with (he | hseen) | hrest
      · exact Or.inr (Or.inl he)
      · exact Or.inl hseen
      · exact Or.inr (Or.inr hrest)
    | some a =>
      simp only [aliasDeclarationFieldConflictIn?.go, hf] at h
      cases hd : aliasFieldDifference? a b with
      | some found =>
        rw [hd] at h
        cases h
        have agreed := List.find?_some hf
        exact ⟨a, List.mem_append_left _ (List.mem_of_find?_eq_some hf),
          b, List.mem_cons_self .., agreed, hd, rfl⟩
      | none =>
        rw [hd] at h
        obtain ⟨x, hx, y, hy, heq⟩ := ih h
        refine ⟨x, ?_, y, List.mem_cons_of_mem _ hy, heq⟩
        simp only [List.mem_append, List.mem_cons] at hx ⊢
        exact hx.elim Or.inl (fun hrest => Or.inr (Or.inr hrest))

/-- **A FIELD REFUSAL IS NEVER SPURIOUS.** The reported field differs between two occurrences of one
    declaration in one declaring context, as judged by the written-target rule's binding relation
    (`AliasFieldOccurrence.sameBinding`); the later occurrence carries the reported target. -/
theorem aliasDeclarationFieldConflictIn_sound {l : List AliasFieldOccurrence} {t : Expr}
    {field : AliasDeclarationField} (h : aliasDeclarationFieldConflictIn? l = some (t, field)) :
    ∃ a ∈ l, ∃ b ∈ l,
      a.sameBinding b = true ∧ aliasFieldDifference? a b = some field ∧ b.target = t := by
  simpa using aliasDeclarationFieldConflictGo_sound h

/-- **A CONFLICTING ALIAS DECLARATION FIELD IS REFUSED AT ADMISSION.** If a declaring scope of the
    identified tree holds two aliases of one declaration that differ in a declaration field, the
    public run fails with a validator error and returns its entry state: nothing is evaluated or
    published. -/
theorem public_refused_aliasDeclarationField (e : Expr) (rootRows : RootRowInputs) (s : EvalState)
    (h : aliasDeclarationFieldConflictExpr? (identified e) ≠ none) :
    ∃ err, (runResultM e rootRows).runState s = (.error err, s) ∧ ValidatorError err :=
  public_refused e rootRows s fun ⟨_, hf, _⟩ => h (by
    unfold aliasDeclarationFieldViolation? at hf
    exact Option.map_eq_none_iff.1 hf)

/-- The refusal's exact error: for a received program with no activated host level and a clean host
    provenance check, the field conflict found first, reported with its alias's target and the first
    differing field, before the materializer refusal and the walk. -/
theorem public_refused_aliasDeclarationField_exact (e : Expr) (rootRows : RootRowInputs) (s : EvalState)
    (target : Expr) (field : AliasDeclarationField)
    (incoming : e.holdsActivatedHostLevel = false)
    (hv : hostProvenanceViolation? (identified e) = none)
    (h : aliasDeclarationFieldConflictExpr? (identified e) = some (target, field)) :
    (runResultM e rootRows).runState s =
      (.error (.illegalInEval
        (aliasDeclarationFieldConflictMessage (aliasDeclarationTargetName target) field)), s) := by
  rw [public_split_clean e rootRows s incoming]
  have hf : aliasDeclarationFieldViolation? (identified e) =
      some (.aliasDeclarationFieldConflict (aliasDeclarationTargetName target) field) := by
    unfold aliasDeclarationFieldViolation?
    rw [h]; rfl
  unfold checkProgramAdmission
  rw [hv, hf]
  rfl

/-! ### The declaration identity rules (owner decision of 2026-12-07, option D)

An explicit shared property identity must denote one property definition, and one owner
declaration must give distinguishably different property lists distinct view tokens
(`declarationIdentityViolation?`). The public admission check applies the property identity rule,
then the owner view rule, right after the alias declaration field rule and before the materializer
refusal and the walk. Both read declaration data only (`propertyDefinitionsAgree`,
`propertyListsAgree`): no property is evaluated. `propertyIdentityConflictIn_sound` — a property
identity refusal is never spurious: the two reported definitions are declarations of the scanned
program, both carry the reported shared identity, and they are not one definition.
`ownerViewConflictIn_sound` — an owner view refusal is never spurious: the two reported views are
declaration levels of the scanned program, views of one owner (`OwnerViewOccurrence.sameOwnerView`:
one owner declaration without two distinguishing tokens), the later one names the
reported owner, and their property lists differ. `public_refused_declarationIdentity` and the exact
forms — such a tree is refused at admission with the entry state, before evaluation or publication;
in a tree that breaks both rules the property identity conflict is the reported error. -/

/-- The first conflicting occurrence has the reported identity and disagrees with a prior definition
    under that identity. The prior occurrence can already be in the remembered prefix. -/
theorem propertyIdentityConflictGo_sound {seen l : List DeclaredPropertyOccurrence} {n : Nat}
    {a b : DeclaredPropertyOccurrence} (h : propertyIdentityConflictIn?.go seen l = some (n, a, b)) :
    a.prop.sharedIdentity? = some n ∧ b.prop.sharedIdentity? = some n ∧ a.agrees b = false ∧
      (a ∈ seen ∨ a ∈ l) ∧ b ∈ l := by
  induction l generalizing seen with
  | nil => simp [propertyIdentityConflictIn?.go] at h
  | cons c rest ih =>
    cases hc : c.prop.sharedIdentity? with
    | none =>
      simp only [propertyIdentityConflictIn?.go, hc] at h
      obtain ⟨h1, h2, h3, h4, h5⟩ := ih h
      exact ⟨h1, h2, h3, h4.imp_right (List.mem_cons_of_mem _), List.mem_cons_of_mem _ h5⟩
    | some m =>
      cases hf : seen.find? (fun x => x.prop.sharedIdentity? == some m && !x.agrees c) with
      | some x =>
        simp only [propertyIdentityConflictIn?.go, hc, hf] at h
        cases h
        have both := List.find?_some hf
        simp only [Bool.and_eq_true, beq_iff_eq, Bool.not_eq_true'] at both
        exact ⟨both.1, hc, both.2, Or.inl (List.mem_of_find?_eq_some hf), List.mem_cons_self ..⟩
      | none =>
        simp only [propertyIdentityConflictIn?.go, hc, hf] at h
        obtain ⟨h1, h2, h3, h4, h5⟩ := ih h
        refine ⟨h1, h2, h3, ?_, List.mem_cons_of_mem _ h5⟩
        rcases h4 with hs | hr
        · rcases List.mem_cons.1 hs with he | hs
          · subst he
            exact Or.inr (List.mem_cons_self ..)
          · exact Or.inl hs
        · exact Or.inr (List.mem_cons_of_mem _ hr)

/-- A property identity refusal reports two occurrences from the scanned program. They carry the
    reported shared identity and disagree on their written definitions. -/
theorem propertyIdentityConflictIn_sound {l : List DeclaredPropertyOccurrence} {n : Nat}
    {a b : DeclaredPropertyOccurrence} (h : propertyIdentityConflictIn? l = some (n, a, b)) :
    a.prop.sharedIdentity? = some n ∧ b.prop.sharedIdentity? = some n ∧ a.agrees b = false ∧
      a ∈ l ∧ b ∈ l := by
  unfold propertyIdentityConflictIn? at h
  obtain ⟨h1, h2, h3, h4, h5⟩ := propertyIdentityConflictGo_sound h
  exact ⟨h1, h2, h3, h4.resolve_left (by simp), h5⟩

/-- A reported owner view conflict comes from two views of one owner whose property lists differ.
    The later one is in the scanned list and names the reported owner; the earlier one can already
    be in the prefix the scan remembered. -/
theorem ownerViewConflictGo_sound {seen l : List OwnerViewOccurrence} {owner : PropertyIdentity}
    {a b : OwnerViewOccurrence} (h : ownerViewConflictIn?.go seen l = some (owner, a, b)) :
    PropertyIdentity.ownerDeclaration? b.declaration = some owner ∧ a.sameOwnerView b = true ∧
      a.listsAgree b = false ∧ (a ∈ seen ∨ a ∈ l) ∧ b ∈ l := by
  induction l generalizing seen with
  | nil => simp [ownerViewConflictIn?.go] at h
  | cons c rest ih =>
    cases hc : PropertyIdentity.ownerDeclaration? c.declaration with
    | none =>
      simp only [ownerViewConflictIn?.go, hc] at h
      obtain ⟨h1, h2, h3, h4, h5⟩ := ih h
      exact ⟨h1, h2, h3, h4.imp_right (List.mem_cons_of_mem _), List.mem_cons_of_mem _ h5⟩
    | some o =>
      cases hf : seen.find? (fun x => x.sameOwnerView c && !x.listsAgree c) with
      | some x =>
        simp only [ownerViewConflictIn?.go, hc, hf] at h
        cases h
        have both := List.find?_some hf
        simp only [Bool.and_eq_true, Bool.not_eq_true'] at both
        exact ⟨hc, both.1, both.2, Or.inl (List.mem_of_find?_eq_some hf), List.mem_cons_self ..⟩
      | none =>
        simp only [ownerViewConflictIn?.go, hc, hf] at h
        obtain ⟨h1, h2, h3, h4, h5⟩ := ih h
        refine ⟨h1, h2, h3, ?_, List.mem_cons_of_mem _ h5⟩
        rcases h4 with hs | hr
        · rcases List.mem_cons.1 hs with he | hs
          · subst he
            exact Or.inr (List.mem_cons_self ..)
          · exact Or.inl hs
        · exact Or.inr (List.mem_cons_of_mem _ hr)

/-- **AN OWNER VIEW REFUSAL IS NEVER SPURIOUS.** The two reported views are among the scanned
    declaration levels, they are views of one owner (one owner declaration without two distinguishing tokens, `OwnerViewOccurrence.sameOwnerView`), the later one names the reported owner,
    and their property lists differ (`propertyListsAgree`). -/
theorem ownerViewConflictIn_sound {l : List OwnerViewOccurrence} {owner : PropertyIdentity}
    {a b : OwnerViewOccurrence} (h : ownerViewConflictIn? l = some (owner, a, b)) :
    PropertyIdentity.ownerDeclaration? b.declaration = some owner ∧ a.sameOwnerView b = true ∧
      a.listsAgree b = false ∧ a ∈ l ∧ b ∈ l := by
  unfold ownerViewConflictIn? at h
  obtain ⟨h1, h2, h3, h4, h5⟩ := ownerViewConflictGo_sound h
  exact ⟨h1, h2, h3, h4.resolve_left (by simp), h5⟩

/-- **INCOHERENT DECLARATION IDENTITIES ARE REFUSED AT ADMISSION.** If the identified tree breaks a
    declaration identity rule, the public run fails with a validator error and returns its entry
    state: nothing is evaluated or published. -/
theorem public_refused_declarationIdentity (e : Expr) (rootRows : RootRowInputs) (s : EvalState)
    (h : declarationIdentityViolation? (identified e) ≠ none) :
    ∃ err, (runResultM e rootRows).runState s = (.error err, s) ∧ ValidatorError err :=
  public_refused e rootRows s fun ⟨_, _, hd, _⟩ => h hd

/-- A property identity conflict in the identified tree is refused at admission. -/
theorem public_refused_propertyIdentity (e : Expr) (rootRows : RootRowInputs) (s : EvalState)
    (h : propertyIdentityConflictExpr? (identified e) ≠ none) :
    ∃ err, (runResultM e rootRows).runState s = (.error err, s) ∧ ValidatorError err :=
  public_refused_declarationIdentity e rootRows s (by
    unfold declarationIdentityViolation? propertyIdentityViolation?
    cases hc : propertyIdentityConflictExpr? (identified e) with
    | none => exact absurd hc h
    | some t => simp)

/-- An owner view conflict in the identified tree is refused at admission (with the property identity
    error when the tree breaks that rule too). -/
theorem public_refused_ownerView (e : Expr) (rootRows : RootRowInputs) (s : EvalState)
    (h : ownerViewConflictExpr? (identified e) ≠ none) :
    ∃ err, (runResultM e rootRows).runState s = (.error err, s) ∧ ValidatorError err :=
  public_refused_declarationIdentity e rootRows s (by
    unfold declarationIdentityViolation? propertyIdentityViolation? ownerViewViolation?
    cases hp : propertyIdentityConflictExpr? (identified e) with
    | some t => simp
    | none =>
      cases hc : ownerViewConflictExpr? (identified e) with
      | none => exact absurd hc h
      | some t => simp)

/-- The exact error of a property identity conflict: for a received program with no activated host
    level, a clean host provenance check and a clean alias declaration field rule, the conflict found
    first, reported with its identity and the names of the remembered and the conflicting
    definition, before the owner view rule, the materializer refusal and the walk. -/
theorem public_refused_propertyIdentity_exact (e : Expr) (rootRows : RootRowInputs) (s : EvalState)
    (identity : Nat) (first second : PropDef)
    (incoming : e.holdsActivatedHostLevel = false)
    (hv : hostProvenanceViolation? (identified e) = none)
    (hf : aliasDeclarationFieldViolation? (identified e) = none)
    (h : propertyIdentityConflictExpr? (identified e) = some (identity, first, second)) :
    (runResultM e rootRows).runState s =
      (.error (.illegalInEval (propertyIdentityConflictMessage identity first.name second.name)), s) := by
  rw [public_split_clean e rootRows s incoming]
  have hd : declarationIdentityViolation? (identified e) =
      some (.propertyIdentityConflict identity first.name second.name) := by
    unfold declarationIdentityViolation? propertyIdentityViolation?
    rw [h]; rfl
  unfold checkProgramAdmission
  rw [hv, hf, hd]
  rfl

/-- The exact error of an owner view conflict: for a received program with no activated host level,
    a clean host provenance check, a clean alias declaration field rule and no property identity
    conflict, the owner view conflict found first, reported with its owner declaration, before the
    materializer refusal and the walk. -/
theorem public_refused_ownerView_exact (e : Expr) (rootRows : RootRowInputs) (s : EvalState)
    (owner : PropertyIdentity) (first second : OwnerViewOccurrence)
    (incoming : e.holdsActivatedHostLevel = false)
    (hv : hostProvenanceViolation? (identified e) = none)
    (hf : aliasDeclarationFieldViolation? (identified e) = none)
    (hp : propertyIdentityConflictExpr? (identified e) = none)
    (h : ownerViewConflictExpr? (identified e) = some (owner, first, second)) :
    (runResultM e rootRows).runState s =
      (.error (.illegalInEval (ownerViewConflictMessage owner.label)), s) := by
  rw [public_split_clean e rootRows s incoming]
  have hd : declarationIdentityViolation? (identified e) = some (.ownerViewConflict owner.label) := by
    unfold declarationIdentityViolation? propertyIdentityViolation? ownerViewViolation?
    rw [hp, h]; rfl
  unfold checkProgramAdmission
  rw [hv, hf, hd]
  rfl

/-! ## 6. Success of arbitrary EvalM steps -/

/-- A validation step PASSES: it returns `ok` from every entry state. For a `Frame` it is the same
    as returning `ok` from one state (`passes_iff_at`). -/
def Passes (m : EvalM PUnit) : Prop := ∀ s, (m.runState s).1 = .ok ()

theorem passes_iff_at {m : EvalM PUnit} (hm : Frame m) (s : EvalState) :
    Passes m ↔ (m.runState s).1 = .ok () :=
  ⟨fun h => h s, fun h s' => by rw [hm.indep s' s]; exact h⟩

theorem passes_pure : Passes (pure PUnit.unit) ↔ True := ⟨fun _ => trivial, fun _ _ => rfl⟩

theorem passes_error {e : Error} : Passes (EvalM.error e : EvalM PUnit) ↔ False :=
  ⟨fun h => (by have := h EvalState.empty; cases this), False.elim⟩

/-- A failed check fails its whole continuation, unvisited. -/
theorem passes_error_bind {α : Type} {e : Error} {k : α → EvalM PUnit} :
    Passes (EvalM.error e >>= k) ↔ False :=
  ⟨fun h => (by have := h EvalState.empty; cases this), False.elim⟩

theorem passes_ite {c : Prop} [Decidable c] {m m' : EvalM PUnit} :
    Passes (if c then m else m') ↔ (c → Passes m) ∧ (¬ c → Passes m') := by
  by_cases hc : c <;> simp [hc]

/-- A frame followed by a continuation passes exactly when both pass. -/
theorem passes_bind {m : EvalM PUnit} {k : PUnit → EvalM PUnit} (hm : Frame m) :
    Passes (m >>= k) ↔ Passes m ∧ Passes (k ()) := by
  constructor
  · intro h
    have hm' : Passes m := by
      intro s
      have hs := h s
      rw [EvalM.bind_runState] at hs
      rcases hr : m.runState s with ⟨o, t⟩
      rw [hr] at hs
      cases o with
      | ok u => rfl
      | error e => cases hs
    refine ⟨hm', fun s => ?_⟩
    have hs := h s
    rw [EvalM.bind_runState] at hs
    have h1 := hm' s
    have h2 := hm.state s
    rcases hr : m.runState s with ⟨o, t⟩
    rw [hr] at hs h1 h2
    simp only at h1 h2; subst h1 h2
    exact hs
  · rintro ⟨h1, h2⟩ s
    rw [EvalM.bind_runState]
    have h3 := h1 s
    have h4 := hm.state s
    rcases hr : m.runState s with ⟨o, t⟩
    rw [hr] at h3 h4
    simp only at h3 h4; subst h3 h4
    exact h2 _

/-- A `for` loop over frames passes exactly when every iteration passes. -/
theorem passes_forIn {α : Type} (l : List α) (g : α → EvalM PUnit) (hg : ∀ x ∈ l, Frame (g x)) :
    Passes (forIn l PUnit.unit fun x (_ : PUnit) => do g x; pure (ForInStep.yield PUnit.unit)) ↔
      ∀ x ∈ l, Passes (g x) := by
  induction l with
  | nil => simp only [List.forIn_nil, List.not_mem_nil, false_implies, implies_true, iff_true]; exact fun _ => rfl
  | cons x xs ih =>
    have hx := hg x (by simp)
    have ihx := ih (fun y hy => hg y (by simp [hy]))
    simp only [List.forIn_cons, List.mem_cons, forall_eq_or_imp]
    rw [← ihx]
    constructor
    · intro h
      have hgx : Passes (g x) := by
        intro s; have hs := h s
        rw [EvalM.bind_runState, EvalM.bind_runState] at hs
        rcases hr : (g x).runState s with ⟨o, t⟩
        rw [hr] at hs; cases o with | ok u => rfl | error e => cases hs
      refine ⟨hgx, fun s => ?_⟩
      have hs := h s
      rw [EvalM.bind_runState, EvalM.bind_runState] at hs
      have h1 := hgx s; have h2 := hx.state s
      rcases hr : (g x).runState s with ⟨o, t⟩
      rw [hr] at hs h1 h2; simp only at h1 h2; subst h1 h2
      exact hs
    · rintro ⟨h1, h2⟩ s
      rw [EvalM.bind_runState, EvalM.bind_runState]
      have h3 := h1 s; have h4 := hx.state s
      rcases hr : (g x).runState s with ⟨o, t⟩
      rw [hr] at h3 h4; simp only at h3 h4; subst h3 h4
      exact h2 _

/-- An `attach`ed `forM` over frames passes exactly when every element passes. -/
theorem passes_forM_attach {α : Type} (l : List α) (f : {x // x ∈ l} → EvalM PUnit)
    (hf : ∀ x (hx : x ∈ l), Frame (f ⟨x, hx⟩)) :
    Passes (l.attach.forM f) ↔ ∀ x (hx : x ∈ l), Passes (f ⟨x, hx⟩) := by
  suffices h : ∀ (l' : List {x // x ∈ l}), (Passes (l'.forM f) ↔ ∀ y ∈ l', Passes (f y)) by
    rw [h]; exact ⟨fun h x hx => h ⟨x, hx⟩ (List.mem_attach _ _), fun h y _ => h y.1 y.2⟩
  intro l'
  induction l' with
  | nil => exact ⟨fun _ _ h => (by cases h), fun _ _ => rfl⟩
  | cons y ys ih =>
    rw [List.forM_eq_forM, List.forM_cons, passes_bind (hf y.1 y.2), ← List.forM_eq_forM, ih]
    simp only [List.mem_cons, forall_eq_or_imp]

end KatLang.AdmittedSet
