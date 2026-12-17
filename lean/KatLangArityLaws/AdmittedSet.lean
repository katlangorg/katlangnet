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
  subexpression — is admitted in turn. `Admitted e` adds the HOST-LEAN-O6 host token check
  (`hostTokenViolation?`), the one declaration rule (`declarationViolation?`, FWD-03, owner decision
  of 2026-12-10, option B-2: every occurrence of a declaration identity is one written declaration;
  `public_refused_declaration`), the absence of every internal pipeline step anywhere in the tree
  (`internalOperationViolation?`: the materializer, the map element, filter verdict and take verdict
  steps; `public_refused_internalMaterializer`, `public_refused_internalOperation`),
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
* **The rules before the walk** (§ 5): the host token check passes exactly on a clean host-token
  scan (`hostTokenViolation_none_iff`); a tree that breaks the one declaration rule, holds an
  internal pipeline step or declares a name twice in one level is refused at admission with the
  entry state and the error of that rule's violation (`public_refused_declaration`,
  `public_refused_internalOperation`, `public_refused_internalMaterializer`,
  `public_refused_duplicateName`), each under the rules the check applies before it. They read a
  received program that holds no activated host level, which the incoming check refuses first.

What is NOT re-expressed: the node conditions are the validator's own total executable checks
(`Algorithm.hasSingletonSequencePattern`, `staticAliasCycle`, `hostTokenViolation?`, …), named
as such, not restated in a second vocabulary; and the admitted set is a set of IDENTIFIED trees —
how identification moves a source tree into or out of it is not characterized here.
-/

/-! ## The builtin scan

The specification the laws of § 5 read the internal operation rule against: one scan per builtin. No run
calls it, so it stands here, in the namespace of the model, and not in `KatLang.lean` (since 2026-12-13,
with its text unchanged). -/

namespace KatLang

/- A BUILTIN IN A TREE: whether a tree holds one builtin `b` anywhere. The scan matches the builtin
   itself, never a name: a host binding such as `M = materializedBuiltin` holds it, an ordinary
   declaration named `M` or `map` does not. It reads every part of the tree the host provenance scan
   reads — expressions, algorithm bodies, opens, properties, clause-family branches, alias targets and
   host-built parent scopes with their output rows and branches — so a builtin held as an uncalled
   member counts as much as a called one. The internal operation rule reads the same parts for all four
   internal pipeline steps in one pass (`Expr.heldInternalOperations`); this scan answers for one
   builtin, which is how the laws state that a tree holds none. -/
mutual
  /-- Whether an algorithm holds the builtin `b`: it is that builtin, or a part holds it. -/
  def Algorithm.holdsBuiltin (b : Builtin) : Algorithm -> Bool
    | .mk p _ op pr out _ =>
        ScopeCtx.parentHoldsBuiltin b p || (op.map (Expr.holdsBuiltin b)).any id
          || (pr.map (fun prop => prop.alg.holdsBuiltin b)).any id
          || (out.map (Expr.holdsBuiltin b)).any id
    | .builtin held => held == b
    | .conditional p op branches _ =>
        ScopeCtx.parentHoldsBuiltin b p || (op.map (Expr.holdsBuiltin b)).any id
          || (branches.map (fun branch => branch.body.holdsBuiltin b)).any id
    | .alias p op pr target _ _ =>
        ScopeCtx.parentHoldsBuiltin b p || (op.map (Expr.holdsBuiltin b)).any id
          || (pr.map (fun prop => prop.alg.holdsBuiltin b)).any id
          || target.holdsBuiltin b
  termination_by a => sizeOf a
  decreasing_by validation_decreasing

  /-- Whether a parent scope chain holds the builtin `b`: in a level's opens, properties, output rows
      or branches, or in an outer level. -/
  def ScopeCtx.parentHoldsBuiltin (b : Builtin) : Option ScopeCtx -> Bool
    | none => false
    | some (.mk parent? _ op pr out branches _ _) =>
        ScopeCtx.parentHoldsBuiltin b parent? || (op.map (Expr.holdsBuiltin b)).any id
          || (pr.map (fun prop => prop.alg.holdsBuiltin b)).any id
          || (out.map (Expr.holdsBuiltin b)).any id
          || (branches.map (fun branch => branch.body.holdsBuiltin b)).any id
  termination_by p => sizeOf p
  decreasing_by validation_decreasing

  /-- Whether an expression holds the builtin `b` in one of its blocks. -/
  def Expr.holdsBuiltin (b : Builtin) : Expr -> Bool
    | .algorithmExpr alg => alg.holdsBuiltin b
    | .unary _ operand => operand.holdsBuiltin b
    | .binary _ left right => left.holdsBuiltin b || right.holdsBuiltin b
    | .comparison first links =>
        first.holdsBuiltin b || (links.map (fun link => link.operand.holdsBuiltin b)).any id
    | .index target selectors =>
        target.holdsBuiltin b || (selectors.map (Expr.holdsBuiltin b)).any id
    | .sequenceConstruct left right => left.holdsBuiltin b || right.holdsBuiltin b
    | .sequenceSpread operand => operand.holdsBuiltin b
    | .listLiteral items => (items.map (Expr.holdsBuiltin b)).any id
    | .capture rows => (rows.map (Expr.holdsBuiltin b)).any id
    | .call fn args => fn.holdsBuiltin b || (args.map (Expr.holdsBuiltin b)).any id
    | .dotMember target _ fallback args? =>
        target.holdsBuiltin b || fallback.holdsBuiltin b || (match args? with
          | none => false
          | some args => (args.map (Expr.holdsBuiltin b)).any id)
    | .param _ | .num _ | .stringLiteral _ | .boolLiteral _ | .emptySequence _ | .resolve _ => false
  termination_by e => sizeOf e
  decreasing_by validation_decreasing
end

/-- Whether an expression holds the internal materializer (`Builtin.materializedBuiltin`) anywhere. -/
def Expr.holdsInternalMaterializer (e : Expr) : Bool :=
  e.holdsBuiltin .materializedBuiltin

end KatLang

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

/-- **THE ADMITTED SET** of the pre-evaluation validation: a program tree whose host tokens are
    coherent (HOST-LEAN-O6, `hostTokenViolation?`), in which every occurrence of a declaration
    identity is one written declaration (`declarationViolation?`, FWD-03, owner decision of
    2026-12-10, option B-2), that holds no internal pipeline step (`internalOperationViolation?`: no
    materializer, map element, filter verdict or take verdict step), in which no declaration level
    declares a name more than once (`duplicateNameViolation?`, owner decision of 2026-12-10, option
    A-1) and that is admitted at the root, with the empty static chain and the tree's own alias
    count. The conjuncts follow the order of the check (`checkProgramAdmission`). -/
def Admitted (e : Expr) : Prop :=
  hostTokenViolation? e = none ∧ declarationViolation? e = none ∧
    internalOperationViolation? e = none ∧ duplicateNameViolation? e = none ∧
    AdmittedExpr e [] e.aliasCount

/-- The admitted set of one algorithm tree (`validateExplicitParamOutputInvariant`): the conditions of
    `Admitted` in the order of its check (`checkAlgorithmAdmission`), over the algorithm's own walk. -/
def AdmittedRoot (a : Algorithm) (name : Ident) : Prop :=
  hostTokenViolation? (.algorithmExpr a) = none ∧ declarationViolation? (.algorithmExpr a) = none ∧
    internalOperationViolation? (.algorithmExpr a) = none ∧ duplicateNameViolation? (.algorithmExpr a) = none ∧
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
  cases hostTokenViolation? e with
  | some violation => simp [ok_error_bind]
  | none =>
    cases declarationViolation? e with
    | some violation =>
      -- A declaration conflict refuses the tree before or after the internal operation rule.
      cases hp : violation.precedesInternalOperations <;> cases internalOperationViolation? e <;>
        simp [ok_error_bind, Option.filter, hp]
    | none =>
      cases internalOperationViolation? e <;> cases duplicateNameViolation? e <;>
        simp [ok_error_bind, Option.filter, validateExprTree_passes]

/-- The admission check of one algorithm tree succeeds exactly on `AdmittedRoot`. -/
theorem checkAlgorithmAdmission_ok_iff (a : Algorithm) (name : Ident) :
    checkAlgorithmAdmission a name = .ok () ↔ AdmittedRoot a name := by
  unfold checkAlgorithmAdmission AdmittedRoot
  cases hostTokenViolation? (.algorithmExpr a) with
  | some violation => simp [ok_error_bind]
  | none =>
    cases declarationViolation? (.algorithmExpr a) with
    | some violation =>
      cases hp : violation.precedesInternalOperations <;> cases internalOperationViolation? (.algorithmExpr a) <;>
        simp [ok_error_bind, Option.filter, hp]
    | none =>
      cases internalOperationViolation? (.algorithmExpr a) <;> cases duplicateNameViolation? (.algorithmExpr a) <;>
        simp [ok_error_bind, Option.filter, validateAlgorithmTree_passes]

/-- **THE ADMITTED-SET THEOREM.** From any entry state, the pre-evaluation validation of `e`
    returns `ok` exactly when `e` is in the admitted set. -/
theorem validate_ok_iff (e : Expr) (s : EvalState) :
    ((validateExplicitParamOutputInvariantExpr e).runState s).1 = .ok () ↔ Admitted e := by
  rw [validate_runState]
  exact EvalOutcome.ofExcept_eq_ok.trans ((ok_mapError _ _).trans (checkProgramAdmission_ok_iff e))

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
  exact EvalOutcome.ofExcept_eq_ok.trans ((ok_mapError _ _).trans (checkAlgorithmAdmission_ok_iff a name))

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
    root step the entry state itself. A statement about outcomes only (`Incomplete`): it does not say
    that a public run can or cannot be incomplete (RUN-03). -/
theorem public_incomplete_iff_root (e : Expr) (rootRows : RootRowInputs) (s : EvalState) :
    Incomplete ((runResultM e rootRows).runState s).1 ↔
      AdmittedReceived e ∧ Incomplete ((rootRun evalUnbounded (identified e) rootRows).runState s).1 := by
  by_cases h : AdmittedReceived e
  · rw [public_admitted e rootRows s h]; exact ⟨fun hi => ⟨h, hi⟩, fun hi => hi.2⟩
  · obtain ⟨err, hr, herr⟩ := public_refused_received e rootRows s h
    rw [hr]
    exact ⟨fun hi => absurd hi (failure_not_incomplete err), fun hi => absurd hi.1 h⟩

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
      exact ⟨fun hi => absurd (hi 0) (failure_not_incomplete v.toError), fun hi => absurd hi.1 h⟩

/-! ## 5. The refusals of the rules before the walk

`hostTokenViolation_none_iff` — the host token check passes exactly when the host-token scan is
clean. `public_refused_declaration` — a tree whose host tokens are coherent and that breaks the one
declaration rule (`declarationViolation?`, FWD-03, owner decision of 2026-12-10, option B-2) is
refused at admission with the entry state, before evaluation or publication, with the error of the
rule's violation, when the violation is one the check reports before the internal operation rule or
the tree holds no internal operation. `public_refused_internalOperation`,
`public_refused_internalMaterializer` and `public_refused_duplicateName` state the same of the
internal operation rule and the duplicate name rule, each under the rules the check applies before
it. `internalOperationViolation?_eq_scans` — the internal operation rule, which reads the four steps
in one pass (`Expr.heldInternalOperations`), reports what the builtin scan finds at each step
(`Expr.heldInternalOperations_has`). The guards of `ValidationFrameGuards` and of
`CoreTests/AliasDeclarationIdentity`, `CoreTests/DeclarationIdentityCoherence` and
`CoreTests/DeclarationStructure` exercise the rules executably. What these theorems do not state:
which difference the one declaration rule reports, and that a reported difference is a real one. -/

/-- The host token check passes exactly when the host-token scan is clean. -/
theorem hostTokenViolation_none_iff (e : Expr) :
    hostTokenViolation? e = none ↔
      ((scanHostProvenanceExpr e).run {}).2.misplaced = false ∧
      ((scanHostProvenanceExpr e).run {}).2.conflict = none := by
  unfold hostTokenViolation?
  generalize ((scanHostProvenanceExpr e).run {}).2 = scan
  obtain ⟨levels, misplaced, conflict⟩ := scan
  cases misplaced <;> cases conflict <;> simp

/-- The early declaration check keeps a violation the checks report before the internal operation
    rule. -/
theorem filter_precedes_of_true {v : AdmissionViolation} (h : v.precedesInternalOperations = true) :
    (some v).filter AdmissionViolation.precedesInternalOperations = some v := by
  simp [Option.filter, h]

/-- The early declaration check leaves every other violation to the late one. -/
theorem filter_precedes_of_false {v : AdmissionViolation} (h : v.precedesInternalOperations = false) :
    (some v).filter AdmissionViolation.precedesInternalOperations = none := by
  simp [Option.filter, h]

/-- **A DECLARATION CONFLICT IS REFUSED AT ADMISSION** (owner decision of 2026-12-10, option B-2). For
    a received program with no activated host level and coherent host tokens, an identified tree in
    which two occurrences of one declaration identity are not one written declaration
    (`declarationViolation?`) is refused at admission, before the walk, with the violation's error and
    the entry state, for every root-row input — when the violation ranks before the internal operation
    rule (`AdmissionViolation.precedesInternalOperations`) or the tree holds no internal operation:
    nothing is looked up, evaluated or published. -/
theorem public_refused_declaration (e : Expr) (rootRows : RootRowInputs) (s : EvalState) {v : AdmissionViolation}
    (incoming : e.holdsActivatedHostLevel = false)
    (hv : hostTokenViolation? (identified e) = none)
    (h : declarationViolation? (identified e) = some v)
    (order : v.precedesInternalOperations = true ∨ internalOperationViolation? (identified e) = none) :
    (runResultM e rootRows).runState s = (.error v.toError, s) := by
  rw [public_split_clean e rootRows s incoming]
  unfold checkProgramAdmission
  cases hp : v.precedesInternalOperations
  · have hi : internalOperationViolation? (identified e) = none := by
      rcases order with ho | ho
      · rw [hp] at ho; cases ho
      · exact ho
    simp only [hv, h, filter_precedes_of_false hp, hi]
    rfl
  · simp only [hv, h, filter_precedes_of_true hp]
    rfl

/-! ### The one-pass internal operation scan -/

/-- The operations a union holds are those either part holds. -/
theorem HeldInternalOperations.has_union (a b : HeldInternalOperations) (op : InternalOperation) :
    (a.union b).has op = (a.has op || b.has op) := by
  cases op <;> rfl

/-- The empty flags hold no operation. -/
theorem HeldInternalOperations.has_empty (op : InternalOperation) : ({} : HeldInternalOperations).has op = false := by
  cases op <;> rfl

/-- The operations a union of mapped parts holds are those some part holds. -/
theorem HeldInternalOperations.has_unionAll_map {α : Type} (l : List α) (f : α → HeldInternalOperations)
    (op : InternalOperation) :
    (HeldInternalOperations.unionAll (l.map f)).has op = (l.map (fun x => (f x).has op)).any id := by
  induction l with
  | nil => exact HeldInternalOperations.has_empty op
  | cons x xs ih =>
    show ((f x).union (HeldInternalOperations.unionAll (xs.map f))).has op = _
    rw [HeldInternalOperations.has_union, ih]
    rfl

/-- A builtin holds the operation it is. -/
theorem HeldInternalOperations.has_ofBuiltin (b : Builtin) (op : InternalOperation) :
    (HeldInternalOperations.ofBuiltin b).has op = (b == op.builtin) := by
  cases op <;> rfl

/-- Two maps of one list that agree on every member hold alike. -/
theorem any_map_congr {α : Type} {l : List α} {f g : α → Bool} (h : ∀ x ∈ l, f x = g x) :
    (l.map f).any id = (l.map g).any id := by
  rw [List.map_congr_left h]

set_option maxHeartbeats 1000000 in
mutual
/-- **THE ONE-PASS SCAN IS THE BUILTIN SCAN.** Each flag of the internal operation scan of an
    expression (`Expr.heldInternalOperations`) is the builtin scan (`Expr.holdsBuiltin`) at that step's
    builtin. -/
theorem Expr.heldInternalOperations_has (op : InternalOperation) (e : Expr) :
    e.heldInternalOperations.has op = e.holdsBuiltin op.builtin := by
  have ihE := fun (x : Expr) (_ : sizeOf x < sizeOf e) => Expr.heldInternalOperations_has op x
  have ihA := fun (x : Algorithm) (_ : sizeOf x < sizeOf e) => Algorithm.heldInternalOperations_has op x
  rw [Expr.heldInternalOperations.eq_def, Expr.holdsBuiltin.eq_def]
  cases e
  all_goals dsimp only
  case algorithmExpr alg => exact ihA alg (by validation_decreasing)
  case unary _ operand => exact ihE operand (by validation_decreasing)
  case binary _ left right =>
    simp only [HeldInternalOperations.has_union]
    rw [ihE left (by validation_decreasing), ihE right (by validation_decreasing)]
  case comparison first links =>
    simp only [HeldInternalOperations.has_union, HeldInternalOperations.has_unionAll_map]
    rw [ihE first (by validation_decreasing),
      any_map_congr (l := links) fun link _ => ihE link.operand (by validation_decreasing)]
  case index target selectors =>
    simp only [HeldInternalOperations.has_union, HeldInternalOperations.has_unionAll_map]
    rw [ihE target (by validation_decreasing),
      any_map_congr (l := selectors) fun selector _ => ihE selector (by validation_decreasing)]
  case sequenceConstruct left right =>
    simp only [HeldInternalOperations.has_union]
    rw [ihE left (by validation_decreasing), ihE right (by validation_decreasing)]
  case sequenceSpread operand => exact ihE operand (by validation_decreasing)
  case listLiteral items =>
    simp only [HeldInternalOperations.has_unionAll_map]
    exact any_map_congr fun item _ => ihE item (by validation_decreasing)
  case capture rows =>
    simp only [HeldInternalOperations.has_unionAll_map]
    exact any_map_congr fun row _ => ihE row (by validation_decreasing)
  case call fn args =>
    simp only [HeldInternalOperations.has_union, HeldInternalOperations.has_unionAll_map]
    rw [ihE fn (by validation_decreasing),
      any_map_congr (l := args) fun arg _ => ihE arg (by validation_decreasing)]
  case dotMember target _ fallback args? =>
    cases args? with
    | none =>
      simp only [HeldInternalOperations.has_union, HeldInternalOperations.has_empty]
      rw [ihE target (by validation_decreasing), ihE fallback (by validation_decreasing)]
    | some args =>
      simp only [HeldInternalOperations.has_union, HeldInternalOperations.has_unionAll_map]
      rw [ihE target (by validation_decreasing), ihE fallback (by validation_decreasing),
        any_map_congr (l := args) fun arg _ => ihE arg (by validation_decreasing)]
  all_goals exact HeldInternalOperations.has_empty op
termination_by sizeOf e
decreasing_by all_goals (simp_wf; assumption)

/-- The one-pass scan of an algorithm is the builtin scan at each step. -/
theorem Algorithm.heldInternalOperations_has (op : InternalOperation) (a : Algorithm) :
    a.heldInternalOperations.has op = a.holdsBuiltin op.builtin := by
  have ihE := fun (x : Expr) (_ : sizeOf x < sizeOf a) => Expr.heldInternalOperations_has op x
  have ihA := fun (x : Algorithm) (_ : sizeOf x < sizeOf a) => Algorithm.heldInternalOperations_has op x
  have ihS := fun (x : Option ScopeCtx) (_ : sizeOf x < sizeOf a) =>
    ScopeCtx.parentHeldInternalOperations_has op x
  rw [Algorithm.heldInternalOperations.eq_def, Algorithm.holdsBuiltin.eq_def]
  cases a
  all_goals dsimp only
  case mk p _ opens props out _ =>
    simp only [HeldInternalOperations.has_union, HeldInternalOperations.has_unionAll_map]
    rw [ihS p (by validation_decreasing),
      any_map_congr (l := opens) fun x _ => ihE x (by validation_decreasing),
      any_map_congr (l := props) fun prop _ => ihA prop.alg (by validation_decreasing),
      any_map_congr (l := out) fun x _ => ihE x (by validation_decreasing)]
  case builtin held => exact HeldInternalOperations.has_ofBuiltin held op
  case conditional p opens branches _ =>
    simp only [HeldInternalOperations.has_union, HeldInternalOperations.has_unionAll_map]
    rw [ihS p (by validation_decreasing),
      any_map_congr (l := opens) fun x _ => ihE x (by validation_decreasing),
      any_map_congr (l := branches) fun branch _ => ihA branch.body (by validation_decreasing)]
  case alias p opens props target _ _ =>
    simp only [HeldInternalOperations.has_union, HeldInternalOperations.has_unionAll_map]
    rw [ihS p (by validation_decreasing),
      any_map_congr (l := opens) fun x _ => ihE x (by validation_decreasing),
      any_map_congr (l := props) fun prop _ => ihA prop.alg (by validation_decreasing),
      ihE target (by validation_decreasing)]
termination_by sizeOf a
decreasing_by all_goals (simp_wf; assumption)

/-- The one-pass scan of a parent scope chain is the builtin scan at each step. -/
theorem ScopeCtx.parentHeldInternalOperations_has (op : InternalOperation) (p : Option ScopeCtx) :
    (ScopeCtx.parentHeldInternalOperations p).has op = ScopeCtx.parentHoldsBuiltin op.builtin p := by
  have ihE := fun (x : Expr) (_ : sizeOf x < sizeOf p) => Expr.heldInternalOperations_has op x
  have ihA := fun (x : Algorithm) (_ : sizeOf x < sizeOf p) => Algorithm.heldInternalOperations_has op x
  have ihS := fun (x : Option ScopeCtx) (_ : sizeOf x < sizeOf p) =>
    ScopeCtx.parentHeldInternalOperations_has op x
  rw [ScopeCtx.parentHeldInternalOperations.eq_def, ScopeCtx.parentHoldsBuiltin.eq_def]
  cases p with
  | none => exact HeldInternalOperations.has_empty op
  | some scope =>
    cases scope with
    | mk parent? _ opens props out branches _ _ =>
      dsimp only
      simp only [HeldInternalOperations.has_union, HeldInternalOperations.has_unionAll_map]
      rw [ihS parent? (by validation_decreasing),
        any_map_congr (l := opens) fun x _ => ihE x (by validation_decreasing),
        any_map_congr (l := props) fun prop _ => ihA prop.alg (by validation_decreasing),
        any_map_congr (l := out) fun x _ => ihE x (by validation_decreasing),
        any_map_congr (l := branches) fun branch _ => ihA branch.body (by validation_decreasing)]
termination_by sizeOf p
decreasing_by all_goals (simp_wf; assumption)
end

/-- **THE ONE-PASS RULE IS THE FOUR SCANS.** The internal operation rule reports what the builtin
    scan finds at each step, in the rule's order: the materializer, then the map element, filter
    verdict and take verdict steps. -/
theorem internalOperationViolation?_eq_scans (e : Expr) :
    internalOperationViolation? e =
      if e.holdsInternalMaterializer then some (.internalOperation .materializer)
      else if e.holdsBuiltin .mappedBuiltin then some (.internalOperation .mapElement)
      else if e.holdsBuiltin .keptBuiltin then some (.internalOperation .filterVerdict)
      else if e.holdsBuiltin .takenBuiltin then some (.internalOperation .takeVerdict)
      else none := by
  have hm := Expr.heldInternalOperations_has .materializer e
  have hp := Expr.heldInternalOperations_has .mapElement e
  have hk := Expr.heldInternalOperations_has .filterVerdict e
  have ht := Expr.heldInternalOperations_has .takeVerdict e
  simp only [HeldInternalOperations.has, InternalOperation.builtin] at hm hp hk ht
  unfold internalOperationViolation? Expr.holdsInternalMaterializer
  simp only [hm, hp, hk, ht]

/-- A tree that holds the internal materializer is refused with the materializer's violation. -/
theorem internalOperationViolation?_of_materializer {e : Expr} (h : e.holdsInternalMaterializer = true) :
    internalOperationViolation? e = some (.internalOperation .materializer) := by
  simp [internalOperationViolation?_eq_scans, h]

/-- **A HELD INTERNAL PIPELINE STEP IS REFUSED.** For a received program with no activated host
    level, coherent host tokens and no declaration conflict, an identified tree that holds an internal
    pipeline step — called or not — is refused at admission, before the walk, with the error of the
    internal operation rule's violation (`internalOperationViolation?`) and the entry state, for every
    root-row input: nothing is evaluated. -/
theorem public_refused_internalOperation (e : Expr) (rootRows : RootRowInputs) (s : EvalState) {v : AdmissionViolation}
    (incoming : e.holdsActivatedHostLevel = false)
    (hv : hostTokenViolation? (identified e) = none)
    (hd : declarationViolation? (identified e) = none)
    (h : internalOperationViolation? (identified e) = some v) :
    (runResultM e rootRows).runState s = (.error v.toError, s) := by
  rw [public_split_clean e rootRows s incoming]
  unfold checkProgramAdmission
  rw [hv, hd, h]
  rfl

/-- **A HELD INTERNAL MATERIALIZER IS REFUSED**. Under the conditions of
    `public_refused_internalOperation`, an identified tree that holds the internal materializer
    (`Expr.holdsInternalMaterializer`) is refused with the exact error of the materializer's violation
    and the entry state, for every root-row input: nothing is evaluated. The internal operation rule
    reads the materializer first, whatever other step the tree holds. -/
theorem public_refused_internalMaterializer (e : Expr) (rootRows : RootRowInputs) (s : EvalState)
    (incoming : e.holdsActivatedHostLevel = false)
    (hv : hostTokenViolation? (identified e) = none)
    (hd : declarationViolation? (identified e) = none)
    (h : (identified e).holdsInternalMaterializer = true) :
    (runResultM e rootRows).runState s = (.error (.illegalInEval internalMaterializerMessage), s) := by
  exact public_refused_internalOperation e rootRows s incoming hv hd (internalOperationViolation?_of_materializer h)

/-- **A NAME DECLARED TWICE IS REFUSED** (owner decision of 2026-12-10, option A-1). For a received
    program with no activated host level whose identified tree passes the host token check, the one
    declaration rule and the internal operation rule, a duplicate name violation of that tree
    (`duplicateNameViolation?`: a declaration level, read or not, that declares a name more than once)
    is refused at admission, before the walk, with the violation's error and the entry state, for
    every root-row input: nothing is looked up, evaluated or published. -/
theorem public_refused_duplicateName (e : Expr) (rootRows : RootRowInputs) (s : EvalState)
    {v : AdmissionViolation}
    (incoming : e.holdsActivatedHostLevel = false)
    (hv : hostTokenViolation? (identified e) = none)
    (hd : declarationViolation? (identified e) = none)
    (hs : internalOperationViolation? (identified e) = none)
    (h : duplicateNameViolation? (identified e) = some v) :
    (runResultM e rootRows).runState s = (.error v.toError, s) := by
  rw [public_split_clean e rootRows s incoming]
  unfold checkProgramAdmission
  rw [hv, hd, hs, h]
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

/-- An incomplete check passes nothing: it established no outcome. -/
theorem passes_incomplete : Passes (EvalM.incomplete : EvalM PUnit) ↔ False :=
  ⟨fun h => (by have := h EvalState.empty; cases this), False.elim⟩

/-- An incomplete check leaves its whole continuation unvisited, and so passes nothing. -/
theorem passes_incomplete_bind {α : Type} {k : α → EvalM PUnit} :
    Passes (EvalM.incomplete >>= k) ↔ False :=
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
      | incomplete => cases hs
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
        rw [hr] at hs; cases o with | ok u => rfl | error e => cases hs | incomplete => cases hs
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
