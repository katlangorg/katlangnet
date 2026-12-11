import KatLangArityLaws.TypedAdmission

open KatLang KatLang.ValidationFrame KatLang.TypedAdmission KatLang.MaterializerAdmission KatLang.AliasFieldAdmission KatLang.FormerDeclarationRules

/-!
# E-6: the pure public admission check is the former validation

The pre-evaluation validation walk of `lean/KatLang.lean` — `validateConditionalBranchArities` and
the mutual `validateAlgorithmTree` / `validateScopeTree` / `validateExprTree` — became pure at
this change: it returned `Except Error Unit`. The public admission checks `viewAdmittingCheckProgramAdmission`
and `viewAdmittingCheckAlgorithmAdmission` added the host provenance check, and each public `EvalM` entry became
ONE explicit lift of its check: `viewAdmittingValidateExplicitParamOutputInvariantExpr e` was
`monadLift (viewAdmittingCheckProgramAdmission e)` and `viewAdmittingValidateExplicitParamOutputInvariant a name` was
`monadLift (viewAdmittingCheckAlgorithmAdmission a name)`. `viewAdmittingRunResultM` still runs the program entry on the
identified program, before root wiring and evaluation. Through commit `412b3f43` the walk itself was
an `EvalM Unit` computation.

This module is the FROZEN LAYER of that change:

* **The former definitions** (§ 1): the six validation definitions and `viewAdmittingRunResultM` as they stood
  at `412b3f43`, verbatim except for the `legacy` names of the definitions and of the calls between
  them, and for the host provenance check they call: `TypedAdmission.untypedHostProvenanceViolation?`,
  that check frozen as it stood at `06bc4999`, before it became typed.
* **The lift** (§ 2): `monadLift` from `Except Error` into `EvalM` commutes with everything the
  walk is written with — `pure`, binds, an early error, `if`, `for` loops and `attach`ed `forM`s
  (`lift_pure`, `lift_bind`, `lift_error_bind`, `lift_ite`, `lift_forIn`, `lift_forM`).
* **The equivalence** (§ 3), for EVERY input, including any host-built tree, malformed or not:
  the former walk is the lift of the pure walk (`legacyBranchArities_eq`,
  `legacyAlgorithmTree_eq`, `legacyScopeTree_eq`, `legacyExprTree_eq`). The former public entries
  ARE their successors as `EvalM` computations (`legacyValidate_eq`, `legacyValidateAlgorithm_eq`).
  So from every entry state they give the same success or failure, the same first error with its
  payload, and the same returned state, namely the entry state (`legacyValidate_runState`,
  `legacyValidateAlgorithm_runState`). The former public run IS its successor for every program,
  every root-row input and every entry state (`legacyRunResultM_eq`).

The pure walk and checks these statements name are the `Except Error Unit` definitions of this
change. Since the admission check became typed (`AdmissionViolation`), they are frozen in
`TypedAdmission` (`untyped*`), which proves each of them the translation of its typed successor
(`AdmissionViolation.toError`) for every input. The statements over the public program entry and the
run name that successor as it stood before option 2, which made the
public admission check refuse a program that holds the internal materializer:
`MaterializerAdmission.historicalValidateExplicitParamOutputInvariantExpr` and
`MaterializerAdmission.historicalRunResultM`, equal to the current definitions where the materializer diagnostic
does not apply (`historicalValidate_eq`, `historicalRunResultM_eq`). The
algorithm-level statements name the definitions before the alias declaration field rule (`AliasFieldAdmission`).

The kernel checks the equalities; that the frozen copies are the former source text is a source
comparison.
-/

/-! Since the owner decision of 2026-12-10, option B-2, the check this module calls current is the
check of `70429f81`, kept as `viewAdmittingCheckProgramAdmission` with its entries, prefix and run
(`FormerDeclarationRules` § 3): the one declaration rule replaced six of its rules, and no statement
here relates the two. -/

namespace KatLang.PureAdmission

/-! ## 1. The former definitions (`lean/KatLang.lean` at `412b3f43`) -/

/-- The former `validateConditionalBranchArities`. -/
def legacyValidateConditionalBranchArities (name : Ident) (a : Algorithm) : EvalM Unit :=
  match Algorithm.validateBranchArities a with
  | some (expected, actual) => .error (Error.branchArityMismatch name expected actual)
  | none =>
      match Algorithm.validateBranchOutputArities a with
      | some (expected, actual) => .error (Error.branchOutputArityMismatch name expected actual)
      | none => pure ()

mutual
  /-- The former `validateAlgorithmTree`. -/
  def legacyValidateAlgorithmTree (a : Algorithm) (name : Ident)
      (chain : List Algorithm) (aliases : Nat) : EvalM Unit := do
    -- A loaded module is rooted at the prelude (Q-31 H-P): the static chain its aliases
    -- resolve in restarts at the module, whatever holds it.
    let chain := if a.isModuleRoot then [] else chain
    if a.hasSingletonSequencePattern then
      .error (Error.illegalInEval singletonSequencePatternMessage)
    if a.hasMultipleCollectingCaptures then
      .error (Error.illegalInEval multipleCollectingBindingsPerLevelMessage)
    let inner := chain ++ [a]
    match a with
    | .mk parent? parameters op pr out _ =>
        if let some .repeatedNameIncludesCollecting := ParameterPattern.signatureViolation? parameters then
          .error (Error.illegalInEval repeatedNameIncludesCollectingMessage)
        if (ParameterPattern.metaViolation? parameters).isSome then
          .error (Error.illegalInEval invalidMetaParameterMessage)
        if !parameters.isEmpty && out.isEmpty then
          .error Error.explicitParamsRequireOutput
        for openExpr in op do
          legacyValidateExprTree openExpr inner aliases
        for prop in pr do
          legacyValidateAlgorithmTree prop.alg prop.name inner aliases
        for expr in out do
          legacyValidateExprTree expr inner aliases
        if let some scope := parent? then
          legacyValidateScopeTree scope aliases
    | .builtin _ => pure ()
    | .conditional parent? op branches _ =>
        if a.hasFamilyDirectCollector then
          .error (Error.illegalInEval familyDirectCollectorMessage)
        if a.hasFamilyRepeatedNameIncludingCollecting then
          .error (Error.illegalInEval repeatedNameIncludesCollectingMessage)
        legacyValidateConditionalBranchArities name a
        for openExpr in op do
          legacyValidateExprTree openExpr inner aliases
        for branch in branches do
          legacyValidateAlgorithmTree branch.body name inner aliases
        if let some scope := parent? then
          legacyValidateScopeTree scope aliases
    | .alias parent? op pr target _ _ =>
        if !(target.isStaticAliasPath || target.isRuntimeAliasRow) then
          .error (Error.illegalInEval (aliasTargetNotStaticPathMessage (openExprName target)))
        if staticAliasCycle aliases chain a then
          .error (Error.illegalInEval aliasCycleMessage)
        for openExpr in op do
          legacyValidateExprTree openExpr inner aliases
        for prop in pr do
          legacyValidateAlgorithmTree prop.alg prop.name inner aliases
        legacyValidateExprTree target inner aliases
        if let some scope := parent? then
          legacyValidateScopeTree scope aliases
  termination_by sizeOf a
  decreasing_by validation_decreasing

  /-- The former `validateScopeTree`. -/
  def legacyValidateScopeTree (s : ScopeCtx) (aliases : Nat) : EvalM Unit := do
    let chain := s.staticChain
    match s with
    | .mk parent? _ op pr _ _ _ _ =>
        for openExpr in op do
          legacyValidateExprTree openExpr chain aliases
        for prop in pr do
          legacyValidateAlgorithmTree prop.alg prop.name chain aliases
        if let some outer := parent? then
          legacyValidateScopeTree outer aliases
  termination_by sizeOf s
  decreasing_by validation_decreasing

  /-- The former `validateExprTree`. -/
  def legacyValidateExprTree (e : Expr) (chain : List Algorithm) (aliases : Nat) : EvalM Unit :=
    match e with
    | .param _ => pure ()
    | .num _ => pure ()
    | .stringLiteral _ => pure ()
    | .boolLiteral _ => pure ()
    | .resolve _ => pure ()
    | .unary _ operand =>
        legacyValidateExprTree operand chain aliases
    | .binary _ left right => do
        legacyValidateExprTree left chain aliases
        legacyValidateExprTree right chain aliases
    | .comparison first links => do
        legacyValidateExprTree first chain aliases
        links.attach.forM (fun ⟨link, _⟩ => legacyValidateExprTree link.operand chain aliases)
    | .index target selectors => do
        legacyValidateExprTree target chain aliases
        selectors.attach.forM (fun ⟨selector, _⟩ => legacyValidateExprTree selector chain aliases)
    | .sequenceConstruct left right => do
      legacyValidateExprTree left chain aliases
      legacyValidateExprTree right chain aliases
    | .emptySequence _ => pure ()
    | .sequenceSpread operand => do
        legacyValidateExprTree operand chain aliases
    | .listLiteral items =>
        items.attach.forM (fun ⟨item, _⟩ => legacyValidateExprTree item chain aliases)
    | .algorithmExpr alg =>
        legacyValidateAlgorithmTree alg "conditional" chain aliases
    | .capture rows =>
        rows.attach.forM (fun ⟨row, _⟩ => legacyValidateExprTree row chain aliases)
    | .call fn args => do
        legacyValidateExprTree fn chain aliases
        args.attach.forM (fun ⟨arg, _⟩ => legacyValidateExprTree arg chain aliases)
    | .dotMember target _ fallback args? => do
        legacyValidateExprTree target chain aliases
        -- The stored lexical fallback is a real child (Resolve/Param for
        -- front-end trees, but hand-built trees could hide algorithms in it),
        -- so the validation walk covers it like every other reference.
        legacyValidateExprTree fallback chain aliases
        match args? with
        | some args => args.attach.forM (fun ⟨arg, _⟩ => legacyValidateExprTree arg chain aliases)
        | none => pure ()
  termination_by sizeOf e
  decreasing_by validation_decreasing
end

/-- The former `viewAdmittingValidateExplicitParamOutputInvariant`. -/
def legacyValidateExplicitParamOutputInvariant (a : Algorithm) (name : Ident := "conditional") : EvalM Unit := do
  if let some message := untypedHostProvenanceViolation? (.algorithmExpr a) then
    .error (Error.illegalInEval message)
  legacyValidateAlgorithmTree a name [] a.aliasCount

/-- The former `viewAdmittingValidateExplicitParamOutputInvariantExpr`. -/
def legacyValidateExplicitParamOutputInvariantExpr (e : Expr) : EvalM Unit := do
  if let some message := untypedHostProvenanceViolation? e then
    .error (Error.illegalInEval message)
  legacyValidateExprTree e [] e.aliasCount

/-- `viewAdmittingRunResultM` with the former validation; the rest of its text is unchanged. -/
def legacyRunResultM (e : Expr) (rootRows : RootRowInputs := []) : EvalM Result := do
  let e := (identifyPropertyExpr e).run' 0
  legacyValidateExplicitParamOutputInvariantExpr e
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

/-! ## 2. The lift is a monad morphism -/

/-- An early error ends an `EvalM` computation, whatever follows it. -/
theorem error_bind {α β : Type} (e : Error) (f : α → EvalM β) : (EvalM.error e >>= f) = EvalM.error e :=
  EvalM.ext fun s => by rw [EvalM.bind_runState]; rfl

theorem lift_pure {α : Type} (a : α) : (monadLift (pure a : Except Error α) : EvalM α) = pure a := rfl

theorem lift_bind {α β : Type} (x : Except Error α) (f : α → Except Error β) :
    (monadLift (x >>= f) : EvalM β) = (monadLift x : EvalM α) >>= fun a => monadLift (f a) := by
  cases x with
  | ok a => rfl
  | error e => exact (error_bind e _).symm

/-- A pure early error is the `EvalM` one, whatever follows it. -/
theorem lift_error_bind {α β : Type} (e : Error) (f : α → Except Error β) :
    (monadLift (Except.error e >>= f) : EvalM β) = EvalM.error e := rfl

/-- The lift of an early error ends the computation, whatever follows it. -/
theorem lift_error_bind' {α β : Type} (e : Error) (f : α → EvalM β) :
    ((monadLift (Except.error e : Except Error α) : EvalM α) >>= f) = EvalM.error e := error_bind e f

theorem lift_ite {α : Type} (c : Prop) [Decidable c] (x y : Except Error α) :
    (monadLift (if c then x else y) : EvalM α) = if c then monadLift x else monadLift y := by
  split <;> rfl

theorem lift_forIn {α β : Type} (l : List α) (b : β) (f : α → β → Except Error (ForInStep β)) :
    (monadLift (forIn l b f) : EvalM β) = forIn l b (fun x b => (monadLift (f x b) : EvalM (ForInStep β))) := by
  induction l generalizing b with
  | nil => rfl
  | cons x xs ih =>
    rw [List.forIn_cons, List.forIn_cons, lift_bind]
    congr 1; funext r
    cases r with
    | done b' => rfl
    | yield b' => exact ih b'

theorem lift_forM {α : Type} (l : List α) (f : α → Except Error PUnit) :
    (monadLift (l.forM f) : EvalM PUnit) = l.forM (fun x => (monadLift (f x) : EvalM PUnit)) := by
  induction l with
  | nil => rfl
  | cons x xs ih =>
    show (monadLift (f x >>= fun _ => xs.forM f) : EvalM PUnit) =
      ((monadLift (f x) : EvalM PUnit) >>= fun _ => xs.forM fun x => (monadLift (f x) : EvalM PUnit))
    rw [lift_bind, ih]

/-- Congruence of a `for` loop under list membership: the recursive calls sit under loop binders,
    and their size side conditions need the member. -/
theorem forIn_congr_mem {m : Type → Type} [Monad m] {α β : Type} {l l' : List α} {b b' : β}
    {f g : α → β → m (ForInStep β)} (hl : l = l') (hb : b = b') (h : ∀ x, x ∈ l' → ∀ c, f x c = g x c) :
    forIn l b f = forIn l' b' g := by
  subst hl hb
  induction l generalizing b with
  | nil => rfl
  | cons x xs ih =>
    rw [List.forIn_cons, List.forIn_cons, h x (by simp)]
    congr 1; funext r
    cases r with
    | done _ => rfl
    | yield c => exact ih (fun y hy c => h y (by simp [hy]) c)

/-- Congruence of a `forM` under list membership. -/
theorem forM_congr_mem {m : Type → Type} [Monad m] {α : Type} {l l' : List α}
    {f g : α → m PUnit} (hl : l = l') (h : ∀ x, x ∈ l' → f x = g x) :
    l.forM f = l'.forM g := by
  subst hl
  induction l with
  | nil => rfl
  | cons x xs ih =>
    show (f x >>= fun _ => xs.forM f) = (g x >>= fun _ => xs.forM g)
    rw [h x (by simp), ih (fun y hy => h y (by simp [hy]))]

attribute [local congr] forIn_congr_mem forM_congr_mem

/-! ## 3. The equivalence, for every input -/

theorem legacyBranchArities_eq (name : Ident) (a : Algorithm) :
    legacyValidateConditionalBranchArities name a = monadLift (untypedValidateConditionalBranchArities name a) := by
  unfold legacyValidateConditionalBranchArities untypedValidateConditionalBranchArities
  cases h1 : a.validateBranchArities with
  | some p => obtain ⟨e, c⟩ := p; rfl
  | none =>
    cases h2 : a.validateBranchOutputArities with
    | some p => obtain ⟨e, c⟩ := p; rfl
    | none => rfl

/-- Discharge a recursive call's size side condition: a list member, a constructor child. -/
macro "lift_disch" : tactic => `(tactic| first
  | assumption
  | (validation_decreasing; done)
  | (have := Subtype.property ‹{x // x ∈ _}›; validation_decreasing; done)
  | (have h1 := List.sizeOf_lt_of_mem (Subtype.property ‹{x : ComparisonLink // x ∈ _}›);
     have h2 := ComparisonLink.sizeOf_operand_lt (Subtype.val ‹{x : ComparisonLink // x ∈ _}›);
     simp; omega))

/- Each proof unfolds both walks one level and pushes the lift inward, top-down (`↓`): a failed
   check ends both sides at once (`error_bind`, `lift_error_bind'`; the `do` elaboration duplicates
   each continuation per `if`), and a recursive call on a proper subterm is the induction
   hypothesis, guarded by its size (`ihE`/`ihA`/`ihS`). -/
mutual
/-- **THE FORMER WALK IS THE LIFTED WALK** over an algorithm tree, for every tree, label, chain and
    alias count. -/
theorem legacyAlgorithmTree_eq (a : Algorithm) (name : Ident) (chain : List Algorithm) (aliases : Nat) :
    legacyValidateAlgorithmTree a name chain aliases = monadLift (untypedValidateAlgorithmTree a name chain aliases) := by
  have ihE := fun (x : Expr) (_ : sizeOf x < sizeOf a) c k => legacyExprTree_eq x c k
  have ihA := fun (x : Algorithm) (_ : sizeOf x < sizeOf a) n c k => legacyAlgorithmTree_eq x n c k
  have ihS := fun (x : ScopeCtx) (_ : sizeOf x < sizeOf a) k => legacyScopeTree_eq x k
  rw [legacyValidateAlgorithmTree.eq_def, untypedValidateAlgorithmTree.eq_def]
  dsimp only
  generalize (if a.isModuleRoot = true then ([] : List Algorithm) else chain) = ch
  cases a with
  | builtin b =>
    simp only [↓error_bind, ↓lift_error_bind', ↓lift_bind, ↓lift_ite, ↓lift_pure]
  | mk p ps op pr out id =>
    cases p <;> dsimp only <;>
    rcases hsv : ParameterPattern.signatureViolation? ps with _ | ⟨_ | _ | _⟩ <;> dsimp only <;>
    simp (config := { contextual := true }) (disch := lift_disch) only [↓error_bind,
      ↓lift_error_bind', ↓lift_bind, ↓lift_ite, ↓lift_pure, ↓lift_forIn, ihE, ihA, ihS]
  | conditional p op bs id =>
    cases p <;> dsimp only <;>
    simp (config := { contextual := true }) (disch := lift_disch) only [↓error_bind,
      ↓lift_error_bind', ↓lift_bind, ↓lift_ite, ↓lift_pure, ↓lift_forIn, legacyBranchArities_eq,
      ihE, ihA, ihS]
  | alias p op pr t id r =>
    cases p <;> dsimp only <;>
    simp (config := { contextual := true }) (disch := lift_disch) only [↓error_bind,
      ↓lift_error_bind', ↓lift_bind, ↓lift_ite, ↓lift_pure, ↓lift_forIn, ihE, ihA, ihS]
termination_by sizeOf a
decreasing_by all_goals (simp_wf; assumption)

/-- The former walk is the lifted walk over a host-built parent scope. -/
theorem legacyScopeTree_eq (s : ScopeCtx) (aliases : Nat) :
    legacyValidateScopeTree s aliases = monadLift (untypedValidateScopeTree s aliases) := by
  have ihE := fun (x : Expr) (_ : sizeOf x < sizeOf s) c k => legacyExprTree_eq x c k
  have ihA := fun (x : Algorithm) (_ : sizeOf x < sizeOf s) n c k => legacyAlgorithmTree_eq x n c k
  have ihS := fun (x : ScopeCtx) (_ : sizeOf x < sizeOf s) k => legacyScopeTree_eq x k
  rw [legacyValidateScopeTree.eq_def, untypedValidateScopeTree.eq_def]
  cases s with
  | mk parent? ps op pr out bs act id =>
  cases parent? <;> dsimp only <;>
  simp (config := { contextual := true }) (disch := lift_disch) only [↓lift_bind, ↓lift_forIn,
    ↓lift_pure, ihE, ihA, ihS]
termination_by sizeOf s
decreasing_by all_goals (simp_wf; assumption)

/-- The former walk is the lifted walk over an expression. -/
theorem legacyExprTree_eq (e : Expr) (chain : List Algorithm) (aliases : Nat) :
    legacyValidateExprTree e chain aliases = monadLift (untypedValidateExprTree e chain aliases) := by
  have ihE := fun (x : Expr) (_ : sizeOf x < sizeOf e) c k => legacyExprTree_eq x c k
  have ihA := fun (x : Algorithm) (_ : sizeOf x < sizeOf e) n c k => legacyAlgorithmTree_eq x n c k
  rw [legacyValidateExprTree.eq_def, untypedValidateExprTree.eq_def]
  cases e
  all_goals (try cases ‹Option (List Expr)›)
  all_goals dsimp only
  all_goals simp (config := { contextual := true }) (disch := lift_disch) only [↓lift_bind,
    ↓lift_forM, ↓lift_pure, ihE, ihA]
termination_by sizeOf e
decreasing_by all_goals (simp_wf; assumption)
end

/-- **THE FORMER PUBLIC VALIDATION IS ITS SUCCESSOR**, for every program: equal `EvalM`
    computations. The successor is the public entry before the refusal of the internal materializer
    (`MaterializerAdmission.historicalValidateExplicitParamOutputInvariantExpr`). -/
theorem legacyValidate_eq (e : Expr) :
    legacyValidateExplicitParamOutputInvariantExpr e = historicalValidateExplicitParamOutputInvariantExpr e := by
  rw [← untypedValidate_eq]
  unfold legacyValidateExplicitParamOutputInvariantExpr untypedValidateExplicitParamOutputInvariantExpr
    untypedCheckProgramAdmission
  cases untypedHostProvenanceViolation? e with
  | none => simp only [legacyExprTree_eq]
  | some m => simp only [↓error_bind, ↓lift_error_bind]

/-- The former validation of one algorithm tree is the typed entry before the field rule, for every tree and label. -/
theorem legacyValidateAlgorithm_eq (a : Algorithm) (name : Ident) :
    legacyValidateExplicitParamOutputInvariant a name = targetOnlyValidateAlgorithm a name := by
  rw [← untypedValidateAlgorithm_eq]
  unfold legacyValidateExplicitParamOutputInvariant untypedValidateExplicitParamOutputInvariant
    untypedCheckAlgorithmAdmission
  cases untypedHostProvenanceViolation? (.algorithmExpr a) with
  | none => simp only [legacyAlgorithmTree_eq]
  | some m => simp only [↓error_bind, ↓lift_error_bind]

/-- From every entry state the former validation of a program returned the outcome of the pure
    public admission check — success, or its first error with that error's payload — and the entry
    state itself. -/
theorem legacyValidate_runState (e : Expr) (s : EvalState) :
    (legacyValidateExplicitParamOutputInvariantExpr e).runState s = (untypedCheckProgramAdmission e, s) := by
  rw [legacyValidate_eq, ← untypedValidate_eq]
  exact lift_runState _ _

/-- The same for the former validation of one algorithm tree. -/
theorem legacyValidateAlgorithm_runState (a : Algorithm) (name : Ident) (s : EvalState) :
    (legacyValidateExplicitParamOutputInvariant a name).runState s = (untypedCheckAlgorithmAdmission a name, s) := by
  rw [legacyValidateAlgorithm_eq, ← untypedValidateAlgorithm_eq]
  exact lift_runState _ _

/-- **THE FORMER PUBLIC RUN IS ITS SUCCESSOR**, for every program and every root-row input:
    equal `EvalM` computations, so from every entry state the same outcome and the same final state.
    The successor is the public run before the refusal of the internal materializer
    (`MaterializerAdmission.historicalRunResultM`). -/
theorem legacyRunResultM_eq (e : Expr) (rootRows : RootRowInputs) :
    legacyRunResultM e rootRows = historicalRunResultM e rootRows := by
  unfold legacyRunResultM historicalRunResultM
  simp only [legacyValidate_eq]
  -- The two bodies now differ only in their `match` auxiliaries, one per definition.
  rfl

/-! ## 4. Axioms -/

/-- info: 'KatLang.PureAdmission.legacyAlgorithmTree_eq' depends on axioms: [propext, Quot.sound] -/
#guard_msgs (whitespace := lax) in
#print axioms legacyAlgorithmTree_eq

/-- info: 'KatLang.PureAdmission.legacyValidate_eq' depends on axioms: [propext, Quot.sound] -/
#guard_msgs (whitespace := lax) in
#print axioms legacyValidate_eq

/-- info: 'KatLang.PureAdmission.legacyValidateAlgorithm_eq' depends on axioms: [propext, Quot.sound] -/
#guard_msgs (whitespace := lax) in
#print axioms legacyValidateAlgorithm_eq

/-- info: 'KatLang.PureAdmission.legacyValidate_runState' depends on axioms: [propext, Quot.sound] -/
#guard_msgs (whitespace := lax) in
#print axioms legacyValidate_runState

/-- info: 'KatLang.PureAdmission.legacyRunResultM_eq' depends on axioms: [propext, Classical.choice, Quot.sound] -/
#guard_msgs (whitespace := lax) in
#print axioms legacyRunResultM_eq

end KatLang.PureAdmission
