import KatLangArityLaws.MaterializerAdmission

open KatLang KatLang.ValidationFrame KatLang.MaterializerAdmission KatLang.AliasFieldAdmission KatLang.FormerDeclarationRules

/-!
# E-6: the typed public admission check is the former pure check

The public admission check of `lean/KatLang.lean` returns a closed violation type: the walk —
`validateConditionalBranchArities` and the mutual `validateAlgorithmTree` / `validateScopeTree` /
`validateExprTree` — the host provenance check `hostProvenanceViolation?` with its alias declaration
rule `aliasDeclarationViolation?`, and the two checks `viewAdmittingCheckProgramAdmission` and
`viewAdmittingCheckAlgorithmAdmission` all refuse with an `AdmissionViolation`. The admission boundary, the two
`EvalM` entries `viewAdmittingValidateExplicitParamOutputInvariantExpr` and `viewAdmittingValidateExplicitParamOutputInvariant`,
translates the first violation through the ONE function `AdmissionViolation.toError`; their names and
signatures are unchanged. Through commit `06bc4999` the same definitions returned `Except Error Unit`
(the host check `Option String`), each refusal its `Error` directly.

This module is the FROZEN LAYER of that change:

* **The former definitions** (§ 1): the walk, the host provenance check, the alias declaration rule,
  the two checks, the two `EvalM` entries and `viewAdmittingRunResultM` as they stood at `06bc4999`, verbatim
  except for the `untyped` names of the definitions and of the calls between them.
* **The translation** (§ 2): `Except.mapError` commutes with everything the walk is written with —
  `pure`, binds, an early error, `if`, `for` loops and `attach`ed `forM`s.
* **The equivalence** (§ 3), for EVERY input, including any host-built tree, malformed or not: the
  former walk is the translated current walk (`untypedBranchArities_eq`, `untypedAlgorithmTree_eq`,
  `untypedScopeTree_eq`, `untypedExprTree_eq`), the former host check reports the translated
  violation's message (`untypedAliasDeclarationViolation_eq`, `untypedHostProvenanceViolation_eq`),
  and the former checks are the translated typed ones (`untypedCheckProgramAdmission_eq`,
  `untypedCheckAlgorithmAdmission_eq`): the same success, and the same first error with the same
  payload. The former `EvalM` entries ARE the typed ones (`untypedValidate_eq`,
  `untypedValidateAlgorithm_eq`), so from every entry state they return the same outcome and the
  entry state (`untypedValidate_runState`, `untypedValidateAlgorithm_runState`), and the former
  public run IS the typed public run for every program, root-row input and entry state
  (`untypedRunResultM_eq`).

The typed program check, entry and public run these statements name are the definitions as they
stood before option 2, which made the public admission check
refuse a program that holds the internal materializer: `MaterializerAdmission`'s frozen copies
`historicalCheckProgramAdmission`, `historicalValidateExplicitParamOutputInvariantExpr` and
`historicalRunResultM`. That module proves them equal to the current definitions where the materializer
diagnostic does not apply (`historicalCheckProgramAdmission_eq`,
`historicalValidate_eq`, `historicalRunResultM_eq`). The algorithm-level statements name the check and
entry before the alias declaration field rule (`AliasFieldAdmission`).

The kernel checks the equalities; that the frozen copies are the former source text is a source
comparison. `PureAdmission`, the frozen layer of the change before this one, states its theorems
over these copies.
-/

/-! Since the owner decision of 2026-12-10, option B-2, the check this module calls current is the
check of `70429f81`, kept as `viewAdmittingCheckProgramAdmission` with its entries, prefix and run
(`FormerDeclarationRules` § 3): the one declaration rule replaced six of its rules, and no statement
here relates the two. -/

namespace KatLang.TypedAdmission

/-! ## 1. The former definitions (`lean/KatLang.lean` at `06bc4999`) -/

/-- The former `validateConditionalBranchArities`. -/
def untypedValidateConditionalBranchArities (name : Ident) (a : Algorithm) : Except Error Unit :=
  match Algorithm.validateBranchArities a with
  | some (expected, actual) => .error (Error.branchArityMismatch name expected actual)
  | none =>
      match Algorithm.validateBranchOutputArities a with
      | some (expected, actual) => .error (Error.branchOutputArityMismatch name expected actual)
      | none => pure ()

mutual
  /-- The former `validateAlgorithmTree`. -/
  def untypedValidateAlgorithmTree (a : Algorithm) (name : Ident)
      (chain : List Algorithm) (aliases : Nat) : Except Error Unit := do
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
          untypedValidateExprTree openExpr inner aliases
        for prop in pr do
          untypedValidateAlgorithmTree prop.alg prop.name inner aliases
        for expr in out do
          untypedValidateExprTree expr inner aliases
        if let some scope := parent? then
          untypedValidateScopeTree scope aliases
    | .builtin _ => pure ()
    | .conditional parent? op branches _ =>
        if a.hasFamilyDirectCollector then
          .error (Error.illegalInEval familyDirectCollectorMessage)
        if a.hasFamilyRepeatedNameIncludingCollecting then
          .error (Error.illegalInEval repeatedNameIncludesCollectingMessage)
        untypedValidateConditionalBranchArities name a
        for openExpr in op do
          untypedValidateExprTree openExpr inner aliases
        for branch in branches do
          untypedValidateAlgorithmTree branch.body name inner aliases
        if let some scope := parent? then
          untypedValidateScopeTree scope aliases
    | .alias parent? op pr target _ _ =>
        if !(target.isStaticAliasPath || target.isRuntimeAliasRow) then
          .error (Error.illegalInEval (aliasTargetNotStaticPathMessage (openExprName target)))
        if staticAliasCycle aliases chain a then
          .error (Error.illegalInEval aliasCycleMessage)
        for openExpr in op do
          untypedValidateExprTree openExpr inner aliases
        for prop in pr do
          untypedValidateAlgorithmTree prop.alg prop.name inner aliases
        untypedValidateExprTree target inner aliases
        if let some scope := parent? then
          untypedValidateScopeTree scope aliases
  termination_by sizeOf a
  decreasing_by validation_decreasing

  /-- The former `validateScopeTree`. -/
  def untypedValidateScopeTree (s : ScopeCtx) (aliases : Nat) : Except Error Unit := do
    let chain := s.staticChain
    match s with
    | .mk parent? _ op pr _ _ _ _ =>
        for openExpr in op do
          untypedValidateExprTree openExpr chain aliases
        for prop in pr do
          untypedValidateAlgorithmTree prop.alg prop.name chain aliases
        if let some outer := parent? then
          untypedValidateScopeTree outer aliases
  termination_by sizeOf s
  decreasing_by validation_decreasing

  /-- The former `validateExprTree`. -/
  def untypedValidateExprTree (e : Expr) (chain : List Algorithm) (aliases : Nat) : Except Error Unit :=
    match e with
    | .param _ => pure ()
    | .num _ => pure ()
    | .stringLiteral _ => pure ()
    | .boolLiteral _ => pure ()
    | .resolve _ => pure ()
    | .unary _ operand =>
        untypedValidateExprTree operand chain aliases
    | .binary _ left right => do
        untypedValidateExprTree left chain aliases
        untypedValidateExprTree right chain aliases
    | .comparison first links => do
        untypedValidateExprTree first chain aliases
        links.attach.forM (fun ⟨link, _⟩ => untypedValidateExprTree link.operand chain aliases)
    | .index target selectors => do
        untypedValidateExprTree target chain aliases
        selectors.attach.forM (fun ⟨selector, _⟩ => untypedValidateExprTree selector chain aliases)
    | .sequenceConstruct left right => do
      untypedValidateExprTree left chain aliases
      untypedValidateExprTree right chain aliases
    | .emptySequence _ => pure ()
    | .sequenceSpread operand => do
        untypedValidateExprTree operand chain aliases
    | .listLiteral items =>
        items.attach.forM (fun ⟨item, _⟩ => untypedValidateExprTree item chain aliases)
    | .algorithmExpr alg =>
        untypedValidateAlgorithmTree alg "conditional" chain aliases
    | .capture rows =>
        rows.attach.forM (fun ⟨row, _⟩ => untypedValidateExprTree row chain aliases)
    | .call fn args => do
        untypedValidateExprTree fn chain aliases
        args.attach.forM (fun ⟨arg, _⟩ => untypedValidateExprTree arg chain aliases)
    | .dotMember target _ fallback args? => do
        untypedValidateExprTree target chain aliases
        -- The stored lexical fallback is a real child (Resolve/Param for
        -- front-end trees, but hand-built trees could hide algorithms in it),
        -- so the validation walk covers it like every other reference.
        untypedValidateExprTree fallback chain aliases
        match args? with
        | some args => args.attach.forM (fun ⟨arg, _⟩ => untypedValidateExprTree arg chain aliases)
        | none => pure ()
  termination_by sizeOf e
  decreasing_by validation_decreasing
end

/-- The former `aliasDeclarationViolation?`. -/
def untypedAliasDeclarationViolation? (e : Expr) : Option String :=
  (aliasDeclarationConflictExpr? e).map fun (first, second) =>
    aliasDeclarationConflictMessage (aliasDeclarationTargetName first) (aliasDeclarationTargetName second)

/-- The former `hostProvenanceViolation?`. -/
def untypedHostProvenanceViolation? (e : Expr) : Option String :=
  let scan := ((scanHostProvenanceExpr e).run {}).2
  if scan.misplaced then some hostIdentityMisplacedMessage
  else match scan.conflict with
    | some token => some (hostProvenanceIncoherentMessage token)
    | none => untypedAliasDeclarationViolation? e

/-- The former `viewAdmittingCheckAlgorithmAdmission`. -/
def untypedCheckAlgorithmAdmission (a : Algorithm) (name : Ident := "conditional") : Except Error Unit := do
  if let some message := untypedHostProvenanceViolation? (.algorithmExpr a) then
    .error (Error.illegalInEval message)
  untypedValidateAlgorithmTree a name [] a.aliasCount

/-- The former `viewAdmittingValidateExplicitParamOutputInvariant`. -/
def untypedValidateExplicitParamOutputInvariant (a : Algorithm) (name : Ident := "conditional") : EvalM Unit :=
  monadLift (untypedCheckAlgorithmAdmission a name)

/-- The former `viewAdmittingCheckProgramAdmission`. -/
def untypedCheckProgramAdmission (e : Expr) : Except Error Unit := do
  if let some message := untypedHostProvenanceViolation? e then
    .error (Error.illegalInEval message)
  untypedValidateExprTree e [] e.aliasCount

/-- The former `viewAdmittingValidateExplicitParamOutputInvariantExpr`. -/
def untypedValidateExplicitParamOutputInvariantExpr (e : Expr) : EvalM Unit :=
  monadLift (untypedCheckProgramAdmission e)

/-- `viewAdmittingRunResultM` with the former validation; the rest of its text is unchanged. -/
def untypedRunResultM (e : Expr) (rootRows : RootRowInputs := []) : EvalM Result := do
  let e := (identifyPropertyExpr e).run' 0
  untypedValidateExplicitParamOutputInvariantExpr e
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

/-! ## 2. The translation is a monad morphism -/

/-- A pure early error ends an `Except` computation, whatever follows it. -/
theorem except_error_bind {ε α β : Type} (e : ε) (k : α → Except ε β) :
    (Except.error e >>= k) = Except.error e := rfl

theorem mapError_pure {ε ε' α : Type} (f : ε → ε') (a : α) :
    (pure a : Except ε α).mapError f = pure a := rfl

theorem mapError_error {ε ε' α : Type} (f : ε → ε') (e : ε) :
    (Except.error e : Except ε α).mapError f = Except.error (f e) := rfl

/-- A translated early error is the translated error, whatever follows it. -/
theorem mapError_error_bind {ε ε' α β : Type} (f : ε → ε') (e : ε) (k : α → Except ε β) :
    (Except.error e >>= k).mapError f = Except.error (f e) := rfl

/-- The translation of an early error ends the translated computation, whatever follows it. -/
theorem mapError_error_bind' {ε ε' α β : Type} (f : ε → ε') (e : ε) (k : α → Except ε' β) :
    ((Except.error e : Except ε α).mapError f >>= k) = Except.error (f e) := rfl

theorem mapError_bind {ε ε' α β : Type} (f : ε → ε') (x : Except ε α) (g : α → Except ε β) :
    (x >>= g).mapError f = x.mapError f >>= fun a => (g a).mapError f := by
  cases x <;> rfl

theorem mapError_ite {ε ε' α : Type} (f : ε → ε') (c : Prop) [Decidable c] (x y : Except ε α) :
    (if c then x else y).mapError f = if c then x.mapError f else y.mapError f := by
  split <;> rfl

theorem mapError_forIn {ε ε' α β : Type} (f : ε → ε') (l : List α) (b : β)
    (g : α → β → Except ε (ForInStep β)) :
    (forIn l b g).mapError f = forIn l b (fun x b => (g x b).mapError f) := by
  induction l generalizing b with
  | nil => rfl
  | cons x xs ih =>
    rw [List.forIn_cons, List.forIn_cons, mapError_bind]
    congr 1; funext r
    cases r with
    | done b' => rfl
    | yield b' => exact ih b'

theorem mapError_forM {ε ε' α : Type} (f : ε → ε') (l : List α) (g : α → Except ε PUnit) :
    (l.forM g).mapError f = l.forM (fun x => (g x).mapError f) := by
  induction l with
  | nil => rfl
  | cons x xs ih =>
    show (g x >>= fun _ => xs.forM g).mapError f =
      ((g x).mapError f >>= fun _ => xs.forM fun x => (g x).mapError f)
    cases g x with
    | ok _ => exact ih
    | error _ => rfl

/-- Congruence of a `for` loop under list membership: the recursive calls sit under loop binders,
    and their size side conditions need the member. -/
theorem forIn_congr_member {m : Type → Type} [Monad m] {α β : Type} {l l' : List α} {b b' : β}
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
theorem forM_congr_member {m : Type → Type} [Monad m] {α : Type} {l l' : List α}
    {f g : α → m PUnit} (hl : l = l') (h : ∀ x, x ∈ l' → f x = g x) :
    l.forM f = l'.forM g := by
  subst hl
  induction l with
  | nil => rfl
  | cons x xs ih =>
    show (f x >>= fun _ => xs.forM f) = (g x >>= fun _ => xs.forM g)
    rw [h x (by simp), ih (fun y hy => h y (by simp [hy]))]

attribute [local congr] forIn_congr_member forM_congr_member

/-! ## 3. The equivalence, for every input -/

theorem untypedBranchArities_eq (name : Ident) (a : Algorithm) :
    untypedValidateConditionalBranchArities name a =
      (validateConditionalBranchArities name a).mapError AdmissionViolation.toError := by
  unfold untypedValidateConditionalBranchArities validateConditionalBranchArities
  cases h1 : a.validateBranchArities with
  | some p => obtain ⟨e, c⟩ := p; rfl
  | none =>
    cases h2 : a.validateBranchOutputArities with
    | some p => obtain ⟨e, c⟩ := p; rfl
    | none => rfl

/-- Discharge a recursive call's size side condition: a list member, a constructor child. -/
macro "translate_disch" : tactic => `(tactic| first
  | assumption
  | (validation_decreasing; done)
  | (have := Subtype.property ‹{x // x ∈ _}›; validation_decreasing; done)
  | (have h1 := List.sizeOf_lt_of_mem (Subtype.property ‹{x : ComparisonLink // x ∈ _}›);
     have h2 := ComparisonLink.sizeOf_operand_lt (Subtype.val ‹{x : ComparisonLink // x ∈ _}›);
     simp; omega))

/- Each proof unfolds both walks one level and pushes the translation inward, top-down (`↓`): a
   failed check ends both sides at once (`except_error_bind`, `mapError_error_bind`; the `do`
   elaboration duplicates each continuation per `if`), a violation becomes its error
   (`AdmissionViolation.toError`), and a recursive call on a proper subterm is the induction
   hypothesis, guarded by its size (`ihE`/`ihA`/`ihS`). -/
mutual
/-- **THE FORMER WALK IS THE TRANSLATED WALK** over an algorithm tree, for every tree, label, chain
    and alias count. -/
theorem untypedAlgorithmTree_eq (a : Algorithm) (name : Ident) (chain : List Algorithm) (aliases : Nat) :
    untypedValidateAlgorithmTree a name chain aliases =
      (validateAlgorithmTree a name chain aliases).mapError AdmissionViolation.toError := by
  have ihE := fun (x : Expr) (_ : sizeOf x < sizeOf a) c k => untypedExprTree_eq x c k
  have ihA := fun (x : Algorithm) (_ : sizeOf x < sizeOf a) n c k => untypedAlgorithmTree_eq x n c k
  have ihS := fun (x : ScopeCtx) (_ : sizeOf x < sizeOf a) k => untypedScopeTree_eq x k
  rw [untypedValidateAlgorithmTree.eq_def, validateAlgorithmTree.eq_def]
  dsimp only
  generalize (if a.isModuleRoot = true then ([] : List Algorithm) else chain) = ch
  cases a with
  | builtin b =>
    simp only [↓except_error_bind, ↓mapError_error_bind', ↓mapError_bind, ↓mapError_ite, ↓mapError_pure,
      AdmissionViolation.toError]
  | mk p ps op pr out id =>
    cases p <;> dsimp only <;>
    rcases hsv : ParameterPattern.signatureViolation? ps with _ | ⟨_ | _ | _⟩ <;> dsimp only <;>
    simp (config := { contextual := true }) (disch := translate_disch) only [↓except_error_bind,
      ↓mapError_error_bind', ↓mapError_bind, ↓mapError_ite, ↓mapError_pure, ↓mapError_forIn,
      AdmissionViolation.toError, ihE, ihA, ihS]
  | conditional p op bs id =>
    cases p <;> dsimp only <;>
    simp (config := { contextual := true }) (disch := translate_disch) only [↓except_error_bind,
      ↓mapError_error_bind', ↓mapError_bind, ↓mapError_ite, ↓mapError_pure, ↓mapError_forIn,
      AdmissionViolation.toError, untypedBranchArities_eq, ihE, ihA, ihS]
  | alias p op pr t id r =>
    cases p <;> dsimp only <;>
    simp (config := { contextual := true }) (disch := translate_disch) only [↓except_error_bind,
      ↓mapError_error_bind', ↓mapError_bind, ↓mapError_ite, ↓mapError_pure, ↓mapError_forIn,
      AdmissionViolation.toError, ihE, ihA, ihS]
termination_by sizeOf a
decreasing_by all_goals (simp_wf; assumption)

/-- The former walk is the translated walk over a host-built parent scope. -/
theorem untypedScopeTree_eq (s : ScopeCtx) (aliases : Nat) :
    untypedValidateScopeTree s aliases = (validateScopeTree s aliases).mapError AdmissionViolation.toError := by
  have ihE := fun (x : Expr) (_ : sizeOf x < sizeOf s) c k => untypedExprTree_eq x c k
  have ihA := fun (x : Algorithm) (_ : sizeOf x < sizeOf s) n c k => untypedAlgorithmTree_eq x n c k
  have ihS := fun (x : ScopeCtx) (_ : sizeOf x < sizeOf s) k => untypedScopeTree_eq x k
  rw [untypedValidateScopeTree.eq_def, validateScopeTree.eq_def]
  cases s with
  | mk parent? ps op pr out bs act id =>
  cases parent? <;> dsimp only <;>
  simp (config := { contextual := true }) (disch := translate_disch) only [↓mapError_bind,
    ↓mapError_forIn, ↓mapError_pure, ihE, ihA, ihS]
termination_by sizeOf s
decreasing_by all_goals (simp_wf; assumption)

/-- The former walk is the translated walk over an expression. -/
theorem untypedExprTree_eq (e : Expr) (chain : List Algorithm) (aliases : Nat) :
    untypedValidateExprTree e chain aliases = (validateExprTree e chain aliases).mapError AdmissionViolation.toError := by
  have ihE := fun (x : Expr) (_ : sizeOf x < sizeOf e) c k => untypedExprTree_eq x c k
  have ihA := fun (x : Algorithm) (_ : sizeOf x < sizeOf e) n c k => untypedAlgorithmTree_eq x n c k
  rw [untypedValidateExprTree.eq_def, validateExprTree.eq_def]
  cases e
  all_goals (try cases ‹Option (List Expr)›)
  all_goals dsimp only
  all_goals simp (config := { contextual := true }) (disch := translate_disch) only [↓mapError_bind,
    ↓mapError_forM, ↓mapError_pure, ihE, ihA]
termination_by sizeOf e
decreasing_by all_goals (simp_wf; assumption)
end

/-- The former alias declaration rule reported the message of the current rule's violation. -/
theorem untypedAliasDeclarationViolation_eq (e : Expr) :
    (untypedAliasDeclarationViolation? e).map Error.illegalInEval =
      (aliasDeclarationViolation? e).map AdmissionViolation.toError := by
  unfold untypedAliasDeclarationViolation? aliasDeclarationViolation?
  cases aliasDeclarationConflictExpr? e with
  | none => rfl
  | some p => obtain ⟨first, second⟩ := p; rfl

/-- The former host provenance check reported the message of the current check's violation, for
    every program: the same refusal, in the same order (a misplaced token, an incoherent one with
    its token, then the alias declaration rule), or none. -/
theorem untypedHostProvenanceViolation_eq (e : Expr) :
    (untypedHostProvenanceViolation? e).map Error.illegalInEval =
      (hostProvenanceViolation? e).map AdmissionViolation.toError := by
  unfold untypedHostProvenanceViolation? hostProvenanceViolation?
  generalize ((scanHostProvenanceExpr e).run {}).2 = scan
  dsimp only
  split
  · rfl
  · cases scan.conflict with
    | some token => rfl
    | none => exact untypedAliasDeclarationViolation_eq e

/-- **THE FORMER PUBLIC ADMISSION CHECK IS THE TRANSLATED TYPED ONE**, for every program: the same
    success, and the same first error with the same payload. The typed check is the one before the
    refusal of the internal materializer (`MaterializerAdmission.historicalCheckProgramAdmission`). -/
theorem untypedCheckProgramAdmission_eq (e : Expr) :
    untypedCheckProgramAdmission e = (historicalCheckProgramAdmission e).mapError AdmissionViolation.toError := by
  unfold untypedCheckProgramAdmission historicalCheckProgramAdmission
  have h := untypedHostProvenanceViolation_eq e
  cases hv : hostProvenanceViolation? e with
  | none =>
    rw [hv] at h
    cases hp : untypedHostProvenanceViolation? e with
    | none => simp only [untypedExprTree_eq]
    | some m => rw [hp] at h; cases h
  | some v =>
    rw [hv] at h
    cases hp : untypedHostProvenanceViolation? e with
    | none => rw [hp] at h; cases h
    | some m =>
      rw [hp] at h
      simp only [Option.map_some, Option.some.injEq] at h
      simp only [↓except_error_bind, ↓mapError_error_bind, h]

/-- The former admission check of one algorithm tree is the translated typed one, for every tree
    and label. -/
theorem untypedCheckAlgorithmAdmission_eq (a : Algorithm) (name : Ident) :
    untypedCheckAlgorithmAdmission a name =
      (targetOnlyCheckAlgorithmAdmission a name).mapError AdmissionViolation.toError := by
  unfold untypedCheckAlgorithmAdmission targetOnlyCheckAlgorithmAdmission
  have h := untypedHostProvenanceViolation_eq (.algorithmExpr a)
  cases hv : hostProvenanceViolation? (.algorithmExpr a) with
  | none =>
    rw [hv] at h
    cases hp : untypedHostProvenanceViolation? (.algorithmExpr a) with
    | none => simp only [untypedAlgorithmTree_eq]
    | some m => rw [hp] at h; cases h
  | some v =>
    rw [hv] at h
    cases hp : untypedHostProvenanceViolation? (.algorithmExpr a) with
    | none => rw [hp] at h; cases h
    | some m =>
      rw [hp] at h
      simp only [Option.map_some, Option.some.injEq] at h
      simp only [↓except_error_bind, ↓mapError_error_bind, h]

/-- **THE FORMER PUBLIC VALIDATION IS THE TYPED ONE**, for every program: equal `EvalM`
    computations. The typed entry is the one before the refusal of the internal materializer
    (`MaterializerAdmission.historicalValidateExplicitParamOutputInvariantExpr`). -/
theorem untypedValidate_eq (e : Expr) :
    untypedValidateExplicitParamOutputInvariantExpr e = historicalValidateExplicitParamOutputInvariantExpr e := by
  unfold untypedValidateExplicitParamOutputInvariantExpr historicalValidateExplicitParamOutputInvariantExpr
  rw [untypedCheckProgramAdmission_eq]

/-- The former validation of one algorithm tree is the typed entry before the field rule, for every tree and label. -/
theorem untypedValidateAlgorithm_eq (a : Algorithm) (name : Ident) :
    untypedValidateExplicitParamOutputInvariant a name = targetOnlyValidateAlgorithm a name := by
  unfold untypedValidateExplicitParamOutputInvariant targetOnlyValidateAlgorithm
  rw [untypedCheckAlgorithmAdmission_eq]

/-- From every entry state the former validation of a program returned the translated outcome of
    the typed public admission check — success, or its first violation's error with that error's
    payload — and the entry state itself. The typed check is the one before the refusal of the
    internal materializer (`MaterializerAdmission.historicalCheckProgramAdmission`). -/
theorem untypedValidate_runState (e : Expr) (s : EvalState) :
    (untypedValidateExplicitParamOutputInvariantExpr e).runState s =
      ((historicalCheckProgramAdmission e).mapError AdmissionViolation.toError, s) := by
  rw [untypedValidate_eq, historicalValidate_runState]

/-- The same for the former validation of one algorithm tree. -/
theorem untypedValidateAlgorithm_runState (a : Algorithm) (name : Ident) (s : EvalState) :
    (untypedValidateExplicitParamOutputInvariant a name).runState s =
      ((targetOnlyCheckAlgorithmAdmission a name).mapError AdmissionViolation.toError, s) := by
  rw [untypedValidateAlgorithm_eq]
  exact lift_runState _ _

/-- **THE FORMER PUBLIC RUN IS THE TYPED ONE**, for every program and every root-row input:
    equal `EvalM` computations, so from every entry state the same outcome and the same final state.
    The typed run is the one before the refusal of the internal materializer
    (`MaterializerAdmission.historicalRunResultM`). -/
theorem untypedRunResultM_eq (e : Expr) (rootRows : RootRowInputs) :
    untypedRunResultM e rootRows = historicalRunResultM e rootRows := by
  unfold untypedRunResultM historicalRunResultM
  simp only [untypedValidate_eq]
  -- The two bodies now differ only in their `match` auxiliaries, one per definition.
  rfl

/-! ## 4. Axioms -/

/-- info: 'KatLang.TypedAdmission.untypedAlgorithmTree_eq' depends on axioms: [propext, Quot.sound] -/
#guard_msgs (whitespace := lax) in
#print axioms untypedAlgorithmTree_eq

/-- info: 'KatLang.TypedAdmission.untypedCheckProgramAdmission_eq' depends on axioms: [propext, Quot.sound] -/
#guard_msgs (whitespace := lax) in
#print axioms untypedCheckProgramAdmission_eq

/-- info: 'KatLang.TypedAdmission.untypedValidate_eq' depends on axioms: [propext, Quot.sound] -/
#guard_msgs (whitespace := lax) in
#print axioms untypedValidate_eq

/-- info: 'KatLang.TypedAdmission.untypedValidate_runState' depends on axioms: [propext, Quot.sound] -/
#guard_msgs (whitespace := lax) in
#print axioms untypedValidate_runState

/-- info: 'KatLang.TypedAdmission.untypedRunResultM_eq' depends on axioms: [propext, Classical.choice, Quot.sound] -/
#guard_msgs (whitespace := lax) in
#print axioms untypedRunResultM_eq

end KatLang.TypedAdmission
