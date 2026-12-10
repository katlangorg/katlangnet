import Lean
import KatLangArityLaws.PublicRunBridge
import KatLangArityLaws.AddressInvariantProduction

open KatLang KatLang.EvaluatorCore

/-!
# E-6 Tier 2: the total pre-evaluation validation and the public-run frame

`runResultM` (`lean/KatLang.lean`) checks the program as received (`validateIncomingProgram`: a
host level that carries an activation is refused, owner decision of 2026-12-07, option 2), then
identifies it and validates it with `validateExplicitParamOutputInvariantExpr` through
`withAdmittedProgram`, the prefix it shares with the corpus definitions of `runCountedM`. An admitted program takes the root step from the entry state.
That step makes at most one production call (`PublicRunBridge.rootRun_shape`). Since
FG-I1 identification and wiring are total; since this module's task the validation is total too:
`Algorithm.aliasCount`/`ScopeCtx.parentAliasCount`/`Expr.aliasCount`, `ScopeCtx.staticChain`,
`validateAlgorithmTree`/`validateScopeTree`/`validateExprTree` and the HOST-LEAN-O6 scan
`scanHostProvenance*` are well-founded definitions (formerly `partial`, kernel-opaque).

The validation is PURE and TYPED: the walk and `validateConditionalBranchArities` return
`Except AdmissionViolation Unit`, the public admission checks `checkProgramAdmission` /
`checkAlgorithmAdmission` apply the host provenance check (`hostProvenanceViolation?`, also typed),
the alias declaration field rule (`aliasDeclarationFieldViolation?`), the declaration identity
rules (`declarationIdentityViolation?`: one shared property identity, one definition; one owner view,
one property list), the internal step rule (`internalStepViolation?`, owner decision of
2026-12-08, option 4: a tree that holds the internal materializer, map element, filter verdict or
take verdict step is refused), the declaration structure rules (`declarationStructureViolation?`,
the owner decision of 2026-12-08 on declaration structure, option 4: one owner view, one open list;
one standalone algorithm declaration, one written body) and the duplicate name rule
(`duplicateNameViolation?`, owner decision of 2026-12-10, option A-1: one name, one declaration per
level), and each `EvalM` entry is ONE
explicit lift (`monadLift`) of its check translated by `AdmissionViolation.toError`.
`TypedAdmission` proves the translated check equal to the former `Except Error Unit` check, and
`PureAdmission` the lift of that check equal to the former `EvalM` walk, for every input; both name
the program check as it stood before the materializer refusal (`MaterializerAdmission`), which
equals the check before the field rule (`AliasFieldAdmission.targetOnlyCheckProgramAdmission`) on
every program that does not hold the materializer, which in turn equals the check before the
declaration identity rules (`IdentityCoherenceAdmission.identityTrustingCheckProgramAdmission`) on
every program the field rule does not refuse, which equals the check before the internal step rule
(`InternalStepAdmission.stepAdmittingCheckProgramAdmission`) on every program the declaration
identity rules do not refuse, which equals the check before the declaration structure rules
(`DeclarationStructureAdmission.structureTrustingCheckProgramAdmission`) on every program where the
internal step rule's diagnostic does not take precedence (`InternalStepAdmission.stepRefusal?`), which
equals the check before the duplicate name rule
(`DuplicateNameAdmission.duplicateAdmittingCheckProgramAdmission`) on every program where the declaration
structure rules' diagnostic does not take precedence (`DeclarationStructureAdmission.structureRefusal?`),
which equals the current check on every program where the duplicate name rule's diagnostic does not
take precedence (`DuplicateNameAdmission.duplicateRefusal?`).

* **Former bodies** (§ 1): each former `partial` body, verbatim, is an equation of the total
  definition (`*_equation`); the validation walk's bodies are stated in
  `Except AdmissionViolation Unit`, each former error its violation. Where the total body differs
  in form (an `attach`ed `forM`, an explicit `match` on an optional child), the equation is proved,
  otherwise it is the unfolding.
* **The error set** (§ 2): every violation translates to a `ValidatorError`, by cases on the
  closed violation type (`AdmissionViolation.validatorError`), so no translation is the incomplete
  outcome (`AdmissionViolation.toError_ne_fuelExhausted`), and the validator's error set is exactly
  the translation's range (`validatorError_iff`).
* **The validator frame** (§ 3): the lift returns its entry state and the translated outcome
  (`lift_runState`, hence `validate_runState`), whose errors are validator errors
  (`ValidatorRange.translate`, `checkProgramAdmission_range`). So `validate_frame` — the
  validation leaves the state unchanged and fails only with a `ValidatorError`;
  `validate_never_incomplete` — it never yields the incomplete outcome
  (`PublicRunBridge.Incomplete`); `validate_state_independent` — its outcome does not depend on
  the entry state. The pure admission of a received program, `admitReceived`, is the incoming
  check followed by the public admission check of the identified tree: it is that check on every
  program without an activated host level (`admitReceived_of_clean`) and `hostMisplaced` on every
  other (`admitReceived_of_activated`). For every evaluator answer, the public composition is the
  root step from the ENTRY state when `admitReceived` admits the program, and the error of its
  first violation with that state when it refuses it (`runResultWith_split_pure`); the public address invariant,
  the admitted-set run theorems and the canonical-value run read it. The admission prefix that
  `runResultM` shares with the counted runners of the test corpora splits the same way for EVERY
  run it starts (`withAdmittedProgram_runState`): a refused program never starts its run.
* **Identification keeps the root shape** (§ 4): `identify_root_shape`.
* **The public address invariant** (§ 5, E-5's `runResultM`-level instance): `public_inv` — from
  every `AddressInvariant.Inv` entry state the public run ends in an `Inv` state, and a completed
  value is address-valid there; `public_inv_from_empty`.

What stays parametric: the prefix reaches `reprStr` in `HostProvenanceScan.level` during
validation and in `sameDeclaringScope`'s fallback on the root wiring's scope-comparison path. The
`Repr` printers it calls are total since E-6 Tier 3 (written out, `lean/KatLang.lean` § Total
`Repr` printers); the core layout `Std.Format.pretty` inside `reprStr` stays kernel-opaque. The
error-set proofs never compute it: they read only the violation a refusal carries. Which trees
the validation accepts is `AdmittedSet` (E-6 Tier 3). Nothing here claims the public run
never returns the incomplete outcome (Constitution Q-82, open): incomplete runs are related by
outcome only, through `PublicRunBridge.Incomplete`.
-/

namespace KatLang.ValidationFrame

/-! ## 1. The former bodies -/

/-- An `attach`ed `forM` whose body ignores the membership proof is the plain `forM`. -/
theorem forM_attachWith_eq {m : Type → Type} [Monad m] {α : Type} (l : List α) (P : α → Prop)
    (H : ∀ x ∈ l, P x) (g : {x // P x} → m PUnit) (f : α → m PUnit) (h : ∀ x hx, g ⟨x, hx⟩ = f x) :
    (l.attachWith P H).forM g = l.forM f := by
  induction l with
  | nil => rfl
  | cons a l ih =>
    simp only [List.attachWith_cons, List.forM_eq_forM, List.forM_cons, h]
    rw [← List.forM_eq_forM, ← List.forM_eq_forM, ih]

theorem forM_attach_eq {m : Type → Type} [Monad m] {α : Type} (l : List α)
    (g : {x // x ∈ l} → m PUnit) (f : α → m PUnit) (h : ∀ x hx, g ⟨x, hx⟩ = f x) :
    l.attach.forM g = l.forM f :=
  forM_attachWith_eq l _ _ g f h

/-- `forM_attach_eq` in the shape a simplified `attach`ed body takes (`fun x => f x.val`). -/
theorem forM_attach_val {m : Type → Type} [Monad m] {α : Type} (l : List α) (f : α → m PUnit) :
    (l.attach.forM fun x => f x.val) = l.forM f :=
  forM_attach_eq l _ f (fun _ _ => rfl)

/-- `forM_attach_val` through a field: `fun x => f (g x.val)`. -/
theorem forM_attach_comp {m : Type → Type} [Monad m] {α β : Type} (l : List α) (f : β → m PUnit)
    (g : α → β) : (l.attach.forM fun x => f (g x.val)) = l.forM (fun y => f (g y)) :=
  forM_attach_eq l _ _ (fun _ _ => rfl)

/-- The former body of `Algorithm.aliasCount` (unchanged). -/
theorem Algorithm.aliasCount_equation (a : Algorithm) :
    a.aliasCount = match a with
      | .mk p _ op pr out _ =>
          ScopeCtx.parentAliasCount p + (op.map Expr.aliasCount).sum
            + (pr.map (fun prop => prop.alg.aliasCount)).sum + (out.map Expr.aliasCount).sum
      | .builtin _ => 0
      | .conditional p op branches _ =>
          ScopeCtx.parentAliasCount p + (op.map Expr.aliasCount).sum
            + (branches.map (fun branch => branch.body.aliasCount)).sum
      | .alias p op pr target _ _ =>
          1 + ScopeCtx.parentAliasCount p + (op.map Expr.aliasCount).sum
            + (pr.map (fun prop => prop.alg.aliasCount)).sum + target.aliasCount := by
  cases a <;> rw [Algorithm.aliasCount]

/-- The former body of `ScopeCtx.parentAliasCount` (unchanged). -/
theorem ScopeCtx.parentAliasCount_equation (p : Option ScopeCtx) :
    ScopeCtx.parentAliasCount p = match p with
      | none => 0
      | some (.mk parent? _ op pr _ _ _ _) =>
          ScopeCtx.parentAliasCount parent? + (op.map Expr.aliasCount).sum
            + (pr.map (fun prop => prop.alg.aliasCount)).sum := by
  rw [ScopeCtx.parentAliasCount.eq_def]
  rcases p with _ | ⟨_⟩ <;> rfl

/-- The former body of `Expr.aliasCount`: its `dotMember` row read `args?.getD []`. -/
theorem Expr.aliasCount_equation (e : Expr) :
    e.aliasCount = match e with
      | .algorithmExpr alg => alg.aliasCount
      | .unary _ operand => operand.aliasCount
      | .binary _ left right => left.aliasCount + right.aliasCount
      | .comparison first links => first.aliasCount + (links.map (fun link => link.operand.aliasCount)).sum
      | .index target selectors => target.aliasCount + (selectors.map Expr.aliasCount).sum
      | .sequenceConstruct left right => left.aliasCount + right.aliasCount
      | .sequenceSpread operand => operand.aliasCount
      | .listLiteral items => (items.map Expr.aliasCount).sum
      | .capture rows => (rows.map Expr.aliasCount).sum
      | .call fn args => fn.aliasCount + (args.map Expr.aliasCount).sum
      | .dotMember target _ fallback args? =>
          target.aliasCount + fallback.aliasCount + ((args?.getD []).map Expr.aliasCount).sum
      | _ => 0 := by
  rw [Expr.aliasCount.eq_def]
  cases e
  case dotMember t n f args => cases args <;> rfl
  all_goals rfl

/-- The former body of `ScopeCtx.staticChain`: it read `(parent?.map ScopeCtx.staticChain).getD []`. -/
theorem ScopeCtx.staticChain_equation (s : ScopeCtx) :
    s.staticChain = match s with
      | .mk parent? _ op pr _ _ _ _ =>
          ((parent?.map ScopeCtx.staticChain).getD []) ++ [Algorithm.mk none [] op pr [] none] := by
  rcases s with ⟨_ | _⟩ <;> rfl

/-- The body of `validateAlgorithmTree`, as written: its `partial` predecessor's, plus the two
    clause-family collector checks of Q-47 (a direct collector, a repeated collecting name), in the
    pure walk's monad `Except AdmissionViolation Unit`, each former error its violation (the former
    errors are their translations, `TypedAdmission.untypedAlgorithmTree_eq`). -/
theorem validateAlgorithmTree_equation (a : Algorithm) (name : Ident) (chain : List Algorithm)
    (aliases : Nat) :
    validateAlgorithmTree a name chain aliases = (do
      let chain := if a.isModuleRoot then [] else chain
      if a.hasSingletonSequencePattern then
        .error .singletonSequencePattern
      if a.hasMultipleCollectingCaptures then
        .error .multipleCollectingCaptures
      let inner := chain ++ [a]
      match a with
      | .mk parent? parameters op pr out _ =>
          if let some .repeatedNameIncludesCollecting := ParameterPattern.signatureViolation? parameters then
            .error .repeatedNameIncludesCollecting
          if (ParameterPattern.metaViolation? parameters).isSome then
            .error .invalidMetaParameter
          if !parameters.isEmpty && out.isEmpty then
            .error .explicitParamsRequireOutput
          for openExpr in op do
            validateExprTree openExpr inner aliases
          for prop in pr do
            validateAlgorithmTree prop.alg prop.name inner aliases
          for expr in out do
            validateExprTree expr inner aliases
          if let some scope := parent? then
            validateScopeTree scope aliases
      | .builtin _ => pure ()
      | .conditional parent? op branches _ =>
          if a.hasFamilyDirectCollector then
            .error .familyDirectCollector
          if a.hasFamilyRepeatedNameIncludingCollecting then
            .error .repeatedNameIncludesCollecting
          validateConditionalBranchArities name a
          for openExpr in op do
            validateExprTree openExpr inner aliases
          for branch in branches do
            validateAlgorithmTree branch.body name inner aliases
          if let some scope := parent? then
            validateScopeTree scope aliases
      | .alias parent? op pr target _ _ =>
          if !(target.isStaticAliasPath || target.isRuntimeAliasRow) then
            .error (.aliasTargetNotStaticPath (openExprName target))
          if staticAliasCycle aliases chain a then
            .error .aliasCycle
          for openExpr in op do
            validateExprTree openExpr inner aliases
          for prop in pr do
            validateAlgorithmTree prop.alg prop.name inner aliases
          validateExprTree target inner aliases
          if let some scope := parent? then
            validateScopeTree scope aliases : Except AdmissionViolation Unit) := by
  rw [validateAlgorithmTree.eq_def] <;> rfl

/-- The former body of `validateScopeTree` (unchanged text, in `Except AdmissionViolation Unit`). -/
theorem validateScopeTree_equation (s : ScopeCtx) (aliases : Nat) :
    validateScopeTree s aliases = (do
      let chain := s.staticChain
      match s with
      | .mk parent? _ op pr _ _ _ _ =>
          for openExpr in op do
            validateExprTree openExpr chain aliases
          for prop in pr do
            validateAlgorithmTree prop.alg prop.name chain aliases
          if let some outer := parent? then
            validateScopeTree outer aliases : Except AdmissionViolation Unit) := by
  rw [validateScopeTree.eq_def] <;> rfl

/-- Close a former-body goal whose `forM` walked the list itself where the total body walks its
    `attach`ment: through the binds, then `forM_attach_eq`. -/
macro "attach_equation" : tactic => `(tactic| repeat (first
  | rfl
  | exact forM_attach_eq _ _ _ (fun _ _ => rfl)
  | (congr 1; funext _)))

/-- The former body of `validateExprTree`, in `Except AdmissionViolation Unit`: its `forM`s walked
    the lists themselves. -/
theorem validateExprTree_equation (e : Expr) (chain : List Algorithm) (aliases : Nat) :
    validateExprTree e chain aliases = (match e with
      | .param _ => pure ()
      | .num _ => pure ()
      | .stringLiteral _ => pure ()
      | .boolLiteral _ => pure ()
      | .resolve _ => pure ()
      | .unary _ operand =>
          validateExprTree operand chain aliases
      | .binary _ left right => do
          validateExprTree left chain aliases
          validateExprTree right chain aliases
      | .comparison first links => do
          validateExprTree first chain aliases
          links.forM (fun link => validateExprTree link.operand chain aliases)
      | .index target selectors => do
          validateExprTree target chain aliases
          selectors.forM (fun selector => validateExprTree selector chain aliases)
      | .sequenceConstruct left right => do
        validateExprTree left chain aliases
        validateExprTree right chain aliases
      | .emptySequence _ => pure ()
      | .sequenceSpread operand => do
          validateExprTree operand chain aliases
      | .listLiteral items =>
          items.forM (fun item => validateExprTree item chain aliases)
      | .algorithmExpr alg =>
          validateAlgorithmTree alg "conditional" chain aliases
      | .capture rows =>
          rows.forM (fun row => validateExprTree row chain aliases)
      | .call fn args => do
          validateExprTree fn chain aliases
          args.forM (fun arg => validateExprTree arg chain aliases)
      | .dotMember target _ fallback args? => do
          validateExprTree target chain aliases
          validateExprTree fallback chain aliases
          match args? with
          | some args => args.forM (fun arg => validateExprTree arg chain aliases)
          | none => pure () : Except AdmissionViolation Unit) := by
  rw [validateExprTree.eq_def]
  cases e
  case dotMember t n f args => cases args <;> dsimp only <;> attach_equation
  all_goals dsimp only
  all_goals attach_equation

/-- The former body of `scanHostProvenanceExpr`. -/
theorem scanHostProvenanceExpr_equation (e : Expr) :
    scanHostProvenanceExpr e = (match e with
      | .algorithmExpr a => scanHostProvenanceAlgorithm a
      | .unary _ operand => scanHostProvenanceExpr operand
      | .binary _ left right => do scanHostProvenanceExpr left; scanHostProvenanceExpr right
      | .comparison first links => do
          scanHostProvenanceExpr first
          links.forM (scanHostProvenanceExpr ·.operand)
      | .index target selectors => do
          scanHostProvenanceExpr target
          selectors.forM scanHostProvenanceExpr
      | .sequenceConstruct left right => do scanHostProvenanceExpr left; scanHostProvenanceExpr right
      | .sequenceSpread operand => scanHostProvenanceExpr operand
      | .listLiteral items => items.forM scanHostProvenanceExpr
      | .capture rows => rows.forM scanHostProvenanceExpr
      | .call fn args => do scanHostProvenanceExpr fn; args.forM scanHostProvenanceExpr
      | .dotMember target _ fallback args? => do
          scanHostProvenanceExpr target
          scanHostProvenanceExpr fallback
          (args?.getD []).forM scanHostProvenanceExpr
      | _ => pure () : StateM HostProvenanceScan Unit) := by
  rw [scanHostProvenanceExpr.eq_def]
  cases e
  all_goals (try cases ‹Option (List Expr)›)
  all_goals simp only [Option.getD, List.forM, forM_attach_val, forM_attach_comp]

/-- The former body of `scanHostProvenanceAlgorithm`: it read each optional parent with
    `Option.forM`. -/
theorem scanHostProvenanceAlgorithm_equation (a : Algorithm) :
    scanHostProvenanceAlgorithm a = (do
      if (PropertyIdentity.hostToken? a.declarationId).isSome then
        modify fun scan => { scan with misplaced := true }
      match a with
      | .builtin _ => pure ()
      | .mk parent _ opens props output _ => do
          parent.forM scanHostProvenanceScope
          opens.forM scanHostProvenanceExpr
          props.forM scanHostProvenanceProperty
          output.forM scanHostProvenanceExpr
      | .conditional parent opens branches _ => do
          parent.forM scanHostProvenanceScope
          opens.forM scanHostProvenanceExpr
          branches.forM (scanHostProvenanceAlgorithm ·.body)
      | .alias parent opens props target _ _ => do
          parent.forM scanHostProvenanceScope
          opens.forM scanHostProvenanceExpr
          props.forM scanHostProvenanceProperty
          scanHostProvenanceExpr target : StateM HostProvenanceScan Unit) := by
  rw [scanHostProvenanceAlgorithm.eq_def]
  cases a
  all_goals (try cases ‹Option ScopeCtx›)
  all_goals simp only [Option.forM, pure_bind, forM_attach_val, forM_attach_comp]

/-- The former body of `scanHostProvenanceScope`. -/
theorem scanHostProvenanceScope_equation (scope : ScopeCtx) :
    scanHostProvenanceScope scope = (do
      match scope with
      | .mk parent _ opens props output branches _ id => do
          if let some token := PropertyIdentity.hostToken? id then
            modify (HostProvenanceScan.level scope token)
          parent.forM scanHostProvenanceScope
          opens.forM scanHostProvenanceExpr
          props.forM scanHostProvenanceProperty
          output.forM scanHostProvenanceExpr
          branches.forM (scanHostProvenanceAlgorithm ·.body) : StateM HostProvenanceScan Unit) := by
  rw [scanHostProvenanceScope.eq_def]
  cases scope
  all_goals (try cases ‹Option ScopeCtx›)
  all_goals simp only [Option.forM, pure_bind, forM_attach_val, forM_attach_comp]
  all_goals rfl

/-- The former body of `scanHostProvenanceProperty` (unchanged). -/
theorem scanHostProvenanceProperty_equation (p : PropDef) :
    scanHostProvenanceProperty p = (do
      if (PropertyIdentity.hostToken? p.identity).isSome then
        modify fun scan => { scan with misplaced := true }
      scanHostProvenanceAlgorithm p.alg : StateM HostProvenanceScan Unit) := by
  rw [scanHostProvenanceProperty.eq_def]

/-! ## 2. The error set of the admission boundary -/

/-- THE VALIDATOR'S ERROR SET: every error the pre-evaluation validation can raise — the
    host-provenance check's three messages (HOST-LEAN-O6 and the alias declaration rule of FWD-03),
    the alias declaration field rule (FWD-03, option 2), the property identity and owner view
    rules (option D), the owner view open and algorithm body rules (option 4 of 2026-12-08), the
    duplicate name rule's structured `duplicateProperty` (option A-1 of 2026-12-10),
    the refusals of the four internal pipeline steps (the materializer, and since option 4 the map
    element, filter verdict and take verdict steps), the six fixed pattern/alias messages (a clause
    family's direct collector among them, Q-47), a non-static alias target, explicit parameters
    without output, and the two conditional arity mismatches. It is exactly the range of the
    translation `AdmissionViolation.toError` (`validatorError_iff`). -/
inductive ValidatorError : Error → Prop
  | hostMisplaced : ValidatorError (.illegalInEval hostIdentityMisplacedMessage)
  | hostIncoherent (t : Nat) : ValidatorError (.illegalInEval (hostProvenanceIncoherentMessage t))
  | aliasDeclaration (first second : String) :
      ValidatorError (.illegalInEval (aliasDeclarationConflictMessage first second))
  | aliasDeclarationField (target : String) (field : AliasDeclarationField) :
      ValidatorError (.illegalInEval (aliasDeclarationFieldConflictMessage target field))
  | propertyIdentity (identity : Nat) (first second : Ident) :
      ValidatorError (.illegalInEval (propertyIdentityConflictMessage identity first second))
  | ownerView (owner : String) : ValidatorError (.illegalInEval (ownerViewConflictMessage owner))
  | ownerOpens (owner : String) : ValidatorError (.illegalInEval (ownerOpensConflictMessage owner))
  | algorithmBody (field : AlgorithmBodyField) :
      ValidatorError (.illegalInEval (algorithmBodyConflictMessage field))
  | duplicateProperty (name : Ident) : ValidatorError (.duplicateProperty name)
  | internalMaterializer : ValidatorError (.illegalInEval internalMaterializerMessage)
  | internalMapElement : ValidatorError (.illegalInEval internalMapElementMessage)
  | internalFilterVerdict : ValidatorError (.illegalInEval internalFilterVerdictMessage)
  | internalTakeVerdict : ValidatorError (.illegalInEval internalTakeVerdictMessage)
  | illegal (m : String) : m ∈ [singletonSequencePatternMessage, multipleCollectingBindingsPerLevelMessage,
      repeatedNameIncludesCollectingMessage, invalidMetaParameterMessage, aliasCycleMessage,
      familyDirectCollectorMessage] →
      ValidatorError (.illegalInEval m)
  | aliasTarget (n : String) : ValidatorError (.illegalInEval (aliasTargetNotStaticPathMessage n))
  | explicitParams : ValidatorError .explicitParamsRequireOutput
  | branchArity (n : String) (a b : Nat) : ValidatorError (.branchArityMismatch n a b)
  | branchOutputArity (n : String) (a b : Nat) : ValidatorError (.branchOutputArityMismatch n a b)

namespace ValidatorError
theorem singleton : ValidatorError (.illegalInEval singletonSequencePatternMessage) :=
  .illegal _ (List.mem_cons_self ..)
theorem multipleCollecting : ValidatorError (.illegalInEval multipleCollectingBindingsPerLevelMessage) :=
  .illegal _ (List.mem_cons_of_mem _ (List.mem_cons_self ..))
theorem repeatedName : ValidatorError (.illegalInEval repeatedNameIncludesCollectingMessage) :=
  .illegal _ (List.mem_cons_of_mem _ (List.mem_cons_of_mem _ (List.mem_cons_self ..)))
theorem invalidMeta : ValidatorError (.illegalInEval invalidMetaParameterMessage) :=
  .illegal _ (List.mem_cons_of_mem _ (List.mem_cons_of_mem _ (List.mem_cons_of_mem _ (List.mem_cons_self ..))))
theorem aliasCycle : ValidatorError (.illegalInEval aliasCycleMessage) :=
  .illegal _ (List.mem_cons_of_mem _ (List.mem_cons_of_mem _ (List.mem_cons_of_mem _
    (List.mem_cons_of_mem _ (List.mem_cons_self ..)))))
theorem familyDirectCollector : ValidatorError (.illegalInEval familyDirectCollectorMessage) :=
  .illegal _ (List.mem_cons_of_mem _ (List.mem_cons_of_mem _ (List.mem_cons_of_mem _
    (List.mem_cons_of_mem _ (List.mem_cons_of_mem _ (List.mem_cons_self ..))))))

/-- No validator error is the incomplete outcome. -/
theorem ne_fuelExhausted {e : Error} (h : ValidatorError e) : e ≠ .fuelExhausted := by
  cases h <;> intro h' <;> cases h'
end ValidatorError

/-- **THE ERROR SET BY CONSTRUCTION.** Every violation the admission check can return translates
    to a validator error: a case analysis of the closed violation type, no traversal of the walk. -/
theorem _root_.KatLang.AdmissionViolation.validatorError (v : AdmissionViolation) : ValidatorError v.toError := by
  cases v
  · exact .hostMisplaced
  · exact .hostIncoherent _
  · exact .aliasDeclaration _ _
  · exact .aliasDeclarationField _ _
  · exact .propertyIdentity _ _ _
  · exact .ownerView _
  · exact .ownerOpens _
  · exact .algorithmBody _
  · exact .duplicateProperty _
  · exact .internalMaterializer
  · exact .internalMapElement
  · exact .internalFilterVerdict
  · exact .internalTakeVerdict
  · exact ValidatorError.singleton
  · exact ValidatorError.multipleCollecting
  · exact ValidatorError.repeatedName
  · exact ValidatorError.invalidMeta
  · exact .explicitParams
  · exact ValidatorError.familyDirectCollector
  · exact .branchArity _ _ _
  · exact .branchOutputArity _ _ _
  · exact .aliasTarget _
  · exact ValidatorError.aliasCycle

/-- No translated violation is the incomplete outcome. -/
theorem _root_.KatLang.AdmissionViolation.toError_ne_fuelExhausted (v : AdmissionViolation) : v.toError ≠ .fuelExhausted :=
  v.validatorError.ne_fuelExhausted

/-- The validator's error set IS the range of the translation: every validator error translates
    one violation, and every translation is a validator error. -/
theorem validatorError_iff (err : Error) : ValidatorError err ↔ ∃ v : AdmissionViolation, v.toError = err := by
  refine ⟨fun h => ?_, fun ⟨v, hv⟩ => hv ▸ v.validatorError⟩
  cases h with
  | hostMisplaced => exact ⟨.hostMisplaced, rfl⟩
  | hostIncoherent t => exact ⟨.hostIncoherent t, rfl⟩
  | aliasDeclaration first second => exact ⟨.aliasDeclarationConflict first second, rfl⟩
  | aliasDeclarationField target field => exact ⟨.aliasDeclarationFieldConflict target field, rfl⟩
  | propertyIdentity identity first second => exact ⟨.propertyIdentityConflict identity first second, rfl⟩
  | ownerView owner => exact ⟨.ownerViewConflict owner, rfl⟩
  | ownerOpens owner => exact ⟨.ownerOpensConflict owner, rfl⟩
  | algorithmBody field => exact ⟨.algorithmBodyConflict field, rfl⟩
  | duplicateProperty name => exact ⟨.duplicateProperty name, rfl⟩
  | internalMaterializer => exact ⟨.internalMaterializer, rfl⟩
  | internalMapElement => exact ⟨.internalMapElement, rfl⟩
  | internalFilterVerdict => exact ⟨.internalFilterVerdict, rfl⟩
  | internalTakeVerdict => exact ⟨.internalTakeVerdict, rfl⟩
  | illegal m hm =>
    cases hm with
    | head => exact ⟨.singletonSequencePattern, rfl⟩
    | tail _ hm =>
    cases hm with
    | head => exact ⟨.multipleCollectingCaptures, rfl⟩
    | tail _ hm =>
    cases hm with
    | head => exact ⟨.repeatedNameIncludesCollecting, rfl⟩
    | tail _ hm =>
    cases hm with
    | head => exact ⟨.invalidMetaParameter, rfl⟩
    | tail _ hm =>
    cases hm with
    | head => exact ⟨.aliasCycle, rfl⟩
    | tail _ hm =>
    cases hm with
    | head => exact ⟨.familyDirectCollector, rfl⟩
    | tail _ hm => nomatch hm
  | aliasTarget n => exact ⟨.aliasTargetNotStaticPath n, rfl⟩
  | explicitParams => exact ⟨.explicitParamsRequireOutput, rfl⟩
  | branchArity n a b => exact ⟨.branchArity n a b, rfl⟩
  | branchOutputArity n a b => exact ⟨.branchOutputArity n a b, rfl⟩

/-- THE ERROR RANGE of a pure validation step: it fails only with a validator error. -/
def ValidatorRange {α : Type} (x : Except Error α) : Prop :=
  ∀ err, x = .error err → ValidatorError err

/-- A translated outcome fails only with a validator error. -/
theorem ValidatorRange.translate {α : Type} (x : Except AdmissionViolation α) :
    ValidatorRange (x.mapError AdmissionViolation.toError) := by
  intro err he
  cases x with
  | ok a => cases he
  | error v => cases he; exact v.validatorError

/-- THE LIFT of a pure outcome into `EvalM` (`monadLift`, the model's `MonadLift (Except Error)
    EvalM` instance): it returns the outcome and its entry state, whatever that state is. -/
theorem lift_runState {α : Type} (x : Except Error α) (s : EvalState) :
    (monadLift x : EvalM α).runState s = (x, s) := by
  cases x <;> rfl

/-! ## 3. The validators are validation steps -/

/-- The public admission check of a program, translated, fails only with a validator error. -/
theorem checkProgramAdmission_range (e : Expr) :
    ValidatorRange ((checkProgramAdmission e).mapError AdmissionViolation.toError) :=
  ValidatorRange.translate _

/-- The admission check of one algorithm tree, translated, fails only with a validator error. -/
theorem checkAlgorithmAdmission_range (a : Algorithm) (name : Ident) :
    ValidatorRange ((checkAlgorithmAdmission a name).mapError AdmissionViolation.toError) :=
  ValidatorRange.translate _

/-- **THE VALIDATION IS ITS PURE CHECK.** From every entry state, the pre-evaluation validation of
    a program returns the outcome of its public admission check, translated by
    `AdmissionViolation.toError`, and that entry state. -/
theorem validate_runState (e : Expr) (s : EvalState) :
    (validateExplicitParamOutputInvariantExpr e).runState s =
      ((checkProgramAdmission e).mapError AdmissionViolation.toError, s) :=
  lift_runState _ _

/-- The validation of one algorithm tree returns its translated pure check's outcome and the
    entry state. -/
theorem validateAlgorithm_runState (a : Algorithm) (name : Ident) (s : EvalState) :
    (validateExplicitParamOutputInvariant a name).runState s =
      ((checkAlgorithmAdmission a name).mapError AdmissionViolation.toError, s) :=
  lift_runState _ _

/-- **THE VALIDATOR FRAME.** The validation leaves the state unchanged and fails only with a
    validator error. -/
theorem validate_frame (e : Expr) (s : EvalState) :
    ((validateExplicitParamOutputInvariantExpr e).runState s).2 = s ∧
    ∀ err, ((validateExplicitParamOutputInvariantExpr e).runState s).1 = .error err → ValidatorError err := by
  rw [validate_runState]
  exact ⟨rfl, checkProgramAdmission_range e⟩

/-- The validation never yields the incomplete outcome. -/
theorem validate_never_incomplete (e : Expr) (s : EvalState) :
    ¬ PublicRunBridge.Incomplete ((validateExplicitParamOutputInvariantExpr e).runState s).1 := by
  intro h
  exact ((validate_frame e s).2 _ h).ne_fuelExhausted rfl

/-- The validation's outcome does not depend on the entry state. -/
theorem validate_state_independent (e : Expr) (s s' : EvalState) :
    ((validateExplicitParamOutputInvariantExpr e).runState s).1 =
      ((validateExplicitParamOutputInvariantExpr e).runState s').1 := by
  rw [validate_runState, validate_runState]

/-! ### The incoming check and the admission of a received program

The prefix first checks the program AS RECEIVED (`checkIncomingProgram`, owner decision of
2026-12-07, option 2: a host level that carries an activation, which identification would clear, is
refused with `hostMisplaced`), then the identified program. `admitReceived` is the two checks in that
order, pure; every split below reads it. -/

/-- The incoming entry returns its translated pure check's outcome and the entry state. -/
theorem validateIncoming_runState (e : Expr) (s : EvalState) :
    (validateIncomingProgram e).runState s =
      ((checkIncomingProgram e).mapError AdmissionViolation.toError, s) :=
  lift_runState _ _

/-- The incoming check, translated, fails only with a validator error. -/
theorem checkIncomingProgram_range (e : Expr) :
    ValidatorRange ((checkIncomingProgram e).mapError AdmissionViolation.toError) :=
  ValidatorRange.translate _

/-- **THE PUBLIC ADMISSION OF A RECEIVED PROGRAM**, pure: the incoming check of the tree as
    received, then the public admission check of the identified tree. Its result is the first
    violation in that order, or success. -/
def admitReceived (e : Expr) : Except AdmissionViolation Unit := do
  checkIncomingProgram e
  checkProgramAdmission ((identifyPropertyExpr e).run' 0)

/-- Without an activated host level, the admission of the received program is the public
    admission check of the identified tree. -/
theorem admitReceived_of_clean {e : Expr} (h : e.holdsActivatedHostLevel = false) :
    admitReceived e = checkProgramAdmission ((identifyPropertyExpr e).run' 0) := by
  unfold admitReceived checkIncomingProgram
  rw [h]
  rfl

/-- With an activated host level, the received program is refused with `hostMisplaced`, whatever
    the identified tree. -/
theorem admitReceived_of_activated {e : Expr} (h : e.holdsActivatedHostLevel = true) :
    admitReceived e = .error .hostMisplaced := by
  unfold admitReceived checkIncomingProgram
  rw [h]
  rfl

/-- A received program is admitted exactly when it holds no activated host level and the public
    admission check accepts its identified tree. -/
theorem admitReceived_ok_iff (e : Expr) :
    admitReceived e = .ok () ↔
      e.holdsActivatedHostLevel = false ∧ checkProgramAdmission ((identifyPropertyExpr e).run' 0) = .ok () := by
  cases h : e.holdsActivatedHostLevel with
  | false => rw [admitReceived_of_clean h]; exact ⟨fun hc => ⟨rfl, hc⟩, fun hc => hc.2⟩
  | true => rw [admitReceived_of_activated h]; exact ⟨(fun hc => nomatch hc), (fun hc => nomatch hc.1)⟩

/-- The shared prefix applies the incoming entry to the program as received and the public
    admission entry to the identified program, then passes that program to the runner. -/
theorem withAdmittedProgram_split {α : Type} (e : Expr) (run : Expr → EvalM α) :
    withAdmittedProgram e run =
      validateIncomingProgram e >>= fun _ =>
        validateExplicitParamOutputInvariantExpr ((identifyPropertyExpr e).run' 0) >>= fun _ =>
          run ((identifyPropertyExpr e).run' 0) := rfl

/-- **THE SHARED ADMISSION PREFIX OVER THE PURE CHECK, for every run it starts.** From every entry
    state, `withAdmittedProgram e run` — the prefix of `runResultM` and of the counted runners of
    the test corpora — is `run` on the identified program from that ENTRY state when the received
    program is admitted (`admitReceived`: the incoming check, then the public admission check of the
    identified tree), and the error of the first violation (`AdmissionViolation.toError`) with the
    entry state when it is refused, malformed host-built trees included: `run` never starts on a
    refused program, so nothing it holds — a runner's root-row facts included — is read there. -/
theorem withAdmittedProgram_runState {α : Type} (e : Expr) (run : Expr → EvalM α) (s : EvalState) :
    (withAdmittedProgram e run).runState s =
      match admitReceived e with
      | .ok () => (run ((identifyPropertyExpr e).run' 0)).runState s
      | .error v => (.error v.toError, s) := by
  rw [withAdmittedProgram_split, EvalM.bind_runState, validateIncoming_runState]
  unfold admitReceived
  cases checkIncomingProgram e with
  | error v => rfl
  | ok u =>
    cases u
    show (validateExplicitParamOutputInvariantExpr _ >>= _).runState s = _
    rw [EvalM.bind_runState, validate_runState]
    cases checkProgramAdmission ((identifyPropertyExpr e).run' 0) <;> rfl

/-- **THE PUBLIC COMPOSITION OVER THE PURE CHECK, for every evaluator answer.** From every entry
    state, `runResultWith rec` is the root step over `rec` from that ENTRY state when the received
    program is admitted (`admitReceived`), and the error of the first violation
    (`AdmissionViolation.toError`) with the entry state when it is refused. Production
    (`PublicRunBridge.runResultM_is_production`), every fuel `evalFuel n` and every other evaluator
    answer are instances: the checks read no answer and no state. -/
theorem runResultWith_split_pure (rec : EvalRec) (e : Expr) (rootRows : RootRowInputs) (s : EvalState) :
    (PublicRunBridge.runResultWith rec e rootRows).runState s =
      match admitReceived e with
      | .ok () => (PublicRunBridge.rootRun rec ((identifyPropertyExpr e).run' 0) rootRows).runState s
      | .error v => (.error v.toError, s) := by
  rw [PublicRunBridge.runResultWith_split]
  exact withAdmittedProgram_runState e (fun e' => PublicRunBridge.rootRun rec e' rootRows) s

/-! ## 4. Identification keeps the root shape -/

/-- Whether an expression is a block root. -/
def isBlock : Expr → Bool
  | .algorithmExpr _ => true
  | _ => false

/-- Identification keeps whether an expression is a block root. -/
theorem identify_isBlock (e : Expr) : isBlock ((identifyPropertyExpr e).run' 0) = isBlock e := by
  cases e
  case dotMember t n f args => rw [identifyPropertyExpr]; cases args <;> rfl
  all_goals (rw [identifyPropertyExpr]; rfl)

/-- Identification maps a block root to a block root and anything else to a non-block. -/
theorem identify_root_shape (e : Expr) :
    (∃ a, e = .algorithmExpr a) ↔ ∃ a', (identifyPropertyExpr e).run' 0 = .algorithmExpr a' := by
  constructor
  · rintro ⟨a, rfl⟩
    exact ⟨_, by rw [identifyPropertyExpr]; rfl⟩
  · rintro ⟨a', h⟩
    have hb := identify_isBlock e
    rw [h] at hb
    cases e
    case algorithmExpr a => exact ⟨a, rfl⟩
    all_goals cases hb

/-! ## 5. The public address invariant (E-5's `runResultM`-level instance) -/

open KatLang.AddressInvariant

/-- The run-result boundary keeps the state and returns its value unchanged when it accepts it. -/
theorem exportRunValue_runState (v : Result) (t : EvalState) :
    (exportRunValue v).runState t =
      (if v.containsCallRef then .error (Error.typeMismatch callReferenceLeavesRunMessage) else .ok v, t) := by
  unfold exportRunValue requireCallRefFree
  by_cases h : v.containsCallRef <;> simp [h] <;> rfl

/-- One production root call followed by the run-result boundary keeps `Inv` and returns a valid
    value. -/
theorem export_after_sound (m : EvalM Result) (hm : SoundOver Inv (fun _ => True) m (fun r h => RV h r))
    (s : EvalState) (hs : Inv s) :
    Inv ((m >>= exportRunValue).runState s).2 ∧
    ∀ r, ((m >>= exportRunValue).runState s).1 = .ok r → RV ((m >>= exportRunValue).runState s).2.needs r := by
  obtain ⟨hv, -, hr⟩ := hm s hs trivial
  rw [EvalM.bind_runState]
  rcases hrun : m.runState s with ⟨o, t⟩
  rw [hrun] at hv hr
  cases o with
  | error err => exact ⟨hv, fun r h => by cases h⟩
  | ok v =>
    simp only
    rw [exportRunValue_runState]
    refine ⟨hv, fun r h => ?_⟩
    by_cases hc : v.containsCallRef
    · simp [hc] at h
    · simp [hc] at h; subst h; exact hr v rfl

/-- **A root with a missing input keeps `Inv` (Q-42).** Its one call — the rows before the first
    requiring row, evaluated by the ordinary counted body evaluation from the entry context — is a
    production call like the run-value call, so the state it leaves satisfies `Inv`; the failure
    that follows changes no state, and the step never returns a value. -/
theorem missingRootInputs_inv (wired : Algorithm) (rootRows : RootRowInputs) (s : EvalState)
    (hs : AddressInvariant.Inv s) :
    AddressInvariant.Inv ((missingRootInputsWith
      (fun root => EvalRec.evalAlgOutputCountedCore evalUnbounded root { callStack := [preludeAlg] } [])
      wired rootRows : EvalM Result).runState s).2 := by
  unfold missingRootInputsWith
  generalize rootRowGate? wired rootRows = gate
  rcases gate with _ | ⟨earlier, names⟩
  · exact hs
  · cases earlier with
    | nil => exact hs
    | cons row rest =>
      simp only []
      rw [EvalM.bind_runState]
      have hcall := (production_sound_all
        (.evalAlgOutputCountedCore (Algorithm.withOutput (row :: rest) wired) { callStack := [preludeAlg] } []))
        s hs ⟨entry_ctx_valid _, VEV.nil⟩
      unfold EvalRec.evalAlgOutputCountedCore
      rcases hrun : (evalUnbounded
        (.evalAlgOutputCountedCore (Algorithm.withOutput (row :: rest) wired) { callStack := [preludeAlg] } [])).runState s
        with ⟨o, t⟩
      rw [hrun] at hcall
      cases o <;> exact hcall.1

/-- **THE PUBLIC ADDRESS INVARIANT.** From every `Inv` entry state, the public run ends in an `Inv`
    state, and a completed value mentions only addresses of that final heap — for every root-row
    input facts (Q-42): a root with a missing input runs its earlier rows and returns no value. -/
theorem public_inv (e : Expr) (rootRows : RootRowInputs) (s : EvalState) (hs : AddressInvariant.Inv s) :
    AddressInvariant.Inv ((runResultM e rootRows).runState s).2 ∧
    ∀ r, ((runResultM e rootRows).runState s).1 = .ok r →
      AddressInvariant.RV ((runResultM e rootRows).runState s).2.needs r := by
  rw [PublicRunBridge.runResultM_is_production, runResultWith_split_pure]
  cases admitReceived e with
  | error err => exact ⟨hs, fun r h => by cases h⟩
  | ok u =>
    cases u
    dsimp only
    generalize (identifyPropertyExpr e).run' 0 = e'
    unfold PublicRunBridge.rootRun
    cases e' with
    | algorithmExpr a =>
      dsimp only
      split
      · exact export_after_sound _ (production_entry_runValue _) _ hs
      · exact ⟨missingRootInputs_inv _ rootRows _ hs,
          fun r h => absurd h (PublicRunBridge.missingRootInputsWith_never_ok _ _ rootRows _ r)⟩
    | _ => exact export_after_sound _ (production_entry_runValue _) _ hs

/-- The public address invariant from the empty state. -/
theorem public_inv_from_empty (e : Expr) (rootRows : RootRowInputs) :
    AddressInvariant.Inv ((runResultM e rootRows).runState EvalState.empty).2 ∧
    ∀ r, ((runResultM e rootRows).runState EvalState.empty).1 = .ok r →
      AddressInvariant.RV ((runResultM e rootRows).runState EvalState.empty).2.needs r :=
  public_inv e rootRows EvalState.empty empty_inv

/-! ## 6. Frames of arbitrary EvalM computations -/

/-- A VALIDATION STEP: it never changes the state, its outcome does not depend on the state, and it
    fails only with a validator error. -/
structure Frame {α : Type} (m : EvalM α) : Prop where
  state : ∀ s, (m.runState s).2 = s
  indep : ∀ s s', (m.runState s).1 = (m.runState s').1
  errors : ∀ s err, (m.runState s).1 = .error err → ValidatorError err

namespace Frame

theorem pure' {α : Type} (a : α) : Frame (pure a : EvalM α) :=
  ⟨fun _ => rfl, fun _ _ => rfl, fun _ _ h => by cases h⟩

theorem error' {α : Type} {e : Error} (h : ValidatorError e) : Frame (EvalM.error e : EvalM α) :=
  ⟨fun _ => rfl, fun _ _ => rfl, fun _ _ he => by cases he; exact h⟩

/-- A step that fails at once frames whatever follows it. -/
theorem error_bind {α β : Type} {e : Error} {k : α → EvalM β} (h : ValidatorError e) :
    Frame (EvalM.error e >>= k) :=
  ⟨fun _ => rfl, fun _ _ => rfl, fun _ _ he => by cases he; exact h⟩

theorem bind' {α β : Type} {m : EvalM α} {k : α → EvalM β} (hm : Frame m) (hk : ∀ a, Frame (k a)) :
    Frame (m >>= k) := by
  refine ⟨fun s => ?_, fun s s' => ?_, fun s err he => ?_⟩
  · rw [EvalM.bind_runState]
    have h2 := hm.state s
    rcases hr : m.runState s with ⟨o, t⟩
    rw [hr] at h2; subst h2
    cases o with
    | ok a => exact (hk a).state _
    | error e => rfl
  · rw [EvalM.bind_runState, EvalM.bind_runState]
    have h1 := hm.indep s s'
    have h2 := hm.state s
    have h3 := hm.state s'
    rcases hr : m.runState s with ⟨o, t⟩
    rcases hr' : m.runState s' with ⟨o', t'⟩
    rw [hr, hr'] at h1; rw [hr] at h2; rw [hr'] at h3
    simp only at h1 h2 h3; subst h1 h2 h3
    cases o with
    | ok a => exact (hk a).indep _ _
    | error e => rfl
  · rw [EvalM.bind_runState] at he
    rcases hr : m.runState s with ⟨o, t⟩
    rw [hr] at he
    cases o with
    | ok a => exact (hk a).errors _ _ he
    | error e =>
      have hee : e = err := by simpa using he
      subst hee; exact hm.errors s e (by rw [hr])

theorem ite' {α : Type} {c : Prop} [Decidable c] {m m' : EvalM α} (h : Frame m) (h' : Frame m') :
    Frame (if c then m else m') := by
  by_cases hc : c <;> simp [hc, h, h']

theorem forIn' {α β : Type} (l : List α) (b : β) (f : α → β → EvalM (ForInStep β))
    (h : ∀ x ∈ l, ∀ b, Frame (f x b)) : Frame (forIn l b f) := by
  induction l generalizing b with
  | nil => exact pure' b
  | cons x xs ih =>
    rw [List.forIn_cons]
    refine bind' (h x (by simp) b) (fun r => ?_)
    cases r with
    | done b => exact pure' b
    | yield b => exact ih b (fun y hy => h y (by simp [hy]))

theorem forM' {α : Type} (l : List α) (f : α → EvalM PUnit) (h : ∀ x ∈ l, Frame (f x)) :
    Frame (l.forM f) := by
  induction l with
  | nil => exact pure' _
  | cons x xs ih =>
    rw [List.forM_eq_forM, List.forM_cons]
    exact bind' (h x (by simp)) (fun _ => by rw [← List.forM_eq_forM]; exact ih (fun y hy => h y (by simp [hy])))

theorem forM_attach {α : Type} (l : List α) (f : {x // x ∈ l} → EvalM PUnit)
    (h : ∀ x (hx : x ∈ l), Frame (f ⟨x, hx⟩)) : Frame (l.attach.forM f) :=
  forM' _ _ (fun ⟨x, hx⟩ _ => h x hx)

end Frame

end KatLang.ValidationFrame
