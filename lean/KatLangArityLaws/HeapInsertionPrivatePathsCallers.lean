import KatLangArityLaws.HeapInsertionPrivatePathsRun
import KatLangArityLaws.HeapInsertionInvariant
import KatLangArityLaws.FiniteLoopSurface

open KatLang KatLang.CallPlan KatLang.EvaluatorCore KatLang.HeapInsertion KatLang.HeapInsertionPrivatePaths
open KatLang.HeapInsertionPrivatePathsBody

/-!
# The evaluator's materializing callers over private paths (ledger E-18.11)

`HeapInsertionPrivatePathsBody.pathSim_materializeVia` relates ONE top-level materialization over growing
private-path records. The five callers considered here are evaluator equality (an `==` / `!=` link of a comparison
chain materializes both operands, issue #204), `atoms`, `contains`, `distinct` and the run result
(`evalRunValue`). This module relates those bodies and composes them with the `.Algorithm` bridge
(`HeapInsertionPrivatePathsBridge.algorithm_core_bridge_paths`).

* § 1 VALUES. What the callers compute from materialized values does not see the shift: `languageAtoms`,
  `asInt?`, the numeric operand check and `applyComparison` (`applyComparison_shift`).
* § 2 A KIT for state-blind computations (`Const`): the comparison itself, and a comparison's static receiver
  resolution, which answers no algorithm (`resolveDotReceiver_comparison`).
* § 3 PER-BODY SIMULATIONS UNDER UNIFORM PREMISES (`PathSim`). For every pair of recursive answers with the
  uniform demand premise `DemandsUnrecorded` and over a `Stable` domain, each body is a simulation whenever its
  recursive requests are: `pathSim_links_cons` / `pathSim_links_nil` (equality), `pathSim_atoms`,
  `pathSim_consumer_materializing` (`contains`, `distinct`: every exit), `pathSim_runValue`. These are per-body
  statements. The uniform premise quantifies over arbitrary framed heaps. Such heaps can expose a recorded
  cell as data (`HeapInsertionPrivatePathsBridgeGuards.leakDiffers`). The production results below use
  state-local replies.
* § 4 STATE-LOCAL BODIES (`HeapInsertionPrivatePathsAt.Step`). The same five bodies, where a materialization is
  `HeapInsertionPrivatePathsRun.viaWith` over a `Nested` discharge of the nested applications. Along production
  that discharge is `Nested.prod k`. It uses the Run pass's provenance of born applications: each one's entry
  and path read are proved (`born_demand_of_rest`). A top-level materialization records an EMPTY path
  (`embedPaths_eq_embed_of_empty`), so these callers add no `hprivate` premise. What a `Step` still asks
  (`needs`) is the foreign replies: those of the callers' own recursive requests (operand values, argument
  values, binder reads), those the chain leaves (`demandReq`, `sourceReq`) and births deeper than `k`.
* § 5 ALONG PRODUCTION. Production's calls of the five bodies answer their shifted calls wherever the `needs`
  hold (`links_production_at`, `atoms_production_at`, `contains_production_at`, `distinct_production_at`,
  `runValue_production_at`). `prodComparison` and `comparisonReceiver` unroll a comparison chain along
  production.
* § 6 THE BRIDGE'S OBLIGATIONS. On every value that is no call reference, `.Algorithm` makes the kind rejection on
  both sides with one message and touches no state (`algorithmOfValue_refused_run`). That discharges `ctail`
  and `ktail` (`ctail_refused`, `ktail_refused`, `algorithm_core_bridge_paths_refused`). A comparison receiver
  returns a non-reference scalar on success (`comparison_receiver_refused`). In the comparison bridge,
  `comparisonReceiver` supplies `cread` from its `needs` at the flight. Its exit frame gives `kread`, and
  `HeapInsertionInvariant.tail_entries_planCallees` supplies `hentry` from `PlanCallees` at the flight.

PER-BODY, NOT WHOLE-RUN. Every theorem here is conditional on the replies its body requests. The WHOLE-RUN
PRIVACY THEOREM is not proved here: that along an admitted production run every foreign reply keeps the
records private, so that the `needs` hold. This remains open in E-18.11. A call-reference receiver value runs
the callee, so its general `ctail` stays a premise. The binder's whole read is a further top-level caller.
THE FORGED WITNESS STAYS OUTSIDE. `(M([tick()], [k]) == [1]).Algorithm(0)` holds the internal materializer, which
public admission refuses (`AdmissionViolation.internalMaterializer`). At its flight from `ctxM` the receiver read
itself disagrees for `k = 3, 5` (`HeapInsertionPrivatePathsCallersGuards`). So `cread`, and with it the
`needs` of `comparisonReceiver`, fails there. The refused-tail theorem still applies to production's successful
receiver value at `k = 5`.
-/

namespace KatLang.HeapInsertionPrivatePathsCallers

/-! ## 1. Values the callers compare and collect -/

mutual
  /-- `atoms` collects numbers only: no address a value names reaches its result. -/
  theorem languageAtoms_shift (σ : Site) : ∀ r : Result, (shiftResult σ r).languageAtoms = r.languageAtoms
    | .atom _ => rfl
    | .str _ => rfl
    | .bool _ => rfl
    | .callRef _ => by simp only [shiftResult, Result.languageAtoms]
    | .argView _ => by simp only [shiftResult, Result.languageAtoms]
    | .deferred _ => by simp only [shiftResult, Result.languageAtoms]
    | .pendingList _ => by simp only [shiftResult, Result.languageAtoms]
    | .sequenceValue rs => by
      rw [shiftResult, Result.languageAtoms, Result.languageAtoms, languageAtoms_shifts σ rs]
    | .listValue rs => by
      rw [shiftResult, Result.languageAtoms, Result.languageAtoms, languageAtoms_shifts σ rs]

  theorem languageAtoms_shifts (σ : Site) :
      ∀ rs : List Result, (shiftResults σ rs).flatMap Result.languageAtoms = rs.flatMap Result.languageAtoms
    | [] => rfl
    | r :: rs => by
      rw [shiftResults, List.flatMap_cons, List.flatMap_cons, languageAtoms_shift σ r, languageAtoms_shifts σ rs]
end

theorem asInt?_shift (σ : Site) (r : Result) : (shiftResult σ r).asInt? = r.asInt? := by
  cases r with
  | sequenceValue rs =>
    have h := HeapInsertionBinderExits.normalize_shift σ (.sequenceValue rs)
    rw [shiftResult] at h
    simp only [Result.asInt?, shiftResult, h]
    cases (Result.sequenceValue rs).normalize <;> rfl
  | _ => rfl

theorem requireNumericComparisonOperand_shift (op : ComparisonOp) (side : String) (σ : Site) (v : Result) :
    requireNumericComparisonOperand op side (shiftResult σ v) = requireNumericComparisonOperand op side v := by
  unfold requireNumericComparisonOperand requireNumericScalarOperandOf
  rw [asInt?_shift, HeapInsertionPendingCandidates.operandDescription_shift]

/-- The shift preserves the string cases of an ordering comparison for any choice of branch results. -/
private theorem stringCases_shift {α : Type} (σ : Site) (a b : Result) (both one neither : α) :
    (match shiftResult σ a, shiftResult σ b with
      | .str _, .str _ => both | .str _, _ => one | _, .str _ => one | _, _ => neither) =
    (match a, b with
      | .str _, .str _ => both | .str _, _ => one | _, .str _ => one | _, _ => neither) := by
  cases a <;> cases b <;> rfl

/-- **One comparison link ignores the shift**: equality is injective in it (`beq_shift`), and the ordering
    comparisons read kinds, numbers and descriptions, none of which names an address. -/
theorem applyComparison_shift (op : ComparisonOp) (l r : Expr) (σ : Site) (a b : Result) :
    applyComparison op l r (shiftResult σ a) (shiftResult σ b) = applyComparison op l r a b := by
  unfold applyComparison
  split
  · simp only [resultValueEq, HeapInsertionConsumerExits.beq_shift]
  · simp only [resultValueEq, HeapInsertionConsumerExits.beq_shift]
  · rw [requireNumericComparisonOperand_shift, requireNumericComparisonOperand_shift]
    exact stringCases_shift σ a b _ _ _

/-! ## 2. The kit: computations that ignore the state -/

/-- A computation that returns the same outcome from every state and preserves its entry state. -/
def Const {α : Type} (m : EvalM α) (o : Except Error α) : Prop := ∀ s, m.runState s = (o, s)

theorem const_pure {α : Type} (a : α) : Const (pure a : EvalM α) (.ok a) := fun _ => rfl

theorem const_error {α : Type} (e : Error) : Const (EvalM.error e : EvalM α) (.error e) := fun _ => rfl

theorem const_bind_ok {α β : Type} {m : EvalM α} {k : α → EvalM β} {a : α} {o : Except Error β}
    (hm : Const m (.ok a)) (hk : Const (k a) o) : Const (m >>= k) o := by
  intro s
  rw [EvalM.bind_runState, hm s]
  exact hk s

theorem const_bind_error {α β : Type} {m : EvalM α} {k : α → EvalM β} {e : Error}
    (hm : Const m (.error e)) : Const (m >>= k) (.error e) := by
  intro s
  rw [EvalM.bind_runState, hm s]

theorem const_withCtx {α : Type} (c : String) {m : EvalM α} {o : Except Error α} (hm : Const m o)
    (hinc : o ≠ .error .fuelExhausted) :
    Const (withCtx c m) (match o with | .ok a => .ok a | .error e => .error (Error.withContext c e)) := by
  intro s
  unfold withCtx
  rw [EvalM.bind_runState, HeapInsertionBinderExits.evalAttempt_run, hm s]
  cases o with
  | ok a => rfl
  | error e =>
    have : (Except.error e : Except Error α).isIncomplete = false :=
      HeapInsertionBinderExits.isIncomplete_eq_false hinc
    simp only [this, Bool.false_eq_true, ↓reduceIte]
    rfl

/-- A state-blind computation run on both sides is its own simulation over private paths, records unchanged. -/
theorem pathSim_const {α : Type} {G : List PathCell → EvalState → Prop} (ι : Insertion) {m : EvalM α}
    {o : Except Error α} (hm : Const m o) : PathSim G G ι id m m := by
  intro S s hs
  rw [hm, hm]
  exact ⟨Iff.rfl, fun _ => ⟨S, Grows.refl _ _, Nat.le_refl _, hs, by cases o <;> rfl⟩⟩

theorem requireNumericComparisonOperand_const (op : ComparisonOp) (side : String) (v : Result) :
    ∃ o, o ≠ .error .fuelExhausted ∧ Const (requireNumericComparisonOperand op side v) o := by
  unfold requireNumericComparisonOperand requireNumericScalarOperandOf
  cases v.asInt? with
  | some n => exact ⟨.ok n, nofun, const_pure n⟩
  | none =>
    refine ⟨.error (Error.typeMismatch _), fun h => ?_, const_error _⟩
    injection h with h
    cases h

theorem applyComparison_const (op : ComparisonOp) (l r : Expr) (a b : Result) :
    ∃ o, Const (applyComparison op l r a b) o := by
  unfold applyComparison
  split
  · exact ⟨_, const_pure _⟩
  · exact ⟨_, const_pure _⟩
  · split
    · exact ⟨_, const_error _⟩
    · exact ⟨_, const_error _⟩
    · exact ⟨_, const_error _⟩
    · obtain ⟨oa, hna, ha⟩ := requireNumericComparisonOperand_const op "left" _
      obtain ⟨ob, hnb, hb⟩ := requireNumericComparisonOperand_const op "right" _
      cases oa with
      | error e => exact ⟨_, const_bind_error (const_withCtx _ ha hna)⟩
      | ok x =>
        cases ob with
        | error e => exact ⟨_, const_bind_ok (const_withCtx _ ha hna) (const_bind_error (const_withCtx _ hb hnb))⟩
        | ok y =>
          exact ⟨_, const_bind_ok (const_withCtx _ ha hna)
            (const_bind_ok (const_withCtx _ hb hnb) (const_pure _))⟩

/-- A state-blind computation's outcome is its outcome from any one state. -/
theorem const_canonical {α : Type} {m : EvalM α} (h : ∃ o, Const m o) : Const m ((m.runState EvalState.empty).1) := by
  obtain ⟨o, hm⟩ := h
  rw [hm EvalState.empty]
  exact hm

/-- A comparison is no receiver head: its static resolution answers no algorithm, from every state, touching
    nothing (`resolveAlg` refuses it as `notAnAlgorithm`, the absence report). -/
theorem resolveDotReceiver_comparison (first : Expr) (links : List ComparisonLink) (ctx : EvalCtx) :
    Const (evalUnbounded (.resolveDotReceiver? (.comparison first links) ctx)) (.ok none) := by
  intro s
  have halg : (evalUnbounded (.resolveAlg (.comparison first links) ctx)).runState s =
      (.error (.notAnAlgorithm "comparison expression"), s) := by
    rw [production_eq_step_or_entry]
    rfl
  have hstep : (evalStep evalUnbounded (.resolveDotReceiver? (.comparison first links) ctx)).runState s =
      (.ok none, s) := by
    show (EvalBody.resolveDotReceiver? evalUnbounded (.comparison first links) ctx).runState s = _
    simp only [EvalBody.resolveDotReceiver?, EvalM.bind_runState, HeapInsertionBinderExits.evalAttempt_run,
      EvalRec.resolveAlg, halg]
    rfl
  rw [production_eq_step_or_entry, hstep]
  rfl

/-! ## 3. The callers' bodies for every pair of recursive answers (uniform premises) -/

/-- The head of the run value: a root algorithm's zero-argument demand output, any other expression's value. -/
def runHead (rec : EvalRec) (e : Expr) (ctx : EvalCtx) (env : ValEnv) : EvalM CountedResult :=
  match e with
  | .algorithmExpr a => rec (.evalZeroArgumentDemandOutputCounted (wireToCaller ctx a) ctx env)
  | _ => rec (.evalCounted e ctx env)

/-- `EvalBody.evalRunValue` is its head, then the top-level materialization. -/
theorem evalStep_runValue (rec : EvalRec) (e : Expr) (ctx : EvalCtx) (env : ValEnv) :
    evalStep rec (.evalRunValue e ctx env) =
      (Prod.fst <$> runHead rec e ctx env) >>= fun v => materializeVia rec.demandNeedRecursive v := by
  cases e <;> rfl

/-- The `atoms` arm of `EvalBody.applyBuiltinCounted`. -/
theorem evalStep_atoms (rec : EvalRec) (a : ResolvedArgumentAlgorithm) (ctx : EvalCtx) (env : ValEnv) :
    evalStep rec (.applyBuiltinCounted .atomsBuiltin [a] ctx env) =
      withNestedMissingOutput (do
        let r <- rec.evalArgumentValue a ctx env
        if let .argView _ := r then
          .error (Error.typeMismatch (argumentViewUnsupportedMessage "atoms"))
        let r <- materializeVia rec.demandNeedRecursive r
        pure (makeCollectionListResult ((Result.languageAtoms r).map Result.atom))) :=
  rfl

section Uniform

variable {ι : Insertion} {recp reco : EvalRec} (hdem : DemandsUnrecorded ι recp reco)
  {G : List PathCell → EvalState → Prop} (hG : Stable ι G)
include hdem hG

/-- **A top-level materialization** (`materializeVia` with its default EMPTY path): `pathSim_materializeVia` on the
    stable domain. -/
theorem pathSim_materialize (w : Result) :
    PathSim G G ι (shiftResult ι.site) (materializeVia recp.demandNeedRecursive (shiftResult ι.site w))
      (materializeVia reco.demandNeedRecursive w) :=
  pathSim_materializeVia hdem hG w []

/-- Every item materialized at the top level, in order (`contains`, `distinct`). -/
theorem pathSim_materializeItems (items : List Result) :
    PathSim G G ι (List.map (shiftResult ι.site))
      ((items.map (shiftResult ι.site)).mapM (fun value => materializeVia recp.demandNeedRecursive value))
      (items.mapM (fun value => materializeVia reco.demandNeedRecursive value)) :=
  pathSim_mapM (shiftResult ι.site) _ _ items (fun x _ => pathSim_materialize hdem hG x)

/-- **EVALUATOR EQUALITY, one link** (`EvalBody.evalComparisonLinksCounted` on `link :: rest`): the operand's value
    (`hop`, a request from `D`); for `==` and `!=` both sides materialized at the top level, the left one first; the
    comparison, which ignores the shift; then the rest of the chain at the right value (`hrest`, a request from the
    stable domain). -/
theorem pathSim_links_cons (pe : Expr) (prev : Result) (holds : Bool) (link : ComparisonLink)
    (rest : List ComparisonLink) (ctx : EvalCtx) (env : ValEnv) {D : List PathCell → EvalState → Prop}
    (hop : PathSim D G ι (shiftCounted ι.site)
      (recp (shiftCall ι.site (.evalCounted link.operand ctx env))) (reco (.evalCounted link.operand ctx env)))
    (hrest : ∀ v b, PathSim G G ι (shiftCounted ι.site)
      (recp (shiftCall ι.site (.evalComparisonLinksCounted link.operand v b rest ctx env)))
      (reco (.evalComparisonLinksCounted link.operand v b rest ctx env))) :
    PathSim D G ι (shiftCounted ι.site)
      (evalStep recp (shiftCall ι.site (.evalComparisonLinksCounted pe prev holds (link :: rest) ctx env)))
      (evalStep reco (.evalComparisonLinksCounted pe prev holds (link :: rest) ctx env)) := by
  rcases link with ⟨op, operand⟩
  have hnext : PathSim D G ι (shiftResult ι.site)
      (recp.eval operand (shiftCtx ι.site ctx) (shiftValEnv ι.site env)) (reco.eval operand ctx env) :=
    hop.bind (fun out => pathSim_pure (fun _ _ h => h) ι (shiftResult ι.site) out.1)
  show PathSim D G ι _ (EvalBody.evalComparisonLinksCounted recp pe (shiftResult ι.site prev) holds
    (⟨op, operand⟩ :: rest) (shiftCtx ι.site ctx) (shiftValEnv ι.site env)) _
  unfold EvalBody.evalComparisonLinksCounted
  refine hnext.bind (fun next => ?_)
  have hfin : ∀ l r, PathSim G G ι (shiftCounted ι.site)
      (applyComparison op pe operand (shiftResult ι.site l) (shiftResult ι.site r) >>= fun linkHolds =>
        recp.evalComparisonLinksCounted operand (shiftResult ι.site r) (holds && linkHolds) rest (shiftCtx ι.site ctx)
          (shiftValEnv ι.site env))
      (applyComparison op pe operand l r >>= fun linkHolds =>
        reco.evalComparisonLinksCounted operand r (holds && linkHolds) rest ctx env) := by
    intro l r
    rw [applyComparison_shift]
    obtain ⟨o, ho⟩ := applyComparison_const op pe operand l r
    exact (pathSim_const ι ho).bind (fun b => hrest r (holds && b))
  have hwhole : PathSim G G ι (shiftCounted ι.site)
      (materializeVia recp.demandNeedRecursive (shiftResult ι.site prev) >>= fun left =>
        materializeVia recp.demandNeedRecursive (shiftResult ι.site next) >>= fun right =>
          applyComparison op pe operand left right >>= fun linkHolds =>
            recp.evalComparisonLinksCounted operand right (holds && linkHolds) rest (shiftCtx ι.site ctx)
              (shiftValEnv ι.site env))
      (materializeVia reco.demandNeedRecursive prev >>= fun left =>
        materializeVia reco.demandNeedRecursive next >>= fun right =>
          applyComparison op pe operand left right >>= fun linkHolds =>
            reco.evalComparisonLinksCounted operand right (holds && linkHolds) rest ctx env) :=
    (pathSim_materialize hdem hG prev).bind fun left => (pathSim_materialize hdem hG next).bind fun right =>
      hfin left right
  cases op
  case eq => exact hwhole
  case ne => exact hwhole
  all_goals exact hfin prev next

omit hdem hG in
/-- The end of a chain: the verdict so far, which names no address. -/
theorem pathSim_links_nil (pe : Expr) (prev : Result) (holds : Bool) (ctx : EvalCtx) (env : ValEnv) :
    PathSim G G ι (shiftCounted ι.site)
      (evalStep recp (shiftCall ι.site (.evalComparisonLinksCounted pe prev holds [] ctx env)))
      (evalStep reco (.evalComparisonLinksCounted pe prev holds [] ctx env)) :=
  pathSim_pure_eq (fun _ _ h => h) ι rfl

/-- **`atoms`**: the argument's value (`harg`, a request from `D`); an argument view refused on both sides; any
    other value materialized at the top level; the numbers collected, which name no address. -/
theorem pathSim_atoms (a : ResolvedArgumentAlgorithm) (ctx : EvalCtx) (env : ValEnv)
    {D : List PathCell → EvalState → Prop}
    (harg : PathSim D G ι (shiftCounted ι.site)
      (recp (shiftCall ι.site (.evalArgumentValueCounted a ctx env))) (reco (.evalArgumentValueCounted a ctx env))) :
    PathSim D G ι (shiftCounted ι.site)
      (evalStep recp (shiftCall ι.site (.applyBuiltinCounted .atomsBuiltin [a] ctx env)))
      (evalStep reco (.applyBuiltinCounted .atomsBuiltin [a] ctx env)) := by
  show PathSim D G ι _ (evalStep recp (.applyBuiltinCounted .atomsBuiltin [shiftArgument ι.site a]
    (shiftCtx ι.site ctx) (shiftValEnv ι.site env))) _
  rw [evalStep_atoms, evalStep_atoms]
  refine PathSim.nested ?_
  have hval : PathSim D G ι (shiftResult ι.site)
      (recp.evalArgumentValue (shiftArgument ι.site a) (shiftCtx ι.site ctx) (shiftValEnv ι.site env))
      (reco.evalArgumentValue a ctx env) :=
    harg.bind (fun out => pathSim_pure (fun _ _ h => h) ι (shiftResult ι.site) out.1)
  refine hval.bind (fun r => ?_)
  have htail : ∀ r : Result, PathSim G G ι (shiftCounted ι.site)
      (materializeVia recp.demandNeedRecursive (shiftResult ι.site r) >>= fun r =>
        pure (makeCollectionListResult ((Result.languageAtoms r).map Result.atom)))
      (materializeVia reco.demandNeedRecursive r >>= fun r =>
        pure (makeCollectionListResult ((Result.languageAtoms r).map Result.atom))) := fun r =>
    (pathSim_materialize hdem hG r).bind fun r' => pathSim_pure_eq (fun _ _ h => h) ι (by
      rw [languageAtoms_shift, ← HeapInsertionConsumerExits.makeCollectionListResult_shift, List.map_map]
      rfl)
  cases r with
  | argView x => exact pathSim_error (fun _ _ h => h) ι _ _
  | atom x => exact htail (.atom x)
  | str x => exact htail (.str x)
  | bool x => exact htail (.bool x)
  | callRef x => exact htail (.callRef x)
  | deferred x => exact htail (.deferred x)
  | pendingList x => exact htail (.pendingList x)
  | sequenceValue x => exact htail (.sequenceValue x)
  | listValue x => exact htail (.listValue x)

/-- **THE RUN VALUE** (`EvalBody.evalRunValue`): the head (`hhead`, the root's zero-argument demand output or the
    expression's value, a request from `D`), then the top-level materialization. -/
theorem pathSim_runValue (e : Expr) (ctx : EvalCtx) (env : ValEnv) {D : List PathCell → EvalState → Prop}
    (hhead : PathSim D G ι (shiftCounted ι.site)
      (runHead recp e (shiftCtx ι.site ctx) (shiftValEnv ι.site env)) (runHead reco e ctx env)) :
    PathSim D G ι (shiftResult ι.site)
      (evalStep recp (shiftCall ι.site (.evalRunValue e ctx env))) (evalStep reco (.evalRunValue e ctx env)) := by
  show PathSim D G ι _ (evalStep recp (.evalRunValue e (shiftCtx ι.site ctx) (shiftValEnv ι.site env))) _
  rw [evalStep_runValue, evalStep_runValue]
  exact (hhead.map (kp := Prod.fst) (ko := Prod.fst) (g := shiftResult ι.site) (fun _ => rfl)).bind
    (fun v => pathSim_materialize hdem hG v)

omit hdem hG in
/-- `contains`'s searched value, read from the shifted controls: the shifted value, or the same refusal. -/
theorem pathSim_expectValue (b : Builtin) (ds : List SequenceBuiltinSuffixArgDescriptor)
    (args : List PreparedSequenceBuiltinSuffixArg) (index : Nat) :
    PathSim G G ι (shiftResult ι.site)
      (expectPreparedSequenceBuiltinValueSuffixArg b ds (args.map (shiftSuffix ι.site)) index)
      (expectPreparedSequenceBuiltinValueSuffixArg b ds args index) := by
  have herr : ∀ e, PathSim G G ι (shiftResult ι.site) (EvalM.error e : EvalM Result) (EvalM.error e) :=
    fun e => pathSim_error (fun _ _ h => h) ι _ e
  unfold expectPreparedSequenceBuiltinValueSuffixArg expectPreparedSequenceBuiltinSuffixArgAt
  rw [List.length_map, ← List.map_drop]
  by_cases hlen : (ds.length != args.length) = true
  · rw [ite_eq_left hlen, ite_eq_left hlen]
    exact herr _
  · rw [ite_eq_right hlen, ite_eq_right hlen]
    cases List.drop index ds with
    | nil => cases List.drop index args <;> exact herr _
    | cons d ds' =>
      cases List.drop index args with
      | nil => exact herr _
      | cons a as =>
        dsimp only [List.map]
        by_cases hk : d.kind = .value
        · rw [ite_eq_left hk, ite_eq_left hk]
          cases a with
          | value v => exact pathSim_pure (fun _ _ h => h) ι _ v
          | algorithm _ => exact herr _
          | needAlgorithm _ => exact herr _
          | wholeNumber _ => exact herr _
          | deferred _ => exact herr _
        · rw [ite_eq_right hk, ite_eq_right hk]
          exact herr _

/-- **`contains` AND `distinct`, the consumer on EVERY exit** (`EvalBody.applyBuiltinCountedSequence`): the binder's
    answer (`hbind`, a request from `D`); an argument view is read by its own request (`hview`); a retained slice and
    a pending list are refused on both sides; on the ordinary alternative `contains` reads its searched value, then
    materializes every item and the searched value at the top level, and `distinct` materializes every item; equality
    of the materialized values ignores the shift. -/
theorem pathSim_consumer_materializing (b : Builtin) (hb : b = .containsBuiltin ∨ b = .distinctBuiltin)
    (metadata : SequenceBuiltinMetadata) (args : List ResolvedArgumentAlgorithm) (ctx : EvalCtx) (env : ValEnv)
    {D : List PathCell → EvalState → Prop}
    (hbind : PathSim D G ι (shiftBound ι.site)
      (recp (shiftCall ι.site (.bindSequenceBuiltinArguments b metadata args ctx env)))
      (reco (.bindSequenceBuiltinArguments b metadata args ctx env)))
    (hview : ∀ a, PathSim G G ι (shiftCounted ι.site)
      (recp (shiftCall ι.site (.evalArgumentViewBuiltin b a))) (reco (.evalArgumentViewBuiltin b a))) :
    PathSim D G ι (shiftCounted ι.site)
      (evalStep recp (shiftCall ι.site (.applyBuiltinCountedSequence b metadata args ctx env)))
      (evalStep reco (.applyBuiltinCountedSequence b metadata args ctx env)) := by
  show PathSim D G ι _ (EvalBody.applyBuiltinCountedSequence recp b metadata (args.map (shiftArgument ι.site))
    (shiftCtx ι.site ctx) (shiftValEnv ι.site env)) (EvalBody.applyBuiltinCountedSequence reco b metadata args ctx env)
  have herr : ∀ e, PathSim G G ι (shiftCounted ι.site) (EvalM.error e : EvalM CountedResult) (EvalM.error e) :=
    fun e => pathSim_error (fun _ _ h => h) ι _ e
  unfold EvalBody.applyBuiltinCountedSequence
  refine hbind.bind (fun r => ?_)
  cases r with
  | argumentView a => exact hview a
  | retainedSlice slice controls =>
    rcases hb with rfl | rfl
    all_goals
      simp only [shiftBound]
      exact herr _
  | pendingCandidates cs controls =>
    rcases hb with rfl | rfl
    all_goals
      simp only [shiftBound, List.length_map]
      exact herr _
  | ordinary input controls =>
    rcases hb with rfl | rfl
    · simp only [shiftBound]
      refine (pathSim_expectValue _ _ controls 0).bind (fun searched => ?_)
      refine (pathSim_materializeItems hdem hG input.items).bind (fun items => ?_)
      refine (pathSim_materialize hdem hG searched).bind (fun x => ?_)
      exact pathSim_pure_eq (fun _ _ h => h) ι
        (by simp only [List.any_map, Function.comp_def, HeapInsertionConsumerExits.beq_shift]; rfl)
    · simp only [shiftBound]
      refine (pathSim_materializeItems hdem hG input.items).bind (fun items => ?_)
      exact pathSim_pure_eq (fun _ _ h => h) ι
        (by rw [HeapInsertionConsumerExits.dedupList_map_shift, HeapInsertionConsumerExits.makeCollectionListResult_shift])

end Uniform

/-! ## 4. The callers' bodies at their actual entries (state-local premises) -/

section AtEntries

open KatLang.HeapInsertionPrivatePathsAt (Step ReplyAt unchanged)
open KatLang.HeapInsertionPrivatePathsRun (Nested viaWith asStep replyAt_production)

variable {ι : Insertion}

/-- A step over the production evaluator's bodies is a step of the production calls (`replyAt_production`). -/
def Step.production {c c' : EvalCall} {f : c.Ret → c'.Ret}
    (m : Step ι f (evalStep evalUnbounded c') (evalStep evalUnbounded c)) :
    Step ι f (evalUnbounded c') (evalUnbounded c) where
  needs := m.needs
  sound K S s h := replyAt_production (m.sound K S s h)

/-- A state-blind computation run on both sides: no recursive premise. -/
def constStep {α : Type} {m : EvalM α} {o : Except Error α} (hm : Const m o) : Step ι id m m where
  needs K S s := PathsFrame ι S s ∧ ∀ a, o = .ok a → K a S s
  sound K S s h := by
    unfold ReplyAt
    dsimp only
    rw [hm s, hm (embedPaths ι S s)]
    refine ⟨Iff.rfl, fun _ => ⟨S, Grows.refl _ _, Nat.le_refl _, h.1, by cases o <;> rfl, fun a ha => h.2 a ha⟩⟩

/-- One comparison of a link, on the shifted operands: no recursive premise. -/
def applyStep (op : ComparisonOp) (l r : Expr) (a b : Result) :
    Step ι id (applyComparison op l r (shiftResult ι.site a) (shiftResult ι.site b)) (applyComparison op l r a b) :=
  (constStep (const_canonical (applyComparison_const op l r a b))).congr (applyComparison_shift op l r ι.site a b)
    rfl

variable {recp reco : EvalRec}

/-- A top-level materialization along `N` (`HeapInsertionPrivatePathsRun.viaWith` with the EMPTY path). -/
def topVia (N : Nested ι recp reco) (w : Result) :
    Step ι (shiftResult ι.site) (materializeVia recp.demandNeedRecursive (shiftResult ι.site w))
      (materializeVia reco.demandNeedRecursive w) :=
  viaWith recp reco N w []

/-- Every item materialized at the top level, in order, along `N`. -/
def itemsLoop (N : Nested ι recp reco) : (xs acc : List Result) → Step ι (List.map (shiftResult ι.site))
    (List.mapM.loop (fun value => materializeVia recp.demandNeedRecursive value) (xs.map (shiftResult ι.site))
      (acc.map (shiftResult ι.site)))
    (List.mapM.loop (fun value => materializeVia reco.demandNeedRecursive value) xs acc)
  | [], acc => unchanged acc.reverse _ (List.map_reverse ..).symm
  | x :: rest, acc => (topVia N x).bind (fun w => itemsLoop N rest (w :: acc))

/-- **EVALUATOR EQUALITY, one link, at its entries.** The operand's value is a recursive request; for `==` and `!=`
    both values are materialized along `N`; the comparison needs nothing; the rest of the chain is `rest`. The plan
    side's contexts are arbitrary (`ctxp`, `envp`): the `.Algorithm` receiver read runs the same contexts on both
    sides. -/
def linksCons (N : Nested ι recp reco) (pe : Expr) (prev : Result) (holds : Bool) (op : ComparisonOp)
    (operand : Expr) (rest : List ComparisonLink) (ctxp ctxo : EvalCtx) (envp envo : ValEnv)
    (restStep : ∀ v b, Step ι (shiftCounted ι.site)
      (recp (.evalComparisonLinksCounted operand (shiftResult ι.site v) b rest ctxp envp))
      (reco (.evalComparisonLinksCounted operand v b rest ctxo envo))) :
    Step ι (shiftCounted ι.site)
      (EvalBody.evalComparisonLinksCounted recp pe (shiftResult ι.site prev) holds (⟨op, operand⟩ :: rest) ctxp envp)
      (EvalBody.evalComparisonLinksCounted reco pe prev holds (⟨op, operand⟩ :: rest) ctxo envo) := by
  have head : Step ι (shiftResult ι.site) (recp.eval operand ctxp envp) (reco.eval operand ctxo envo) :=
    (asStep (shiftCounted ι.site) (recp (.evalCounted operand ctxp envp)) (reco (.evalCounted operand ctxo envo))).map
      Prod.fst Prod.fst (fun _ => rfl)
  unfold EvalBody.evalComparisonLinksCounted
  refine head.bind (fun next => ?_)
  have finish : ∀ l r, Step ι (shiftCounted ι.site)
      (applyComparison op pe operand (shiftResult ι.site l) (shiftResult ι.site r) >>= fun linkHolds =>
        recp.evalComparisonLinksCounted operand (shiftResult ι.site r) (holds && linkHolds) rest ctxp envp)
      (applyComparison op pe operand l r >>= fun linkHolds =>
        reco.evalComparisonLinksCounted operand r (holds && linkHolds) rest ctxo envo) := fun l r =>
    (applyStep op pe operand l r).bind (fun b => restStep r (holds && b))
  have whole : Step ι (shiftCounted ι.site)
      (materializeVia recp.demandNeedRecursive (shiftResult ι.site prev) >>= fun left =>
        materializeVia recp.demandNeedRecursive (shiftResult ι.site next) >>= fun right =>
          applyComparison op pe operand left right >>= fun linkHolds =>
            recp.evalComparisonLinksCounted operand right (holds && linkHolds) rest ctxp envp)
      (materializeVia reco.demandNeedRecursive prev >>= fun left =>
        materializeVia reco.demandNeedRecursive next >>= fun right =>
          applyComparison op pe operand left right >>= fun linkHolds =>
            reco.evalComparisonLinksCounted operand right (holds && linkHolds) rest ctxo envo) :=
    (topVia N prev).bind fun left => (topVia N next).bind fun right => finish left right
  cases op
  case eq => exact whole
  case ne => exact whole
  all_goals exact finish prev next

/-- A comparison chain: its first operand's value, a recursive request, then its links. -/
def comparisonCounted (first : Expr) (links : List ComparisonLink) (ctxp ctxo : EvalCtx) (envp envo : ValEnv)
    (linksStep : ∀ v, Step ι (shiftCounted ι.site)
      (recp (.evalComparisonLinksCounted first (shiftResult ι.site v) true links ctxp envp))
      (reco (.evalComparisonLinksCounted first v true links ctxo envo))) :
    Step ι (shiftCounted ι.site) (EvalBody.evalComparisonCounted recp first links ctxp envp)
      (EvalBody.evalComparisonCounted reco first links ctxo envo) :=
  ((asStep (shiftCounted ι.site) (recp (.evalCounted first ctxp envp)) (reco (.evalCounted first ctxo envo))).map
    Prod.fst Prod.fst (fun _ => rfl)).bind linksStep

/-- **`atoms` at its entries**: the argument's value a recursive request; the materialization along `N`. -/
def atomsStep (N : Nested ι recp reco) (a : ResolvedArgumentAlgorithm) (ctx : EvalCtx) (env : ValEnv) :
    Step ι (shiftCounted ι.site) (evalStep recp (shiftCall ι.site (.applyBuiltinCounted .atomsBuiltin [a] ctx env)))
      (evalStep reco (.applyBuiltinCounted .atomsBuiltin [a] ctx env)) := by
  have hval : Step ι (shiftResult ι.site)
      (recp.evalArgumentValue (shiftArgument ι.site a) (shiftCtx ι.site ctx) (shiftValEnv ι.site env))
      (reco.evalArgumentValue a ctx env) :=
    (asStep (shiftCounted ι.site) (recp (shiftCall ι.site (.evalArgumentValueCounted a ctx env)))
      (reco (.evalArgumentValueCounted a ctx env))).map Prod.fst Prod.fst (fun _ => rfl)
  have htail : ∀ r : Result, Step ι (shiftCounted ι.site)
      (materializeVia recp.demandNeedRecursive (shiftResult ι.site r) >>= fun r =>
        pure (makeCollectionListResult ((Result.languageAtoms r).map Result.atom)))
      (materializeVia reco.demandNeedRecursive r >>= fun r =>
        pure (makeCollectionListResult ((Result.languageAtoms r).map Result.atom))) := fun r =>
    (topVia N r).bind fun r' => unchanged _ _ (by
      rw [languageAtoms_shift, ← HeapInsertionConsumerExits.makeCollectionListResult_shift, List.map_map]
      rfl)
  show Step ι _ (evalStep recp (.applyBuiltinCounted .atomsBuiltin [shiftArgument ι.site a]
    (shiftCtx ι.site ctx) (shiftValEnv ι.site env))) _
  rw [evalStep_atoms, evalStep_atoms]
  refine Step.nested (hval.bind (fun r => ?_))
  cases r with
  | argView x => exact HeapInsertionPrivatePathsAt.failure _
  | atom x => exact htail (.atom x)
  | str x => exact htail (.str x)
  | bool x => exact htail (.bool x)
  | callRef x => exact htail (.callRef x)
  | deferred x => exact htail (.deferred x)
  | pendingList x => exact htail (.pendingList x)
  | sequenceValue x => exact htail (.sequenceValue x)
  | listValue x => exact htail (.listValue x)

/-- **The run value at its entries**: the head a recursive request; the materialization along `N`. -/
def runValueStep (N : Nested ι recp reco) (e : Expr) (ctx : EvalCtx) (env : ValEnv) :
    Step ι (shiftResult ι.site) (evalStep recp (shiftCall ι.site (.evalRunValue e ctx env)))
      (evalStep reco (.evalRunValue e ctx env)) := by
  show Step ι _ (evalStep recp (.evalRunValue e (shiftCtx ι.site ctx) (shiftValEnv ι.site env))) _
  rw [evalStep_runValue, evalStep_runValue]
  exact ((asStep (shiftCounted ι.site) (runHead recp e (shiftCtx ι.site ctx) (shiftValEnv ι.site env))
    (runHead reco e ctx env)).map Prod.fst Prod.fst (fun _ => rfl)).bind (fun v => topVia N v)

/-- `contains`'s searched value from the shifted controls: no recursive premise. -/
def expectValueStep (b : Builtin) (ds : List SequenceBuiltinSuffixArgDescriptor)
    (args : List PreparedSequenceBuiltinSuffixArg) (index : Nat) :
    Step ι (shiftResult ι.site) (expectPreparedSequenceBuiltinValueSuffixArg b ds (args.map (shiftSuffix ι.site)) index)
      (expectPreparedSequenceBuiltinValueSuffixArg b ds args index) := by
  unfold expectPreparedSequenceBuiltinValueSuffixArg expectPreparedSequenceBuiltinSuffixArgAt
  rw [List.length_map, ← List.map_drop]
  by_cases hlen : (ds.length != args.length) = true
  · rw [ite_eq_left hlen, ite_eq_left hlen]
    exact HeapInsertionPrivatePathsAt.failure _
  · rw [ite_eq_right hlen, ite_eq_right hlen]
    cases List.drop index ds with
    | nil => cases List.drop index args <;> exact HeapInsertionPrivatePathsAt.failure _
    | cons d ds' =>
      cases List.drop index args with
      | nil => exact HeapInsertionPrivatePathsAt.failure _
      | cons a as =>
        dsimp only [List.map]
        by_cases hk : d.kind = .value
        · rw [ite_eq_left hk, ite_eq_left hk]
          cases a with
          | value v => exact unchanged v _ rfl
          | algorithm _ => exact HeapInsertionPrivatePathsAt.failure _
          | needAlgorithm _ => exact HeapInsertionPrivatePathsAt.failure _
          | wholeNumber _ => exact HeapInsertionPrivatePathsAt.failure _
          | deferred _ => exact HeapInsertionPrivatePathsAt.failure _
        · rw [ite_eq_right hk, ite_eq_right hk]
          exact HeapInsertionPrivatePathsAt.failure _

/-- **`contains` at its entries**: the binder's answer and an argument view's read are recursive requests; a retained
    slice and a pending list are refused; the ordinary alternative materializes every item and the searched value
    along `N`. -/
def containsStep (N : Nested ι recp reco) (metadata : SequenceBuiltinMetadata) (args : List ResolvedArgumentAlgorithm)
    (ctx : EvalCtx) (env : ValEnv) :
    Step ι (shiftCounted ι.site)
      (evalStep recp (shiftCall ι.site (.applyBuiltinCountedSequence .containsBuiltin metadata args ctx env)))
      (evalStep reco (.applyBuiltinCountedSequence .containsBuiltin metadata args ctx env)) := by
  show Step ι _ (EvalBody.applyBuiltinCountedSequence recp .containsBuiltin metadata (args.map (shiftArgument ι.site))
    (shiftCtx ι.site ctx) (shiftValEnv ι.site env)) _
  unfold EvalBody.applyBuiltinCountedSequence
  refine (asStep (shiftBound ι.site)
    (recp (shiftCall ι.site (.bindSequenceBuiltinArguments .containsBuiltin metadata args ctx env)))
    (reco (.bindSequenceBuiltinArguments .containsBuiltin metadata args ctx env))).bind (fun r => ?_)
  cases r with
  | argumentView a => exact asStep _ _ _
  | retainedSlice slice controls =>
    simp only [shiftBound]
    exact HeapInsertionPrivatePathsAt.failure _
  | pendingCandidates cs controls =>
    simp only [shiftBound, List.length_map]
    exact HeapInsertionPrivatePathsAt.failure _
  | ordinary input controls =>
    simp only [shiftBound]
    exact (expectValueStep _ _ controls 0).bind fun searched => (itemsLoop N input.items []).bind fun items =>
      (topVia N searched).bind fun x => unchanged _ _
        (by simp only [List.any_map, Function.comp_def, HeapInsertionConsumerExits.beq_shift]; rfl)

/-- **`distinct` at its entries**: as `contains`, the ordinary alternative materializing every item along `N`. -/
def distinctStep (N : Nested ι recp reco) (metadata : SequenceBuiltinMetadata) (args : List ResolvedArgumentAlgorithm)
    (ctx : EvalCtx) (env : ValEnv) :
    Step ι (shiftCounted ι.site)
      (evalStep recp (shiftCall ι.site (.applyBuiltinCountedSequence .distinctBuiltin metadata args ctx env)))
      (evalStep reco (.applyBuiltinCountedSequence .distinctBuiltin metadata args ctx env)) := by
  show Step ι _ (EvalBody.applyBuiltinCountedSequence recp .distinctBuiltin metadata (args.map (shiftArgument ι.site))
    (shiftCtx ι.site ctx) (shiftValEnv ι.site env)) _
  unfold EvalBody.applyBuiltinCountedSequence
  refine (asStep (shiftBound ι.site)
    (recp (shiftCall ι.site (.bindSequenceBuiltinArguments .distinctBuiltin metadata args ctx env)))
    (reco (.bindSequenceBuiltinArguments .distinctBuiltin metadata args ctx env))).bind (fun r => ?_)
  cases r with
  | argumentView a => exact asStep _ _ _
  | retainedSlice slice controls =>
    simp only [shiftBound]
    exact HeapInsertionPrivatePathsAt.failure _
  | pendingCandidates cs controls =>
    simp only [shiftBound, List.length_map]
    exact HeapInsertionPrivatePathsAt.failure _
  | ordinary input controls =>
    simp only [shiftBound]
    exact (itemsLoop N input.items []).bind fun items => unchanged _ _
      (by rw [HeapInsertionConsumerExits.dedupList_map_shift, HeapInsertionConsumerExits.makeCollectionListResult_shift])

end AtEntries

/-! ## 5. Along production -/

section Production

open KatLang.HeapInsertionPrivatePathsAt (Step ReplyAt unchanged)
open KatLang.HeapInsertionPrivatePathsRun (Nested asStep replyAt_production)

variable {ι : Insertion}

/-- **A comparison chain's links along production**: each link is production's own body, its materializations
    discharged by the chain to depth `k` (`HeapInsertionPrivatePathsRun.Nested.prod`). -/
def prodLinks (k : Nat) (ctxp ctxo : EvalCtx) (envp envo : ValEnv) :
    (links : List ComparisonLink) → (pe : Expr) → (prev : Result) → (holds : Bool) →
    Step ι (shiftCounted ι.site)
      (evalUnbounded (.evalComparisonLinksCounted pe (shiftResult ι.site prev) holds links ctxp envp))
      (evalUnbounded (.evalComparisonLinksCounted pe prev holds links ctxo envo))
  | [], pe, prev, holds =>
    Step.production (c := .evalComparisonLinksCounted pe prev holds [] ctxo envo)
      (c' := .evalComparisonLinksCounted pe (shiftResult ι.site prev) holds [] ctxp envp)
      (unchanged (f := shiftCounted ι.site) (Result.bool holds, 1) (Result.bool holds, 1) rfl)
  | ⟨op, operand⟩ :: rest, pe, prev, holds =>
    Step.production (c := .evalComparisonLinksCounted pe prev holds (⟨op, operand⟩ :: rest) ctxo envo)
      (c' := .evalComparisonLinksCounted pe (shiftResult ι.site prev) holds (⟨op, operand⟩ :: rest) ctxp envp)
      (linksCons (Nested.prod k) pe prev holds op operand rest ctxp ctxo envp envo
        (fun v b => prodLinks k ctxp ctxo envp envo rest operand v b))

/-- **A comparison expression along production**: its counted dispatch and its chain are production's bodies; what
    remains are its operands' values and the chain's foreign replies. -/
def prodComparison (k : Nat) (first : Expr) (links : List ComparisonLink) (ctxp ctxo : EvalCtx) (envp envo : ValEnv) :
    Step ι (shiftCounted ι.site) (evalUnbounded (.evalCounted (.comparison first links) ctxp envp))
      (evalUnbounded (.evalCounted (.comparison first links) ctxo envo)) :=
  Step.production (c := .evalCounted (.comparison first links) ctxo envo)
    (c' := .evalCounted (.comparison first links) ctxp envp)
    (Step.nested (Step.production (c := .evalComparisonCounted first links ctxo envo)
      (c' := .evalComparisonCounted first links ctxp envp)
      (comparisonCounted first links ctxp ctxo envp envo (fun v => prodLinks k ctxp ctxo envp envo links first v true))))

/-- **The `.Algorithm` receiver read of a comparison** (the same call on both sides, as the bridge's `cread` runs it):
    the receiver's static resolution answers no algorithm on both sides, touching nothing
    (`resolveDotReceiver_comparison`); then the comparison along production. The arm of a resolved head is never
    taken; it is a recursive request. -/
def comparisonReceiver (k : Nat) (first : Expr) (links : List ComparisonLink) (ctx : EvalCtx) (env : ValEnv) :
    Step ι (shiftResult ι.site) (invocationReceiverValue (.comparison first links) ctx env)
      (invocationReceiverValue (.comparison first links) ctx env) :=
  (constStep (resolveDotReceiver_comparison first links ctx)).bind fun found =>
    match found with
    | none => Step.nested ((prodComparison k first links ctx ctx env env).map Prod.fst Prod.fst (fun _ => rfl))
    | some t => asStep (shiftResult ι.site) (evalUnbounded (.referenceReceiverValue (.comparison first links) t ctx env))
        (evalUnbounded (.referenceReceiverValue (.comparison first links) t ctx env))

/-! ### The production calls of the five callers -/

theorem links_production_at (k : Nat) (pe : Expr) (prev : Result) (holds : Bool) (links : List ComparisonLink)
    (ctx : EvalCtx) (env : ValEnv) {K : CountedResult → HeapInsertionPrivatePathsAt.Domain} {S : List PathCell}
    {s : EvalState}
    (h : (prodLinks (ι := ι) k (shiftCtx ι.site ctx) ctx (shiftValEnv ι.site env) env links pe prev holds).needs K S s) :
    ReplyAt ι (shiftCounted ι.site)
      (evalUnbounded (shiftCall ι.site (.evalComparisonLinksCounted pe prev holds links ctx env)))
      (evalUnbounded (.evalComparisonLinksCounted pe prev holds links ctx env)) K S s :=
  (prodLinks k (shiftCtx ι.site ctx) ctx (shiftValEnv ι.site env) env links pe prev holds).sound K S s h

theorem atoms_production_at (k : Nat) (a : ResolvedArgumentAlgorithm) (ctx : EvalCtx) (env : ValEnv)
    {K : CountedResult → HeapInsertionPrivatePathsAt.Domain} {S : List PathCell} {s : EvalState}
    (h : (atomsStep (ι := ι) (Nested.prod k) a ctx env).needs K S s) :
    ReplyAt ι (shiftCounted ι.site) (evalUnbounded (shiftCall ι.site (.applyBuiltinCounted .atomsBuiltin [a] ctx env)))
      (evalUnbounded (.applyBuiltinCounted .atomsBuiltin [a] ctx env)) K S s :=
  replyAt_production ((atomsStep (Nested.prod k) a ctx env).sound K S s h)

theorem contains_production_at (k : Nat) (metadata : SequenceBuiltinMetadata) (args : List ResolvedArgumentAlgorithm)
    (ctx : EvalCtx) (env : ValEnv) {K : CountedResult → HeapInsertionPrivatePathsAt.Domain} {S : List PathCell}
    {s : EvalState} (h : (containsStep (ι := ι) (Nested.prod k) metadata args ctx env).needs K S s) :
    ReplyAt ι (shiftCounted ι.site)
      (evalUnbounded (shiftCall ι.site (.applyBuiltinCountedSequence .containsBuiltin metadata args ctx env)))
      (evalUnbounded (.applyBuiltinCountedSequence .containsBuiltin metadata args ctx env)) K S s :=
  replyAt_production ((containsStep (Nested.prod k) metadata args ctx env).sound K S s h)

theorem distinct_production_at (k : Nat) (metadata : SequenceBuiltinMetadata) (args : List ResolvedArgumentAlgorithm)
    (ctx : EvalCtx) (env : ValEnv) {K : CountedResult → HeapInsertionPrivatePathsAt.Domain} {S : List PathCell}
    {s : EvalState} (h : (distinctStep (ι := ι) (Nested.prod k) metadata args ctx env).needs K S s) :
    ReplyAt ι (shiftCounted ι.site)
      (evalUnbounded (shiftCall ι.site (.applyBuiltinCountedSequence .distinctBuiltin metadata args ctx env)))
      (evalUnbounded (.applyBuiltinCountedSequence .distinctBuiltin metadata args ctx env)) K S s :=
  replyAt_production ((distinctStep (Nested.prod k) metadata args ctx env).sound K S s h)

theorem runValue_production_at (k : Nat) (e : Expr) (ctx : EvalCtx) (env : ValEnv)
    {K : Result → HeapInsertionPrivatePathsAt.Domain} {S : List PathCell} {s : EvalState}
    (h : (runValueStep (ι := ι) (Nested.prod k) e ctx env).needs K S s) :
    ReplyAt ι (shiftResult ι.site) (evalUnbounded (shiftCall ι.site (.evalRunValue e ctx env)))
      (evalUnbounded (.evalRunValue e ctx env)) K S s :=
  replyAt_production ((runValueStep (Nested.prod k) e ctx env).sound K S s h)

end Production

/-! ## 6. The `.Algorithm` tail on a receiver value that is no call reference -/

section RefusedTail

open KatLang.PlanAlgorithmBridge (After KeepsOn Unrecorded PlanCallees planInsertion receiverMemo algorithmProduction
  finalInsertion)
open KatLang.HeapInsertionPrivatePathsBridge (InsertedPathsAt)
open KatLang.AddressInvariant (Inv)
open KatLang.FiniteLoopSurface (OkSat okSat_bind_of okSat_nested ScalarValue scalarRow_scalar)

/-- A receiver value that is no call reference: what `.Algorithm` rejects by kind (`decodeCallRef`). -/
def NotCallRef (v : Result) : Prop := ∀ c, v ≠ .callRef c

theorem notCallRef_shift (σ : Site) {v : Result} (h : NotCallRef v) : NotCallRef (shiftResult σ v) := by
  intro c hc
  cases v <;> (try exact h _ rfl) <;> simp [shiftResult] at hc

theorem algorithmRequiresCallReferenceMessage_shift (σ : Site) (v : Result) :
    algorithmRequiresCallReferenceMessage (shiftResult σ v) = algorithmRequiresCallReferenceMessage v := by
  unfold algorithmRequiresCallReferenceMessage
  rw [HeapInsertionPendingCandidates.operandDescription_shift]

/-- **`.Algorithm` refuses a value that is no call reference**: production's run, from any state, is the kind
    rejection at the state it started from. -/
theorem algorithmOfValue_refused_run {v : Result} (hv : NotCallRef v) (argsOpt : Option OutputBundle)
    (ctx : EvalCtx) (env : ValEnv) (s : EvalState) :
    (algorithmOfValue v argsOpt ctx env).runState s =
      (.error (.typeMismatch (algorithmRequiresCallReferenceMessage v)), s) := by
  have hstep : (evalStep evalUnbounded (.algorithmOfValue v argsOpt ctx env)).runState s =
      (.error (.typeMismatch (algorithmRequiresCallReferenceMessage v)), s) := by
    cases v <;> first | exact absurd rfl (hv _) | rfl
  unfold algorithmOfValue
  rw [production_eq_step_or_entry, hstep]
  rfl

/-- **The tail of a refused receiver** (the bridge's `ctail`): wherever the read value is no call reference,
    `.Algorithm` refuses it on both sides with one message, at the state it started from, under the records it
    started with. -/
theorem ctail_refused {P : EvalState → Prop} {G : List PathCell → EvalState → Prop} {ι : Insertion} (v : Result)
    (hv : ∀ t, P t → NotCallRef v) (argsOpt : Option OutputBundle) (ctx : EvalCtx) (env : ValEnv) :
    InsertedPathsAt (fun S t => P t ∧ G S t) G ι shiftCounted
      (algorithmOfValue (shiftResult ι.site v) argsOpt ctx env) (algorithmOfValue v argsOpt ctx env) := by
  intro S t ⟨hP, hG⟩
  have hn := hv t hP
  rw [algorithmOfValue_refused_run hn, algorithmOfValue_refused_run (notCallRef_shift ι.site hn),
    algorithmRequiresCallReferenceMessage_shift]
  exact ⟨Iff.rfl, fun _ => ⟨S, Grows.refl _ _, hG, rfl⟩⟩

/-- **The refused tail keeps the plan cell unrecorded** (the bridge's `ktail`): the refusal touches no state, and the
    receiver read that reached it kept the cell unrecorded (`kread`). -/
theorem ktail_refused {E : EvalState → Prop} {a : Nat} {read : EvalM Result} (kread : KeepsOn E (Unrecorded a) read)
    (v : Result) (hv : ∀ t, After E read v t → NotCallRef v) (argsOpt : Option OutputBundle) (ctx : EvalCtx)
    (env : ValEnv) : KeepsOn (After E read v) (Unrecorded a) (algorithmOfValue v argsOpt ctx env) := by
  intro t ht _
  rw [algorithmOfValue_refused_run (hv t ht)]
  obtain ⟨s, hs, hrun⟩ := ht
  have hk := kread s hs (by rw [hrun]; intro h; cases h)
  rw [hrun] at hk
  exact hk

/-- **The `.Algorithm` bridge over private paths on a refused receiver**: `algorithm_core_bridge_paths` with its
    tail premises `ctail` and `ktail` discharged, wherever every value the receiver read reaches is no call
    reference. What remains is the receiver read's own contract (`cread`, `kread`, `hentry`). -/
theorem algorithm_core_bridge_paths_refused (E : EvalState → Prop) (G : List PathCell → EvalState → Prop)
    (hG : ∀ S t, G S t → PathCells S t) (a : Nat) (shape : NeedPlan.CallShape)
    (receiver fallback : Expr) (x : EvalState) (ca : NeedCell)
    (hedge : shape.callee = .dotMember receiver "Algorithm" fallback none) (hnp : ∀ p, receiver ≠ .param p)
    (ha : x.needs[a]? = some ca) (hshape : NeedPlan.ofSuspension? ca.suspension = some shape)
    (hroute : ca.route = some .algorithm) (hnone : ca.callee = none)
    (hinv : Inv x) (hE : E x)
    (cread : InsertedPathsAt (fun S s => S = [] ∧ E s) G
      (planInsertion x.needs.size a shape.callee shape.caller shape.values .evaluating) shiftResult
      (invocationReceiverValue receiver shape.caller shape.values)
      (invocationReceiverValue receiver shape.caller shape.values))
    (kread : KeepsOn E (Unrecorded a) (invocationReceiverValue receiver shape.caller shape.values))
    (hentry : ∀ v t, After E (invocationReceiverValue receiver shape.caller shape.values) v t → PlanCallees t)
    (hrefused : ∀ v t, After E (invocationReceiverValue receiver shape.caller shape.values) v t → NotCallRef v)
    (hcomp : ProductionCompletes
      (algorithmProduction shape.ctxMsg receiver shape.args shape.caller shape.values) x) :
    ∃ S, Grows x.needs.size [] S ∧
      G S ((algorithmProduction shape.ctxMsg receiver shape.args shape.caller shape.values).runState x).2 ∧
      BridgedPaths (finalInsertion x a shape receiver) S
        ((ordinaryCall productionPlanRoute a shape .algorithm).runState x)
        ((algorithmProduction shape.ctxMsg receiver shape.args shape.caller shape.values).runState x) :=
  HeapInsertionPrivatePathsBridge.algorithm_core_bridge_paths E G hG a shape receiver fallback x ca hedge hnp ha hshape
    hroute hnone hinv hE cread kread hentry
    (fun v => ctail_refused v (hrefused v) (some shape.args) shape.caller shape.values)
    (fun v => ktail_refused kread v (hrefused v) (some shape.args) shape.caller shape.values) hcomp

/-! ### A comparison receiver -/

theorem notCallRef_of_scalar {r : Result} (h : ScalarValue r) : NotCallRef r := by
  rcases h with ⟨n, rfl⟩ | ⟨b, rfl⟩ | ⟨x, rfl⟩ | rfl <;> intro c hc <;> cases hc

/-- A successful comparison receiver read yields a scalar, so `.Algorithm` rejects it from every state. -/
theorem comparison_receiver_refused (first : Expr) (links : List ComparisonLink) (ctx : EvalCtx) (env : ValEnv) :
    OkSat NotCallRef (invocationReceiverValue (.comparison first links) ctx env) := by
  refine okSat_bind_of (Q := fun o => o = none) ?_ ?_
  · intro s o t h
    rw [EvalRec.resolveDotReceiver?, resolveDotReceiver_comparison first links ctx s] at h
    cases h
    rfl
  · intro o ho
    subst ho
    refine okSat_nested (okSat_bind_of (scalarRow_scalar (.comparison first links) rfl ctx env) fun out hout => ?_)
    intro s r t h
    cases h
    exact notCallRef_of_scalar hout.2

/-- **The `.Algorithm` bridge over private paths on a comparison receiver** (`(a == b).Algorithm(…)`): the tail
    premises are discharged outright, since a comparison reads a Boolean. What remains is the receiver read's own
    contract, which `comparisonReceiver` builds along production up to foreign replies. -/
theorem algorithm_core_bridge_paths_comparison (E : EvalState → Prop) (G : List PathCell → EvalState → Prop)
    (hG : ∀ S t, G S t → PathCells S t) (a : Nat) (shape : NeedPlan.CallShape)
    (first : Expr) (links : List ComparisonLink) (fallback : Expr) (x : EvalState) (ca : NeedCell)
    (hedge : shape.callee = .dotMember (.comparison first links) "Algorithm" fallback none)
    (ha : x.needs[a]? = some ca) (hshape : NeedPlan.ofSuspension? ca.suspension = some shape)
    (hroute : ca.route = some .algorithm) (hnone : ca.callee = none)
    (hinv : Inv x) (hE : E x)
    (cread : InsertedPathsAt (fun S s => S = [] ∧ E s) G
      (planInsertion x.needs.size a shape.callee shape.caller shape.values .evaluating) shiftResult
      (invocationReceiverValue (.comparison first links) shape.caller shape.values)
      (invocationReceiverValue (.comparison first links) shape.caller shape.values))
    (kread : KeepsOn E (Unrecorded a) (invocationReceiverValue (.comparison first links) shape.caller shape.values))
    (hentry : ∀ v t, After E (invocationReceiverValue (.comparison first links) shape.caller shape.values) v t →
      PlanCallees t)
    (hcomp : ProductionCompletes
      (algorithmProduction shape.ctxMsg (.comparison first links) shape.args shape.caller shape.values) x) :
    ∃ S, Grows x.needs.size [] S ∧
      G S ((algorithmProduction shape.ctxMsg (.comparison first links) shape.args shape.caller shape.values).runState
        x).2 ∧
      BridgedPaths (finalInsertion x a shape (.comparison first links)) S
        ((ordinaryCall productionPlanRoute a shape .algorithm).runState x)
        ((algorithmProduction shape.ctxMsg (.comparison first links) shape.args shape.caller shape.values).runState
          x) :=
  algorithm_core_bridge_paths_refused E G hG a shape (.comparison first links) fallback x ca hedge
    (fun _ h => Expr.noConfusion h) ha hshape hroute hnone hinv hE cread kread hentry
    (fun _ _ ⟨s, _, hrun⟩ => comparison_receiver_refused first links shape.caller shape.values s _ _ hrun) hcomp

/-! ### The receiver read from its state-local simulation -/

/-- **A receiver read's contract from its state-local simulation** (the bridge's `cread` with no record on entry):
    what the simulation asks of the entry states, its `needs` with no continuation. -/
theorem cread_of_step {E : EvalState → Prop} {ι : Insertion} {m : EvalM Result}
    (st : HeapInsertionPrivatePathsAt.Step ι (shiftResult ι.site) m m)
    (h : ∀ s, E s → st.needs (fun _ _ _ => True) [] s) :
    InsertedPathsAt (fun S s => S = [] ∧ E s) (PathsFrame ι) ι shiftResult m m :=
  HeapInsertionPrivatePathsRun.insertedPathsAt_of_replyAt fun S s ⟨hS, hs⟩ => by
    subst hS
    exact st.sound _ [] s (h s hs)

/-- The receiver's exit frame keeps the plan cell unrecorded. -/
theorem keeps_unrecorded_of_paths_read {E : EvalState → Prop} {ι : Insertion} {m : EvalM Result}
    (read : InsertedPathsAt (fun S s => S = [] ∧ E s) (PathsFrame ι) ι shiftResult m m) :
    KeepsOn E (Unrecorded ι.plan) m := by
  intro s hs hc
  obtain ⟨_, _, frame, _⟩ := (read [] s ⟨rfl, hs⟩).2 hc
  exact frame.1.2.2

/-- At this comparison flight, the receiver's state-local simulation supplies both its read contract and
    the frame at every completed exit. The latter keeps the plan cell unrecorded. The receiver read also
    preserves the flight's `PlanCallees`. Its remaining simulation premises are the replies to operand and
    materializer requests at their reached states and the applications born deeper than `k`. -/
theorem algorithm_core_bridge_paths_comparison_at (k : Nat) (a : Nat)
    (shape : NeedPlan.CallShape) (first : Expr) (links : List ComparisonLink) (fallback : Expr) (x : EvalState)
    (ca : NeedCell) (hedge : shape.callee = .dotMember (.comparison first links) "Algorithm" fallback none)
    (ha : x.needs[a]? = some ca) (hshape : NeedPlan.ofSuspension? ca.suspension = some shape)
    (hroute : ca.route = some .algorithm) (hnone : ca.callee = none)
    (hinv : Inv x) (hplans : PlanCallees x)
    (hneeds : (comparisonReceiver
      (ι := planInsertion x.needs.size a shape.callee shape.caller shape.values .evaluating) k first links
      shape.caller shape.values).needs (fun _ _ _ => True) [] x)
    (hcomp : ProductionCompletes
      (algorithmProduction shape.ctxMsg (.comparison first links) shape.args shape.caller shape.values) x) :
    ∃ S, Grows x.needs.size [] S ∧
      PathsFrame (planInsertion x.needs.size a shape.callee shape.caller shape.values .evaluating) S
        ((algorithmProduction shape.ctxMsg (.comparison first links) shape.args shape.caller shape.values).runState
          x).2 ∧
      BridgedPaths (finalInsertion x a shape (.comparison first links)) S
        ((ordinaryCall productionPlanRoute a shape .algorithm).runState x)
        ((algorithmProduction shape.ctxMsg (.comparison first links) shape.args shape.caller shape.values).runState
          x) := by
  let ι := planInsertion x.needs.size a shape.callee shape.caller shape.values .evaluating
  have read := cread_of_step (E := (· = x)) (comparisonReceiver (ι := ι) k first links shape.caller shape.values)
    (by rintro _ rfl; exact hneeds)
  refine algorithm_core_bridge_paths_comparison (· = x) (PathsFrame ι) (fun _ _ h => h.2) a shape first links
    fallback x ca hedge ha hshape hroute hnone hinv rfl read (keeps_unrecorded_of_paths_read read)
    (HeapInsertionInvariant.tail_entries_planCallees _ _ _ (by rintro _ rfl; exact hplans)) hcomp

end RefusedTail

end KatLang.HeapInsertionPrivatePathsCallers
