import Lean
import KatLang
import KatLangArityLaws.EvaluatorDialogue

open KatLang
open Lean.Order

/-!
# R7: the fuel-indexed evaluator core — monotonicity, fuel laws and the production bridge

`lean/KatLang.lean` § The fuel-indexed evaluator core defines the recursive evaluator as the
functional `evalStep : EvalRec → EvalRec` over the call universe `EvalCall` (one constructor per
recursive evaluator operation plus the `while` round, 82 in all; the 22 derived `EvalRec`
operations forward or project a call's answer without adding a constructor), iterated by
`evalFuel n`, and runs production as the fuel search
`evalUnbounded` over the same core. This module proves, with standard axioms only:

* **Monotonicity** `evalStep_monotone` (in `EvalM.Approx`: the incomplete outcome below every
  answer, a completed answer only below itself), derived from the ordered-dialogue witness
  `EvaluatorDialogue.evalStep_sequential` by `EvaluatorDialogue.Sequential.monotone`
  (interpreting a dialogue is monotone in its recursive oracle, `Dialogue.run_approx`), with no
  second enumeration of the bodies. The total helpers that take evaluator callbacks are monotone
  in arbitrary callbacks and capabilities (§ Monotonicity of the total helpers), for the proofs
  that compose them directly.
* **Fuel laws.** Law 1 `completed_stable` (outcome AND final state, for every larger fuel);
  law 3 `completed_deterministic`; law 4 `completed_failure_stable`; the incomplete outcome is
  THE canonical one (`evalFuel_incomplete_normal`). Law 2 is `derives_iff_fuel`: the relational
  semantics `Derives n` (one step over an answer whose completed answers are derivable at height
  `n`) coincides with fuel `n`. Law 5 (divergence stays possible; a bound is not divergence) is
  executable evidence (`EvaluatorCoreGuards`), not a kernel theorem.
* **The production bridge** `production_completes_iff`: a production operation completes with
  `r` exactly when the core completes with `r` at some fuel (through `searchFuel`'s kernel
  fixpoint induction and unfolding equation). Consequences: `evalFuel_approx_production`, and
  `production_unfolds` — a completed production outcome is its body over the production
  operations.
* **Finite use and the converse unfolding** (§ Finite use). Every large enough fuel iterate answers
  a completed production request exactly (`evalFuel_eventually`). So every sequential computation
  that completes over production is its run over every large enough fuel iterate
  (`EvaluatorDialogue.Sequential.fuel_eventually`, an instance of `Dialogue.run_eventually`).
  `production_folds` is the converse of `production_unfolds`: wherever a body run over production
  completes, production completes with that outcome and exit state. With it come
  `production_completes_iff_step`, the equation up to the normalization of incompleteness
  `production_fixpoint`, and production's exact outcome at its body
  (`production_eq_step_or_entry`, § Production equations).
* **Whole-run invariants** `invariant_transfer` / `production_preserves`: a reflexive state
  relation every body preserves (given its recursive answer does) holds for every completed core
  run at every fuel and for every production run. `EvaluatorDiscipline` instantiates it for the heap
  (discharging `ProductionDiscipline`), `EvaluatorCacheLaws` for the property cache (Q-37).
* **Delegation equations** `delegation_equation`: an operation whose body is one recursive call
  and a non-recursive continuation EQUALS its delegate under production, with no completion
  premise. Every plain operation is its counted twin's value (`*_is_counted_projection`, FORMAL-05):
  since the plain projections are derived answers these thirteen equations are DEFINITIONAL (`rfl`);
  the equation remains the tool for a call whose body delegates and then continues.

These results concern the Lean evaluator. The finite-use bound depends on the completed run.
`FiniteUseBoundaries.lean` gives counterexamples to a bound shared by calls or entry states and
to the raw equation `evalUnbounded c = evalStep evalUnbounded c`. Its incomplete production run
retains the entry state while the body retains a state with additional allocations.
-/

namespace KatLang.EvaluatorCore

open Lean Meta Elab Tactic in
/-- Closes `monotone (fun x => core x a₁ … aₖ)` from a local hypothesis — possibly universally
    quantified — whose statement is `monotone (fun x => core x a₁ … aᵢ)` for some `i ≤ k`
    (`monotone_apply` strips the remaining constant arguments). Fails fast when none matches. -/
elab "mono_hyp" : tactic => do
  let goal ← getMainGoal
  let solved ← goal.withContext do
    let ty ← instantiateMVars (← goal.getType)
    let_expr Lean.Order.monotone _ _ _ _ f := ty | return false
    let f := f.headBeta
    unless f.isLambda do return false
    let body := f.bindingBody!.headBeta
    unless body.hasLooseBVars do return false
    let args := body.getAppArgs
    let mut k := 0
    for i in [0:args.size] do
      let a := args[args.size - 1 - i]!
      if a.hasLooseBVars then break
      k := k + 1
    let hyps := (← getLCtx).foldl (init := #[]) fun acc d =>
      if d.isImplementationDetail then acc else acc.push d
    let mut found := false
    for j' in [0:k+1] do
      if found then break
      let j := k - j'
      let saved ← saveState
      let mut g := goal
      let mut ok := true
      for _ in [0:j] do
        if ok then
          match ← observing? (g.apply (← mkConstWithFreshMVarLevels ``Lean.Order.monotone_apply)) with
          | some [g'] => g := g'
          | _ => ok := false
      if ok then
        let gty ← instantiateMVars (← g.getType)
        for d in hyps do
          if found then break
          let s2 ← saveState
          let (ms, _, hty) ← withReducible (forallMetaTelescopeReducing (← instantiateMVars d.type))
          if (← isDefEq gty hty) && (← ms.allM (fun m => return !(← instantiateMVars m).hasMVar)) then
            g.assign (mkAppN d.toExpr ms)
            found := true
          else
            restoreState s2
      unless found do restoreState saved
    return found
  if solved then replaceMainGoal [] else throwError "mono_hyp: no hypothesis matches"

/-- Syntax-directed monotonicity in callbacks and evaluator answers. -/
macro "mono_cb_tac" : tactic =>
  `(tactic| repeat' (first | assumption | monotonicity | mono_hyp | (apply Lean.Order.monotone_of_monotone_apply; intro)))

/-- The body tactic: zeta-reduce local definitions first, then the same procedure. -/
macro "mono_tac" : tactic => `(tactic| (try dsimp only) <;> mono_cb_tac)

/-- THE ONE ACCESSOR LIST of the per-body procedures (`pres_tac`, `disc_tac`, `link_tac`, `pub_tac`,
    `act_tac`, `ht_tac`). `evalrec_unfold cfg [extra, …]` is `dsimp cfg only [<accessors>, extra, …] at *`:
    a call accessor `rec.f args` becomes `rec (.f args)`, a DERIVED answer (`rec.eval …`,
    `rec.lookupLexical …`: a projection of its twin's answer, or its twin) its definition over its
    twin. Each procedure's `*_unfold_rec` passes its own simplifier configuration and the further
    definitions it unfolds. An accessor a body starts to use is added HERE, once. -/
macro "evalrec_unfold" cfg:Lean.Parser.Tactic.optConfig " [" extra:Lean.Parser.Tactic.simpLemma,* "]" : tactic =>
  `(tactic| dsimp $cfg:optConfig only [
    EvalRec.whileLoop, EvalRec.aliasStepIsRuntime, EvalRec.aliasValue, EvalRec.resolveAliasChase,
    EvalRec.resolveAliasTarget, EvalRec.resolveAliasStructure, EvalRec.resolveAliasValueTarget,
    EvalRec.aliasOriginBinding?, EvalRec.lookupLexicalProperty,
    EvalRec.lookupLexicalValueProperty, EvalRec.lookupLexical, EvalRec.needPlanNormalizeCallee,
    EvalRec.resolveAlg, EvalRec.projectNeedCallable, EvalRec.projectNeedWrittenAt, EvalRec.linkCallable,
    EvalRec.projectParameterCallable, EvalRec.projectNeedWritten, EvalRec.projectNeedStructuralMember,
    EvalRec.resolveCalleeAlg, EvalRec.expectPreparedSequenceBuiltinAlgorithmSuffixArg,
    EvalRec.resolveDotReceiver?, EvalRec.resolveDotReceiver, EvalRec.algorithmIntrinsicRoute,
    EvalRec.demandNeedRecursive, EvalRec.evalSuppliedAt, EvalRec.linkValue, EvalRec.algorithmOfValue,
    EvalRec.capturedCallee, EvalRec.referenceReceiverValue, EvalRec.algorithmCalleeOf,
    EvalRec.evalSuppliedCallCounted, EvalRec.evalNeedUserSupply, EvalRec.evalNeedFamilySupply,
    EvalRec.invokeNeed, EvalRec.argumentNeed, EvalRec.runNeedStepSlots, EvalRec.runNeedWhileRound,
    EvalRec.evalAlgOutputSlots, EvalRec.formOutputRow, EvalRec.whileVerdictSlots,
    EvalRec.evalAlgOutputPreparedCore, EvalRec.evalOutputRowsPreparedCore, EvalRec.evalCaptureCountedCore,
    EvalRec.evalAlgOutputCountedCore, EvalRec.evalZeroArgumentDemandOutputCounted,
    EvalRec.evalArgumentValueCounted, EvalRec.evalZeroArgPropertyAccessCounted,
    EvalRec.evalConditionalCallbackCallCounted, EvalRec.evalUserCallbackCallCounted,
    EvalRec.evalResolvedCallbackCallCounted,
    EvalRec.demandSequenceBuiltinCallItemValue, EvalRec.bindSequenceBuiltinArguments,
    EvalRec.evalReduceCounted, EvalRec.evalFilterCounted, EvalRec.evalMapCounted,
    EvalRec.applyBuiltinCountedSequence, EvalRec.applyBuiltinCounted, EvalRec.evalExplicitSequenceValueItems,
    EvalRec.evalExplicitSequenceValueRowSlots, EvalRec.evalExplicitSequenceValueExprSlots,
    EvalRec.evalUserCallCounted, EvalRec.evalConditionalCallCounted, EvalRec.evalResolvedCallCounted,
    EvalRec.evalCallCountedExpr, EvalRec.callLexicalWithReceiverCounted,
    EvalRec.rejectDotStringIntrinsicArguments, EvalRec.evalDotStringReceiverValue, EvalRec.evalDotCallCounted,
    EvalRec.rejectInvokeIntrinsicArguments, EvalRec.invokeCallReferenceValue, EvalRec.argumentViewCells,
    EvalRec.evalArgumentViewBuiltin, EvalRec.evalSequenceSpreadOperandValue, EvalRec.evalRunValue, EvalRec.evalSequenceSpreadCounted,
    EvalRec.evalSupplySpread, EvalRec.evalListLiteralCounted, EvalRec.evalSequenceConstructCounted,
    EvalRec.evalUnaryCounted, EvalRec.evalBinaryCounted, EvalRec.evalComparisonCounted,
    EvalRec.evalComparisonLinksCounted, EvalRec.evalCounted, EvalRec.evalAlgOutputCore, EvalRec.evalAlgOutput,
    EvalRec.evalAlgOutputCounted, EvalRec.evalCapturePreparedCore, EvalRec.evalCaptureValue,
    EvalRec.evalZeroArgumentDemandOutput, EvalRec.evalProgramOutput, EvalRec.evalArgumentValue,
    EvalRec.evalZeroArgPropertyAccess, EvalRec.evalResolvedCallbackCall, EvalRec.evalSequenceCallbackCall,
    EvalRec.evalSequenceCallbackCallCounted, EvalRec.applyBuiltin, EvalRec.applyBuiltinCountedResolved,
    EvalRec.evalUserCall, EvalRec.evalConditionalCall, EvalRec.evalResolvedCall, EvalRec.evalCallExpr,
    EvalRec.evalDotCall, EvalRec.eval, $extra,*] at *)

/-! ## Monotonicity of the total helpers the bodies call with evaluator callbacks

Each lemma states that a total helper is monotone in the callbacks it is given (`γ` is any
order; in use, a function of the evaluator answer `EvalRec`). Registered for the syntax-directed
`monotonicity` tactic, they let a proof cross a helper call, as the loop correspondence does for
its activations (`FiniteLoopCorrespondence.lean`). `evalStep_monotone` needs none of them: it is
derived from the ordered-dialogue witness. -/

section Helpers
variable {γ : Type} [PartialOrder γ]

@[partial_fixpoint_monotone] theorem monotone_map_evalM {α β : Type} (f : α → β)
    (m : γ → EvalM α) (h : monotone m) : monotone (fun x => f <$> m x) := by
  show monotone (fun x => bind (m x) (Function.comp pure f))
  mono_cb_tac

@[partial_fixpoint_monotone] theorem monotone_withCtx {α : Type} (c : String)
    (m : γ → EvalM α) (h : monotone m) : monotone (fun x => withCtx c (m x)) := by
  unfold withCtx; mono_cb_tac

@[partial_fixpoint_monotone] theorem monotone_withMissingOutputCtx {α : Type} (c : String)
    (m : γ → EvalM α) (h : monotone m) : monotone (fun x => withMissingOutputCtx c (m x)) := by
  unfold withMissingOutputCtx; mono_cb_tac

@[partial_fixpoint_monotone] theorem monotone_withNestedMissingOutput {α : Type}
    (m : γ → EvalM α) (h : monotone m) : monotone (fun x => withNestedMissingOutput (m x)) := by
  unfold withNestedMissingOutput; mono_cb_tac

@[partial_fixpoint_monotone] theorem monotone_withMissingOutputNesting {α : Type} (nested : Bool)
    (m : γ → EvalM α) (h : monotone m) : monotone (fun x => withMissingOutputNesting nested (m x)) := by
  unfold withMissingOutputNesting; mono_cb_tac

@[partial_fixpoint_monotone] theorem monotone_formLeftToRight
    (form : γ → Expr → EvalM (List Result)) (h : monotone form) (rows : List Expr) :
    monotone (fun x => OutputRows.formLeftToRight (form x) rows) := by
  induction rows with
  | nil => unfold OutputRows.formLeftToRight; mono_cb_tac
  | cons e rest ih => unfold OutputRows.formLeftToRight; mono_cb_tac

@[partial_fixpoint_monotone] theorem monotone_discover
    (form : γ → Expr → EvalM (List Result)) (h : monotone form) (rows : List Expr) :
    monotone (fun x => WhileRound.discover (form x) rows) := by
  induction rows with
  | nil => unfold WhileRound.discover; mono_cb_tac
  | cons e rest ih => unfold WhileRound.discover; mono_cb_tac

@[partial_fixpoint_monotone] theorem monotone_conditionFirst
    (form : γ → Expr → EvalM (List Result)) (h : monotone form) (rows : List Expr) :
    monotone (fun x => WhileRound.conditionFirst (form x) rows) := by
  unfold WhileRound.conditionFirst; mono_cb_tac

@[partial_fixpoint_monotone] theorem monotone_whileAdvance
    (round : γ → List NeedSupply.Sourced → EvalM (Option (List Result))) (h : monotone round) (cells : List NeedSupply.Sourced) :
    monotone (fun x => WhileRound.advance (round x) cells) := by
  unfold WhileRound.advance; mono_cb_tac

@[partial_fixpoint_monotone] theorem monotone_planRouteOf
    (classify : γ → NeedPlan.CallShape → EvalM PlanRoute) (h : monotone classify) (a : Nat)
    (shape : NeedPlan.CallShape) :
    monotone (fun x => NeedPlan.routeOf (classify x) a shape) := by
  unfold NeedPlan.routeOf; mono_cb_tac

@[partial_fixpoint_monotone] theorem monotone_planCalleeCell
    (classify : γ → NeedPlan.CallShape → EvalM PlanRoute) (h : monotone classify) (a : Nat) :
    monotone (fun x => NeedPlan.calleeCell (classify x) a) := by
  unfold NeedPlan.calleeCell; mono_cb_tac

@[partial_fixpoint_monotone] theorem monotone_metaLoopCaptureSourced
    (classify : γ → NeedPlan.CallShape → EvalM PlanRoute) (hc : monotone classify)
    (read : γ → Nat → EvalM CountedResult) (hr : monotone read)
    (view : γ → Nat → EvalM (List NeedSupply.Sourced)) (hv : monotone view) (adapter : Nat) :
    monotone (fun x => metaLoopCaptureSourced (classify x) (read x) (view x) adapter) := by
  unfold metaLoopCaptureSourced; mono_cb_tac

@[partial_fixpoint_monotone] theorem monotone_metaLoopCapture
    (classify : γ → NeedPlan.CallShape → EvalM PlanRoute) (hc : monotone classify)
    (read : γ → Nat → EvalM CountedResult) (hr : monotone read)
    (view : γ → Nat → EvalM (List NeedSupply.Sourced)) (hv : monotone view) (adapter : Nat) :
    monotone (fun x => metaLoopCapture (classify x) (read x) (view x) adapter) := by
  unfold metaLoopCapture; mono_cb_tac

@[partial_fixpoint_monotone] theorem monotone_metaRepeatSetup {α : Type}
    (setup : γ → EvalM α) (hs : monotone setup) (count : γ → EvalM Int) (hc : monotone count) :
    monotone (fun x => metaRepeatSetup (setup x) (count x)) := by
  unfold metaRepeatSetup; mono_cb_tac

@[partial_fixpoint_monotone] theorem monotone_runtimeAliasStepWith
    (project : γ → Nat → EvalM (Option Algorithm)) (h : monotone project)
    (owner : Algorithm) (target : Expr) (ctx : EvalCtx) :
    monotone (fun x => runtimeAliasStepWith (project x) owner target ctx) := by
  unfold runtimeAliasStepWith; mono_cb_tac

@[partial_fixpoint_monotone] theorem monotone_aliasStepNavigateWith
    (structureOf : γ → Algorithm → EvalCtx → EvalM (Option Algorithm)) (h : monotone structureOf)
    (stepCtx : EvalCtx) (notStatic : Error) (value : Algorithm) (last : Option ResolvedProperty)
    (receiverName : String) (steps : List Ident) :
    monotone (fun x => aliasStepNavigateWith (structureOf x) stepCtx notStatic value last receiverName steps) := by
  induction steps generalizing value last receiverName with
  | nil => unfold aliasStepNavigateWith; mono_cb_tac
  | cons member rest ih => unfold aliasStepNavigateWith; mono_cb_tac

@[partial_fixpoint_monotone] theorem monotone_staticPathSelectWith
    (structureOf : γ → Algorithm → EvalCtx → EvalM (Option Algorithm)) (h : monotone structureOf)
    (owner : Algorithm) (target : Expr) (stepCtx : EvalCtx) :
    monotone (fun x => staticPathSelectWith (structureOf x) owner target stepCtx) := by
  unfold staticPathSelectWith; mono_cb_tac

@[partial_fixpoint_monotone] theorem monotone_resolveAliasStepWith
    (structureOf : γ → Algorithm → EvalCtx → EvalM (Option Algorithm)) (h : monotone structureOf)
    (step : Algorithm) (target : Expr) (ctx : EvalCtx) :
    monotone (fun x => resolveAliasStepWith (structureOf x) step target ctx) := by
  unfold resolveAliasStepWith; exact monotone_staticPathSelectWith structureOf h step target (ctx.push step)

@[partial_fixpoint_monotone] theorem monotone_aliasRouteIsIntrinsicWith
    (structureOf : γ → Algorithm → EvalCtx → EvalM (Option Algorithm)) (h : monotone structureOf)
    (receiver : Expr) (ctx : EvalCtx) :
    monotone (fun x => aliasRouteIsIntrinsicWith (structureOf x) receiver ctx) := by
  unfold aliasRouteIsIntrinsicWith; mono_cb_tac

@[partial_fixpoint_monotone] theorem monotone_projectParameterWith
    (project : γ → Nat → EvalM (Option Algorithm)) (h : monotone project) (name : Ident) (ctx : EvalCtx) :
    monotone (fun x => projectParameterWith (project x) name ctx) := by
  unfold projectParameterWith; mono_cb_tac

@[partial_fixpoint_monotone] theorem monotone_resolveCalleeAlgWith
    (project : γ → Expr → EvalCtx → EvalM (Option Algorithm)) (hp : monotone project)
    (normalize : γ → Algorithm → EvalCtx → EvalM Algorithm) (hn : monotone normalize)
    (resolve : γ → Expr → EvalCtx → EvalM Algorithm) (hr : monotone resolve) (f : Expr) (ctx : EvalCtx) :
    monotone (fun x => resolveCalleeAlgWith (project x) (normalize x) (resolve x) f ctx) := by
  unfold resolveCalleeAlgWith; mono_cb_tac

/-- The ONE ordered selection loop; its three readers below are its specializations. -/
@[partial_fixpoint_monotone] theorem monotone_selectMany {α : Type}
    (demand : γ → α → EvalM Result) (hd : monotone demand)
    (atIndex : γ → Nat → EvalM Result) (ha : monotone atIndex) (selectors : List α) :
    monotone (fun x => selectMany (demand x) (atIndex x) selectors) := by
  induction selectors with
  | nil => unfold selectMany; mono_cb_tac
  | cons c rest ih => unfold selectMany; mono_cb_tac

@[partial_fixpoint_monotone] theorem monotone_selectWith {α : Type}
    (demand : γ → α → EvalM Result) (h : monotone demand) (receiver : Result) (cells : List α) :
    monotone (fun x => selectWith (demand x) receiver cells) :=
  monotone_selectMany demand h (fun _ => selectAt receiver) (monotone_const _) cells

@[partial_fixpoint_monotone] theorem monotone_selectViewWith {α : Type}
    (demand : γ → α → EvalM Result) (hd : monotone demand)
    (cellsOf : γ → EvalM (List NeedSupply.Sourced)) (hc : monotone cellsOf)
    (demandCell : γ → Nat → EvalM Result) (hdc : monotone demandCell) (selectors : List α) :
    monotone (fun x => selectViewWith (demand x) (cellsOf x) (demandCell x) selectors) := by
  unfold selectViewWith; mono_cb_tac

@[partial_fixpoint_monotone] theorem monotone_expectPreparedSuffixArgAt {α : Type} (b : Builtin)
    (descriptors : List SequenceBuiltinSuffixArgDescriptor) (args : List PreparedSequenceBuiltinSuffixArg)
    (index : Nat) (expectedKind : SequenceBuiltinSuffixArgKind)
    (projector : γ → SequenceBuiltinSuffixArgDescriptor → PreparedSequenceBuiltinSuffixArg → EvalM α)
    (h : monotone projector) :
    monotone (fun x => expectPreparedSequenceBuiltinSuffixArgAt b descriptors args index expectedKind (projector x)) := by
  unfold expectPreparedSequenceBuiltinSuffixArgAt; mono_cb_tac

@[partial_fixpoint_monotone] theorem monotone_argumentViewBuiltin
    (cellsOf : γ → EvalM (List NeedSupply.Sourced)) (hc : monotone cellsOf)
    (demandCell : γ → Nat → EvalM Result) (hdc : monotone demandCell) (b : Builtin) :
    monotone (fun x => argumentViewBuiltin (cellsOf x) (demandCell x) b) := by
  unfold argumentViewBuiltin; mono_cb_tac

/-! ### Need cells: projection, demand, supply, plans and links -/

@[partial_fixpoint_monotone] theorem monotone_projectionSuspended
    (written : γ → Expr → EvalCtx → EvalM (Option Algorithm)) (h : monotone written) :
    monotone (fun x => NeedProjection.suspended (written x)) := by
  intro x y hxy s
  cases s with
  | ready _ => exact Lean.Order.PartialOrder.rel_refl
  | collector _ => exact Lean.Order.PartialOrder.rel_refl
  | applied _ _ _ _ _ => exact Lean.Order.PartialOrder.rel_refl
  | expression source caller values =>
    show NeedProjection.suspended (written x) (.expression source caller values) ⊑
      NeedProjection.suspended (written y) (.expression source caller values)
    simp only [NeedProjection.suspended]
    split
    · exact Lean.Order.PartialOrder.rel_refl
    · exact h x y hxy source caller

@[partial_fixpoint_monotone] theorem monotone_projectionStep
    (project : γ → NeedSuspension → EvalM (Option Algorithm)) (h : monotone project) (a : Nat) :
    monotone (fun x => NeedProjection.step (project x) a) := by
  unfold NeedProjection.step; mono_cb_tac

@[partial_fixpoint_monotone] theorem monotone_supplySlot
    (spread : γ → NeedSupply.SpreadEval) (h : monotone spread) (ctx : EvalCtx) (env : ValEnv) (e : Expr) :
    monotone (fun x => NeedSupply.slot (spread x) ctx env e) := by
  unfold NeedSupply.slot; mono_cb_tac

@[partial_fixpoint_monotone] theorem monotone_supplyForm
    (spread : γ → NeedSupply.SpreadEval) (h : monotone spread) (ctx : EvalCtx) (env : ValEnv)
    (args : OutputBundle) :
    monotone (fun x => NeedSupply.form (spread x) ctx env args) := by
  induction args with
  | nil => unfold NeedSupply.form; mono_cb_tac
  | cons e rest ih => unfold NeedSupply.form; mono_cb_tac

@[partial_fixpoint_monotone] theorem monotone_supplyAddresses
    (spread : γ → NeedSupply.SpreadEval) (h : monotone spread) (ctx : EvalCtx) (env : ValEnv)
    (args : OutputBundle) :
    monotone (fun x => NeedSupply.addresses (spread x) ctx env args) := by
  unfold NeedSupply.addresses; mono_cb_tac

@[partial_fixpoint_monotone] theorem monotone_planPrepare
    (spread : γ → NeedSupply.SpreadEval) (h : monotone spread) (a : Nat) (shape : NeedPlan.CallShape) :
    monotone (fun x => NeedPlan.prepare (spread x) a shape) := by
  unfold NeedPlan.prepare; mono_cb_tac

/-- A plan route given by monotone fields. -/
structure RouteMono (route : γ → NeedPlan.Route) : Prop where
  target : monotone (fun x => (route x).target)
  normalize : monotone (fun x => (route x).normalize)
  dispatch : monotone (fun x => (route x).dispatch)
  spread : monotone (fun x => (route x).spread)
  classify : monotone (fun x => (route x).classify)
  project : monotone (fun x => (route x).project)

theorem monotone_planCalleeAlong (route : γ → NeedPlan.Route) (h : RouteMono route) (a : Nat)
    (eff : NeedPlan.CallShape) (r : PlanRoute) :
    monotone (fun x => NeedPlan.calleeAlong (route x) a eff r) := by
  have ht := h.target; have hp := h.project
  have := monotone_planCalleeCell (fun x => (route x).classify) h.classify a
  cases r <;> (simp only [NeedPlan.calleeAlong]; mono_cb_tac)

theorem monotone_planExecuteAlong (route : γ → NeedPlan.Route) (h : RouteMono route) (a : Nat)
    (shape : NeedPlan.CallShape) (r : PlanRoute) :
    monotone (fun x => NeedPlan.executeAlong (route x) a shape r) := by
  have hn := h.normalize; have hd := h.dispatch; have hs := h.spread
  have := monotone_planCalleeAlong route h a (NeedPlan.effective shape r) r
  unfold NeedPlan.executeAlong; dsimp only; mono_cb_tac

theorem monotone_planExecute (route : γ → NeedPlan.Route) (h : RouteMono route) (a : Nat)
    (shape : NeedPlan.CallShape) :
    monotone (fun x => NeedPlan.execute (route x) a shape) := by
  have := monotone_planRouteOf (fun x => (route x).classify) h.classify a shape
  have := monotone_planExecuteAlong route h a shape
  unfold NeedPlan.execute; mono_cb_tac

theorem monotone_planInvoke (route : γ → NeedPlan.Route) (h : RouteMono route)
    (r : NeedPlan.CallReference) :
    monotone (fun x => NeedPlan.invoke (route x) r) := by
  unfold NeedPlan.invoke
  have := monotone_planExecute route h
  mono_cb_tac

@[partial_fixpoint_monotone] theorem monotone_planViewCells
    (spread : γ → NeedSupply.SpreadEval) (h : monotone spread)
    (classify : γ → NeedPlan.CallShape → EvalM PlanRoute) (hc : monotone classify) (a : Nat) :
    monotone (fun x => NeedPlan.viewCells (spread x) (classify x) a) := by
  unfold NeedPlan.viewCells; mono_cb_tac

@[partial_fixpoint_monotone] theorem monotone_planViewSupply
    (spread : γ → NeedSupply.SpreadEval) (h : monotone spread)
    (classify : γ → NeedPlan.CallShape → EvalM PlanRoute) (hc : monotone classify) (a : Nat) :
    monotone (fun x => NeedPlan.viewSupply (spread x) (classify x) a) := by
  unfold NeedPlan.viewSupply; mono_cb_tac

@[partial_fixpoint_monotone] theorem monotone_demandMaterialize
    (demand : γ → Nat → EvalM CountedResult) (h : monotone demand) (slice : List Nat) :
    monotone (fun x => NeedDemand.materialize (demand x) slice) := by
  unfold NeedDemand.materialize; mono_cb_tac

@[partial_fixpoint_monotone] theorem monotone_retainedCollectorBuiltin
    (demand : γ → Nat → EvalM CountedResult) (h : monotone demand) (b : Builtin)
    (metadata : SequenceBuiltinMetadata) (suffixArgs : List PreparedSequenceBuiltinSuffixArg) (slice : List Nat) :
    monotone (fun x => retainedCollectorBuiltin (demand x) b metadata suffixArgs slice) := by
  unfold retainedCollectorBuiltin; mono_cb_tac

/-! ### Lazy collections (issue #204): the positional helpers are monotone in the VALUE demand -/

@[partial_fixpoint_monotone] theorem monotone_forcePosition
    (demand : γ → Nat → EvalM CountedResult) (h : monotone demand) (item : Result) :
    monotone (fun x => forcePosition (demand x) item) := by
  unfold forcePosition; mono_cb_tac

@[partial_fixpoint_monotone] theorem monotone_lazyDiscover
    (demand : γ → Nat → EvalM CountedResult) (hd : monotone demand)
    (visit : γ → Nat → EvalM Result) (hv : monotone visit)
    (limit : Option Nat) (candidates : List (Nat × Nat)) :
    monotone (fun x => LazyList.discover (demand x) (visit x) limit candidates) := by
  induction candidates generalizing limit with
  | nil => unfold LazyList.discover; mono_cb_tac
  | cons candidate rest ih => unfold LazyList.discover; mono_cb_tac

@[partial_fixpoint_monotone] theorem monotone_lazyPositions
    (demand : γ → Nat → EvalM CountedResult) (hd : monotone demand)
    (limit : Option Nat) (candidates : List (Nat × Nat)) :
    monotone (fun x => LazyList.positions (demand x) limit candidates) := by
  unfold LazyList.positions; mono_cb_tac

@[partial_fixpoint_monotone] theorem monotone_lazyValues
    (demand : γ → Nat → EvalM CountedResult) (hd : monotone demand) (candidates : List (Nat × Nat)) :
    monotone (fun x => LazyList.values (demand x) candidates) := by
  unfold LazyList.values; mono_cb_tac

@[partial_fixpoint_monotone] theorem monotone_earlierPositions
    (demand : γ → Nat → EvalM CountedResult) (hd : monotone demand)
    (limit : Option Nat) (source : Result) (before : Int) :
    monotone (fun x => LazyList.earlierPositions (demand x) limit source before) := by
  cases source <;> unfold LazyList.earlierPositions <;> mono_cb_tac

@[partial_fixpoint_monotone] theorem monotone_discoveredPositions
    (demand : γ → Nat → EvalM CountedResult) (hd : monotone demand) (limit : Option Nat) (value : Result) :
    monotone (fun x => discoveredPositions (demand x) limit value) := by
  unfold discoveredPositions; mono_cb_tac

@[partial_fixpoint_monotone] theorem monotone_forceLevel
    (demand : γ → Nat → EvalM CountedResult) (hd : monotone demand) (value : Result) :
    monotone (fun x => forceLevel (demand x) value) := by
  unfold forceLevel; mono_cb_tac

@[partial_fixpoint_monotone] theorem monotone_collectionPositions
    (demand : γ → Nat → EvalM CountedResult) (hd : monotone demand) (b : Builtin) (value : Result) :
    monotone (fun x => collectionPositions (demand x) b value) := by
  unfold collectionPositions; mono_cb_tac

@[partial_fixpoint_monotone] theorem monotone_selectPositionsWith {α : Type}
    (demand : γ → α → EvalM Result) (hd : monotone demand)
    (positionAt : γ → Nat → EvalM (Option Result)) (hp : monotone positionAt)
    (read : γ → Result → EvalM Result) (hr : monotone read) (selectors : List α) :
    monotone (fun x => selectPositionsWith (demand x) (positionAt x) (read x) selectors) := by
  unfold selectPositionsWith; mono_cb_tac

@[partial_fixpoint_monotone] theorem monotone_peelSpreadLayers
    (force : γ → Result → EvalM Result) (hf : monotone force) (layers : Nat) (value : Result) :
    monotone (fun x => peelSpreadLayers (force x) layers value) := by
  induction layers generalizing value with
  | zero => unfold peelSpreadLayers; mono_cb_tac
  | succ n ih => unfold peelSpreadLayers; mono_cb_tac

@[partial_fixpoint_monotone] theorem monotone_materializeVia
    (demand : γ → Nat → EvalM CountedResult) (hd : monotone demand) (value : Result) (visiting : List Nat) :
    monotone (fun x => materializeVia (demand x) value visiting) := by
  unfold materializeVia; mono_cb_tac

@[partial_fixpoint_monotone] theorem monotone_materializePosition
    (demand : γ → Nat → EvalM CountedResult) (hd : monotone demand) (visiting : List Nat) (item : Result) :
    monotone (fun x => materializePosition (demand x) visiting item) := by
  unfold materializePosition; mono_cb_tac

theorem monotone_suspendedValue
    (ev : γ → Expr → EvalCtx → ValEnv → EvalM CountedResult) (hev : monotone ev)
    (route : γ → NeedPlan.Route) (hroute : RouteMono route)
    (demand : γ → Nat → EvalM CountedResult) (hd : monotone demand) (a : Nat) (sus : NeedSuspension) :
    monotone (fun x => NeedDemand.suspendedValue (ev x) (route x) (demand x) a sus) := by
  cases sus with
  | ready v =>
    -- A Ready cell holding a deferred list item is that position's demand; any other is constant.
    simp only [NeedDemand.suspendedValue]
    mono_cb_tac
  | collector slice =>
    exact monotone_withNestedMissingOutput _ (monotone_demandMaterialize demand hd slice)
  | applied callee cells caller values calleeName =>
    -- A deferred application is the route's dispatch of its formed supply.
    exact monotone_map_evalM _ _ (monotone_withNestedMissingOutput _
      (monotone_apply _ _ (monotone_apply _ _ (monotone_apply _ _ (monotone_apply _ _
        (monotone_apply _ _ (monotone_apply _ _ hroute.dispatch)))))))
  | expression e c v =>
    simp only [NeedDemand.suspendedValue]
    cases NeedPlan.callShape? e c v with
    | none => exact monotone_map_evalM _ _ (monotone_apply _ _ (monotone_apply _ _ (monotone_apply _ _ hev)))
    | some shape =>
      have := monotone_planExecuteAlong route hroute a shape
      have := monotone_planRouteOf (fun x => (route x).classify) hroute.classify a shape
      have hm : monotone (fun x => reCountValueBoundary <$> ev x e c v) :=
        monotone_map_evalM _ _ (monotone_apply _ _ (monotone_apply _ _ (monotone_apply _ _ hev)))
      mono_cb_tac

theorem monotone_demandStep
    (ev : γ → Expr → EvalCtx → ValEnv → EvalM CountedResult) (hev : monotone ev)
    (route : γ → NeedPlan.Route) (hroute : RouteMono route)
    (demand : γ → Nat → EvalM CountedResult) (hd : monotone demand) (a : Nat) :
    monotone (fun x => NeedDemand.step (ev x) (route x) (demand x) a) := by
  have hsv := monotone_suspendedValue ev hev route hroute demand hd a
  unfold NeedDemand.step; mono_cb_tac

@[partial_fixpoint_monotone] theorem monotone_linkDecodeCallee
    (classify : γ → NeedPlan.CallShape → EvalM PlanRoute) (hc : monotone classify)
    (demand : γ → Nat → EvalM CountedResult) (h : monotone demand) (a : Nat) :
    monotone (fun x => NeedLink.decodeCallee (classify x) (demand x) a) := by
  unfold NeedLink.decodeCallee; mono_cb_tac

@[partial_fixpoint_monotone] theorem monotone_linkValue
    (classify : γ → NeedPlan.CallShape → EvalM PlanRoute) (hc : monotone classify)
    (demand : γ → Nat → EvalM CountedResult) (h : monotone demand) (a : Nat) :
    monotone (fun x => NeedLink.value (classify x) (demand x) a) := by
  unfold NeedLink.value; mono_cb_tac

@[partial_fixpoint_monotone] theorem monotone_linkCallable
    (classify : γ → NeedPlan.CallShape → EvalM PlanRoute) (hc : monotone classify)
    (demand : γ → Nat → EvalM CountedResult) (h : monotone demand)
    (project : γ → Nat → EvalM (Option Algorithm)) (hp : monotone project) (a : Nat) :
    monotone (fun x => NeedLink.callable (classify x) (demand x) (project x) a) := by
  unfold NeedLink.callable; mono_cb_tac

@[partial_fixpoint_monotone] theorem monotone_classifyPlanRouteWith
    (resolve : γ → Expr → EvalCtx → EvalM (Option Algorithm)) (hr : monotone resolve)
    (route : γ → Expr → EvalCtx → EvalM Bool) (hg : monotone route) :
    monotone (fun x => classifyPlanRouteWith (resolve x) (route x)) := by
  apply Lean.Order.monotone_of_monotone_apply; intro shape
  unfold classifyPlanRouteWith; mono_cb_tac

/-! ### The generic binder and the family dispatcher -/

/-- Capabilities given by monotone fields. -/
structure CapsMono (caps : γ → NeedCapabilities EvalM) : Prop where
  value : monotone (fun x => (caps x).value)
  callable : monotone (fun x => (caps x).callable)
  allocate : monotone (fun x => (caps x).allocate)
  reference : monotone (fun x => (caps x).reference)
  positions : monotone (fun x => (caps x).positions)
  whole : monotone (fun x => (caps x).whole)

@[partial_fixpoint_monotone] theorem monotone_cardinalityGate {β : Type} (patterns : List NeedPattern) (count : Nat) (family : Bool)
    (accepted : γ → EvalM (Option β)) (h : monotone accepted) :
    monotone (fun x => NeedBinder.cardinalityGate patterns count family (accepted x)) := by
  unfold NeedBinder.cardinalityGate; mono_cb_tac

@[partial_fixpoint_monotone] theorem monotone_sourceAddress (allocate : γ → NeedSuspension → EvalM Nat) (h : monotone allocate)
    (source : NeedSource Nat) :
    monotone (fun x => NeedBinder.sourceAddress (allocate x) source) := by
  unfold NeedBinder.sourceAddress; mono_cb_tac

/-- META-DIAG-1: the META capture combinator is monotone in its capture (its handler is fixed). -/
@[partial_fixpoint_monotone] theorem monotone_captureMeta (name : Ident) (capture : γ → EvalM Nat)
    (h : monotone capture) : monotone (fun x => NeedBinder.captureMeta name (capture x)) := by
  intro a b hab s
  show EvalM.IsIncompleteAt _ s ∨ _
  unfold EvalM.IsIncompleteAt
  rw [NeedBinder.captureMeta_runState, NeedBinder.captureMeta_runState]
  rcases h a b hab s with hs | hs
  · left; unfold EvalM.IsIncompleteAt at hs; rw [hs]; rfl
  · right; rw [hs]

/-- NEED-04's data-anchor check is monotone in the WHOLE-VALUE capability it demands through. -/
@[partial_fixpoint_monotone] theorem monotone_checkAnchor (caps : γ → NeedCapabilities EvalM)
    (hv : monotone (fun x => (caps x).whole)) (name : Ident) (anchor : CountedResult) (family : Bool)
    (cells : List Nat) :
    monotone (fun x => NeedBinder.checkAnchor (caps x) name anchor family cells) := by
  induction cells with
  | nil => unfold NeedBinder.checkAnchor; mono_cb_tac
  | cons cell rest ih => unfold NeedBinder.checkAnchor; mono_tac

theorem monotone_bindName (caps : γ → NeedCapabilities EvalM) (hc : CapsMono caps)
    (name : Ident) (address : Nat) (repeated : List Ident) (bound : NeedBindState) (family : Bool) :
    monotone (fun x => NeedBinder.bindName (caps x) name address repeated bound family) := by
  have hv := hc.whole; have hcl := hc.callable
  have hck := fun anchor cells => monotone_checkAnchor caps hv name anchor family cells
  unfold NeedBinder.bindName; mono_tac

/-- The read a structural pattern opens its cell through (issue #204) is one of two monotone
    capabilities. -/
theorem monotone_structuralRead (caps : γ → NeedCapabilities EvalM) (hc : CapsMono caps)
    (pattern : NeedPattern) (address : Nat) :
    monotone (fun x => NeedBinder.structuralRead (caps x) pattern address) := by
  cases pattern <;> first
    | exact Lean.Order.monotone_apply address _ hc.value
    | exact Lean.Order.monotone_apply address _ hc.positions

theorem monotone_binder (caps : γ → NeedCapabilities EvalM) (hc : CapsMono caps)
    (repeated : List Ident) (family : Bool) :
    (∀ pattern address bound,
      monotone (fun x => NeedBinder.bindOne (caps x) pattern address repeated bound family)) ∧
    (∀ patterns sources current,
      monotone (fun x => NeedBinder.bindSources (caps x) patterns sources repeated current family)) := by
  have hv := hc.value; have hcl := hc.callable; have hal := hc.allocate; have hre := hc.reference
  have hread := monotone_structuralRead caps hc
  have hname := monotone_bindName caps hc
  have hsrc := monotone_sourceAddress (fun x => (caps x).allocate) hal
  refine NeedBinder.bindOne.mutual_induct
    (motive_1 := fun pattern address bound =>
      monotone (fun x => NeedBinder.bindOne (caps x) pattern address repeated bound family))
    (motive_2 := fun patterns sources current =>
      monotone (fun x => NeedBinder.bindSources (caps x) patterns sources repeated current family))
    ?_ ?_ ?_ ?_ ?_ ?_ ?_ ?_
  · intro address bound name collecting
    simp only [NeedBinder.bindOne]
    exact hname name address repeated bound family
  · intro address bound name
    simp only [NeedBinder.bindOne]
    mono_tac
  · intro address bound literal
    simp only [NeedBinder.bindOne]
    mono_tac
  · intro address bound ps ih
    simp only [NeedBinder.bindOne]
    have hg := monotone_cardinalityGate (γ := γ) (β := NeedBindState) ps
    mono_tac
  · intro address bound ps ih
    simp only [NeedBinder.bindOne]
    have hg := monotone_cardinalityGate (γ := γ) (β := NeedBindState) ps
    mono_tac
  · intro address bound ps ih
    simp only [NeedBinder.bindOne]
    have hg := monotone_cardinalityGate (γ := γ) (β := NeedBindState) ps
    mono_tac
  · intro sources current
    simp only [NeedBinder.bindSources]
    mono_tac
  · intro sources current pattern rest ih1 ih2
    simp only [NeedBinder.bindSources]
    mono_tac

theorem monotone_bindPatterns (caps : γ → NeedCapabilities EvalM) (hc : CapsMono caps)
    (patterns : List NeedPattern) (cells : List Nat) (family : Bool) :
    monotone (fun x => NeedBinder.bindPatterns (caps x) patterns cells family) := by
  unfold NeedBinder.bindPatterns NeedBinder.bindLevel
  have hl := monotone_cardinalityGate (γ := γ) (β := NeedBindState) patterns cells.length family
    (fun x => NeedBinder.bindSources (caps x) patterns (needLevelSources patterns cells)
      (needRepeatedNames patterns) {} family)
    ((monotone_binder caps hc (needRepeatedNames patterns) family).2 _ _ _)
  mono_tac

theorem monotone_chooseBranch {β : Type} (caps : γ → NeedCapabilities EvalM) (hc : CapsMono caps)
    (cells : List Nat) (calleeName : String) (activate : CondBranch → NeedEnv → EvalM β)
    (branches : List CondBranch) :
    monotone (fun x => NeedBinder.chooseBranch (caps x) cells calleeName activate branches) := by
  induction branches with
  | nil => unfold NeedBinder.chooseBranch; mono_cb_tac
  | cons b rest ih =>
    unfold NeedBinder.chooseBranch
    have := fun ps fam => monotone_bindPatterns caps hc ps cells fam
    mono_tac

theorem monotone_selectFamily {β : Type} (caps : γ → NeedCapabilities EvalM) (hc : CapsMono caps)
    (callee : Algorithm) (cells : List Nat) (calleeName : String)
    (activate : CondBranch → NeedEnv → EvalM β) :
    monotone (fun x => NeedBinder.selectFamily (caps x) callee cells calleeName activate) := by
  unfold NeedBinder.selectFamily
  have := monotone_chooseBranch caps hc cells calleeName activate
  mono_tac

end Helpers

/-! ### The production records over an evaluator answer -/

/-- The invocation receiver read (D-3): the helper `algorithmCalleeOf`, `evalSuppliedAt` and
    `plannedLinkCallable` share. -/
theorem EvalBody.invocationReceiverValue_mono (receiver : Expr) (ctx : EvalCtx) (env : ValEnv) :
    monotone (fun rec : EvalRec => EvalBody.invocationReceiverValue rec receiver ctx env) := by
  unfold EvalBody.invocationReceiverValue; mono_tac

/-- The receiver VALUE a planned `.Algorithm` invocation reads. -/
theorem EvalBody.plannedReceiverValue_mono (link : NeedCell) (cell : Nat) :
    monotone (fun rec : EvalRec => EvalBody.plannedReceiverValue rec link cell) := by
  have := EvalBody.invocationReceiverValue_mono
  unfold EvalBody.plannedReceiverValue; mono_tac

/-- The planned `.Algorithm` invocation's callee read: the production route's `project`. -/
theorem EvalBody.plannedLinkCallable_mono (link : Nat) :
    monotone (fun rec : EvalRec => EvalBody.plannedLinkCallable rec link) := by
  have := EvalBody.plannedReceiverValue_mono
  unfold EvalBody.plannedLinkCallable; mono_tac

theorem planRoute_mono {γ : Type} [PartialOrder γ] (recOf : γ → EvalRec) (h : monotone recOf) :
    RouteMono (fun x => (recOf x).planRoute) :=
  ⟨fun _ _ hxy _ _ => h _ _ hxy _, fun _ _ hxy _ _ => h _ _ hxy _,
   fun _ _ hxy _ _ _ _ _ _ => h _ _ hxy _, fun _ _ hxy _ _ _ => h _ _ hxy _,
   monotone_classifyPlanRouteWith _ (fun _ _ hxy _ _ => h _ _ hxy _) _ (fun _ _ hxy _ _ => h _ _ hxy _),
   fun _ _ hxy link => EvalBody.plannedLinkCallable_mono link _ _ (h _ _ hxy)⟩

theorem bindingCaps_mono {γ : Type} [PartialOrder γ] (recOf : γ → EvalRec) (h : monotone recOf) :
    CapsMono (fun x => (recOf x).bindingChannels.capabilities) := by
  have hvalue : monotone (fun x => (recOf x).bindingChannels.value) := by
    intro x y hxy a
    exact monotone_demandStep (fun x => (recOf x).evalSuppliedAt a) (fun _ _ hxy _ _ _ => h _ _ hxy _)
      _ (planRoute_mono recOf h) (fun x => (recOf x).demandNeedRecursive) (fun _ _ hxy _ => h _ _ hxy _)
      a x y hxy
  refine ⟨hvalue, ?_, monotone_const _, monotone_const _, ?_, ?_⟩
  · intro x y hxy a
    exact monotone_projectionStep _ (monotone_projectionSuspended
      (fun x => (recOf x).projectNeedWrittenAt a) (fun _ _ hxy _ _ => h _ _ hxy _)) a x y hxy
  -- The two lazy-collection capabilities (issue #204) are the VALUE channel followed by a
  -- positional helper over that same channel.
  · apply Lean.Order.monotone_of_monotone_apply; intro address
    dsimp only [NeedChannels.capabilities]; mono_cb_tac
  · apply Lean.Order.monotone_of_monotone_apply; intro address
    dsimp only [NeedChannels.capabilities]; mono_cb_tac

@[partial_fixpoint_monotone] theorem monotone_bindNeedPatterns {γ : Type} [PartialOrder γ]
    (recOf : γ → EvalRec) (h : monotone recOf) (patterns : List NeedPattern) (cells : List Nat)
    (family : Bool) :
    monotone (fun x => bindNeedPatterns (recOf x).bindingChannels patterns cells family) :=
  monotone_bindPatterns _ (bindingCaps_mono recOf h) patterns cells family

@[partial_fixpoint_monotone] theorem monotone_selectNeedFamilyBranch {γ : Type} [PartialOrder γ]
    (recOf : γ → EvalRec) (h : monotone recOf) (callee : Algorithm) (cells : List Nat)
    (ctx : EvalCtx) (env : ValEnv) (calleeName : String) :
    monotone (fun x => selectNeedFamilyBranch (recOf x).bindingChannels callee cells ctx env calleeName) :=
  monotone_selectFamily _ (bindingCaps_mono recOf h) callee cells calleeName _

@[partial_fixpoint_monotone] theorem monotone_planInvoke_rec {γ : Type} [PartialOrder γ]
    (recOf : γ → EvalRec) (h : monotone recOf) (r : NeedPlan.CallReference) :
    monotone (fun x => NeedPlan.invoke (recOf x).planRoute r) :=
  monotone_planInvoke _ (planRoute_mono recOf h) r

@[partial_fixpoint_monotone] theorem monotone_demandStep_rec {γ : Type} [PartialOrder γ]
    (recOf : γ → EvalRec) (h : monotone recOf) (ev : γ → Expr → EvalCtx → ValEnv → EvalM CountedResult)
    (hev : monotone ev) (a : Nat) :
    monotone (fun x => NeedDemand.step (ev x) (recOf x).planRoute (recOf x).demandNeedRecursive a) :=
  monotone_demandStep ev hev _ (planRoute_mono recOf h) _ (fun _ _ hxy _ => h _ _ hxy _) a

/-! ### The head binder over an evaluator answer (issue #207) -/

/-- The unpacking of an argument view (issue #207): the right-hand side's VALUE and the view's
    supply are evaluator answers; the rest is fixed. -/
theorem EvalBody.unpackedHead_mono (patterns : List NeedPattern) (cells : List Nat) :
    monotone (fun rec : EvalRec => EvalBody.unpackedHead rec patterns cells) := by
  unfold EvalBody.unpackedHead needCardinalityGate NeedBinder.cardinalityGate; mono_tac

/-- The head of a user algorithm over its supply: the unpacked head, then the binder. -/
theorem EvalBody.bindUserHead_mono (patterns : List NeedPattern) (cells : List Nat) :
    monotone (fun rec : EvalRec => EvalBody.bindUserHead rec patterns cells) := by
  have := EvalBody.unpackedHead_mono
  unfold EvalBody.bindUserHead; mono_tac

/-- A head is the unpacking receiver over one cell exactly when it is written so. -/
theorem unpackingHead?_eq_some_iff (patterns : List NeedPattern) (cells : List Nat)
    (targets : List NeedPattern) (cell : Nat) :
    unpackingHead? patterns cells = some (targets, cell) ↔ patterns = [.unpack targets] ∧ cells = [cell] := by
  constructor
  · intro h
    unfold unpackingHead? at h
    split at h
    · cases h; exact ⟨rfl, rfl⟩
    · cases h
  · rintro ⟨rfl, rfl⟩; rfl

/-- The empty supply (the zero-argument demand, an explicit zero-supply call) is never unpacked. -/
theorem unpackingHead?_empty_supply (patterns : List NeedPattern) : unpackingHead? patterns [] = none := by
  unfold unpackingHead?
  split
  · rename_i h; cases h
  · rfl

/-- EVERY OTHER HEAD IS RETURNED UNCHANGED, with no effect: a head that is not exactly the
    unpacking receiver over one cell is never inspected by the unpacking step. -/
theorem EvalBody.unpackedHead_ordinary (rec : EvalRec) (patterns : List NeedPattern) (cells : List Nat)
    (h : unpackingHead? patterns cells = none) :
    EvalBody.unpackedHead rec patterns cells = pure (patterns, cells) := by
  unfold EvalBody.unpackedHead; rw [h]

/-- …so such a head is bound by the ONE binder at the evaluator's channels, exactly as before
    issue #207: the unpacking of an argument view is a conservative extension of every call whose
    head is not an assignment deconstruction's. -/
theorem EvalBody.bindUserHead_ordinary (rec : EvalRec) (patterns : List NeedPattern) (cells : List Nat)
    (h : unpackingHead? patterns cells = none) :
    EvalBody.bindUserHead rec patterns cells = bindNeedPatterns rec.bindingChannels patterns cells := by
  unfold EvalBody.bindUserHead
  rw [EvalBody.unpackedHead_ordinary rec patterns cells h]
  rfl

/-- The production head binder is the core's head binder at the production answer. -/
theorem bindUserHead_is_core (patterns : List NeedPattern) (cells : List Nat) :
    bindUserHead patterns cells = EvalBody.bindUserHead evalUnbounded patterns cells := rfl

/-! ## Monotonicity of the evaluator functional -/

/-- **Monotonicity of `evalStep`**, DERIVED from the ordered-dialogue witness: at each entry state
    every call's body is one dialogue (`EvaluatorDialogue.evalStep_sequential`), and interpreting a
    dialogue is monotone in its recursive oracle (`EvaluatorDialogue.Dialogue.run_approx`), so each
    body is monotone (`EvaluatorDialogue.Sequential.monotone`), with no premise on the answers. -/
theorem evalStep_monotone : monotone evalStep :=
  fun _ _ h c => (EvaluatorDialogue.evalStep_sequential c).monotone _ _ h

/-- info: 'KatLang.EvaluatorCore.evalStep_monotone' depends on axioms: [propext, Classical.choice, Quot.sound] -/
#guard_msgs (whitespace := lax) in
#print axioms evalStep_monotone

/-! ## Fuel laws

`evalFuel n` is `n` iterations of `evalStep` from the everywhere-incomplete answer; `evalStep` is
monotone (`evalStep_monotone`), so the iterates form a chain in `EvalM.Approx`. -/

/-- A run of `m` from `s` COMPLETES: its outcome is not the incomplete outcome. -/
def Completes {α : Type} (m : EvalM α) (s : EvalState) : Prop := ¬ m.IsIncompleteAt s

theorem normalize_mono {α : Type} {a b : EvalM α} (h : a ⊑ b) :
    a.normalizeIncomplete ⊑ b.normalizeIncomplete :=
  monotone_normalizeIncomplete (fun x : EvalM α => x) (fun _ _ h => h) a b h

theorem normalize_of_complete {α : Type} (m : EvalM α) (s : EvalState)
    (h : (m.runState s).1 ≠ .error .fuelExhausted) :
    m.normalizeIncomplete.runState s = m.runState s := by
  dsimp only [EvalM.normalizeIncomplete]
  revert h
  generalize m.runState s = r
  rcases r with ⟨o, t⟩
  intro h
  cases o with
  | ok _ => rfl
  | error e => cases e <;> first | rfl | exact absurd rfl h

theorem normalize_of_incomplete {α : Type} (m : EvalM α) (s : EvalState)
    (h : (m.runState s).1 = .error .fuelExhausted) :
    m.normalizeIncomplete.runState s = (.error .fuelExhausted, {}) := by
  dsimp only [EvalM.normalizeIncomplete]
  revert h
  generalize m.runState s = r
  rcases r with ⟨o, t⟩
  intro h
  simp only at h
  subst h
  rfl

theorem evalFuel_succ (n : Nat) (c : EvalCall) :
    evalFuel (n + 1) c = (evalStep (evalFuel n) c).normalizeIncomplete := rfl

/-- One more unit of fuel never loses a completed outcome. -/
theorem evalFuel_mono_succ : ∀ n, evalFuel n ⊑ evalFuel (n + 1)
  | 0 => fun _ => EvalM.incomplete_approx _
  | Nat.succ n => fun c => normalize_mono (evalStep_monotone _ _ (evalFuel_mono_succ n) c)

/-- **Fuel monotonicity.** -/
theorem evalFuel_mono {n m : Nat} (h : n ≤ m) : evalFuel n ⊑ evalFuel m := by
  induction h with
  | refl => exact PartialOrder.rel_refl
  | step _ ih => exact PartialOrder.rel_trans ih (evalFuel_mono_succ _)

/-- Every incomplete outcome of the core is THE incomplete outcome (no retained state). -/
theorem evalFuel_incomplete_normal (n : Nat) (c : EvalCall) (s : EvalState) :
    ((evalFuel n c).runState s).1 = .error .fuelExhausted → (evalFuel n c).IsIncompleteAt s := by
  intro h
  cases n with
  | zero => rfl
  | succ n =>
    unfold EvalM.IsIncompleteAt
    rw [evalFuel_succ] at h ⊢
    by_cases hc : ((evalStep (evalFuel n) c).runState s).1 = .error .fuelExhausted
    · exact normalize_of_incomplete _ s hc
    · rw [normalize_of_complete _ s hc] at h; exact absurd h hc

/-- A run of the core completes exactly when its outcome is not `fuelExhausted`. -/
theorem evalFuel_completes_iff (n : Nat) (c : EvalCall) (s : EvalState) :
    Completes (evalFuel n c) s ↔ ((evalFuel n c).runState s).1 ≠ .error .fuelExhausted := by
  constructor
  · intro h he; exact h (evalFuel_incomplete_normal n c s he)
  · intro h hi; exact h (by unfold EvalM.IsIncompleteAt at hi; rw [hi])

/-- **LAW 1 — completion is stable under more fuel**: the same outcome, emitted count, error
    payload and final state (the whole `(outcome, EvalState)` pair; the core carries no proof
    instrumentation to erase). -/
theorem completed_stable {n m : Nat} (h : n ≤ m) (c : EvalCall) (s : EvalState)
    (hc : Completes (evalFuel n c) s) :
    (evalFuel m c).runState s = (evalFuel n c).runState s := by
  rcases evalFuel_mono h c s with hi | he
  · exact absurd hi hc
  · exact he.symm

/-- **LAW 4 — a completed ordinary failure keeps its state and stays that failure**: more fuel
    never turns it into a success, another error or an incomplete run. -/
theorem completed_failure_stable {n m : Nat} (h : n ≤ m) (c : EvalCall) (s t : EvalState)
    (e : Error) (he : e ≠ .fuelExhausted) (hr : (evalFuel n c).runState s = (.error e, t)) :
    (evalFuel m c).runState s = (.error e, t) := by
  rw [completed_stable h c s (fun hi => he (by unfold EvalM.IsIncompleteAt at hi; rw [hi] at hr; cases hr; rfl)), hr]

/-- **LAW 3 — determinism**: two completed runs of the same call from the same state, at any
    two fuels, have the same outcome and final state. -/
theorem completed_deterministic {n m : Nat} (c : EvalCall) (s : EvalState)
    (hn : Completes (evalFuel n c) s) (hm : Completes (evalFuel m c) s) :
    (evalFuel n c).runState s = (evalFuel m c).runState s := by
  rcases Nat.le_total n m with h | h
  · exact (completed_stable h c s hn).symm
  · exact completed_stable h c s hm

/-! ## Derivations of finite height (LAW 2)

`Derives n c s r`: call `c` from state `s` has the completed outcome `r` by ONE evaluator step
(`evalStep`, normalized) over an answer `rec` all of whose completed answers are themselves
derivable at height `n`. It is a relational semantics over the SAME bodies, independent of the
fuel function; its finite heights correspond exactly to fuel. -/
inductive Derives : Nat → (c : EvalCall) → EvalState → Except Error c.Ret × EvalState → Prop where
  | step (n : Nat) (rec : EvalRec)
      (hrec : ∀ (c' : EvalCall) (s' : EvalState), Completes (rec c') s' →
        Derives n c' s' ((rec c').runState s'))
      (c : EvalCall) (s : EvalState)
      (hc : Completes (evalStep rec c).normalizeIncomplete s) :
      Derives (n + 1) c s (((evalStep rec c).normalizeIncomplete).runState s)

theorem derives_complete {n : Nat} {c : EvalCall} {s : EvalState} {r : Except Error c.Ret × EvalState}
    (h : Derives n c s r) : (evalFuel n c).runState s = r ∧ Completes (evalFuel n c) s := by
  induction h with
  | step n rec hrec c s hc ih =>
    have hle : rec ⊑ evalFuel n := by
      intro c' s'
      by_cases hcomp : Completes (rec c') s'
      · exact .inr (ih c' s' hcomp).1.symm
      · exact .inl (Classical.not_not.mp hcomp)
    have hstep := normalize_mono (evalStep_monotone _ _ hle c) s
    rcases hstep with hi | he
    · exact absurd hi hc
    · refine ⟨he.symm, ?_⟩
      intro hi
      apply hc
      unfold EvalM.IsIncompleteAt at hi ⊢
      rw [he]; exact hi

/-- **LAW 2 — finite derivations and sufficient fuel correspond in both directions.** -/
theorem derives_iff_fuel (n : Nat) (c : EvalCall) (s : EvalState) (r : Except Error c.Ret × EvalState) :
    Derives n c s r ↔ ((evalFuel n c).runState s = r ∧ Completes (evalFuel n c) s) := by
  constructor
  · exact derives_complete
  · rintro ⟨hr, hc⟩
    induction n generalizing c s r with
    | zero => exact absurd rfl hc
    | succ n ih =>
      subst hr
      exact Derives.step n (evalFuel n) (fun c' s' hc' => ih c' s' _ rfl hc') c s hc

/-! ## The production bridge

`evalUnbounded` — every production operation — is the fuel search `searchFuel` over the SAME core.
-/

theorem searchFuel_sound (c : EvalCall) (s : EvalState) :
    ∀ fuel r, searchFuel c s fuel = some r → ∃ m, (evalFuel m c).runState s = r ∧ Completes (evalFuel m c) s := by
  have adm : admissible (fun f : Nat → Option (Except Error c.Ret × EvalState) =>
      ∀ fuel, (fun (_ : Nat) (o : Option (Except Error c.Ret × EvalState)) =>
        ∀ r, o = some r → ∃ m, (evalFuel m c).runState s = r ∧ Completes (evalFuel m c) s) fuel (f fuel)) := by
    apply admissible_pi_apply (P := fun (_ : Nat) (o : Option (Except Error c.Ret × EvalState)) =>
      ∀ r, o = some r → ∃ m, (evalFuel m c).runState s = r ∧ Completes (evalFuel m c) s)
    intro fuel
    apply admissible_flatOrder
    intro r h; cases h
  have key := searchFuel.fixpoint_induct c s _ adm
  intro fuel r h
  refine key ?_ fuel r h
  · intro f ih fuel r h
    simp only at h
    revert h
    cases hrun : (evalFuel fuel c).runState s with
    | mk o t =>
      cases o with
      | ok v =>
        intro h; cases h
        exact ⟨fuel, hrun, fun hi => by unfold EvalM.IsIncompleteAt at hi; rw [hi] at hrun; cases hrun⟩
      | error e =>
        cases e
        all_goals first
          | (intro h; exact ih _ _ h)
          | (intro h; cases h
             exact ⟨fuel, hrun, fun hi => by unfold EvalM.IsIncompleteAt at hi; rw [hi] at hrun; cases hrun⟩)

theorem searchFuel_complete (c : EvalCall) (s : EvalState) (m : Nat)
    (hm : Completes (evalFuel m c) s) (fuel : Nat) :
    searchFuel c s fuel = some ((evalFuel m c).runState s) := by
  rw [searchFuel.eq_1]
  by_cases hf : Completes (evalFuel fuel c) s
  · rw [completed_deterministic c s hf hm]
    have hne := (evalFuel_completes_iff m c s).1 hm
    revert hne
    generalize (evalFuel m c).runState s = r
    rcases r with ⟨o, t⟩
    intro hne
    cases o with
    | ok v => rfl
    | error e => cases e <;> first | (exact absurd rfl hne) | rfl
  · have hlt : fuel < m := by
      rcases Nat.lt_or_ge fuel m with hl | hl
      · exact hl
      · exact absurd (fun hi => hm (by
          unfold EvalM.IsIncompleteAt at hi ⊢; rw [← completed_stable hl c s hm]; exact hi)) hf
    have hinc : (evalFuel fuel c).runState s = (.error .fuelExhausted, {}) := Classical.not_not.mp hf
    rw [hinc]
    exact searchFuel_complete c s m hm (2 * fuel + 1)
termination_by m - fuel

/-- A production outcome that is not `fuelExhausted` is COMPLETE. -/
def ProductionCompletes {α : Type} (m : EvalM α) (s : EvalState) : Prop :=
  (m.runState s).1 ≠ .error .fuelExhausted

/-- **THE PRODUCTION BRIDGE.** A production evaluator operation completes from `s` with outcome
    `r` exactly when the total core completes with `r` at some fuel. -/
theorem production_completes_iff (c : EvalCall) (s : EvalState) (r : Except Error c.Ret × EvalState) :
    ((evalUnbounded c).runState s = r ∧ ProductionCompletes (evalUnbounded c) s) ↔
    ∃ m, (evalFuel m c).runState s = r ∧ Completes (evalFuel m c) s := by
  constructor
  · rintro ⟨hr, hc⟩
    unfold ProductionCompletes at hc
    revert hr hc
    show (searchFuel c s initialFuel).getD (.error .fuelExhausted, s) = r →
      ((searchFuel c s initialFuel).getD (.error .fuelExhausted, s)).1 ≠ .error .fuelExhausted → _
    cases hs : searchFuel c s initialFuel with
    | none => intro _ hc; exact absurd rfl hc
    | some r' => intro hr _; simp only [Option.getD_some] at hr; subst hr; exact searchFuel_sound c s _ _ hs
  · rintro ⟨m, hr, hc⟩
    have hsearch := searchFuel_complete c s m hc initialFuel
    have hrun : (evalUnbounded c).runState s = (evalFuel m c).runState s := by
      show (searchFuel c s initialFuel).getD (.error .fuelExhausted, s) = _
      rw [hsearch]; rfl
    refine ⟨hrun.trans hr, ?_⟩
    unfold ProductionCompletes
    rw [hrun]
    exact (evalFuel_completes_iff m c s).1 hc

/-- Every fuel iterate approximates production: where the core completes, production agrees. -/
theorem evalFuel_approx_production (n : Nat) : ∀ c, evalFuel n c ⊑ evalUnbounded c := by
  intro c s
  by_cases hc : Completes (evalFuel n c) s
  · exact .inr ((production_completes_iff c s _).2 ⟨n, rfl, hc⟩).1.symm
  · exact .inl (Classical.not_not.mp hc)

/-- **Production unfolds through its own bodies.** A completed production outcome is ONE
    evaluator step over production itself: for every operation, its completed production outcome
    is its body (`EvalBody.*`) run with the production operations as its recursive calls — e.g.
    a completed `demandNeedRecursive a` is `NeedDemand.step (evalSuppliedAt a) productionPlanRoute
    demandNeedRecursive a` (`production_demand_unfolds`). The converse, that a completed body run
    over production is production's outcome, is `production_folds` (§ Finite use). -/
theorem production_unfolds (c : EvalCall) (s : EvalState)
    (hc : ProductionCompletes (evalUnbounded c) s) :
    (evalStep evalUnbounded c).runState s = (evalUnbounded c).runState s := by
  obtain ⟨m, hr, hm⟩ := (production_completes_iff c s _).1 ⟨rfl, hc⟩
  cases m with
  | zero => exact absurd rfl hm
  | succ k =>
    have happrox : evalFuel k ⊑ evalUnbounded := evalFuel_approx_production k
    have hstep := evalStep_monotone _ _ happrox c s
    have hne := (evalFuel_completes_iff (k + 1) c s).1 hm
    -- the normalization is the identity on a completed outcome
    have hnorm : (evalStep (evalFuel k) c).runState s = (evalFuel (k + 1) c).runState s := by
      rw [evalFuel_succ] at hne ⊢
      by_cases hc : ((evalStep (evalFuel k) c).runState s).1 = .error .fuelExhausted
      · rw [normalize_of_incomplete _ s hc] at hne; exact absurd rfl hne
      · exact (normalize_of_complete _ s hc).symm
    rcases hstep with hi | he
    · exfalso; apply hm
      unfold EvalM.IsIncompleteAt at hi ⊢
      rw [← hnorm]; exact hi
    · rw [← he, hnorm, hr]

/-! ### Production operations are the core at their call -/

theorem production_demand_unfolds (a : Nat) (s : EvalState)
    (hc : ProductionCompletes (demandNeedRecursive a) s) :
    (NeedDemand.step (evalSuppliedAt a) productionPlanRoute demandNeedRecursive a).runState s =
      (demandNeedRecursive a).runState s :=
  production_unfolds (.demandNeedRecursive a) s hc

theorem productionPlanRoute_is_core : productionPlanRoute = EvalRec.planRoute evalUnbounded := rfl
theorem bindingChannels_is_core : bindingChannels = EvalRec.bindingChannels evalUnbounded := rfl

/-! ## Finite use: production folds through its own bodies

Every large enough fuel iterate answers a completed production request with exactly its outcome
and exit state (`evalFuel_eventually`, from the production bridge and law 1). Interpretation
follows an eventually agreeing family of oracles (`EvaluatorDialogue.Dialogue.run_eventually`),
so every sequential computation that completes over production is exactly its run over every
large enough fuel iterate (`EvaluatorDialogue.Sequential.fuel_eventually`). The threshold
depends on the computation and the entry state: it is the largest of the finitely many request
thresholds on the executed path. Every body is sequential
(`EvaluatorDialogue.evalStep_sequential`), so production folds through its own bodies
(`production_folds`): wherever a body run over the production operations completes, production
completes with exactly that outcome and exit state. An ordinary error is a completed outcome, and
its exit state is kept.

Incomplete outcomes agree only after normalization (`production_fixpoint`). An incomplete
production run keeps its ENTRY state (`production_incomplete_state`; the exact equation is
`production_eq_step_or_entry`), while an incomplete body run over production may keep another
state. The raw equation `evalUnbounded c = evalStep evalUnbounded c` is therefore not claimed, and
it is false for some calls (`FiniteUseBoundaries.raw_fixpoint_false`). No termination is claimed:
each threshold exists only for a run that completes, and no fuel bound is shared by calls or entry
states (`FiniteUseBoundaries`). -/

/-- Every completed production request is answered with exactly its outcome and exit state by
    every large enough fuel iterate (the production bridge and law 1). -/
theorem evalFuel_eventually (c : EvalCall) (s : EvalState)
    (hc : ProductionCompletes (evalUnbounded c) s) :
    ∃ n, ∀ m ≥ n, (evalFuel m c).runState s = (evalUnbounded c).runState s := by
  obtain ⟨n, hn, hnc⟩ := (production_completes_iff c s _).1 ⟨rfl, hc⟩
  exact ⟨n, fun _ hm => (completed_stable hm c s hnc).trans hn⟩

/-- **Finite use, for every sequential computation.** Wherever a sequential computation over the
    evaluator answer completes over production, every large enough fuel iterate gives it exactly
    that outcome and exit state. The threshold depends on the computation and the entry state.
    Declared beside the production bridge it needs, in the namespace of `Sequential`, so that
    `hB.fuel_eventually` reads like `hB.monotone`. -/
theorem _root_.KatLang.EvaluatorDialogue.Sequential.fuel_eventually {α : Type}
    {B : EvalRec → EvalM α} (hB : EvaluatorDialogue.Sequential B) (s : EvalState)
    (hc : ProductionCompletes (B evalUnbounded) s) :
    ∃ n, ∀ m ≥ n, (B (evalFuel m)).runState s = (B evalUnbounded).runState s :=
  hB.eventually evalFuel evalUnbounded evalFuel_eventually s hc

/-- **Production folds through its own bodies.** This is the converse of `production_unfolds`, for
    every call and entry state. Wherever a call's body run over the production operations
    completes, production completes with exactly that outcome and exit state; an ordinary error is
    a completed outcome. -/
theorem production_folds (c : EvalCall) (s : EvalState)
    (hc : ProductionCompletes (evalStep evalUnbounded c) s) :
    (evalUnbounded c).runState s = (evalStep evalUnbounded c).runState s := by
  obtain ⟨m, hm⟩ := (EvaluatorDialogue.evalStep_sequential c).fuel_eventually s hc
  have hm' : (evalStep (evalFuel m) c).runState s = (evalStep evalUnbounded c).runState s :=
    hm m (Nat.le_refl m)
  have hne : ((evalStep (evalFuel m) c).runState s).1 ≠ .error .fuelExhausted := by
    rw [hm']; exact hc
  have hfuel : (evalFuel (m + 1) c).runState s = (evalStep evalUnbounded c).runState s := by
    rw [evalFuel_succ, normalize_of_complete _ s hne, hm']
  exact ((production_completes_iff c s _).2
    ⟨m + 1, hfuel, (evalFuel_completes_iff (m + 1) c s).2 (by rw [hfuel]; exact hc)⟩).1

/-- Production completes from a state exactly when its body over production does. -/
theorem production_completes_iff_step (c : EvalCall) (s : EvalState) :
    ProductionCompletes (evalUnbounded c) s ↔ ProductionCompletes (evalStep evalUnbounded c) s := by
  constructor
  · intro hc
    unfold ProductionCompletes at hc ⊢
    rw [production_unfolds c s hc]; exact hc
  · intro hc
    unfold ProductionCompletes at hc ⊢
    rw [production_folds c s hc]; exact hc

/-- **Production is a fixed point of the evaluator step up to the normalization of
    incompleteness**, for every call, with no completion premise. Where either side completes,
    both give the same outcome and exit state. Elsewhere both are THE incomplete outcome after
    normalization. The raw equation is not claimed (§ Finite use). -/
theorem production_fixpoint (c : EvalCall) :
    (evalUnbounded c).normalizeIncomplete = (evalStep evalUnbounded c).normalizeIncomplete := by
  apply EvalM.ext; intro s
  by_cases hc : ProductionCompletes (evalUnbounded c) s
  · rw [normalize_of_complete _ s hc,
      normalize_of_complete _ s ((production_completes_iff_step c s).1 hc),
      production_unfolds c s hc]
  · have h1 : ((evalUnbounded c).runState s).1 = .error .fuelExhausted := Classical.not_not.mp hc
    have h2 : ((evalStep evalUnbounded c).runState s).1 = .error .fuelExhausted :=
      Classical.not_not.mp (fun h => hc ((production_completes_iff_step c s).2 h))
    rw [normalize_of_incomplete _ s h1, normalize_of_incomplete _ s h2]

/-- info: 'KatLang.EvaluatorCore.evalFuel_eventually' depends on axioms: [propext, Classical.choice, Quot.sound] -/
#guard_msgs (whitespace := lax) in
#print axioms evalFuel_eventually

/-- info: 'KatLang.EvaluatorDialogue.Sequential.fuel_eventually' depends on axioms: [propext, Classical.choice, Quot.sound] -/
#guard_msgs (whitespace := lax) in
#print axioms EvaluatorDialogue.Sequential.fuel_eventually

/-- info: 'KatLang.EvaluatorCore.production_folds' depends on axioms: [propext, Classical.choice, Quot.sound] -/
#guard_msgs (whitespace := lax) in
#print axioms production_folds

/-- info: 'KatLang.EvaluatorCore.production_completes_iff_step' depends on axioms: [propext, Classical.choice, Quot.sound] -/
#guard_msgs (whitespace := lax) in
#print axioms production_completes_iff_step

/-- info: 'KatLang.EvaluatorCore.production_fixpoint' depends on axioms: [propext, Classical.choice, Quot.sound] -/
#guard_msgs (whitespace := lax) in
#print axioms production_fixpoint


/-! ## Whole-run state invariants

A relation `R` between a computation's entry and exit states that every evaluator BODY preserves
whenever its recursive calls do holds for every completed run of the core at every fuel, and for
every production run. This is the induction principle the whole-run heap and cache invariants
use: each instance proves only the per-body step (`EvaluatorDiscipline`). -/

/-- `m` relates every entry state to its exit state by `R`. -/
def Preserves {α : Type} (R : EvalState → EvalState → Prop) (m : EvalM α) : Prop :=
  ∀ s, R s (m.runState s).2

/-- The completed part of an answer, made total with the entry state: where `evalFuel n`
    completes it agrees with it, elsewhere it stops at once without touching the state. -/
noncomputable def completedPart (n : Nat) : EvalRec := fun c =>
  ⟨fun s => @ite _ (Completes (evalFuel n c) s) (Classical.propDecidable _)
    ((evalFuel n c).runState s) (.error .fuelExhausted, s)⟩

theorem evalFuel_approx_completedPart (n : Nat) : evalFuel n ⊑ completedPart n := by
  intro c s
  by_cases hc : Completes (evalFuel n c) s
  · right; simp only [completedPart, ite_eq_left hc]
  · left; exact Classical.not_not.mp hc

/-- **INVARIANT TRANSFER.** -/
theorem invariant_transfer (R : EvalState → EvalState → Prop) (hrefl : ∀ s, R s s)
    (hbody : ∀ rec : EvalRec, (∀ c, Preserves R (rec c)) → ∀ c, Preserves R (evalStep rec c)) :
    ∀ n c s, Completes (evalFuel n c) s → R s ((evalFuel n c).runState s).2 := by
  intro n
  induction n with
  | zero => intro c s hc; exact absurd rfl hc
  | succ n ih =>
    intro c s hc
    have hpart : ∀ c, Preserves R (completedPart n c) := by
      intro c' s'
      by_cases hc' : Completes (evalFuel n c') s'
      · simp only [completedPart, ite_eq_left hc']; exact ih c' s' hc'
      · simp only [completedPart, ite_eq_right hc']; exact hrefl s'
    have hstep := evalStep_monotone _ _ (evalFuel_approx_completedPart n) c s
    have hne := (evalFuel_completes_iff (n + 1) c s).1 hc
    rw [evalFuel_succ] at hne ⊢
    by_cases hraw : ((evalStep (evalFuel n) c).runState s).1 = .error .fuelExhausted
    · rw [normalize_of_incomplete _ s hraw] at hne; exact absurd rfl hne
    · rw [normalize_of_complete _ s hraw]
      rcases hstep with hi | he
      · exfalso; apply hraw; unfold EvalM.IsIncompleteAt at hi; rw [hi]
      · rw [he]; exact hbody _ hpart c s

/-- Production preserves every such invariant, unconditionally (its kernel-level fallback for a
    divergent run keeps the entry state). -/
theorem production_preserves (R : EvalState → EvalState → Prop) (hrefl : ∀ s, R s s)
    (hbody : ∀ rec : EvalRec, (∀ c, Preserves R (rec c)) → ∀ c, Preserves R (evalStep rec c))
    (c : EvalCall) : Preserves R (evalUnbounded c) := by
  intro s
  by_cases hc : ProductionCompletes (evalUnbounded c) s
  · obtain ⟨m, hr, hm⟩ := (production_completes_iff c s _).1 ⟨rfl, hc⟩
    rw [← hr]
    exact invariant_transfer R hrefl hbody m c s hm
  · have hs : (evalUnbounded c).runState s = (.error .fuelExhausted, s) := by
      unfold ProductionCompletes at hc
      have hdef : (evalUnbounded c).runState s = (searchFuel c s initialFuel).getD (.error .fuelExhausted, s) := rfl
      rw [hdef] at hc ⊢
      cases hsearch : searchFuel c s initialFuel with
      | none => rfl
      | some r =>
        exfalso
        obtain ⟨m, hr, hm⟩ := searchFuel_sound c s _ _ hsearch
        rw [hsearch] at hc
        apply hc
        simp only [Option.getD_some]
        rw [← hr]; exact (evalFuel_completes_iff m c s).1 hm
    rw [hs]; exact hrefl s

/-! ## Production equations for delegating operations

A body that runs exactly ONE recursive call and then a non-recursive, never-incomplete
continuation gives an exact production EQUATION (no completion premise: a divergent callee makes
both sides the same non-completing outcome). It is how a call that delegates and then continues
is rewritten to its delegate (e.g. `evalAlgOutputCountedCore` to the prepared core). The
plain/counted projections of the evaluator (FORMAL-05) no longer need it: they are derived
answers, so their equations below hold by definition. -/

theorem production_incomplete_state (c : EvalCall) (s : EvalState)
    (hc : ¬ ProductionCompletes (evalUnbounded c) s) :
    (evalUnbounded c).runState s = (.error .fuelExhausted, s) := by
  unfold ProductionCompletes at hc
  have hdef : (evalUnbounded c).runState s = (searchFuel c s initialFuel).getD (.error .fuelExhausted, s) := rfl
  rw [hdef] at hc ⊢
  cases hsearch : searchFuel c s initialFuel with
  | none => rfl
  | some r =>
    exfalso
    obtain ⟨m, hr, hm⟩ := searchFuel_sound c s _ _ hsearch
    rw [hsearch] at hc
    apply hc
    simp only [Option.getD_some]
    rw [← hr]; exact (evalFuel_completes_iff m c s).1 hm

/-- **Production's exact outcome, read off its body**, for every call and entry state, with no
    completion premise. It is the body's outcome and exit state over the production operations
    where that run completes (`production_folds`). Otherwise it is the incomplete outcome with the
    entry state (`production_incomplete_state`), which may differ from the body's exit state. -/
theorem production_eq_step_or_entry (c : EvalCall) (s : EvalState) :
    (evalUnbounded c).runState s =
      if ((evalStep evalUnbounded c).runState s).1.isIncomplete then (.error .fuelExhausted, s)
      else (evalStep evalUnbounded c).runState s := by
  split
  · next hi =>
      apply production_incomplete_state
      intro hp
      exact ((production_completes_iff_step c s).1 hp) (Except.isIncomplete_eq_true hi)
  · next hi =>
      apply production_folds
      intro h
      apply hi
      rw [h]
      rfl

/-- info: 'KatLang.EvaluatorCore.production_eq_step_or_entry' depends on axioms: [propext, Classical.choice, Quot.sound] -/
#guard_msgs (whitespace := lax) in
#print axioms production_eq_step_or_entry

theorem EvalM.bind_pure' {α : Type} (m : EvalM α) : m >>= (fun x => pure x) = m := by
  apply EvalM.ext; intro s
  rw [EvalM.bind_runState]
  rcases m.runState s with ⟨o, t⟩
  cases o <;> rfl

/-- **THE DELEGATION EQUATION.** -/
theorem delegation_equation (c c' : EvalCall) (k : c'.Ret → EvalM c.Ret)
    (hstep : ∀ rec : EvalRec, evalStep rec c = rec c' >>= k)
    (hk : ∀ v t, ((k v).runState t).1 ≠ .error .fuelExhausted) :
    evalUnbounded c = evalUnbounded c' >>= k := by
  apply EvalM.ext; intro s
  rw [EvalM.bind_runState]
  by_cases hc' : ProductionCompletes (evalUnbounded c') s
  · obtain ⟨m, hr, hm⟩ := (production_completes_iff c' s _).1 ⟨rfl, hc'⟩
    have hne := (evalFuel_completes_iff m c' s).1 hm
    rw [← hr]
    rcases hrun : (evalFuel m c').runState s with ⟨o, t⟩
    rw [hrun] at hne
    -- the core at fuel m+1 runs the continuation over the completed callee outcome
    -- the core at fuel m+1 runs the continuation over the completed callee outcome; the
    -- production outcome of `c` is that run
    have key : ∀ r : Except Error c.Ret × EvalState,
        (evalStep (evalFuel m) c).runState s = r → r.1 ≠ .error .fuelExhausted →
        (evalUnbounded c).runState s = r := by
      intro r hr' hne'
      have hfuel : (evalFuel (m + 1) c).runState s = r := by
        rw [evalFuel_succ, normalize_of_complete _ s (by rw [hr']; exact hne'), hr']
      exact ((production_completes_iff c s r).2
        ⟨m + 1, hfuel, (evalFuel_completes_iff (m + 1) c s).2 (by rw [hfuel]; exact hne')⟩).1
    cases o with
    | ok a =>
      apply key
      · rw [hstep, EvalM.bind_runState, hrun]
      · exact hk a t
    | error e =>
      apply key
      · rw [hstep, EvalM.bind_runState, hrun]
      · intro h; apply hne; simp only at h ⊢; injection h with h; rw [h]
  · rw [production_incomplete_state c' s hc']
    apply production_incomplete_state c s
    intro hc
    obtain ⟨m, hr, hm⟩ := (production_completes_iff c s _).1 ⟨rfl, hc⟩
    cases m with
    | zero => exact hm rfl
    | succ j =>
      apply hc'
      by_cases hj : Completes (evalFuel j c') s
      · exact ((production_completes_iff c' s _).2 ⟨j, rfl, hj⟩).2
      · exfalso; apply hm
        have hinc : (evalFuel j c').runState s = (.error .fuelExhausted, {}) := Classical.not_not.mp hj
        unfold EvalM.IsIncompleteAt
        rw [evalFuel_succ, hstep]
        apply normalize_of_incomplete
        rw [EvalM.bind_runState, hinc]

theorem pure_never_incomplete {α : Type} (a : α) (t : EvalState) :
    ((pure a : EvalM α).runState t).1 ≠ .error .fuelExhausted := nofun

/-- **Forwarding equation**: a body that IS one recursive call. -/
theorem forwarding_equation (c c' : EvalCall) (hty : c'.Ret = c.Ret)
    (hstep : ∀ rec : EvalRec, evalStep rec c = rec c' >>= (fun x => pure (cast hty x))) :
    evalUnbounded c = evalUnbounded c' >>= (fun x => pure (cast hty x)) :=
  delegation_equation c c' _ hstep (fun _ _ => nofun)

/-! ### FORMAL-05 at the evaluator level: every plain operation is its counted twin's VALUE

By definition: a plain operation is a derived answer (`lean/KatLang.lean` § Derived answers), the
function `do let out <- <counted twin>; pure out.fst` of the production operations. Until the
projection-only constructors were removed these were consequences of `delegation_equation`. -/

theorem eval_is_counted_projection (e : Expr) (ctx : EvalCtx) (env : ValEnv) :
    eval e ctx env = evalCounted e ctx env >>= fun out => pure out.fst :=
  rfl

theorem evalCallExpr_is_counted_projection (f : Expr) (args : OutputBundle) (ctx : EvalCtx) (env : ValEnv) :
    evalCallExpr f args ctx env = evalCallCountedExpr f args ctx env >>= fun out => pure out.fst :=
  rfl

theorem evalDotCall_is_counted_projection (target : Expr) (name : Ident) (fallback : Expr)
    (argsOpt : Option OutputBundle) (ctx : EvalCtx) (env : ValEnv) :
    evalDotCall target name fallback argsOpt ctx env =
      evalDotCallCounted target name fallback argsOpt ctx env >>= fun out => pure out.fst :=
  rfl

theorem evalUserCall_is_counted_projection (callee : Algorithm) (args : OutputBundle) (ctx : EvalCtx)
    (env : ValEnv) :
    evalUserCall callee args ctx env = evalUserCallCounted callee args ctx env >>= fun out => pure out.fst :=
  rfl

theorem evalConditionalCall_is_counted_projection (callee : Algorithm) (args : OutputBundle)
    (ctx : EvalCtx) (env : ValEnv) (calleeName : String) :
    evalConditionalCall callee args ctx env calleeName =
      evalConditionalCallCounted callee args ctx env calleeName >>= fun out => pure out.fst :=
  rfl

theorem evalResolvedCall_is_counted_projection (callee : Algorithm) (args : OutputBundle)
    (ctx : EvalCtx) (env : ValEnv) (calleeName : String) :
    evalResolvedCall callee args ctx env calleeName =
      evalResolvedCallCounted callee args ctx env calleeName >>= fun out => pure out.fst :=
  rfl

theorem evalResolvedCallbackCall_is_counted_projection (callee : Algorithm) (args : List CountedResult)
    (ctx : EvalCtx) (env : ValEnv) (calleeName : String) :
    evalResolvedCallbackCall callee args ctx env calleeName =
      evalResolvedCallbackCallCounted callee args ctx env calleeName >>= fun out => pure out.fst :=
  rfl

theorem applyBuiltin_is_counted_projection (b : Builtin) (args : List ResolvedArgumentAlgorithm)
    (ctx : EvalCtx) (env : ValEnv) :
    applyBuiltin b args ctx env = applyBuiltinCounted b args ctx env >>= fun out => pure out.fst :=
  rfl

theorem evalAlgOutputCore_is_counted_projection (a : Algorithm) (ctx : EvalCtx) (env : ValEnv) :
    evalAlgOutputCore a ctx env = evalAlgOutputCountedCore a ctx env >>= fun out => pure out.fst :=
  rfl

theorem evalZeroArgPropertyAccess_is_counted_projection (accessKind : ZeroArgPropertyAccessKind)
    (owner : Algorithm) (binding : PropDef) (resolvedAlgorithm : Algorithm) (ctx : EvalCtx) (env : ValEnv) :
    evalZeroArgPropertyAccess accessKind owner binding resolvedAlgorithm ctx env =
      evalZeroArgPropertyAccessCounted accessKind owner binding resolvedAlgorithm ctx env >>=
        fun out => pure out.fst :=
  rfl

theorem evalZeroArgumentDemandOutput_is_counted_projection (a : Algorithm) (ctx : EvalCtx) (env : ValEnv) :
    evalZeroArgumentDemandOutput a ctx env =
      evalZeroArgumentDemandOutputCounted a ctx env >>= fun out => pure out.fst :=
  rfl

theorem evalArgumentValue_is_counted_projection (arg : ResolvedArgumentAlgorithm) (ctx : EvalCtx)
    (env : ValEnv) :
    evalArgumentValue arg ctx env = evalArgumentValueCounted arg ctx env >>= fun out => pure out.fst :=
  rfl

theorem evalCaptureValue_is_counted_projection (rows : OutputBundle) (ctx : EvalCtx) (env : ValEnv) :
    evalCaptureValue rows ctx env = evalCaptureCountedCore rows ctx env >>= fun out => pure out.fst :=
  rfl



end KatLang.EvaluatorCore
