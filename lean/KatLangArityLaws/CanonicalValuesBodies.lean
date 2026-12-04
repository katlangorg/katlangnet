import KatLangArityLaws.CanonicalValuesHelpers

open KatLang KatLang.AddressInvariant KatLang.EvaluatorCore

/-!
# Q-50 (VAL-03): the per-body obligation of the canonical-value invariant

For EVERY evaluator body `EvalBody.X` (one per `EvalCall` constructor, 82 in all), from an answer
`rec` that keeps the call contract (`RecCanon rec`), the body keeps the contract of its own call:
`CSound (EvalBody.X rec …) (CallPostC c)` under `CallPreC c` (`X_canon`), hence
`evalStep_canon : BodyCanon`. The proofs are the syntax-directed procedure `cs_tac`
(`CanonicalValuesTactic`) over the bodies as defined in `lean/KatLang.lean`, with the callback
contracts of the recursive answer discharged here once (`routeC_rec`, `channelsC_rec`,
`capsC_rec`) and the bodies' local loops proved by their own inductions.

WHERE THE GUARANTEE IS ESTABLISHED. No body is given a canonical value it did not receive from
its contract or read from a `CInv` state, and each of these is the one place a shape could go
wrong:

* **capture** — `evalOutputRowsPreparedCore` combines its rows shallowly (`combineOutputSlots`):
  one slot is that slot, several form one sequence (`canon_combineOutputSlots`);
* **selection** — `evalCounted`'s `.index` arm reads positions of a canonical receiver and captures
  the selected values the same way (`canon_select`, `canon_selectionResult`);
* **spread** — every written star opens one boundary of a canonical value and re-captures by
  normalization (`peelSpreadLayers_canon`, `canon_openSpreadItems`, `canon_spreadSupplyResult`);
* **structural patterns and collectors** — the binder allocates one Ready cell per opened item
  (`binder_canon`); a collector materializes ONE LIST of its slice's values
  (`canon_makeCollectionListResult`), whatever the slice's length;
* **lazy-list positions** — a list literal, `map`, `filter` and `take` store cell handles; reading
  one is that cell's VALUE demand, canonical by the demand's own contract, and materialization
  rebuilds a sequence at its ORIGINAL length (`materialized_sequence_canon`);
* **calls and property reads** — a value boundary re-counts and never rebuilds
  (`canon_reCountValueBoundary`); the property cache stores and returns canonical results.
-/

namespace KatLang.CanonicalValues

/-! ## The callback contracts of an answer that keeps the call contract -/

section Rec
variable {rec : EvalRec}

theorem classify_canon {resolve : Expr → EvalCtx → EvalM (Option Algorithm)}
    {route : Expr → EvalCtx → EvalM Bool} (hres : ∀ e ctx, CSound (resolve e ctx) (fun r => canon r))
    (hroute : ∀ e ctx, CSound (route e ctx) (fun r => canon r)) (shape : NeedPlan.CallShape) :
    CSound (classifyPlanRouteWith resolve route shape) (fun r => canon r) := by
  unfold classifyPlanRouteWith; cs_tac

theorem demandC_rec (hrec : RecCanon rec) (a : Nat) :
    CSound (rec.demandNeedRecursive a) (fun r => canon r) := by
  cs_tac

theorem projectC_rec (hrec : RecCanon rec) (a : Nat) :
    CSound (rec.projectNeedCallable a) (fun r => canon r) := by
  cs_tac

theorem classifyC_rec (hrec : RecCanon rec) (shape : NeedPlan.CallShape) :
    CSound (classifyPlanRouteWith rec.resolveDotReceiver? rec.algorithmIntrinsicRoute shape)
      (fun r => canon r) :=
  classify_canon (fun e ctx => by cs_tac) (fun e ctx => by cs_tac) shape

attribute [cs_spec] classifyC_rec

/-- The planned `.Algorithm` invocation's callee read (D-3) keeps the invariant. -/
theorem plannedLinkCallable_canon (hrec : RecCanon rec) (link : Nat) :
    CSound (EvalBody.plannedLinkCallable rec link) (fun r => canon r) := by
  unfold EvalBody.plannedLinkCallable EvalBody.plannedReceiverValue EvalBody.invocationReceiverValue
  cs_tac

theorem routeC_rec (hrec : RecCanon rec) : RouteC rec.planRoute :=
  ⟨fun e ctx => by show CSound (rec.resolveCalleeAlg e ctx) _; cs_tac,
   fun a ctx => by show CSound (rec.needPlanNormalizeCallee a ctx) _; cs_tac,
   fun origin callee cells ctx env name he => by
     show CSound (rec.evalSuppliedCallCounted origin callee cells ctx env name) _; cs_tac,
   fun e ctx env he => by show CSound (rec.evalSupplySpread e ctx env) _; cs_tac,
   fun shape => classifyC_rec hrec shape,
   fun a => plannedLinkCallable_canon hrec a⟩

end Rec

attribute [cs_lemmas] routeC_rec

/-! ## The two shells and the binder's capabilities -/

/-- **THE COMPLETION WRITE POINT** (`NeedDemand.step`): the outcome a cell completes with is the
    captured outcome of its suspension's computation, canonical by that computation's contract —
    a Ready payload and a transported position read by `CInv`, an expression by `ev`, a plan and a
    deferred application by the route's dispatch, a collector as ONE LIST of its slice's values. -/
theorem demandStep_canon {ev : Expr → EvalCtx → ValEnv → EvalM CountedResult} {route : NeedPlan.Route}
    {demand : Nat → EvalM CountedResult} {a : Nat}
    (hev : ∀ e ctx env, canon env → CSound (ev e ctx env) (fun r => canon r)) (hr : RouteC route)
    (hd : ∀ a, CSound (demand a) (fun r => canon r)) :
    CSound (NeedDemand.step ev route demand a) (fun r => canon r) := by
  unfold NeedDemand.step NeedDemand.suspendedValue; cs_tac

theorem projStep_canon {written : Expr → EvalCtx → EvalM (Option Algorithm)}
    (hw : ∀ e ctx, CSound (written e ctx) (fun r => canon r)) {a : Nat} :
    CSound (NeedProjection.step (NeedProjection.suspended written) a) (fun r => canon r) := by
  unfold NeedProjection.step NeedProjection.suspended; cs_tac

theorem channelsC_shell {ev : Nat → Expr → EvalCtx → ValEnv → EvalM CountedResult} {route : NeedPlan.Route}
    {demand : Nat → EvalM CountedResult} {written : Nat → Expr → EvalCtx → EvalM (Option Algorithm)}
    (hev : ∀ a e ctx env, canon env → CSound (ev a e ctx env) (fun r => canon r)) (hr : RouteC route)
    (hd : ∀ a, CSound (demand a) (fun r => canon r))
    (hw : ∀ a e ctx, CSound (written a e ctx) (fun r => canon r)) :
    ChannelsC (NeedChannels.shell ev route demand written) :=
  ⟨fun a => demandStep_canon (hev a) hr hd, fun a => projStep_canon (hw a)⟩

theorem channelsC_rec {rec : EvalRec} (hrec : RecCanon rec) : ChannelsC rec.bindingChannels :=
  channelsC_shell
    (fun a e ctx env he => by show CSound (rec.evalSuppliedAt a e ctx env) _; cs_tac)
    (routeC_rec hrec) (demandC_rec hrec)
    (fun a e ctx => by show CSound (rec.projectNeedWrittenAt a e ctx) _; cs_tac)

theorem capsC_of_channels {channels : NeedChannels} (hc : ChannelsC channels) :
    CapsC (NeedChannels.capabilities channels) where
  value := hc.value
  callable := hc.callable
  positions := by
    intro a
    obtain ⟨demand, project⟩ := channels
    have hd : ∀ a, CSound (demand a) (fun r => canon r) := hc.value
    show CSound (do
      let (value, count) <- demand a
      match value with
      | .pendingList candidates =>
          pure (Result.listValue (<- LazyList.positions demand none candidates), count)
      | _ => pure (value, count) : EvalM CountedResult) (fun r => canon r)
    unfold LazyList.positions
    cs_tac
  whole := by
    intro a
    obtain ⟨demand, project⟩ := channels
    have hd : ∀ a, CSound (demand a) (fun r => canon r) := hc.value
    show CSound (do
      let (value, count) <- demand a
      pure (<- materializeVia demand value, count) : EvalM CountedResult) (fun r => canon r)
    cs_tac
  allocate := fun _ hs => allocate_canon hs
  reference := fun a => by
    show CSound (NeedPlan.reference a) (fun r => canon r)
    unfold NeedPlan.reference NeedPlan.reify
    cs_tac

theorem capsC_rec {rec : EvalRec} (hrec : RecCanon rec) : CapsC rec.bindingChannels.capabilities :=
  capsC_of_channels (channelsC_rec hrec)

attribute [cs_lemmas] channelsC_rec capsC_rec capsC_of_channels

/-! ## The bodies' local loops -/

section Loops
variable {rec : EvalRec} (hrec : RecCanon rec)
include hrec

theorem outputRowsCollect_canon {rowCtx : EvalCtx} {env : ValEnv} (he : canon env) :
    ∀ (rows : List Expr) {acc : List Result} {emitted : Nat}, canon acc →
      CSound (EvalBody.evalOutputRowsPreparedCore.collect rec rowCtx env rows acc emitted)
        (fun p => canon p) := by
  intro rows
  induction rows with
  | nil => intro acc emitted hacc; unfold EvalBody.evalOutputRowsPreparedCore.collect; cs_tac
  | cons e rest ih => intro acc emitted hacc; unfold EvalBody.evalOutputRowsPreparedCore.collect; cs_tac

theorem explicitRowsCollect_canon {rowCtx : EvalCtx} {env : ValEnv} (he : canon env) :
    ∀ (rows : List Expr) {acc : List Result}, canon acc →
      CSound (EvalBody.evalExplicitSequenceValueRowSlots.collect rec rowCtx env rows acc)
        (fun xs => canon xs) := by
  intro rows
  induction rows with
  | nil => intro acc hacc; unfold EvalBody.evalExplicitSequenceValueRowSlots.collect; cs_tac
  | cons e rest ih => intro acc hacc; unfold EvalBody.evalExplicitSequenceValueRowSlots.collect; cs_tac

theorem listLiteralCollect_canon {ctx : EvalCtx} {env : ValEnv} (he : canon env) :
    ∀ (elements : List Expr) {acc : List Result}, canon acc →
      CSound (EvalBody.evalListLiteralCounted.collect rec ctx env elements acc) (fun xs => canon xs) := by
  intro elements
  induction elements with
  | nil => intro acc hacc; unfold EvalBody.evalListLiteralCounted.collect; cs_tac
  | cons e rest ih => intro acc hacc; unfold EvalBody.evalListLiteralCounted.collect; cs_tac

theorem sequenceConstructLoop_canon {ctx : EvalCtx} {env : ValEnv} (he : canon env) :
    ∀ (leaves : List Expr) {items : List Result}, canon items →
      CSound (EvalBody.evalSequenceConstructCounted.loop rec ctx env leaves items) (fun r => canon r) := by
  intro leaves
  induction leaves with
  | nil => intro items hitems; unfold EvalBody.evalSequenceConstructCounted.loop; cs_tac
  | cons e rest ih => intro items hitems; unfold EvalBody.evalSequenceConstructCounted.loop; cs_tac

theorem prepareControls_canon {b : Builtin} {ctx : EvalCtx} {env : ValEnv} (he : canon env) :
    ∀ (descriptors : List SequenceBuiltinSuffixArgDescriptor) {items : List CallableCallItem}, canon items →
      CSound (EvalBody.bindSequenceBuiltinArguments.prepareControls rec b ctx env descriptors items)
        (fun xs => canon xs) := by
  intro descriptors
  induction descriptors with
  | nil =>
    intro items hitems
    cases items <;> (unfold EvalBody.bindSequenceBuiltinArguments.prepareControls; cs_tac)
  | cons d rest ih =>
    intro items hitems
    cases items <;> (unfold EvalBody.bindSequenceBuiltinArguments.prepareControls; cs_tac)

omit hrec in
theorem reduceChain_canon {stepAlg : Algorithm} {ctx : EvalCtx} {env : ValEnv} (he : canon env) :
    ∀ (items : List CountedResult) {accumulator : Nat}, canon items →
      CSound (EvalBody.evalReduceCounted.chain stepAlg ctx env accumulator items) (fun a => canon a) := by
  intro items
  induction items with
  | nil => intro accumulator hitems; unfold EvalBody.evalReduceCounted.chain; cs_tac
  | cons i rest ih => intro accumulator hitems; unfold EvalBody.evalReduceCounted.chain; cs_tac

theorem filterLoop_canon {predicateAlg : Algorithm} {ctx : EvalCtx} {env : ValEnv} (he : canon env) :
    ∀ (items : List CountedResult) {index : Nat}, canon items →
      CSound (EvalBody.evalFilterCounted.filterLoop rec predicateAlg ctx env index items)
        (fun xs => canon xs) := by
  intro items
  induction items with
  | nil => intro index hitems; unfold EvalBody.evalFilterCounted.filterLoop; cs_tac
  | cons i rest ih => intro index hitems; unfold EvalBody.evalFilterCounted.filterLoop; cs_tac

theorem mapLoop_canon {transformAlg : Algorithm} {ctx : EvalCtx} {env : ValEnv} (he : canon env) :
    ∀ (items : List CountedResult), canon items →
      CSound (EvalBody.evalMapCounted.mapLoop rec transformAlg ctx env items) (fun xs => canon xs) := by
  intro items
  induction items with
  | nil => intro hitems; unfold EvalBody.evalMapCounted.mapLoop; cs_tac
  | cons i rest ih => intro hitems; unfold EvalBody.evalMapCounted.mapLoop; cs_tac

theorem repeatLoop_canon {ctx : EvalCtx} {env : ValEnv} {step : ResolvedArgumentAlgorithm}
    {stepName : String} (he : canon env) :
    ∀ (remaining : Nat) {cells : List NeedSupply.Sourced},
      CSound (EvalBody.applyBuiltinCounted.repeatLoop rec ctx env step stepName remaining cells)
        (fun xs => canon xs) := by
  intro remaining
  induction remaining with
  | zero => intro cells; unfold EvalBody.applyBuiltinCounted.repeatLoop; cs_tac
  | succ k ih => intro cells; unfold EvalBody.applyBuiltinCounted.repeatLoop; cs_tac

/-- The bare read at a VALUE terminal (OD-E, M4★): one evaluator call per terminal kind. -/
theorem terminalAccess_canon {t : AliasTerminal} {ctx : EvalCtx} {env : ValEnv} (he : canon env) :
    CSound (EvalBody.terminalAccess rec t ctx env) (fun r => canon r) := by
  cases t <;> (unfold EvalBody.terminalAccess; cs_tac)

theorem retainedCellSlice_canon : ∀ (fuel : Nat) {address : Nat},
    CSound (EvalBody.retainedCellSlice? rec fuel address) (fun r => canon r) := by
  intro fuel
  induction fuel with
  | zero => intro address; unfold EvalBody.retainedCellSlice?; cs_tac
  | succ n ih =>
    intro address
    unfold EvalBody.retainedCellSlice? EvalBody.transparentRetainedCell? EvalBody.staticReferenceTerminal
    cs_tac

end Loops

attribute [cs_spec] outputRowsCollect_canon explicitRowsCollect_canon listLiteralCollect_canon
  sequenceConstructLoop_canon prepareControls_canon reduceChain_canon filterLoop_canon mapLoop_canon
  repeatLoop_canon terminalAccess_canon retainedCellSlice_canon

/-! ## The bodies -/

section Bodies
variable {rec : EvalRec} (hrec : RecCanon rec)
include hrec

theorem whileLoop_canon (step : ResolvedArgumentAlgorithm) (ctx : EvalCtx) (env : ValEnv) (stepName : String) (cells : List NeedSupply.Sourced)
    (hpre : CallPreC (.whileLoop step ctx env stepName cells)) :
    CSound (EvalBody.whileLoop rec step ctx env stepName cells) (CallPostC (.whileLoop step ctx env stepName cells)) := by
  unfold EvalBody.whileLoop; cs_tac

theorem aliasStepIsRuntime_canon (step : Algorithm) (target : Expr) (ctx : EvalCtx) (visited : List AliasChaseKey)
    (_hpre : CallPreC (.aliasStepIsRuntime step target ctx visited)) :
    CSound (EvalBody.aliasStepIsRuntime rec step target ctx visited) (CallPostC (.aliasStepIsRuntime step target ctx visited)) := by
  unfold EvalBody.aliasStepIsRuntime; cs_tac

theorem aliasValue_canon (wired : Algorithm) (ctx : EvalCtx) (env : ValEnv)
    (hpre : CallPreC (.aliasValue wired ctx env)) :
    CSound (EvalBody.aliasValue rec wired ctx env) (CallPostC (.aliasValue wired ctx env)) := by
  unfold EvalBody.aliasValue; cs_tac

theorem resolveAliasChase_canon (followCarriers projectRuntime : Bool) (a : Algorithm) (ctx : EvalCtx) (visited : List AliasChaseKey) (last : Option (Algorithm × PropDef))
    (_hpre : CallPreC (.resolveAliasChase followCarriers projectRuntime a ctx visited last)) :
    CSound (EvalBody.resolveAliasChase rec followCarriers projectRuntime a ctx visited last) (CallPostC (.resolveAliasChase followCarriers projectRuntime a ctx visited last)) := by
  unfold EvalBody.resolveAliasChase; cs_tac

theorem resolveAliasTarget_canon (a : Algorithm) (ctx : EvalCtx)
    (_hpre : CallPreC (.resolveAliasTarget a ctx)) :
    CSound (EvalBody.resolveAliasTarget rec a ctx) (CallPostC (.resolveAliasTarget a ctx)) := by
  unfold EvalBody.resolveAliasTarget; cs_tac

theorem resolveAliasStructure_canon (a : Algorithm) (ctx : EvalCtx)
    (_hpre : CallPreC (.resolveAliasStructure a ctx)) :
    CSound (EvalBody.resolveAliasStructure rec a ctx) (CallPostC (.resolveAliasStructure a ctx)) := by
  unfold EvalBody.resolveAliasStructure; cs_tac

theorem resolveAliasValueTarget_canon (a : Algorithm) (ctx : EvalCtx)
    (_hpre : CallPreC (.resolveAliasValueTarget a ctx)) :
    CSound (EvalBody.resolveAliasValueTarget rec a ctx) (CallPostC (.resolveAliasValueTarget a ctx)) := by
  unfold EvalBody.resolveAliasValueTarget; cs_tac

theorem aliasOriginBinding?_canon (a : Algorithm) (ctx : EvalCtx)
    (_hpre : CallPreC (.aliasOriginBinding? a ctx)) :
    CSound (EvalBody.aliasOriginBinding? rec a ctx) (CallPostC (.aliasOriginBinding? a ctx)) := by
  unfold EvalBody.aliasOriginBinding?; cs_tac

theorem lookupLexicalProperty_canon (a : Algorithm) (name : Ident) (ctx : EvalCtx)
    (_hpre : CallPreC (.lookupLexicalProperty a name ctx)) :
    CSound (EvalBody.lookupLexicalProperty rec a name ctx) (CallPostC (.lookupLexicalProperty a name ctx)) := by
  unfold EvalBody.lookupLexicalProperty; cs_tac

theorem lookupLexicalValueProperty_canon (a : Algorithm) (name : Ident) (ctx : EvalCtx)
    (_hpre : CallPreC (.lookupLexicalValueProperty a name ctx)) :
    CSound (EvalBody.lookupLexicalValueProperty rec a name ctx) (CallPostC (.lookupLexicalValueProperty a name ctx)) := by
  unfold EvalBody.lookupLexicalValueProperty; cs_tac

theorem needPlanNormalizeCallee_canon (callee : Algorithm) (ctx : EvalCtx)
    (_hpre : CallPreC (.needPlanNormalizeCallee callee ctx)) :
    CSound (EvalBody.needPlanNormalizeCallee rec callee ctx) (CallPostC (.needPlanNormalizeCallee callee ctx)) := by
  unfold EvalBody.needPlanNormalizeCallee; cs_tac

theorem resolveAlg_canon (e : Expr) (ctx : EvalCtx)
    (_hpre : CallPreC (.resolveAlg e ctx)) :
    CSound (EvalBody.resolveAlg rec e ctx) (CallPostC (.resolveAlg e ctx)) := by
  unfold EvalBody.resolveAlg; cs_tac

theorem projectNeedCallable_canon (address : Nat)
    (_hpre : CallPreC (.projectNeedCallable address)) :
    CSound (EvalBody.projectNeedCallable rec address) (CallPostC (.projectNeedCallable address)) := by
  unfold EvalBody.projectNeedCallable; cs_tac

theorem projectNeedWrittenAt_canon (address : Nat) (source : Expr) (caller : EvalCtx)
    (_hpre : CallPreC (.projectNeedWrittenAt address source caller)) :
    CSound (EvalBody.projectNeedWrittenAt rec address source caller) (CallPostC (.projectNeedWrittenAt address source caller)) := by
  unfold EvalBody.projectNeedWrittenAt; cs_tac

theorem linkCallable_canon (address : Nat)
    (_hpre : CallPreC (.linkCallable address)) :
    CSound (EvalBody.linkCallable rec address) (CallPostC (.linkCallable address)) := by
  unfold EvalBody.linkCallable; cs_tac

theorem projectParameterCallable_canon (x : Ident) (ctx : EvalCtx)
    (_hpre : CallPreC (.projectParameterCallable x ctx)) :
    CSound (EvalBody.projectParameterCallable rec x ctx) (CallPostC (.projectParameterCallable x ctx)) := by
  unfold EvalBody.projectParameterCallable; cs_tac

theorem projectNeedWritten_canon (source : Expr) (caller : EvalCtx)
    (_hpre : CallPreC (.projectNeedWritten source caller)) :
    CSound (EvalBody.projectNeedWritten rec source caller) (CallPostC (.projectNeedWritten source caller)) := by
  unfold EvalBody.projectNeedWritten; cs_tac

theorem projectNeedStructuralMember_canon (source : Expr) (ctx : EvalCtx)
    (_hpre : CallPreC (.projectNeedStructuralMember source ctx)) :
    CSound (EvalBody.projectNeedStructuralMember rec source ctx) (CallPostC (.projectNeedStructuralMember source ctx)) := by
  unfold EvalBody.projectNeedStructuralMember; cs_tac

theorem resolveCalleeAlg_canon (f : Expr) (ctx : EvalCtx)
    (_hpre : CallPreC (.resolveCalleeAlg f ctx)) :
    CSound (EvalBody.resolveCalleeAlg rec f ctx) (CallPostC (.resolveCalleeAlg f ctx)) := by
  unfold EvalBody.resolveCalleeAlg; cs_tac

theorem expectPreparedSequenceBuiltinAlgorithmSuffixArg_canon (b : Builtin) (descriptors : List SequenceBuiltinSuffixArgDescriptor) (args : List PreparedSequenceBuiltinSuffixArg) (index : Nat)
    (_hpre : CallPreC (.expectPreparedSequenceBuiltinAlgorithmSuffixArg b descriptors args index)) :
    CSound (EvalBody.expectPreparedSequenceBuiltinAlgorithmSuffixArg rec b descriptors args index) (CallPostC (.expectPreparedSequenceBuiltinAlgorithmSuffixArg b descriptors args index)) := by
  unfold EvalBody.expectPreparedSequenceBuiltinAlgorithmSuffixArg; cs_tac

theorem resolveDotReceiver?_canon (e : Expr) (ctx : EvalCtx)
    (_hpre : CallPreC (.resolveDotReceiver? e ctx)) :
    CSound (EvalBody.resolveDotReceiver? rec e ctx) (CallPostC (.resolveDotReceiver? e ctx)) := by
  unfold EvalBody.resolveDotReceiver?; cs_tac

theorem resolveDotReceiver_canon (e : Expr) (ctx : EvalCtx)
    (_hpre : CallPreC (.resolveDotReceiver e ctx)) :
    CSound (EvalBody.resolveDotReceiver rec e ctx) (CallPostC (.resolveDotReceiver e ctx)) := by
  unfold EvalBody.resolveDotReceiver; cs_tac

theorem algorithmIntrinsicRoute_canon (receiver : Expr) (ctx : EvalCtx)
    (_hpre : CallPreC (.algorithmIntrinsicRoute receiver ctx)) :
    CSound (EvalBody.algorithmIntrinsicRoute rec receiver ctx) (CallPostC (.algorithmIntrinsicRoute receiver ctx)) := by
  unfold EvalBody.algorithmIntrinsicRoute; cs_tac

theorem demandNeedRecursive_canon (address : Nat)
    (_hpre : CallPreC (.demandNeedRecursive address)) :
    CSound (EvalBody.demandNeedRecursive rec address) (CallPostC (.demandNeedRecursive address)) := by
  unfold EvalBody.demandNeedRecursive; cs_tac

theorem evalSuppliedAt_canon (address : Nat) (e : Expr) (ctx : EvalCtx) (env : ValEnv)
    (hpre : CallPreC (.evalSuppliedAt address e ctx env)) :
    CSound (EvalBody.evalSuppliedAt rec address e ctx env) (CallPostC (.evalSuppliedAt address e ctx env)) := by
  unfold EvalBody.evalSuppliedAt; cs_tac

theorem linkValue_canon (address : Nat)
    (_hpre : CallPreC (.linkValue address)) :
    CSound (EvalBody.linkValue rec address) (CallPostC (.linkValue address)) := by
  unfold EvalBody.linkValue; cs_tac

theorem algorithmOfValue_canon (val : Result) (argsOpt : Option OutputBundle) (ctx : EvalCtx) (env : ValEnv)
    (hpre : CallPreC (.algorithmOfValue val argsOpt ctx env)) :
    CSound (EvalBody.algorithmOfValue rec val argsOpt ctx env) (CallPostC (.algorithmOfValue val argsOpt ctx env)) := by
  unfold EvalBody.algorithmOfValue; cs_tac

theorem capturedCallee_canon (callee : Nat)
    (_hpre : CallPreC (.capturedCallee callee)) :
    CSound (EvalBody.capturedCallee rec callee) (CallPostC (.capturedCallee callee)) := by
  unfold EvalBody.capturedCallee; cs_tac

theorem referenceReceiverValue_canon (target : Expr) (targetAlg : Algorithm) (ctx : EvalCtx) (env : ValEnv)
    (hpre : CallPreC (.referenceReceiverValue target targetAlg ctx env)) :
    CSound (EvalBody.referenceReceiverValue rec target targetAlg ctx env) (CallPostC (.referenceReceiverValue target targetAlg ctx env)) := by
  unfold EvalBody.referenceReceiverValue; cs_tac

theorem algorithmCalleeOf_canon (receiver : Expr) (ctx : EvalCtx) (env : ValEnv)
    (hpre : CallPreC (.algorithmCalleeOf receiver ctx env)) :
    CSound (EvalBody.algorithmCalleeOf rec receiver ctx env) (CallPostC (.algorithmCalleeOf receiver ctx env)) := by
  unfold EvalBody.algorithmCalleeOf; cs_tac

theorem evalSuppliedCallCounted_canon (origin : CalleeOrigin) (callee : Algorithm) (cells : List NeedSupply.Sourced) (ctx : EvalCtx) (env : ValEnv) (calleeName : String)
    (hpre : CallPreC (.evalSuppliedCallCounted origin callee cells ctx env calleeName)) :
    CSound (EvalBody.evalSuppliedCallCounted rec origin callee cells ctx env calleeName) (CallPostC (.evalSuppliedCallCounted origin callee cells ctx env calleeName)) := by
  unfold EvalBody.evalSuppliedCallCounted; cs_tac

theorem evalNeedUserSupply_canon (callee : Algorithm) (cells : List Nat) (ctx : EvalCtx) (env : ValEnv)
    (hpre : CallPreC (.evalNeedUserSupply callee cells ctx env)) :
    CSound (EvalBody.evalNeedUserSupply rec callee cells ctx env) (CallPostC (.evalNeedUserSupply callee cells ctx env)) := by
  unfold EvalBody.evalNeedUserSupply; cs_tac

theorem evalNeedFamilySupply_canon (callee : Algorithm) (cells : List Nat) (ctx : EvalCtx) (env : ValEnv) (calleeName : String)
    (hpre : CallPreC (.evalNeedFamilySupply callee cells ctx env calleeName)) :
    CSound (EvalBody.evalNeedFamilySupply rec callee cells ctx env calleeName) (CallPostC (.evalNeedFamilySupply callee cells ctx env calleeName)) := by
  unfold EvalBody.evalNeedFamilySupply; cs_tac

theorem invokeNeed_canon (arg : ResolvedArgumentAlgorithm)
    (_hpre : CallPreC (.invokeNeed arg)) :
    CSound (EvalBody.invokeNeed rec arg) (CallPostC (.invokeNeed arg)) := by
  unfold EvalBody.invokeNeed; cs_tac

theorem argumentNeed_canon (arg : ResolvedArgumentAlgorithm) (ctx : EvalCtx) (env : ValEnv)
    (hpre : CallPreC (.argumentNeed arg ctx env)) :
    CSound (EvalBody.argumentNeed rec arg ctx env) (CallPostC (.argumentNeed arg ctx env)) := by
  unfold EvalBody.argumentNeed; cs_tac

theorem runNeedStepSlots_canon (step : Algorithm) (ctx : EvalCtx) (env : ValEnv) (cells : List NeedSupply.Sourced) (stepName : String)
    (hpre : CallPreC (.runNeedStepSlots step ctx env cells stepName)) :
    CSound (EvalBody.runNeedStepSlots rec step ctx env cells stepName) (CallPostC (.runNeedStepSlots step ctx env cells stepName)) := by
  unfold EvalBody.runNeedStepSlots; cs_tac

theorem runNeedWhileRound_canon (step : Algorithm) (ctx : EvalCtx) (env : ValEnv) (cells : List NeedSupply.Sourced) (stepName : String)
    (hpre : CallPreC (.runNeedWhileRound step ctx env cells stepName)) :
    CSound (EvalBody.runNeedWhileRound rec step ctx env cells stepName) (CallPostC (.runNeedWhileRound step ctx env cells stepName)) := by
  unfold EvalBody.runNeedWhileRound; cs_tac

theorem evalAlgOutputSlots_canon (a : Algorithm) (ctx : EvalCtx) (env : ValEnv)
    (hpre : CallPreC (.evalAlgOutputSlots a ctx env)) :
    CSound (EvalBody.evalAlgOutputSlots rec a ctx env) (CallPostC (.evalAlgOutputSlots a ctx env)) := by
  unfold EvalBody.evalAlgOutputSlots; cs_tac

theorem formOutputRow_canon (ctx : EvalCtx) (env : ValEnv) (e : Expr)
    (hpre : CallPreC (.formOutputRow ctx env e)) :
    CSound (EvalBody.formOutputRow rec ctx env e) (CallPostC (.formOutputRow ctx env e)) := by
  unfold EvalBody.formOutputRow; cs_tac

theorem whileVerdictSlots_canon (a : Algorithm) (ctx : EvalCtx) (env : ValEnv)
    (hpre : CallPreC (.whileVerdictSlots a ctx env)) :
    CSound (EvalBody.whileVerdictSlots rec a ctx env) (CallPostC (.whileVerdictSlots a ctx env)) := by
  unfold EvalBody.whileVerdictSlots; cs_tac

theorem evalAlgOutputPreparedCore_canon (a : Algorithm) (ctx : EvalCtx) (env : ValEnv)
    (hpre : CallPreC (.evalAlgOutputPreparedCore a ctx env)) :
    CSound (EvalBody.evalAlgOutputPreparedCore rec a ctx env) (CallPostC (.evalAlgOutputPreparedCore a ctx env)) := by
  unfold EvalBody.evalAlgOutputPreparedCore; cs_tac

theorem evalOutputRowsPreparedCore_canon (rows : OutputBundle) (rowCtx : EvalCtx) (env : ValEnv)
    (hpre : CallPreC (.evalOutputRowsPreparedCore rows rowCtx env)) :
    CSound (EvalBody.evalOutputRowsPreparedCore rec rows rowCtx env) (CallPostC (.evalOutputRowsPreparedCore rows rowCtx env)) := by
  unfold EvalBody.evalOutputRowsPreparedCore; cs_tac

theorem evalAlgOutputCountedCore_canon (a : Algorithm) (ctx : EvalCtx) (env : ValEnv)
    (hpre : CallPreC (.evalAlgOutputCountedCore a ctx env)) :
    CSound (EvalBody.evalAlgOutputCountedCore rec a ctx env) (CallPostC (.evalAlgOutputCountedCore a ctx env)) := by
  unfold EvalBody.evalAlgOutputCountedCore; cs_tac

theorem evalZeroArgumentDemandOutputCounted_canon (a : Algorithm) (ctx : EvalCtx) (env : ValEnv)
    (hpre : CallPreC (.evalZeroArgumentDemandOutputCounted a ctx env)) :
    CSound (EvalBody.evalZeroArgumentDemandOutputCounted rec a ctx env) (CallPostC (.evalZeroArgumentDemandOutputCounted a ctx env)) := by
  unfold EvalBody.evalZeroArgumentDemandOutputCounted; cs_tac

theorem evalArgumentValueCounted_canon (arg : ResolvedArgumentAlgorithm) (ctx : EvalCtx) (env : ValEnv)
    (hpre : CallPreC (.evalArgumentValueCounted arg ctx env)) :
    CSound (EvalBody.evalArgumentValueCounted rec arg ctx env) (CallPostC (.evalArgumentValueCounted arg ctx env)) := by
  unfold EvalBody.evalArgumentValueCounted; cs_tac

set_option maxHeartbeats 4000000 in
theorem evalZeroArgPropertyAccessCounted_canon (accessKind : ZeroArgPropertyAccessKind) (owner : Algorithm) (binding : PropDef) (resolvedAlgorithm : Algorithm) (ctx : EvalCtx) (env : ValEnv) (request : ZeroArgPropertyRequest)
    (hpre : CallPreC (.evalZeroArgPropertyAccessCounted accessKind owner binding resolvedAlgorithm ctx env request)) :
    CSound (EvalBody.evalZeroArgPropertyAccessCounted rec accessKind owner binding resolvedAlgorithm ctx env request) (CallPostC (.evalZeroArgPropertyAccessCounted accessKind owner binding resolvedAlgorithm ctx env request)) := by
  unfold EvalBody.evalZeroArgPropertyAccessCounted; cs_tac

theorem evalConditionalCallbackCallCounted_canon (callee : Algorithm) (args : List CountedResult) (ctx : EvalCtx) (env : ValEnv) (calleeName : String)
    (hpre : CallPreC (.evalConditionalCallbackCallCounted callee args ctx env calleeName)) :
    CSound (EvalBody.evalConditionalCallbackCallCounted rec callee args ctx env calleeName) (CallPostC (.evalConditionalCallbackCallCounted callee args ctx env calleeName)) := by
  unfold EvalBody.evalConditionalCallbackCallCounted; cs_tac

theorem evalUserCallbackCallCounted_canon (callee : Algorithm) (args : List CountedResult) (ctx : EvalCtx) (env : ValEnv)
    (hpre : CallPreC (.evalUserCallbackCallCounted callee args ctx env)) :
    CSound (EvalBody.evalUserCallbackCallCounted rec callee args ctx env) (CallPostC (.evalUserCallbackCallCounted callee args ctx env)) := by
  unfold EvalBody.evalUserCallbackCallCounted; cs_tac

theorem evalResolvedCallbackCallCounted_canon (callee : Algorithm) (args : List CountedResult) (ctx : EvalCtx) (env : ValEnv) (calleeName : String)
    (hpre : CallPreC (.evalResolvedCallbackCallCounted callee args ctx env calleeName)) :
    CSound (EvalBody.evalResolvedCallbackCallCounted rec callee args ctx env calleeName) (CallPostC (.evalResolvedCallbackCallCounted callee args ctx env calleeName)) := by
  unfold EvalBody.evalResolvedCallbackCallCounted; cs_tac

theorem demandSequenceBuiltinCallItemValue_canon (item : CallableCallItem) (ctx : EvalCtx) (env : ValEnv)
    (hpre : CallPreC (.demandSequenceBuiltinCallItemValue item ctx env)) :
    CSound (EvalBody.demandSequenceBuiltinCallItemValue rec item ctx env) (CallPostC (.demandSequenceBuiltinCallItemValue item ctx env)) := by
  unfold EvalBody.demandSequenceBuiltinCallItemValue; cs_tac

theorem bindSequenceBuiltinArguments_canon (b : Builtin) (metadata : SequenceBuiltinMetadata) (args : List ResolvedArgumentAlgorithm) (ctx : EvalCtx) (env : ValEnv)
    (hpre : CallPreC (.bindSequenceBuiltinArguments b metadata args ctx env)) :
    CSound (EvalBody.bindSequenceBuiltinArguments rec b metadata args ctx env) (CallPostC (.bindSequenceBuiltinArguments b metadata args ctx env)) := by
  unfold EvalBody.bindSequenceBuiltinArguments; cs_tac

theorem evalReduceCounted_canon (collection : List CountedResult) (stepAlg : Algorithm) (start : NeedSupply.Sourced) (ctx : EvalCtx) (env : ValEnv)
    (hpre : CallPreC (.evalReduceCounted collection stepAlg start ctx env)) :
    CSound (EvalBody.evalReduceCounted rec collection stepAlg start ctx env) (CallPostC (.evalReduceCounted collection stepAlg start ctx env)) := by
  unfold EvalBody.evalReduceCounted; cs_tac

theorem evalFilterCounted_canon (start : Nat) (items : List CountedResult) (predicateAlg : Algorithm) (ctx : EvalCtx) (env : ValEnv)
    (hpre : CallPreC (.evalFilterCounted start items predicateAlg ctx env)) :
    CSound (EvalBody.evalFilterCounted rec start items predicateAlg ctx env) (CallPostC (.evalFilterCounted start items predicateAlg ctx env)) := by
  unfold EvalBody.evalFilterCounted; cs_tac

theorem evalMapCounted_canon (collection : List CountedResult) (transformAlg : Algorithm) (ctx : EvalCtx) (env : ValEnv)
    (hpre : CallPreC (.evalMapCounted collection transformAlg ctx env)) :
    CSound (EvalBody.evalMapCounted rec collection transformAlg ctx env) (CallPostC (.evalMapCounted collection transformAlg ctx env)) := by
  unfold EvalBody.evalMapCounted; cs_tac

set_option maxHeartbeats 4000000 in
theorem applyBuiltinCountedSequence_canon (b : Builtin) (metadata : SequenceBuiltinMetadata) (args : List ResolvedArgumentAlgorithm) (ctx : EvalCtx) (env : ValEnv)
    (hpre : CallPreC (.applyBuiltinCountedSequence b metadata args ctx env)) :
    CSound (EvalBody.applyBuiltinCountedSequence rec b metadata args ctx env) (CallPostC (.applyBuiltinCountedSequence b metadata args ctx env)) := by
  unfold EvalBody.applyBuiltinCountedSequence; cs_tac

set_option maxHeartbeats 4000000 in
theorem applyBuiltinCounted_canon (b : Builtin) (args : List ResolvedArgumentAlgorithm) (ctx : EvalCtx) (env : ValEnv)
    (hpre : CallPreC (.applyBuiltinCounted b args ctx env)) :
    CSound (EvalBody.applyBuiltinCounted rec b args ctx env) (CallPostC (.applyBuiltinCounted b args ctx env)) := by
  unfold EvalBody.applyBuiltinCounted; cs_tac

theorem evalExplicitSequenceValueItems_canon (a : Algorithm) (ctx : EvalCtx) (env : ValEnv)
    (hpre : CallPreC (.evalExplicitSequenceValueItems a ctx env)) :
    CSound (EvalBody.evalExplicitSequenceValueItems rec a ctx env) (CallPostC (.evalExplicitSequenceValueItems a ctx env)) := by
  unfold EvalBody.evalExplicitSequenceValueItems; cs_tac

theorem evalExplicitSequenceValueRowSlots_canon (rows : OutputBundle) (rowCtx : EvalCtx) (env : ValEnv)
    (hpre : CallPreC (.evalExplicitSequenceValueRowSlots rows rowCtx env)) :
    CSound (EvalBody.evalExplicitSequenceValueRowSlots rec rows rowCtx env) (CallPostC (.evalExplicitSequenceValueRowSlots rows rowCtx env)) := by
  unfold EvalBody.evalExplicitSequenceValueRowSlots; cs_tac

theorem evalExplicitSequenceValueExprSlots_canon (expr : Expr) (ctx : EvalCtx) (env : ValEnv)
    (hpre : CallPreC (.evalExplicitSequenceValueExprSlots expr ctx env)) :
    CSound (EvalBody.evalExplicitSequenceValueExprSlots rec expr ctx env) (CallPostC (.evalExplicitSequenceValueExprSlots expr ctx env)) := by
  unfold EvalBody.evalExplicitSequenceValueExprSlots; cs_tac

theorem evalUserCallCounted_canon (callee : Algorithm) (args : OutputBundle) (ctx : EvalCtx) (env : ValEnv)
    (hpre : CallPreC (.evalUserCallCounted callee args ctx env)) :
    CSound (EvalBody.evalUserCallCounted rec callee args ctx env) (CallPostC (.evalUserCallCounted callee args ctx env)) := by
  unfold EvalBody.evalUserCallCounted; cs_tac

theorem evalConditionalCallCounted_canon (callee : Algorithm) (args : OutputBundle) (ctx : EvalCtx) (env : ValEnv) (calleeName : String)
    (hpre : CallPreC (.evalConditionalCallCounted callee args ctx env calleeName)) :
    CSound (EvalBody.evalConditionalCallCounted rec callee args ctx env calleeName) (CallPostC (.evalConditionalCallCounted callee args ctx env calleeName)) := by
  unfold EvalBody.evalConditionalCallCounted; cs_tac

theorem evalResolvedCallCounted_canon (callee : Algorithm) (args : OutputBundle) (ctx : EvalCtx) (env : ValEnv) (calleeName : String) (origin : CalleeOrigin)
    (hpre : CallPreC (.evalResolvedCallCounted callee args ctx env calleeName origin)) :
    CSound (EvalBody.evalResolvedCallCounted rec callee args ctx env calleeName origin) (CallPostC (.evalResolvedCallCounted callee args ctx env calleeName origin)) := by
  unfold EvalBody.evalResolvedCallCounted; cs_tac

theorem evalCallCountedExpr_canon (f : Expr) (args : OutputBundle) (ctx : EvalCtx) (env : ValEnv)
    (hpre : CallPreC (.evalCallCountedExpr f args ctx env)) :
    CSound (EvalBody.evalCallCountedExpr rec f args ctx env) (CallPostC (.evalCallCountedExpr f args ctx env)) := by
  unfold EvalBody.evalCallCountedExpr; cs_tac

theorem callLexicalWithReceiverCounted_canon (name : Ident) (receiver : Expr) (fallback : Expr) (extraArgs : Option OutputBundle) (ctx : EvalCtx) (env : ValEnv)
    (hpre : CallPreC (.callLexicalWithReceiverCounted name receiver fallback extraArgs ctx env)) :
    CSound (EvalBody.callLexicalWithReceiverCounted rec name receiver fallback extraArgs ctx env) (CallPostC (.callLexicalWithReceiverCounted name receiver fallback extraArgs ctx env)) := by
  unfold EvalBody.callLexicalWithReceiverCounted; cs_tac

theorem rejectDotStringIntrinsicArguments_canon (argsOpt : Option OutputBundle) (ctx : EvalCtx) (env : ValEnv)
    (hpre : CallPreC (.rejectDotStringIntrinsicArguments argsOpt ctx env)) :
    CSound (EvalBody.rejectDotStringIntrinsicArguments rec argsOpt ctx env) (CallPostC (.rejectDotStringIntrinsicArguments argsOpt ctx env)) := by
  unfold EvalBody.rejectDotStringIntrinsicArguments; cs_tac

theorem evalDotStringReceiverValue_canon (target : Expr) (targetAlg : Algorithm) (ctx : EvalCtx) (env : ValEnv)
    (hpre : CallPreC (.evalDotStringReceiverValue target targetAlg ctx env)) :
    CSound (EvalBody.evalDotStringReceiverValue rec target targetAlg ctx env) (CallPostC (.evalDotStringReceiverValue target targetAlg ctx env)) := by
  unfold EvalBody.evalDotStringReceiverValue; cs_tac

set_option maxHeartbeats 4000000 in
theorem evalDotCallCounted_canon (target : Expr) (name : Ident) (fallback : Expr) (argsOpt : Option OutputBundle) (ctx : EvalCtx) (env : ValEnv)
    (hpre : CallPreC (.evalDotCallCounted target name fallback argsOpt ctx env)) :
    CSound (EvalBody.evalDotCallCounted rec target name fallback argsOpt ctx env) (CallPostC (.evalDotCallCounted target name fallback argsOpt ctx env)) := by
  unfold EvalBody.evalDotCallCounted; cs_tac

theorem rejectInvokeIntrinsicArguments_canon (argsOpt : Option OutputBundle) (ctx : EvalCtx) (env : ValEnv)
    (hpre : CallPreC (.rejectInvokeIntrinsicArguments argsOpt ctx env)) :
    CSound (EvalBody.rejectInvokeIntrinsicArguments rec argsOpt ctx env) (CallPostC (.rejectInvokeIntrinsicArguments argsOpt ctx env)) := by
  unfold EvalBody.rejectInvokeIntrinsicArguments; cs_tac

theorem invokeCallReferenceValue_canon (val : Result)
    (hpre : CallPreC (.invokeCallReferenceValue val)) :
    CSound (EvalBody.invokeCallReferenceValue rec val) (CallPostC (.invokeCallReferenceValue val)) := by
  unfold EvalBody.invokeCallReferenceValue; cs_tac

theorem argumentViewCells_canon (a : Nat)
    (_hpre : CallPreC (.argumentViewCells a)) :
    CSound (EvalBody.argumentViewCells rec a) (CallPostC (.argumentViewCells a)) := by
  unfold EvalBody.argumentViewCells; cs_tac

theorem evalArgumentViewBuiltin_canon (b : Builtin) (a : Nat)
    (_hpre : CallPreC (.evalArgumentViewBuiltin b a)) :
    CSound (EvalBody.evalArgumentViewBuiltin rec b a) (CallPostC (.evalArgumentViewBuiltin b a)) := by
  unfold EvalBody.evalArgumentViewBuiltin; cs_tac

theorem evalSequenceSpreadOperandValue_canon (e : Expr) (ctx : EvalCtx) (env : ValEnv)
    (hpre : CallPreC (.evalSequenceSpreadOperandValue e ctx env)) :
    CSound (EvalBody.evalSequenceSpreadOperandValue rec e ctx env) (CallPostC (.evalSequenceSpreadOperandValue e ctx env)) := by
  unfold EvalBody.evalSequenceSpreadOperandValue; cs_tac

theorem evalRunValue_canon (e : Expr) (ctx : EvalCtx) (env : ValEnv)
    (hpre : CallPreC (.evalRunValue e ctx env)) :
    CSound (EvalBody.evalRunValue rec e ctx env) (CallPostC (.evalRunValue e ctx env)) := by
  unfold EvalBody.evalRunValue; cs_tac

theorem evalSequenceSpreadCounted_canon (e : Expr) (ctx : EvalCtx) (env : ValEnv)
    (hpre : CallPreC (.evalSequenceSpreadCounted e ctx env)) :
    CSound (EvalBody.evalSequenceSpreadCounted rec e ctx env) (CallPostC (.evalSequenceSpreadCounted e ctx env)) := by
  unfold EvalBody.evalSequenceSpreadCounted; cs_tac

theorem evalSupplySpread_canon (e : Expr) (ctx : EvalCtx) (env : ValEnv)
    (hpre : CallPreC (.evalSupplySpread e ctx env)) :
    CSound (EvalBody.evalSupplySpread rec e ctx env) (CallPostC (.evalSupplySpread e ctx env)) := by
  unfold EvalBody.evalSupplySpread; cs_tac

theorem evalListLiteralCounted_canon (elements : List Expr) (ctx : EvalCtx) (env : ValEnv)
    (hpre : CallPreC (.evalListLiteralCounted elements ctx env)) :
    CSound (EvalBody.evalListLiteralCounted rec elements ctx env) (CallPostC (.evalListLiteralCounted elements ctx env)) := by
  unfold EvalBody.evalListLiteralCounted; cs_tac

theorem evalSequenceConstructCounted_canon (e : Expr) (ctx : EvalCtx) (env : ValEnv)
    (hpre : CallPreC (.evalSequenceConstructCounted e ctx env)) :
    CSound (EvalBody.evalSequenceConstructCounted rec e ctx env) (CallPostC (.evalSequenceConstructCounted e ctx env)) := by
  unfold EvalBody.evalSequenceConstructCounted; cs_tac

theorem evalUnaryCounted_canon (op : UnaryOp) (operand : Expr) (ctx : EvalCtx) (env : ValEnv)
    (hpre : CallPreC (.evalUnaryCounted op operand ctx env)) :
    CSound (EvalBody.evalUnaryCounted rec op operand ctx env) (CallPostC (.evalUnaryCounted op operand ctx env)) := by
  unfold EvalBody.evalUnaryCounted; cs_tac

theorem evalBinaryCounted_canon (op : BinaryOp) (a b : Expr) (ctx : EvalCtx) (env : ValEnv)
    (hpre : CallPreC (.evalBinaryCounted op a b ctx env)) :
    CSound (EvalBody.evalBinaryCounted rec op a b ctx env) (CallPostC (.evalBinaryCounted op a b ctx env)) := by
  unfold EvalBody.evalBinaryCounted; cs_tac

theorem evalComparisonCounted_canon (first : Expr) (links : List ComparisonLink) (ctx : EvalCtx) (env : ValEnv)
    (hpre : CallPreC (.evalComparisonCounted first links ctx env)) :
    CSound (EvalBody.evalComparisonCounted rec first links ctx env) (CallPostC (.evalComparisonCounted first links ctx env)) := by
  unfold EvalBody.evalComparisonCounted; cs_tac

theorem evalComparisonLinksCounted_canon (previousExpr : Expr) (previous : Result) (holds : Bool) (links : List ComparisonLink) (ctx : EvalCtx) (env : ValEnv)
    (hpre : CallPreC (.evalComparisonLinksCounted previousExpr previous holds links ctx env)) :
    CSound (EvalBody.evalComparisonLinksCounted rec previousExpr previous holds links ctx env) (CallPostC (.evalComparisonLinksCounted previousExpr previous holds links ctx env)) := by
  unfold EvalBody.evalComparisonLinksCounted; cs_tac

set_option maxHeartbeats 4000000 in
theorem evalCounted_canon (e : Expr) (ctx : EvalCtx) (env : ValEnv)
    (hpre : CallPreC (.evalCounted e ctx env)) :
    CSound (EvalBody.evalCounted rec e ctx env) (CallPostC (.evalCounted e ctx env)) := by
  unfold EvalBody.evalCounted; cs_tac

end Bodies

/-- **THE PER-BODY OBLIGATION, DISCHARGED**: every evaluator body keeps the canonical-value
    call contract whenever its recursive answer does. -/
theorem evalStep_canon : BodyCanon := by
  intro rec hrec c hpre
  cases c with
  | whileLoop step ctx env stepName cells => exact whileLoop_canon hrec step ctx env stepName cells hpre
  | aliasStepIsRuntime step target ctx visited => exact aliasStepIsRuntime_canon hrec step target ctx visited hpre
  | aliasValue wired ctx env => exact aliasValue_canon hrec wired ctx env hpre
  | resolveAliasChase followCarriers projectRuntime a ctx visited last => exact resolveAliasChase_canon hrec followCarriers projectRuntime a ctx visited last hpre
  | resolveAliasTarget a ctx => exact resolveAliasTarget_canon hrec a ctx hpre
  | resolveAliasStructure a ctx => exact resolveAliasStructure_canon hrec a ctx hpre
  | resolveAliasValueTarget a ctx => exact resolveAliasValueTarget_canon hrec a ctx hpre
  | aliasOriginBinding? a ctx => exact aliasOriginBinding?_canon hrec a ctx hpre
  | lookupLexicalProperty a name ctx => exact lookupLexicalProperty_canon hrec a name ctx hpre
  | lookupLexicalValueProperty a name ctx => exact lookupLexicalValueProperty_canon hrec a name ctx hpre
  | needPlanNormalizeCallee callee ctx => exact needPlanNormalizeCallee_canon hrec callee ctx hpre
  | resolveAlg e ctx => exact resolveAlg_canon hrec e ctx hpre
  | projectNeedCallable address => exact projectNeedCallable_canon hrec address hpre
  | projectNeedWrittenAt address source caller => exact projectNeedWrittenAt_canon hrec address source caller hpre
  | linkCallable address => exact linkCallable_canon hrec address hpre
  | projectParameterCallable x ctx => exact projectParameterCallable_canon hrec x ctx hpre
  | projectNeedWritten source caller => exact projectNeedWritten_canon hrec source caller hpre
  | projectNeedStructuralMember source ctx => exact projectNeedStructuralMember_canon hrec source ctx hpre
  | resolveCalleeAlg f ctx => exact resolveCalleeAlg_canon hrec f ctx hpre
  | expectPreparedSequenceBuiltinAlgorithmSuffixArg b descriptors args index => exact expectPreparedSequenceBuiltinAlgorithmSuffixArg_canon hrec b descriptors args index hpre
  | resolveDotReceiver? e ctx => exact resolveDotReceiver?_canon hrec e ctx hpre
  | resolveDotReceiver e ctx => exact resolveDotReceiver_canon hrec e ctx hpre
  | algorithmIntrinsicRoute receiver ctx => exact algorithmIntrinsicRoute_canon hrec receiver ctx hpre
  | demandNeedRecursive address => exact demandNeedRecursive_canon hrec address hpre
  | evalSuppliedAt address e ctx env => exact evalSuppliedAt_canon hrec address e ctx env hpre
  | linkValue address => exact linkValue_canon hrec address hpre
  | algorithmOfValue val argsOpt ctx env => exact algorithmOfValue_canon hrec val argsOpt ctx env hpre
  | capturedCallee callee => exact capturedCallee_canon hrec callee hpre
  | referenceReceiverValue target targetAlg ctx env => exact referenceReceiverValue_canon hrec target targetAlg ctx env hpre
  | algorithmCalleeOf receiver ctx env => exact algorithmCalleeOf_canon hrec receiver ctx env hpre
  | evalSuppliedCallCounted origin callee cells ctx env calleeName => exact evalSuppliedCallCounted_canon hrec origin callee cells ctx env calleeName hpre
  | evalNeedUserSupply callee cells ctx env => exact evalNeedUserSupply_canon hrec callee cells ctx env hpre
  | evalNeedFamilySupply callee cells ctx env calleeName => exact evalNeedFamilySupply_canon hrec callee cells ctx env calleeName hpre
  | invokeNeed arg => exact invokeNeed_canon hrec arg hpre
  | argumentNeed arg ctx env => exact argumentNeed_canon hrec arg ctx env hpre
  | runNeedStepSlots step ctx env cells stepName => exact runNeedStepSlots_canon hrec step ctx env cells stepName hpre
  | runNeedWhileRound step ctx env cells stepName => exact runNeedWhileRound_canon hrec step ctx env cells stepName hpre
  | evalAlgOutputSlots a ctx env => exact evalAlgOutputSlots_canon hrec a ctx env hpre
  | formOutputRow ctx env e => exact formOutputRow_canon hrec ctx env e hpre
  | whileVerdictSlots a ctx env => exact whileVerdictSlots_canon hrec a ctx env hpre
  | evalAlgOutputPreparedCore a ctx env => exact evalAlgOutputPreparedCore_canon hrec a ctx env hpre
  | evalOutputRowsPreparedCore rows rowCtx env => exact evalOutputRowsPreparedCore_canon hrec rows rowCtx env hpre
  | evalAlgOutputCountedCore a ctx env => exact evalAlgOutputCountedCore_canon hrec a ctx env hpre
  | evalZeroArgumentDemandOutputCounted a ctx env => exact evalZeroArgumentDemandOutputCounted_canon hrec a ctx env hpre
  | evalArgumentValueCounted arg ctx env => exact evalArgumentValueCounted_canon hrec arg ctx env hpre
  | evalZeroArgPropertyAccessCounted accessKind owner binding resolvedAlgorithm ctx env request => exact evalZeroArgPropertyAccessCounted_canon hrec accessKind owner binding resolvedAlgorithm ctx env request hpre
  | evalConditionalCallbackCallCounted callee args ctx env calleeName => exact evalConditionalCallbackCallCounted_canon hrec callee args ctx env calleeName hpre
  | evalUserCallbackCallCounted callee args ctx env => exact evalUserCallbackCallCounted_canon hrec callee args ctx env hpre
  | evalResolvedCallbackCallCounted callee args ctx env calleeName => exact evalResolvedCallbackCallCounted_canon hrec callee args ctx env calleeName hpre
  | demandSequenceBuiltinCallItemValue item ctx env => exact demandSequenceBuiltinCallItemValue_canon hrec item ctx env hpre
  | bindSequenceBuiltinArguments b metadata args ctx env => exact bindSequenceBuiltinArguments_canon hrec b metadata args ctx env hpre
  | evalReduceCounted collection stepAlg start ctx env => exact evalReduceCounted_canon hrec collection stepAlg start ctx env hpre
  | evalFilterCounted start items predicateAlg ctx env => exact evalFilterCounted_canon hrec start items predicateAlg ctx env hpre
  | evalMapCounted collection transformAlg ctx env => exact evalMapCounted_canon hrec collection transformAlg ctx env hpre
  | applyBuiltinCountedSequence b metadata args ctx env => exact applyBuiltinCountedSequence_canon hrec b metadata args ctx env hpre
  | applyBuiltinCounted b args ctx env => exact applyBuiltinCounted_canon hrec b args ctx env hpre
  | evalExplicitSequenceValueItems a ctx env => exact evalExplicitSequenceValueItems_canon hrec a ctx env hpre
  | evalExplicitSequenceValueRowSlots rows rowCtx env => exact evalExplicitSequenceValueRowSlots_canon hrec rows rowCtx env hpre
  | evalExplicitSequenceValueExprSlots expr ctx env => exact evalExplicitSequenceValueExprSlots_canon hrec expr ctx env hpre
  | evalUserCallCounted callee args ctx env => exact evalUserCallCounted_canon hrec callee args ctx env hpre
  | evalConditionalCallCounted callee args ctx env calleeName => exact evalConditionalCallCounted_canon hrec callee args ctx env calleeName hpre
  | evalResolvedCallCounted callee args ctx env calleeName origin => exact evalResolvedCallCounted_canon hrec callee args ctx env calleeName origin hpre
  | evalCallCountedExpr f args ctx env => exact evalCallCountedExpr_canon hrec f args ctx env hpre
  | callLexicalWithReceiverCounted name receiver fallback extraArgs ctx env => exact callLexicalWithReceiverCounted_canon hrec name receiver fallback extraArgs ctx env hpre
  | rejectDotStringIntrinsicArguments argsOpt ctx env => exact rejectDotStringIntrinsicArguments_canon hrec argsOpt ctx env hpre
  | evalDotStringReceiverValue target targetAlg ctx env => exact evalDotStringReceiverValue_canon hrec target targetAlg ctx env hpre
  | evalDotCallCounted target name fallback argsOpt ctx env => exact evalDotCallCounted_canon hrec target name fallback argsOpt ctx env hpre
  | rejectInvokeIntrinsicArguments argsOpt ctx env => exact rejectInvokeIntrinsicArguments_canon hrec argsOpt ctx env hpre
  | invokeCallReferenceValue val => exact invokeCallReferenceValue_canon hrec val hpre
  | argumentViewCells a => exact argumentViewCells_canon hrec a hpre
  | evalArgumentViewBuiltin b a => exact evalArgumentViewBuiltin_canon hrec b a hpre
  | evalSequenceSpreadOperandValue e ctx env => exact evalSequenceSpreadOperandValue_canon hrec e ctx env hpre
  | evalRunValue e ctx env => exact evalRunValue_canon hrec e ctx env hpre
  | evalSequenceSpreadCounted e ctx env => exact evalSequenceSpreadCounted_canon hrec e ctx env hpre
  | evalSupplySpread e ctx env => exact evalSupplySpread_canon hrec e ctx env hpre
  | evalListLiteralCounted elements ctx env => exact evalListLiteralCounted_canon hrec elements ctx env hpre
  | evalSequenceConstructCounted e ctx env => exact evalSequenceConstructCounted_canon hrec e ctx env hpre
  | evalUnaryCounted op operand ctx env => exact evalUnaryCounted_canon hrec op operand ctx env hpre
  | evalBinaryCounted op a b ctx env => exact evalBinaryCounted_canon hrec op a b ctx env hpre
  | evalComparisonCounted first links ctx env => exact evalComparisonCounted_canon hrec first links ctx env hpre
  | evalComparisonLinksCounted previousExpr previous holds links ctx env => exact evalComparisonLinksCounted_canon hrec previousExpr previous holds links ctx env hpre
  | evalCounted e ctx env => exact evalCounted_canon hrec e ctx env hpre

end KatLang.CanonicalValues
