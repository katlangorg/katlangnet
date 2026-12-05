import KatLangArityLaws.VerdictProvenanceTactic
import KatLangArityLaws.HeapInsertionPrivatePathsRun
import KatLangArityLaws.LazyStepVerdicts

open KatLang KatLang.NeedControl.Allocation KatLang.HeapAddressValidity KatLang.VerdictProvenance
open KatLang.CallPlan (bind_run map_run get_run pure_run modify_run throw_run lift_run evalAttempt_run
  effective_caller effective_values)

/-!
# The verdict invariant (copy of `AddressInvariantSpecs`): the callback-parameterized helper contracts

The verdict-invariant copy of E-5's helper contracts (`VerdictProvenance`). Changed: the route's dispatch contract
carries THE VERDICT LAW of a verdict callee (`RouteSpec.dispatch`, `RouteSpec.dispatch_verdict_app`); a verdict
suspension's computation returns a Boolean at count one (`suspendedValue_verdict_spec`); the VALUE write point keeps
the verdict memo and its production run (`suspendedDemand_sound` and `demandStep_spec`);
the candidate lemmas speak of well-formed verdict cells (`CandV.entry_wf`, `CandV.member_wf`); and the three stage
contracts that allocate verdict cells are proved by hand, each fresh cell in its census form (`filterItems_spec`:
known, `filterCandidates_spec`: pending, `takeCandidates_spec`: taken). The account below is E-5's.

The supply former, invocation plans (preparation, route, callee cell, execution, invocation,
argument views), links (receiver cell, decoding), the VALUE and CALLABLE completion shells and
the loop setup are proved here for EVERY callback satisfying its named contract (`SpreadSpec`,
`ClassifySpec`, `ProjectSpec`, `DemandSpec`, `EvSpec`, `RouteSpec`). Each contract speaks only of
the callback's own inputs and result. Every contract is registered with `vt_tac`.
-/

namespace KatLang.VerdictProvenance

/-! ## Registration of the primitive contracts -/

attribute [vt_spec] allocate_spec allocateAs_spec ready_spec supply_spec captured_spec record_spec bindParameters_spec enterAlgorithmBody_spec enterPropertyOwnerBody_spec needBindingContext_spec parameterContext_spec needActivateBranch_spec identifyRuntimeAlgorithm_spec

/-! ## The input records (ledger R-1): written, never address-bearing -/

/-- A step of the input records (ledger R-1): refused in the state it started from, or the input
    records rewritten — no address is stored there. -/
theorem cellInputsStep_spec {P : Array NeedCell → Prop} {α : Type}
    {step : CellRecords → Except Error (α × CellRecords)} :
    SoundI P (cellInputsStep step) (fun _ _ => True) :=
  SoundI.of_inputsOnly (fun s _ _ => ⟨by
      rw [cellInputsStep_run]
      cases step s.cellInputs <;> rfl,
    fun _ _ => trivial⟩)

theorem noteCellInput_spec {P : Array NeedCell → Prop} {ctx : EvalCtx} {a : Nat} {e : Error} :
    SoundI P (noteCellInput ctx a e) (fun _ _ => True) :=
  SoundI.of_inputsOnly (fun s _ _ => ⟨by
      rw [noteCellInput_run]
      split
      · rfl
      · exact EvalState.noteInput_eq _ _ _,
    fun _ _ => trivial⟩)

theorem recordCellInputs_spec {P : Array NeedCell → Prop} {address watermark : Nat} {refusal : Error} :
    SoundI P (recordCellInputs address watermark refusal) (fun _ _ => True) :=
  cellInputsStep_spec

theorem noteLocalOnlyRead_spec {P : Array NeedCell → Prop} {binding : PropDef} {a : Algorithm} {ctx : EvalCtx} :
    SoundI P (noteLocalOnlyRead binding a ctx) (fun _ _ => True) := by
  unfold noteLocalOnlyRead
  split
  · exact noteCellInput_spec
  · exact SoundI.pure () (fun _ _ => trivial)

/-- An admitted member access inside a retained cell's computation is a note (ledger R-1). -/
theorem noteMemberAccess_spec {P : Array NeedCell → Prop} {ctx : EvalCtx} {reads : List Nat}
    {refusal : Error} :
    SoundI P (noteMemberAccess ctx reads refusal) (fun _ _ => True) := by
  unfold noteMemberAccess
  split
  · exact SoundI.pure () (fun _ _ => trivial)
  · exact cellInputsStep_spec

/-- An admitted `open`-target step a consumed selection depended on is a note (ledger R-1, the
    `open`-target rule). -/
theorem noteOpenAdmission_spec {P : Array NeedCell → Prop} {ctx : EvalCtx} {admission : OpenAdmission} :
    SoundI P (noteOpenAdmission ctx admission) (fun _ _ => True) := by
  unfold noteOpenAdmission
  split
  · exact SoundI.pure () (fun _ _ => trivial)
  · exact cellInputsStep_spec

/-- The judgment of a reuse is a step of the input records. -/
theorem judgeRetainedCellReuse_spec {P : Array NeedCell → Prop} {cell : Nat} {ctx : EvalCtx} :
    SoundI P (judgeRetainedCellReuse cell ctx) (fun _ _ => True) :=
  cellInputsStep_spec

attribute [vt_spec] cellInputsStep_spec noteCellInput_spec recordCellInputs_spec noteLocalOnlyRead_spec
  noteMemberAccess_spec noteOpenAdmission_spec judgeRetainedCellReuse_spec

/-! ## Callback contracts -/

/-- The computed-spread capability: Ready payloads and transported cells valid. -/
def SpreadSpec (spread : NeedSupply.SpreadEval) : Prop :=
  ∀ e ctx env, SoundI (fun h => ValidCtx h ctx ∧ VEV h env) (spread e ctx env) (fun x h => SupplyV h x)

/-- The route classifier: from a valid captured caller. -/
def ClassifySpec (classify : NeedPlan.CallShape → EvalM PlanRoute) : Prop :=
  ∀ shape, SoundI (fun h => ValidCtx h shape.caller ∧ VEV h shape.values) (classify shape) (fun _ _ => True)

/-- A CALLABLE capability over a valid address. -/
def ProjectSpec (project : Nat → EvalM (Option Algorithm)) : Prop :=
  ∀ a, SoundI (fun h => a < h.size) (project a) (fun _ _ => True)

/-- A VALUE capability over a valid address. -/
def DemandSpec (demand : Nat → EvalM CountedResult) : Prop :=
  ∀ a, SoundI (fun h => a < h.size) (demand a) (fun r h => CRV h r)

/-- A written-expression evaluator. -/
def EvSpec (ev : Expr → EvalCtx → ValEnv → EvalM CountedResult) : Prop :=
  ∀ e ctx env, SoundI (fun h => ValidCtx h ctx ∧ VEV h env) (ev e ctx env) (fun r h => CRV h r)

/-- A written-expression resolver. -/
def WrittenSpec (written : Expr → EvalCtx → EvalM (Option Algorithm)) : Prop :=
  ∀ e ctx, SoundI (fun h => ValidCtx h ctx) (written e ctx) (fun _ _ => True)

/-- An invocation-plan route. -/
structure RouteSpec (route : NeedPlan.Route) : Prop where
  target : ∀ e ctx, SoundI (fun h => ValidCtx h ctx) (route.target e ctx) (fun _ _ => True)
  normalize : ∀ a ctx, SoundI (fun h => ValidCtx h ctx) (route.normalize a ctx) (fun _ _ => True)
  dispatch : ∀ origin callee cells ctx env name,
    SoundI (fun h => OriginV h origin ∧ ValidSourced h cells ∧ ValidCtx h ctx ∧ VEV h env)
      (route.dispatch origin callee cells ctx env name) (fun r h => CRV h r ∧ (VerdictCallee callee → VerdictValue r))
  spread : SpreadSpec route.spread
  classify : ClassifySpec route.classify
  project : ProjectSpec route.project
  dispatch_run : ∀ b cells ctx env name s r t,
    (route.dispatch .none (.builtin b) cells ctx env name).runState s = (.ok r, t) →
    (evalSuppliedCallCounted .none (.builtin b) cells ctx env name).runState s = (.ok r, t)

theorem hmono_ctx_env (ctx : EvalCtx) (env : ValEnv) : HMono (fun h => ValidCtx h ctx ∧ VEV h env) :=
  fun _ _ g v => ⟨ValidCtx.mono g.le v.1, VEV.mono g v.2⟩
theorem hmono_ctx (ctx : EvalCtx) : HMono (fun h => ValidCtx h ctx) := fun _ _ g v => ValidCtx.mono g.le v
theorem hmono_lt (a : Nat) : HMono (fun h => a < h.size) := fun _ _ g v => Nat.lt_of_lt_of_le v g.le

theorem SpreadSpec.app {P : Array NeedCell → Prop} {spread : NeedSupply.SpreadEval} (hs : SpreadSpec spread)
    {e : Expr} {ctx : EvalCtx} {env : ValEnv} (hreq : ∀ h, P h → ValidCtx h ctx ∧ VEV h env) :
    SoundI P (spread e ctx env) (fun x h => SupplyV h x) :=
  SoundI.weaken (hs e ctx env) hreq (hmono_ctx_env ctx env) (fun _ _ h => h)

theorem ClassifySpec.app {P : Array NeedCell → Prop} {classify : NeedPlan.CallShape → EvalM PlanRoute}
    (hc : ClassifySpec classify) {shape : NeedPlan.CallShape}
    (hreq : ∀ h, P h → ValidCtx h shape.caller ∧ VEV h shape.values) :
    SoundI P (classify shape) (fun _ _ => True) :=
  SoundI.weaken (hc shape) hreq (hmono_ctx_env _ _) (fun _ _ h => h)

theorem ProjectSpec.app {P : Array NeedCell → Prop} {project : Nat → EvalM (Option Algorithm)}
    (hp : ProjectSpec project) {a : Nat} (hreq : ∀ h, P h → a < h.size) :
    SoundI P (project a) (fun _ _ => True) :=
  SoundI.weaken (hp a) hreq (hmono_lt a) (fun _ _ h => h)

theorem DemandSpec.app {P : Array NeedCell → Prop} {demand : Nat → EvalM CountedResult}
    (hd : DemandSpec demand) {a : Nat} (hreq : ∀ h, P h → a < h.size) :
    SoundI P (demand a) (fun r h => CRV h r) :=
  SoundI.weaken (hd a) hreq (hmono_lt a) (fun _ _ h => h)

theorem EvSpec.app {P : Array NeedCell → Prop} {ev : Expr → EvalCtx → ValEnv → EvalM CountedResult}
    (hev : EvSpec ev) {e : Expr} {ctx : EvalCtx} {env : ValEnv}
    (hreq : ∀ h, P h → ValidCtx h ctx ∧ VEV h env) : SoundI P (ev e ctx env) (fun r h => CRV h r) :=
  SoundI.weaken (hev e ctx env) hreq (hmono_ctx_env ctx env) (fun _ _ h => h)

theorem WrittenSpec.app {P : Array NeedCell → Prop} {written : Expr → EvalCtx → EvalM (Option Algorithm)}
    (hw : WrittenSpec written) {e : Expr} {ctx : EvalCtx} (hreq : ∀ h, P h → ValidCtx h ctx) :
    SoundI P (written e ctx) (fun _ _ => True) :=
  SoundI.weaken (hw e ctx) hreq (hmono_ctx ctx) (fun _ _ h => h)

theorem RouteSpec.target_app {P : Array NeedCell → Prop} {route : NeedPlan.Route} (hr : RouteSpec route)
    {e : Expr} {ctx : EvalCtx} (hreq : ∀ h, P h → ValidCtx h ctx) :
    SoundI P (route.target e ctx) (fun _ _ => True) :=
  SoundI.weaken (hr.target e ctx) hreq (hmono_ctx ctx) (fun _ _ h => h)

theorem RouteSpec.normalize_app {P : Array NeedCell → Prop} {route : NeedPlan.Route} (hr : RouteSpec route)
    {a : Algorithm} {ctx : EvalCtx} (hreq : ∀ h, P h → ValidCtx h ctx) :
    SoundI P (route.normalize a ctx) (fun _ _ => True) :=
  SoundI.weaken (hr.normalize a ctx) hreq (hmono_ctx ctx) (fun _ _ h => h)

theorem RouteSpec.dispatch_app {P : Array NeedCell → Prop} {route : NeedPlan.Route} (hr : RouteSpec route)
    {origin : CalleeOrigin} {callee : Algorithm} {cells : List NeedSupply.Sourced} {ctx : EvalCtx}
    {env : ValEnv} {name : String}
    (hreq : ∀ h, P h → OriginV h origin ∧ ValidSourced h cells ∧ ValidCtx h ctx ∧ VEV h env) :
    SoundI P (route.dispatch origin callee cells ctx env name) (fun r h => CRV h r) :=
  SoundI.weaken (hr.dispatch origin callee cells ctx env name) hreq
    (fun _ _ g v => ⟨OriginV.mono g v.1, ValidSourced.mono g.le v.2.1, ValidCtx.mono g.le v.2.2.1, VEV.mono g v.2.2.2⟩)
    (fun _ _ h => h.1)

/-- The dispatch with its VERDICT contract: a verdict callee's successful value is a Boolean at count one. -/
theorem RouteSpec.dispatch_verdict_app {P : Array NeedCell → Prop} {route : NeedPlan.Route} (hr : RouteSpec route)
    {origin : CalleeOrigin} {callee : Algorithm} {cells : List NeedSupply.Sourced} {ctx : EvalCtx}
    {env : ValEnv} {name : String}
    (hreq : ∀ h, P h → OriginV h origin ∧ ValidSourced h cells ∧ ValidCtx h ctx ∧ VEV h env) :
    SoundI P (route.dispatch origin callee cells ctx env name)
      (fun r h => CRV h r ∧ (VerdictCallee callee → VerdictValue r)) :=
  SoundI.weaken (hr.dispatch origin callee cells ctx env name) hreq
    (fun _ _ g v => ⟨OriginV.mono g v.1, ValidSourced.mono g.le v.2.1, ValidCtx.mono g.le v.2.2.1, VEV.mono g v.2.2.2⟩)
    (fun _ _ h => h)

theorem RouteSpec.project_app {P : Array NeedCell → Prop} {route : NeedPlan.Route} (hr : RouteSpec route)
    {a : Nat} (hreq : ∀ h, P h → a < h.size) : SoundI P (route.project a) (fun _ _ => True) :=
  hr.project.app hreq
theorem RouteSpec.classify_app {P : Array NeedCell → Prop} {route : NeedPlan.Route} (hr : RouteSpec route)
    {shape : NeedPlan.CallShape} (hreq : ∀ h, P h → ValidCtx h shape.caller ∧ VEV h shape.values) :
    SoundI P (route.classify shape) (fun _ _ => True) :=
  hr.classify.app hreq
theorem RouteSpec.spread_app {P : Array NeedCell → Prop} {route : NeedPlan.Route} (hr : RouteSpec route)
    {e : Expr} {ctx : EvalCtx} {env : ValEnv} (hreq : ∀ h, P h → ValidCtx h ctx ∧ VEV h env) :
    SoundI P (route.spread e ctx env) (fun x h => SupplyV h x) :=
  hr.spread.app hreq

attribute [vt_spec] SpreadSpec.app ClassifySpec.app ProjectSpec.app DemandSpec.app EvSpec.app WrittenSpec.app RouteSpec.target_app RouteSpec.normalize_app RouteSpec.dispatch_app RouteSpec.project_app RouteSpec.classify_app RouteSpec.spread_app
attribute [vt_lemmas] RouteSpec.spread RouteSpec.classify RouteSpec.project
attribute [vt_fwd] RouteSpec.spread RouteSpec.classify RouteSpec.project

/-! ## Shapes of plans -/

theorem callShape_ctx {e : Expr} {c : EvalCtx} {v : ValEnv} {shape : NeedPlan.CallShape}
    (h : NeedPlan.callShape? e c v = some shape) : shape.caller = c ∧ shape.values = v := by
  unfold NeedPlan.callShape? at h
  split at h
  · split at h <;> (try cases h) <;> exact ⟨rfl, rfl⟩
  · cases h; exact ⟨rfl, rfl⟩
  · cases h

theorem ofSuspension_ctx {susp : NeedSuspension} {shape : NeedPlan.CallShape}
    (h : NeedPlan.ofSuspension? susp = some shape) :
    ∃ e, susp = .expression e shape.caller shape.values := by
  cases susp with
  | expression e c v =>
    obtain ⟨h1, h2⟩ := callShape_ctx h
    exact ⟨e, by rw [h1, h2]⟩
  | collector _ => cases h
  | ready _ => cases h
  | applied _ _ _ _ _ => cases h

theorem CellV.shape_ctx {h : Array NeedCell} {a : Nat} {c : NeedCell} (v : CellV h a c) {shape : NeedPlan.CallShape}
    (hs : NeedPlan.ofSuspension? c.suspension = some shape) : ValidCtx h shape.caller := by
  obtain ⟨e, he⟩ := ofSuspension_ctx hs
  exact v.expr_ctx he

theorem CellV.shape_values {h : Array NeedCell} {a : Nat} {c : NeedCell} (v : CellV h a c) {shape : NeedPlan.CallShape}
    (hs : NeedPlan.ofSuspension? c.suspension = some shape) : VEV h shape.values := by
  obtain ⟨e, he⟩ := ofSuspension_ctx hs
  exact v.expr_values he

theorem GotV.shape_ctx {st : EvalState} {h : Array NeedCell} (v : GotV st h) {a : Nat}
    {shape : NeedPlan.CallShape} (hs : NeedPlan.shapeAt? st.needs a = some shape) :
    ValidCtx h shape.caller := by
  unfold NeedPlan.shapeAt? at hs
  split at hs
  · rename_i cell hcell; exact (v.cell hcell).shape_ctx hs
  · cases hs

theorem GotV.shape_values {st : EvalState} {h : Array NeedCell} (v : GotV st h) {a : Nat}
    {shape : NeedPlan.CallShape} (hs : NeedPlan.shapeAt? st.needs a = some shape) :
    VEV h shape.values := by
  unfold NeedPlan.shapeAt? at hs
  split at hs
  · rename_i cell hcell; exact (v.cell hcell).shape_values hs
  · cases hs

theorem GotV.shape_lt {st : EvalState} {h : Array NeedCell} (v : GotV st h) {a : Nat}
    {shape : NeedPlan.CallShape} (hs : NeedPlan.shapeAt? st.needs a = some shape) : a < h.size := by
  unfold NeedPlan.shapeAt? at hs
  split at hs
  · rename_i cell hcell; exact v.lt hcell
  · cases hs

theorem effective_ctx {h : Array NeedCell} {shape : NeedPlan.CallShape} (r : PlanRoute)
    (v : ValidCtx h shape.caller) : ValidCtx h (NeedPlan.effective shape r).caller := by
  rw [effective_caller]; exact v

theorem effective_vals {h : Array NeedCell} {shape : NeedPlan.CallShape} (r : PlanRoute)
    (v : VEV h shape.values) : VEV h (NeedPlan.effective shape r).values := by
  rw [effective_values]; exact v

theorem callShape_ctx_valid {h : Array NeedCell} {e : Expr} {c : EvalCtx} {vals : ValEnv}
    {shape : NeedPlan.CallShape} (hs : NeedPlan.callShape? e c vals = some shape) (v : ValidCtx h c) :
    ValidCtx h shape.caller := by rw [(callShape_ctx hs).1]; exact v

theorem callShape_vals_valid {h : Array NeedCell} {e : Expr} {c : EvalCtx} {vals : ValEnv}
    {shape : NeedPlan.CallShape} (hs : NeedPlan.callShape? e c vals = some shape) (v : VEV h vals) :
    VEV h shape.values := by rw [(callShape_ctx hs).2]; exact v

attribute [vt_lemmas] CellV.shape_ctx CellV.shape_values GotV.shape_ctx GotV.shape_values GotV.shape_lt
  effective_ctx effective_vals callShape_ctx_valid callShape_vals_valid
attribute [vt_fwd] CellV.shape_ctx CellV.shape_values GotV.shape_ctx GotV.shape_values GotV.shape_lt
  callShape_ctx_valid callShape_vals_valid

theorem RV.callRef_some {h : Array NeedCell} {val : Result} {a : Nat} (v : RV h val)
    (e : val = .callRef a) : a < h.size := by subst e; exact RV.callRef_lt v
attribute [vt_lemmas] RV.callRef_some

/-! ## Small helpers -/

theorem decodeCallRef_spec {P : Array NeedCell → Prop} {val : Result} (hreq : ∀ h, P h → RV h val) :
    SoundI P (decodeCallRef val) (fun a h => a < h.size) := by
  unfold decodeCallRef; vt_tac

attribute [vt_spec] decodeCallRef_spec

/-! ## Supply formation -/

theorem needWrittenSource_spec {P : Array NeedCell → Prop} {a : Nat} :
    SoundI P (needWrittenSource? a) (fun _ _ => True) := by
  unfold needWrittenSource?; vt_tac

theorem spreadCollectorSlice_spec {P : Array NeedCell → Prop} {operand : Expr} {caller : EvalCtx} :
    SoundI P (spreadCollectorSlice? operand caller)
      (fun r h => OptSliceV h r) := by
  refine SoundI.of_inputsOnly (fun s vs _ => ?_)
  obtain ⟨r, t, hr, ht, hfound⟩ := slice_run operand caller s
  rw [hr]
  refine ⟨ht, fun x hx slice hslice => ?_⟩
  subst hx hslice
  obtain ⟨a, cell, hc, hs⟩ := hfound slice rfl
  exact collector_members_valid vs.collectors hc hs

attribute [vt_spec] needWrittenSource_spec spreadCollectorSlice_spec

theorem SupplyV.items {h : Array NeedCell} {values : List Result} (v : SupplyV h (.items values)) : RLV h values := v
theorem SupplyV.cells {h : Array NeedCell} {cells : List NeedSupply.Sourced} (v : SupplyV h (.cells cells)) :
    ValidSourced h cells := v
attribute [vt_lemmas] SupplyV.items SupplyV.cells

theorem slot_spec {P : Array NeedCell → Prop} {spread : NeedSupply.SpreadEval} {ctx : EvalCtx}
    {env : ValEnv} {e : Expr} (hs : SpreadSpec spread) (hreq : ∀ h, P h → ValidCtx h ctx ∧ VEV h env) :
    SoundI P (NeedSupply.slot spread ctx env e) (fun xs h => ValidSourced h xs) := by
  unfold NeedSupply.slot; vt_tac

theorem form_spec {P : Array NeedCell → Prop} {spread : NeedSupply.SpreadEval} {ctx : EvalCtx}
    {env : ValEnv} {args : OutputBundle} (hs : SpreadSpec spread)
    (hreq : ∀ h, P h → ValidCtx h ctx ∧ VEV h env) :
    SoundI P (NeedSupply.form spread ctx env args) (fun xs h => ValidSourced h xs) := by
  induction args generalizing P with
  | nil => unfold NeedSupply.form; vt_tac
  | cons e rest ih =>
    unfold NeedSupply.form
    refine SoundI.bind (slot_spec hs hreq) (fun _ _ _ g v => ValidSourced.mono g.le v) ?_
    intro head
    refine SoundI.bind (ih (fun h ph => hreq h ph.1)) (fun _ _ _ g v => ValidSourced.mono g.le v) ?_
    intro tail
    exact SoundI.pure _ (fun h ph => ValidSourced.append ph.1.2 ph.2)

theorem addresses_spec {P : Array NeedCell → Prop} {spread : NeedSupply.SpreadEval} {ctx : EvalCtx}
    {env : ValEnv} {args : OutputBundle} (hs : SpreadSpec spread)
    (hreq : ∀ h, P h → ValidCtx h ctx ∧ VEV h env) :
    SoundI P (NeedSupply.addresses spread ctx env args) (fun xs h => ValidAddresses h xs) := by
  unfold NeedSupply.addresses
  refine SoundI.bind (form_spec hs hreq) (fun _ _ _ g v => ValidSourced.mono g.le v) ?_
  intro xs
  exact SoundI.pure _ (fun h ph => ph.2.addresses)

attribute [vt_spec] form_spec addresses_spec

/-! ## Invocation plans -/

theorem routeOf_spec {P : Array NeedCell → Prop} {classify : NeedPlan.CallShape → EvalM PlanRoute}
    {a : Nat} {shape : NeedPlan.CallShape} (hc : ClassifySpec classify)
    (hreq : ∀ h, P h → ValidCtx h shape.caller ∧ VEV h shape.values) :
    SoundI P (NeedPlan.routeOf classify a shape) (fun _ _ => True) := by
  unfold NeedPlan.routeOf NeedPlan.setRoute; vt_tac

/-- **The plan-supply write point.** Every `.prepared (.ok cells)` stored by `prepare` is valid
    in the heap at its write (`setSupply`), hence an `Inv` clause. -/
theorem prepare_spec {P : Array NeedCell → Prop} {spread : NeedSupply.SpreadEval}
    {a : Nat} {shape : NeedPlan.CallShape} (hs : SpreadSpec spread)
    (hreq : ∀ h, P h → ValidCtx h shape.caller ∧ VEV h shape.values) :
    SoundI P (NeedPlan.prepare spread a shape) (fun xs h => ValidSourced h xs) := by
  unfold NeedPlan.prepare NeedPlan.setSupply
  vt_tac

attribute [vt_spec] routeOf_spec prepare_spec

/-- **The callee-link write point.** The selected address remains valid after classification,
    including when a re-entrant callback recorded a different link before `setCallee`. -/
theorem calleeCell_spec {P : Array NeedCell → Prop} {classify : NeedPlan.CallShape → EvalM PlanRoute}
    {a : Nat} (hc : ClassifySpec classify) :
    SoundI P (NeedPlan.calleeCell classify a) (fun c h => c < h.size) := by
  unfold NeedPlan.calleeCell NeedPlan.setCallee; vt_tac

attribute [vt_spec] calleeCell_spec

/-- A callback over a context (callee resolvers, normalizers, receiver resolvers). -/
def CtxSpec {β α : Type} (f : β → EvalCtx → EvalM α) : Prop :=
  ∀ b ctx, SoundI (fun h => ValidCtx h ctx) (f b ctx) (fun _ _ => True)

theorem CtxSpec.app {P : Array NeedCell → Prop} {β α : Type} {f : β → EvalCtx → EvalM α}
    (hf : CtxSpec f) {b : β} {ctx : EvalCtx} (hreq : ∀ h, P h → ValidCtx h ctx) :
    SoundI P (f b ctx) (fun _ _ => True) :=
  SoundI.weaken (hf b ctx) hreq (hmono_ctx ctx) (fun _ _ h => h)

attribute [vt_spec] CtxSpec.app

theorem calleeAlong_spec {P : Array NeedCell → Prop} {route : NeedPlan.Route} {a : Nat}
    {eff : NeedPlan.CallShape} {r : PlanRoute} (hr : RouteSpec route)
    (hreq : ∀ h, P h → ValidCtx h eff.caller) :
    SoundI P (NeedPlan.calleeAlong route a eff r) (fun _ _ => True) := by
  cases r <;> (unfold NeedPlan.calleeAlong; vt_tac)

theorem dispatchName_spec {P : Array NeedCell → Prop} {a : Nat} {eff : NeedPlan.CallShape} {r : PlanRoute} :
    SoundI P (NeedPlan.dispatchName a eff r) (fun _ _ => True) := by
  unfold NeedPlan.dispatchName; vt_tac

theorem dispatchOriginIn_valid {h : Array NeedCell} {needs : Array NeedCell} (st : EvalState)
    (v : GotV st h) (hn : needs = st.needs) {a : Nat} {eff : NeedPlan.CallShape} {r : PlanRoute}
    (vc : ValidCtx h eff.caller) : OriginV h (NeedPlan.dispatchOriginIn needs a eff r) := by
  subst hn
  cases r with
  | algorithm =>
    simp only [NeedPlan.dispatchOriginIn]
    split
    · rename_i c hc
      simp only [Option.bind_eq_some_iff] at hc
      obtain ⟨p, _, cell, hcell, hcallee⟩ := hc
      exact (v.cell hcell).callee_lt hcallee
    · trivial
  | call => exact vc
  | extension => exact vc
  | intrinsic => exact vc

theorem dispatchOrigin_spec {P : Array NeedCell → Prop} {a : Nat} {eff : NeedPlan.CallShape} {r : PlanRoute}
    (hreq : ∀ h, P h → ValidCtx h eff.caller) :
    SoundI P (NeedPlan.dispatchOrigin a eff r) (fun o h => OriginV h o) := by
  intro hp s vs ps
  refine ⟨vs, HeapExt.refl _, fun x hx => ?_⟩
  cases hx
  exact dispatchOriginIn_valid s ⟨vs, HeapExt.refl _⟩ rfl (hreq _ ps)

attribute [vt_spec] calleeAlong_spec dispatchName_spec dispatchOrigin_spec

theorem executeAlong_spec {P : Array NeedCell → Prop} {route : NeedPlan.Route} {a : Nat}
    {shape : NeedPlan.CallShape} {r : PlanRoute} (hr : RouteSpec route)
    (hreq : ∀ h, P h → ValidCtx h shape.caller ∧ VEV h shape.values) :
    SoundI P (NeedPlan.executeAlong route a shape r) (fun x h => CRV h x) := by
  unfold NeedPlan.executeAlong; vt_tac

attribute [vt_spec] executeAlong_spec

theorem execute_spec {P : Array NeedCell → Prop} {route : NeedPlan.Route} {a : Nat}
    {shape : NeedPlan.CallShape} (hr : RouteSpec route)
    (hreq : ∀ h, P h → ValidCtx h shape.caller ∧ VEV h shape.values) :
    SoundI P (NeedPlan.execute route a shape) (fun x h => CRV h x) := by
  unfold NeedPlan.execute; vt_tac

attribute [vt_spec] execute_spec

theorem invoke_spec {P : Array NeedCell → Prop} {route : NeedPlan.Route} {r : NeedPlan.CallReference}
    (hr : RouteSpec route) : SoundI P (NeedPlan.invoke route r) (fun x h => CRV h x) := by
  unfold NeedPlan.invoke; vt_tac

theorem viewCells_spec {P : Array NeedCell → Prop} {spread : NeedSupply.SpreadEval}
    {classify : NeedPlan.CallShape → EvalM PlanRoute} {a : Nat} (hs : SpreadSpec spread)
    (hc : ClassifySpec classify) :
    SoundI P (NeedPlan.viewCells spread classify a) (fun xs h => ValidSourced h xs) := by
  unfold NeedPlan.viewCells; vt_tac

attribute [vt_spec] invoke_spec viewCells_spec

theorem viewSupply_spec {P : Array NeedCell → Prop} {spread : NeedSupply.SpreadEval}
    {classify : NeedPlan.CallShape → EvalM PlanRoute} {a : Nat} (hs : SpreadSpec spread)
    (hc : ClassifySpec classify) :
    SoundI P (NeedPlan.viewSupply spread classify a) (fun x h => SupplyV h x) := by
  unfold NeedPlan.viewSupply; vt_tac

theorem calleeName_spec {P : Array NeedCell → Prop} {a : Nat} :
    SoundI P (NeedPlan.calleeName a) (fun _ _ => True) := by
  unfold NeedPlan.calleeName; vt_tac

theorem reify_spec {P : Array NeedCell → Prop} {a : Nat} :
    SoundI P (NeedPlan.reify a) (fun r h => r.plan < h.size) := by
  intro _ s vs _
  have hrun : (NeedPlan.reify a).runState s = (NeedPlan.reifyResult s.needs a, s) := by
    unfold NeedPlan.reify
    rw [KatLang.CallPlan.bind_run, KatLang.CallPlan.get_run]
    exact KatLang.CallPlan.lift_run _ _
  rw [hrun]
  refine ⟨vs, HeapExt.refl _, fun x hx => ?_⟩
  simp only at hx
  unfold NeedPlan.reifyResult at hx
  split at hx
  · rename_i shape hsh
    cases hx
    exact GotV.shape_lt ⟨vs, HeapExt.refl _⟩ hsh
  · cases hx

attribute [vt_spec] reify_spec

theorem reference_spec {P : Array NeedCell → Prop} {a : Nat} :
    SoundI P (NeedPlan.reference a) (fun r h => r < h.size) := by
  unfold NeedPlan.reference; vt_tac

attribute [vt_spec] viewSupply_spec calleeName_spec reference_spec

/-! ## Links -/

theorem receiverCell_spec {P : Array NeedCell → Prop} {a : Nat} :
    SoundI P (NeedLink.receiverCell a) (fun r h => r < h.size) := by
  unfold NeedLink.receiverCell NeedLink.setReceiver; vt_tac

attribute [vt_spec] receiverCell_spec

theorem decodeCallee_spec {P : Array NeedCell → Prop} {classify : NeedPlan.CallShape → EvalM PlanRoute}
    {demand : Nat → EvalM CountedResult} {a : Nat} (hc : ClassifySpec classify) (hd : DemandSpec demand) :
    SoundI P (NeedLink.decodeCallee classify demand a) (fun r h => r < h.size) := by
  unfold NeedLink.decodeCallee; vt_tac

attribute [vt_spec] decodeCallee_spec

theorem linkValue_spec {P : Array NeedCell → Prop} {classify : NeedPlan.CallShape → EvalM PlanRoute}
    {demand : Nat → EvalM CountedResult} {a : Nat} (hc : ClassifySpec classify) (hd : DemandSpec demand) :
    SoundI P (NeedLink.value classify demand a) (fun r h => CRV h r) := by
  unfold NeedLink.value; vt_tac

theorem linkCallable_spec {P : Array NeedCell → Prop} {classify : NeedPlan.CallShape → EvalM PlanRoute}
    {demand : Nat → EvalM CountedResult} {project : Nat → EvalM (Option Algorithm)} {a : Nat}
    (hc : ClassifySpec classify) (hd : DemandSpec demand) (hp : ProjectSpec project) :
    SoundI P (NeedLink.callable classify demand project a) (fun _ _ => True) := by
  unfold NeedLink.callable; vt_tac

attribute [vt_spec] linkValue_spec linkCallable_spec

/-! ## The VALUE and CALLABLE completion shells -/

theorem materialize_spec {P : Array NeedCell → Prop} {demand : Nat → EvalM CountedResult}
    {slice : List Nat} (hd : DemandSpec demand) (hreq : ∀ h, P h → ValidAddresses h slice) :
    SoundI P (NeedDemand.materialize demand slice) (fun r h => CRV h r) := by
  unfold NeedDemand.materialize makeCollectionListResult; vt_tac

attribute [vt_spec] materialize_spec

theorem suspendedValue_spec {P : Array NeedCell → Prop} {ev : Expr → EvalCtx → ValEnv → EvalM CountedResult}
    {route : NeedPlan.Route} {demand : Nat → EvalM CountedResult} {a : Nat} {susp : NeedSuspension}
    (hev : EvSpec ev) (hr : RouteSpec route) (hd : DemandSpec demand)
    (hreq : ∀ h, P h → SuspV h susp) :
    SoundI P (NeedDemand.suspendedValue ev route demand a susp) (fun r h => CRV h r) := by
  cases susp <;> (unfold NeedDemand.suspendedValue reCountValueBoundary; vt_tac)
  -- A Ready cell holding a deferred list item demands that position's cell (issue #204): the
  -- cell is inside the heap because the Ready value is valid.
  rename_i value _ cell heq
  intro h hp
  have hv : RV h value.1 := hreq h hp
  rw [heq] at hv
  exact RV.deferred_iff.mp hv

attribute [vt_spec] suspendedValue_spec

/-- The VERDICT form of `suspendedValue_spec`: a verdict suspension's successful VALUE is a Boolean at count one
    (the dispatch's verdict contract, through the value boundary). -/
theorem suspendedValue_verdict_spec {P : Array NeedCell → Prop}
    {ev : Expr → EvalCtx → ValEnv → EvalM CountedResult}
    {route : NeedPlan.Route} {demand : Nat → EvalM CountedResult} {a : Nat} {susp : NeedSuspension}
    (hev : EvSpec ev) (hr : RouteSpec route) (hd : DemandSpec demand)
    (hreq : ∀ h, P h → SuspV h susp) :
    SoundI P (NeedDemand.suspendedValue ev route demand a susp)
      (fun r h => CRV h r ∧ (VerdictSusp susp → VerdictValue r)) := by
  cases susp with
  | applied callee cells caller values name =>
    show SoundI P (reCountValueBoundary <$> withNestedMissingOutput
      (route.dispatch .none callee cells caller values name)) _
    refine SoundI.map reCountValueBoundary
      (SoundI.withNestedMissingOutput (hr.dispatch_verdict_app (fun h ph => ?_)) ?_) ?_
    · exact ⟨trivial, (hreq h ph).1, (hreq h ph).2.1, (hreq h ph).2.2⟩
    · exact fun _ _ _ g v => ⟨CRV.mono g v.1, v.2⟩
    · intro x h hx
      refine ⟨hx.1, fun hs => ?_⟩
      obtain ⟨b, rfl⟩ := hx.2 hs
      exact VerdictValue.bool b
  | expression _ _ _ =>
    exact SoundI.conseq (suspendedValue_spec hev hr hd hreq) (fun _ _ _ hx => ⟨hx, fun hs => False.elim hs⟩)
  | collector _ =>
    exact SoundI.conseq (suspendedValue_spec hev hr hd hreq) (fun _ _ _ hx => ⟨hx, fun hs => False.elim hs⟩)
  | ready _ =>
    exact SoundI.conseq (suspendedValue_spec hev hr hd hreq) (fun _ _ _ hx => ⟨hx, fun hs => False.elim hs⟩)

open KatLang.RecursiveMapWholeRead (markEvaluating markCompleted)
open KatLang.HeapInsertionPrivatePathsRun (step_suspended_run finishAt)

/-- Recover the exact builtin result at the point where a verdict VALUE will be memoized. -/
private theorem memoOrigin_of_suspension {ev route demand a s cell r t}
    (hr : RouteSpec route) (hc : s.needs[a]? = some cell) (hs : cell.state = .suspended)
    (hv : VerdictSusp cell.suspension)
    (run : (NeedDemand.suspendedValue ev route demand a cell.suspension).runState
      (markEvaluating s a) = (.ok r, t)) : MemoOrigin t.needs a cell.suspension r := by
  cases he : cell.suspension with
  | applied callee cells ctx env name =>
    cases callee with
    | builtin b =>
      rw [he] at hv run
      change VerdictBuiltin b at hv
      simp only [NeedDemand.suspendedValue, map_run, KatLang.FiniteLoop.nested_run] at run
      rcases hd : (route.dispatch .none (.builtin b) cells ctx env name).runState
        (markEvaluating s a) with ⟨o, u⟩
      rw [hd] at run
      cases o with
      | error err => cases run
      | ok x =>
        have prod := hr.dispatch_run b cells ctx env name _ _ _ hd
        rw [DotFunnel.supplied_builtin_production] at prod
        have vx : VerdictValue x := by
          rcases hv with rfl | rfl
          · exact LazyStepVerdicts.kept_verdict_production _ _ _ _ _ _ prod
          · exact LazyStepVerdicts.taken_verdict_production _ _ _ _ _ _ prod
        obtain ⟨bit, rfl⟩ := vx
        cases run
        exact ⟨s, cell, _, hc, he, hs, prod, HeapExt.refl _⟩
    | _ => simp [he, VerdictSusp, VerdictCallee] at hv
  | _ => simp [he, VerdictSusp] at hv

private theorem suspendedDemand_sound {ev route demand a} {st : EvalState} {cell : NeedCell}
    (hev : EvSpec ev) (hr : RouteSpec route) (hd : DemandSpec demand)
    (vs : Inv st) (hc : st.needs[a]? = some cell) (hs : cell.state = .suspended) :
    SoundAt st (NeedDemand.step ev route demand a) (fun r h => CRV h r) := by
  unfold SoundAt
  rw [step_suspended_run _ _ _ a st cell hc hs]
  have markExt : HeapExt st.needs (markEvaluating st a).needs :=
    HeapExt.modify _ a _ (fun _ _ => rfl)
  have markInv : Inv (markEvaluating st a) :=
    inv_modify vs a _ (fun c ac => ⟨rfl, (vs.cells a c ac).with_evaluating⟩)
  have valid := suspendedValue_verdict_spec (P := fun h => SuspV h cell.suspension)
    (a := a) hev hr hd (fun _ p => p) (fun _ _ g v => SuspV.mono g v)
    (markEvaluating st a) markInv (SuspV.mono markExt (vs.cells a cell hc).susp)
  rcases run : (NeedDemand.suspendedValue ev route demand a cell.suspension).runState
    (markEvaluating st a) with ⟨o, t⟩
  rw [run] at valid
  obtain ⟨vt, ext, result⟩ := valid
  have g : HeapExt st.needs t.needs := markExt.trans ext
  change Inv (finishAt a (o, t)).2 ∧ _
  unfold finishAt
  cases hi : o.isIncomplete with
  | true =>
    simp only [↓reduceIte]
    exact ⟨vt, g, fun _ e => by cases e⟩
  | false =>
    simp only [Bool.false_eq_true, ↓reduceIte]
    have lastExt : HeapExt t.needs (markCompleted t a o).needs :=
      HeapExt.modify _ a _ (fun _ _ => rfl)
    refine ⟨inv_modify vt a _ (fun c ac => ⟨rfl, (vt.cells a c ac).with_state ?_ ?_⟩),
      g.trans lastExt, fun r e => CRV.mono lastExt (result r e).1⟩
    · cases o with
      | error _ => trivial
      | ok r => exact (result r rfl).1
    · intro hv r eq
      have success : o = .ok r := by injection eq
      have same : c.suspension = cell.suspension := by
        obtain ⟨c', ac', same⟩ := g a cell hc
        rw [ac] at ac'
        cases ac'
        exact same
      rw [same] at hv ⊢
      exact ⟨(result r success).2 hv, memoOrigin_of_suspension hr hc hs hv
        (run.trans (congrArg (fun out => (out, t)) success))⟩

/-- **The VALUE write point.** `NeedDemand.step` stores `.evaluating`, then the outcome of the
    cell's computation, valid in the heap at that write; a VERDICT cell's stored success is a Boolean at count
    one, with a witness for that address and its original suspended application. -/
theorem demandStep_spec {P : Array NeedCell → Prop} {ev : Expr → EvalCtx → ValEnv → EvalM CountedResult}
    {route : NeedPlan.Route} {demand : Nat → EvalM CountedResult} {a : Nat}
    (hev : EvSpec ev) (hr : RouteSpec route) (hd : DemandSpec demand) :
    SoundI P (NeedDemand.step ev route demand a) (fun r h => CRV h r) := by
  unfold NeedDemand.step
  refine SoundI.get_bind (fun hp st vs ps => ?_)
  cases hc : st.needs[a]? with
  | none => exact SoundAt.throw _ vs
  | some cell =>
    have vc : CellV st.needs a cell := vs.cells a cell hc
    dsimp only
    cases hs : cell.state with
    | completed outcome =>
      dsimp only
      have vst : StateV st.needs (.completed outcome) := hs ▸ vc.state
      refine SoundAt.of_soundI (P := fun h => P h ∧ StateV h (.completed outcome)) ?_
        (HMono.and hp (fun _ _ g v => StateV.mono g v)) vs ⟨ps, vst⟩
      refine SoundI.conseq (SoundI.liftM outcome) (fun x h ph hx => ?_)
      subst hx
      exact ph.2
    | evaluating => exact SoundAt.throw _ vs
    | suspended =>
      simpa only [SoundAt, NeedDemand.step, EvalM.bind_runState, get_run, hc, hs] using
        suspendedDemand_sound hev hr hd vs hc hs

attribute [vt_spec] demandStep_spec

/-- A suspension-level CALLABLE computation. -/
def SuspProjectSpec (project : NeedSuspension → EvalM (Option Algorithm)) : Prop :=
  ∀ susp, SoundI (fun h => SuspV h susp) (project susp) (fun _ _ => True)

theorem SuspProjectSpec.app {P : Array NeedCell → Prop} {project : NeedSuspension → EvalM (Option Algorithm)}
    (hp : SuspProjectSpec project) {susp : NeedSuspension} (hreq : ∀ h, P h → SuspV h susp) :
    SoundI P (project susp) (fun _ _ => True) :=
  SoundI.weaken (hp susp) hreq (fun _ _ g v => SuspV.mono g v) (fun _ _ h => h)

attribute [vt_spec] SuspProjectSpec.app

theorem projSuspended_spec {written : Expr → EvalCtx → EvalM (Option Algorithm)} (hw : WrittenSpec written) :
    SuspProjectSpec (NeedProjection.suspended written) := by
  intro susp
  cases susp <;> (unfold NeedProjection.suspended; vt_tac)

/-- **The CALLABLE write point.** `NeedProjection.step` writes only `callable`. -/
theorem projStep_spec {P : Array NeedCell → Prop} {project : NeedSuspension → EvalM (Option Algorithm)}
    {a : Nat} (hp : SuspProjectSpec project) :
    SoundI P (NeedProjection.step project a) (fun _ _ => True) := by
  unfold NeedProjection.step; vt_tac

attribute [vt_spec] projStep_spec
attribute [vt_lemmas] projSuspended_spec

/-! ## Opened items of a valid value are valid -/

section Items
variable {h : Array NeedCell}

theorem RV.toItems {r : Result} (v : RV h r) : RLV h r.toItems := by
  cases r with
  | sequenceValue xs => exact RV.seq_iff.1 v
  | _ => exact RLV.singleton v

/-- The one-level view: its one case analysis, which the spread view and the post-binding
collection view share by definition (`RV.spreadItems`, `builtinCollectionItems_valid`). -/
theorem RV.projectionItems {r : Result} (v : RV h r) : RLV h r.projectionItems := by
  cases r with
  | sequenceValue xs => exact RV.seq_iff.1 v
  | listValue xs => exact RV.list_iff.1 v
  | _ => exact RLV.singleton v

theorem RV.spreadItems {r : Result} (v : RV h r) : RLV h r.spreadItems := RV.projectionItems v

theorem RV.sequencePatternItems {r : Result} {xs : List Result} (v : RV h r)
    (e : r.sequencePatternItems? = some xs) : RLV h xs := by
  cases r <;> simp [Result.sequencePatternItems?] at e
  subst e; exact RV.seq_iff.1 v

theorem RV.listPatternItems {r : Result} {xs : List Result} (v : RV h r)
    (e : r.listPatternItems? = some xs) : RLV h xs := by
  cases r <;> simp [Result.listPatternItems?] at e
  subst e; exact RV.list_iff.1 v

theorem RV.structureItems {r : Result} {xs : List Result} (v : RV h r)
    (e : r.structureItems? = some xs) : RLV h xs := by
  cases r <;> simp [Result.structureItems?] at e
  · subst e; exact RV.seq_iff.1 v
  · subst e; exact RV.list_iff.1 v

theorem RV.select {r x : Result} {i : Nat} (v : RV h r) (e : r.select? i = some x) : RV h x :=
  (RV.projectionItems v).getElem? e

end Items

attribute [vt_lemmas] RV.toItems RV.spreadItems RV.projectionItems RV.sequencePatternItems
  RV.listPatternItems RV.structureItems RV.select
attribute [vt_fwd] RV.sequencePatternItems RV.listPatternItems RV.structureItems RV.select

/-! ## Lazy collections (issue #204)

A deferred list item and a pending list's candidates carry need addresses (`Mentions`), so the
positional helpers read and allocate cells: each keeps `Inv` and returns valid values. -/

theorem CandV.nil {h : Array NeedCell} : CandV h [] := fun _ m => by cases m
theorem CandV.head {h : Array NeedCell} {c : Nat × Nat} {cs : List (Nat × Nat)} (v : CandV h (c :: cs)) :
    c.1 < h.size ∧ WFVerdict h c.2 := v c List.mem_cons_self
theorem CandV.tail {h : Array NeedCell} {c : Nat × Nat} {cs : List (Nat × Nat)} (v : CandV h (c :: cs)) :
    CandV h cs := fun x m => v x (List.mem_cons_of_mem _ m)
theorem CandV.cons {h : Array NeedCell} {c : Nat × Nat} {cs : List (Nat × Nat)} (v1 : c.1 < h.size)
    (v2 : WFVerdict h c.2) (vs : CandV h cs) : CandV h (c :: cs) := by
  intro x m
  rcases List.mem_cons.mp m with rfl | m
  · exact ⟨v1, v2⟩
  · exact vs x m
theorem CandV.take {h : Array NeedCell} {cs : List (Nat × Nat)} (v : CandV h cs) (n : Nat) : CandV h (cs.take n) :=
  fun c m => v c (List.mem_of_mem_take m)
theorem CandV.verdicts {h : Array NeedCell} {cs : List (Nat × Nat)} (v : CandV h cs) :
    ValidAddresses h (cs.map Prod.snd) := by
  intro a m
  obtain ⟨c, mc, rfl⟩ := List.mem_map.mp m
  exact (v c mc).2.lt
theorem mem_zipIdx_fst {α : Type} : ∀ (xs : List α) (n : Nat) (e : α × Nat), e ∈ xs.zipIdx n → e.1 ∈ xs
  | [], _, e, m => by simp at m
  | x :: rest, n, e, m => by
    rw [List.zipIdx_cons] at m
    rcases List.mem_cons.mp m with rfl | m
    · exact List.mem_cons_self
    · exact List.mem_cons_of_mem _ (mem_zipIdx_fst rest _ e m)
theorem CandV.entry {h : Array NeedCell} {cs : List (Nat × Nat)} {entry : (Nat × Nat) × Nat}
    (m : entry ∈ cs.zipIdx) (v : CandV h cs) : entry.1.1 < h.size ∧ entry.1.2 < h.size :=
  ⟨(v entry.1 (mem_zipIdx_fst cs 0 entry m)).1, (v entry.1 (mem_zipIdx_fst cs 0 entry m)).2.lt⟩
theorem CandV.entry_wf {h : Array NeedCell} {cs : List (Nat × Nat)} {entry : (Nat × Nat) × Nat}
    (m : entry ∈ cs.zipIdx) (v : CandV h cs) : WFVerdict h entry.1.2 :=
  (v entry.1 (mem_zipIdx_fst cs 0 entry m)).2
theorem CandV.entry_position {h : Array NeedCell} {cs : List (Nat × Nat)} {entry : (Nat × Nat) × Nat}
    (m : entry ∈ cs.zipIdx) (v : CandV h cs) : entry.1.1 < h.size := (CandV.entry m v).1
theorem CandV.entry_verdict {h : Array NeedCell} {cs : List (Nat × Nat)} {entry : (Nat × Nat) × Nat}
    (m : entry ∈ cs.zipIdx) (v : CandV h cs) : entry.1.2 < h.size := (CandV.entry m v).2
theorem CandV.member_position {h : Array NeedCell} {cs : List (Nat × Nat)} {c : Nat × Nat}
    (m : c ∈ cs) (v : CandV h cs) : c.1 < h.size := (v c m).1
theorem CandV.member_verdict {h : Array NeedCell} {cs : List (Nat × Nat)} {c : Nat × Nat}
    (m : c ∈ cs) (v : CandV h cs) : c.2 < h.size := (v c m).2.lt
theorem CandV.member_wf {h : Array NeedCell} {cs : List (Nat × Nat)} {c : Nat × Nat}
    (m : c ∈ cs) (v : CandV h cs) : WFVerdict h c.2 := (v c m).2
theorem RLV.entry {h : Array NeedCell} {xs : List Result} {entry : Result × Nat}
    (m : entry ∈ xs.zipIdx) (v : RLV h xs) : RV h entry.1 := v entry.1 (mem_zipIdx_fst xs 0 entry m)
theorem RV.deferred_lt {h : Array NeedCell} {a : Nat} (v : RV h (.deferred a)) : a < h.size := RV.deferred_iff.1 v
theorem RV.pending_cand {h : Array NeedCell} {cs : List (Nat × Nat)} (v : RV h (.pendingList cs)) : CandV h cs :=
  RV.pendingList_iff.1 v
theorem RV.of_cand {h : Array NeedCell} {cs : List (Nat × Nat)} (v : CandV h cs) : RV h (.pendingList cs) :=
  RV.pendingList_iff.2 v

/-- The empty context binds no cell (the context of an internal pipeline step). -/
theorem ValidCtx.empty {h : Array NeedCell} : ValidCtx h EvalCtx.empty := fun _ m => by cases m

attribute [vt_lemmas] RV.deferred RV.of_cand RV.deferred_lt RV.pending_cand CandV.nil CandV.head CandV.tail CandV.cons
  CandV.take ValidCtx.empty VEV.nil CandV.verdicts CandV.entry_position CandV.entry_verdict
  CandV.member_position CandV.member_verdict CandV.entry_wf CandV.member_wf RLV.entry
attribute [vt_fwd] RV.deferred_lt RV.pending_cand

set_option hygiene false in
macro_rules | `(tactic| vt_pmono) => `(tactic| (intro _ _ _ g v; exact CandV.mono g v))

/-- `mapM` producing candidates. -/
theorem SoundI.mapM_cand {α : Type} {P : Array NeedCell → Prop} {f : α → EvalM (Nat × Nat)} {xs : List α}
    (hf : ∀ x ∈ xs, SoundI P (f x) (fun c h => c.1 < h.size ∧ WFVerdict h c.2)) :
    SoundI P (xs.mapM f) (fun ys h => CandV h ys) :=
  SoundI.mapM (q := fun (c : Nat × Nat) h => c.1 < h.size ∧ WFVerdict h c.2)
    (fun _ _ _ g v => ⟨Nat.lt_of_lt_of_le v.1 g.le, WFVerdict.mono g v.2⟩) xs hf

attribute [vt_spec] SoundI.mapM_cand

theorem forcePosition_spec {P : Array NeedCell → Prop} {demand : Nat → EvalM CountedResult} {value : Result}
    (hd : DemandSpec demand) (hreq : ∀ h, P h → RV h value) :
    SoundI P (forcePosition demand value) (fun r h => RV h r) := by
  unfold forcePosition; vt_tac

attribute [vt_spec] forcePosition_spec

theorem lazyDiscover_spec {demand : Nat → EvalM CountedResult} {visit : Nat → EvalM Result}
    (hd : DemandSpec demand)
    (hv : ∀ cell, SoundI (fun h => cell < h.size) (visit cell) (fun r h => RV h r)) :
    ∀ {candidates : List (Nat × Nat)} {P : Array NeedCell → Prop} {limit : Option Nat},
      (∀ h, P h → CandV h candidates) →
      SoundI P (LazyList.discover demand visit limit candidates) (fun rs h => RLV h rs) := by
  intro candidates
  induction candidates with
  | nil => intro P limit hreq; unfold LazyList.discover; vt_tac
  | cons c rest ih =>
    intro P limit hreq
    obtain ⟨cell, verdictCell⟩ := c
    unfold LazyList.discover
    split
    · exact SoundI.pure _ (fun _ _ => RLV.nil)
    · refine SoundI.bind (hd.app (fun h ph => (hreq h ph).head.2.lt)) (fun _ _ _ g v => CRV.mono g v) ?_
      intro verdictValue
      refine SoundI.bind (Q := fun _ _ => True) ?_ PMono.true ?_
      · unfold LazyList.verdict; vt_tac
      · intro accepted
        split
        · refine SoundI.bind
            (SoundI.weaken (hv cell) (fun h ph => (hreq h ph.1.1).head.1) (hmono_lt cell) (fun _ _ v => v))
            (fun _ _ _ g v => RV.mono g v) ?_
          intro item
          refine SoundI.bind (ih (fun h ph => (hreq h ph.1.1.1).tail)) (fun _ _ _ g v => RLV.mono g v) ?_
          intro tail
          exact SoundI.pure _ (fun h ph => RLV.cons ph.1.2 ph.2)
        · exact ih (fun h ph => (hreq h ph.1.1).tail)

theorem lazyPositions_spec {P : Array NeedCell → Prop} {demand : Nat → EvalM CountedResult}
    {limit : Option Nat} {candidates : List (Nat × Nat)} (hd : DemandSpec demand)
    (hreq : ∀ h, P h → CandV h candidates) :
    SoundI P (LazyList.positions demand limit candidates) (fun rs h => RLV h rs) := by
  unfold LazyList.positions
  exact lazyDiscover_spec hd (fun cell => SoundI.pure _ (fun _ v => RV.deferred v)) hreq

theorem lazyValues_spec {P : Array NeedCell → Prop} {demand : Nat → EvalM CountedResult}
    {candidates : List (Nat × Nat)} (hd : DemandSpec demand) (hreq : ∀ h, P h → CandV h candidates) :
    SoundI P (LazyList.values demand candidates) (fun rs h => RLV h rs) := by
  unfold LazyList.values
  exact lazyDiscover_spec hd (fun cell => forcePosition_spec hd (fun _ v => RV.deferred v)) hreq

/-- `lazyDiscover_spec` in the procedure's contract shape (the visit is its callback). -/
theorem lazyDiscover_app {P : Array NeedCell → Prop} {demand : Nat → EvalM CountedResult}
    {visit : Nat → EvalM Result} {limit : Option Nat} {candidates : List (Nat × Nat)} (hd : DemandSpec demand)
    (hv : ∀ cell, SoundI (fun h => cell < h.size) (visit cell) (fun r h => RV h r))
    (hreq : ∀ h, P h → CandV h candidates) :
    SoundI P (LazyList.discover demand visit limit candidates) (fun rs h => RLV h rs) :=
  lazyDiscover_spec hd hv hreq

attribute [vt_spec] lazyPositions_spec lazyValues_spec lazyDiscover_app

/-- A counted value read back as a list, a sequence or a pending list: its parts are valid. -/
theorem CRV.list_of_eq {h : Array NeedCell} {p : CountedResult} {items : List Result} (v : CRV h p)
    (e : p.fst = .listValue items) : RLV h items := by
  have v' : RV h p.fst := v
  rw [e] at v'
  exact RV.list_iff.1 v'
theorem CRV.seq_of_eq {h : Array NeedCell} {p : CountedResult} {items : List Result} (v : CRV h p)
    (e : p.fst = .sequenceValue items) : RLV h items := by
  have v' : RV h p.fst := v
  rw [e] at v'
  exact RV.seq_iff.1 v'
theorem CRV.pending_of_eq {h : Array NeedCell} {p : CountedResult} {cs : List (Nat × Nat)} (v : CRV h p)
    (e : p.fst = .pendingList cs) : CandV h cs := by
  have v' : RV h p.fst := v
  rw [e] at v'
  exact RV.pending_cand v'
attribute [vt_lemmas] CRV.list_of_eq CRV.seq_of_eq CRV.pending_of_eq
attribute [vt_fwd] CRV.list_of_eq CRV.seq_of_eq CRV.pending_of_eq

theorem discoveredPositions_spec {P : Array NeedCell → Prop} {demand : Nat → EvalM CountedResult}
    {limit : Option Nat} {value : Result} (hd : DemandSpec demand) (hreq : ∀ h, P h → RV h value) :
    SoundI P (discoveredPositions demand limit value) (fun rs h => RLV h rs) := by
  unfold discoveredPositions; vt_tac

theorem forceLevel_spec {P : Array NeedCell → Prop} {demand : Nat → EvalM CountedResult} {value : Result}
    (hd : DemandSpec demand) (hreq : ∀ h, P h → RV h value) :
    SoundI P (forceLevel demand value) (fun r h => RV h r) := by
  unfold forceLevel; vt_tac

attribute [vt_spec] discoveredPositions_spec forceLevel_spec

theorem RLV.path {h : Array NeedCell} (visiting : List Nat) :
    RLV h (visiting.map (fun cell => Result.atom (Int.ofNat cell))) := by
  intro x m
  obtain ⟨n, _, rfl⟩ := List.mem_map.mp m
  exact RV.atom _
attribute [vt_lemmas] RLV.path

theorem materializeVia_spec {P : Array NeedCell → Prop} {demand : Nat → EvalM CountedResult} {value : Result}
    {visiting : List Nat} (hd : DemandSpec demand) (hreq : ∀ h, P h → RV h value) :
    SoundI P (materializeVia demand value visiting) (fun r h => RV h r) := by
  unfold materializeVia; vt_tac

attribute [vt_spec] materializeVia_spec

theorem materializePosition_spec {P : Array NeedCell → Prop} {demand : Nat → EvalM CountedResult}
    {value : Result} {visiting : List Nat} (hd : DemandSpec demand) (hreq : ∀ h, P h → RV h value) :
    SoundI P (materializePosition demand visiting value) (fun r h => RV h r) := by
  unfold materializePosition; vt_tac

attribute [vt_spec] materializePosition_spec

/-! ### The lazy stages: every cell a stage allocates is valid -/

theorem itemCell_spec {P : Array NeedCell → Prop} {item : Result} (hreq : ∀ h, P h → RV h item) :
    SoundI P (LazyList.itemCell item) (fun a h => a < h.size) := by
  unfold LazyList.itemCell; vt_tac

theorem earlierPositions_spec {P : Array NeedCell → Prop} {demand : Nat → EvalM CountedResult}
    {limit : Option Nat} {source : Result} {before : Int} (hd : DemandSpec demand)
    (hreq : ∀ h, P h → RV h source) :
    SoundI P (LazyList.earlierPositions demand limit source before) (fun rs h => RLV h rs) := by
  cases source <;> unfold LazyList.earlierPositions <;> vt_tac

theorem mappedCell_spec {P : Array NeedCell → Prop} {mapper : Nat × Option Expr} {caller : EvalCtx}
    {values : ValEnv} {item : Nat}
    (hreq : ∀ h, P h → item < h.size ∧ mapper.1 < h.size ∧ ValidCtx h caller ∧ VEV h values) :
    SoundI P (LazyList.mappedCell mapper caller values item) (fun a h => a < h.size) := by
  unfold LazyList.mappedCell
  exact allocate_spec (fun h ph =>
    ⟨ValidSourced.pair (hreq h ph).1 (ValidSourced.cons (hreq h ph).2.1 (fun _ m => by cases m)),
      (hreq h ph).2.2.1, (hreq h ph).2.2.2⟩)

attribute [vt_spec] itemCell_spec earlierPositions_spec mappedCell_spec

theorem mapItems_spec {P : Array NeedCell → Prop} {mapper : Nat × Option Expr} {caller : EvalCtx}
    {values : ValEnv} {items : List Result}
    (hreq : ∀ h, P h → RLV h items ∧ mapper.1 < h.size ∧ ValidCtx h caller ∧ VEV h values) :
    SoundI P (LazyList.mapItems mapper caller values items) (fun r h => RV h r) := by
  unfold LazyList.mapItems; vt_tac

theorem mapCandidates_spec {P : Array NeedCell → Prop} {mapper : Nat × Option Expr} {caller : EvalCtx}
    {values : ValEnv} {candidates : List (Nat × Nat)}
    (hreq : ∀ h, P h → CandV h candidates ∧ mapper.1 < h.size ∧ ValidCtx h caller ∧ VEV h values) :
    SoundI P (LazyList.mapCandidates mapper caller values candidates) (fun r h => RV h r) := by
  unfold LazyList.mapCandidates; vt_tac

/-- The heap-bound postcondition is preserved by the heap order. -/
theorem PMono.lt : PMono (fun (a : Nat) (h : Array NeedCell) => a < h.size) :=
  fun _ _ _ g v => Nat.lt_of_lt_of_le v g.le

/-- `filter` over known positions: each candidate's verdict cell is the FRESH `keptBuiltin` application the
    stage allocates for it, in the KNOWN form (`WFVerdict.known`): its marker holds the Ready source index, its
    offset is the marker again, its source holds the stage's Ready empty pending list. -/
theorem filterItems_spec {P : Array NeedCell → Prop} {predicate : Nat × Option Expr} {caller : EvalCtx}
    {values : ValEnv} {items : List Result}
    (hreq : ∀ h, P h → RLV h items ∧ predicate.1 < h.size ∧ ValidCtx h caller ∧ VEV h values) :
    SoundI P (LazyList.filterItems predicate caller values items) (fun r h => RV h r) := by
  unfold LazyList.filterItems
  refine SoundI.bind (ready_holds_spec (v := (Result.pendingList [], 1)) (fun _ _ => RV.of_cand CandV.nil))
    (PMono.holds _) ?_
  intro source
  refine SoundI.bind (SoundI.mapM_cand (fun entry hm => ?_)) (fun _ _ _ g v => CandV.mono g v) ?_
  · refine SoundI.bind (itemCell_spec (fun h ph => RLV.entry hm (hreq h ph.1).1)) PMono.lt ?_
    intro cell
    refine SoundI.bind (ready_holds_spec (v := (Result.atom (Int.ofNat entry.snd), 1)) (fun _ _ => RV.atom _))
      (PMono.holds _) ?_
    intro marker
    refine SoundI.bind (allocate_holds_spec (fun h ph => ?_)) (PMono.holds _) ?_
    · obtain ⟨⟨⟨hp, hsrc⟩, hcell⟩, hmarker⟩ := ph
      obtain ⟨_, pred, context, env⟩ := hreq h hp
      exact ⟨ValidSourced.cons pred (ValidSourced.pair hcell (ValidSourced.pair hmarker.lt
        (ValidSourced.pair hsrc.lt (ValidSourced.pair hmarker.lt ValidSourced.nil)))), context, env⟩
    · intro verdictCell
      exact SoundI.pure _ (fun h ph => ⟨ph.1.1.2, .known ph.2 ph.1.2 ph.1.1.1.2⟩)
  · intro candidates
    exact SoundI.pure _ (fun h ph => RV.of_cand ph.2)

/-- `filter` over a pending list: each candidate keeps its position cell and gets the FRESH `keptBuiltin`
    application the stage allocates for it as its verdict cell, in the PENDING form (`WFVerdict.pendingKept`): its
    source holds the Ready pending list of the source candidates, its offset the candidate's Ready index, and its
    marker is the source candidate's own (well-formed) verdict cell. -/
theorem filterCandidates_spec {P : Array NeedCell → Prop} {predicate : Nat × Option Expr} {caller : EvalCtx}
    {values : ValEnv} {candidates : List (Nat × Nat)}
    (hreq : ∀ h, P h → CandV h candidates ∧ predicate.1 < h.size ∧ ValidCtx h caller ∧ VEV h values) :
    SoundI P (LazyList.filterCandidates predicate caller values candidates) (fun r h => RV h r) := by
  unfold LazyList.filterCandidates
  refine SoundI.bind (ready_holds_spec (v := (Result.pendingList candidates, 1))
    (fun h ph => RV.of_cand (hreq h ph).1)) (PMono.holds _) ?_
  intro source
  refine SoundI.bind (SoundI.mapM_cand (fun entry hm => ?_)) (fun _ _ _ g v => CandV.mono g v) ?_
  · refine SoundI.bind (ready_holds_spec (v := (Result.atom (Int.ofNat entry.snd), 1)) (fun _ _ => RV.atom _))
      (PMono.holds _) ?_
    intro before
    refine SoundI.bind (allocate_holds_spec (fun h ph => ?_)) (PMono.holds _) ?_
    · obtain ⟨⟨hp, hsrc⟩, hbefore⟩ := ph
      obtain ⟨cv, pred, context, env⟩ := hreq h hp
      exact ⟨ValidSourced.cons pred (ValidSourced.pair (CandV.entry_position hm cv)
        (ValidSourced.pair (CandV.entry_verdict hm cv) (ValidSourced.pair hsrc.lt
          (ValidSourced.pair hbefore.lt ValidSourced.nil)))), context, env⟩
    · intro verdictCell
      exact SoundI.pure _ (fun h ph =>
        ⟨CandV.entry_position hm (hreq h ph.1.1.1).1,
         .pendingKept ph.2 ph.1.1.2 ph.1.2 (List.mem_zipIdx_iff_getElem?.mp hm)
           (CandV.entry_wf hm (hreq h ph.1.1.1).1)⟩)
  · intro filtered
    exact SoundI.pure _ (fun h ph => RV.of_cand ph.2)

/-- A positive `take` over a pending list: each candidate keeps its position cell and gets the FRESH
    `takenBuiltin` application the stage allocates for it as its verdict cell, in the TAKEN form
    (`WFVerdict.taken`): its limit holds the Ready positive count, its source the Ready pending list of the source
    candidates, its offset the candidate's Ready index, and its own cell is the source candidate's (well-formed)
    verdict cell. A non-positive count is the empty list. -/
theorem takeCandidates_spec {P : Array NeedCell → Prop} {count : Int} {candidates : List (Nat × Nat)}
    (hreq : ∀ h, P h → CandV h candidates) :
    SoundI P (LazyList.takeCandidates count candidates) (fun r h => RV h r) := by
  unfold LazyList.takeCandidates
  by_cases hc : count ≤ 0
  · simp only [hc, ↓reduceIte]
    exact SoundI.pure _ (fun _ _ => RV.list RLV.nil)
  · simp only [hc, ↓reduceIte]
    refine SoundI.bind (ready_holds_spec (v := (Result.atom count, 1)) (fun _ _ => RV.atom _)) (PMono.holds _) ?_
    intro limit
    refine SoundI.bind (ready_holds_spec (v := (Result.pendingList candidates, 1))
      (fun h ph => RV.of_cand (hreq h ph.1))) (PMono.holds _) ?_
    intro source
    refine SoundI.bind (SoundI.mapM_cand (fun entry hm => ?_)) (fun _ _ _ g v => CandV.mono g v) ?_
    · refine SoundI.bind (ready_holds_spec (v := (Result.atom (Int.ofNat entry.snd), 1)) (fun _ _ => RV.atom _))
        (PMono.holds _) ?_
      intro before
      refine SoundI.bind (allocate_holds_spec (fun h ph => ?_)) (PMono.holds _) ?_
      · obtain ⟨⟨⟨hp, hlimit⟩, hsrc⟩, hbefore⟩ := ph
        exact ⟨ValidSourced.pair hlimit.lt (ValidSourced.pair (CandV.entry_verdict hm (hreq h hp))
          (ValidSourced.pair hsrc.lt (ValidSourced.pair hbefore.lt ValidSourced.nil))), ValidCtx.empty, VEV.nil⟩
      · intro verdictCell
        exact SoundI.pure _ (fun h ph =>
          ⟨CandV.entry_position hm (hreq h ph.1.1.1.1),
           .taken ph.2 ph.1.1.1.2 (Int.not_le.mp hc) ph.1.1.2 ph.1.2 (List.mem_zipIdx_iff_getElem?.mp hm)
             (CandV.entry_wf hm (hreq h ph.1.1.1.1))⟩)
    · intro taken
      exact SoundI.pure _ (fun h ph => RV.of_cand ph.2)

attribute [vt_spec] mapItems_spec mapCandidates_spec filterItems_spec filterCandidates_spec takeCandidates_spec

end KatLang.VerdictProvenance
