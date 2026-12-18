import KatLangArityLaws.BornPassWrites

open KatLang KatLang.EvaluatorCore
open KatLang.CallPlan (bind_run map_run get_run pure_run modify_run throw_run lift_run evalAttempt_run
  effective_caller effective_values)

/-!
# Born-cell pass: the callback-parameterized helper contracts (ledger E-18.11, E-5)

`AddressInvariantSpecs.lean` over the combined triple: the supply former, invocation plans (preparation, route,
callee cell, execution, invocation, argument views), links (receiver cell, decoding), the VALUE and CALLABLE
completion shells and the lazy stages, for EVERY callback satisfying its named contract. Each contract asks the
activation bound of the scope levels the callback is given (an expression, an algorithm, a written shape) and
answers the bound of the identity it returns.
-/

namespace KatLang.BornPass

variable [AliasDomain]

open KatLang.HeapInsertionCellsBorn (Reached Grows GMono BSound bnd Bnd shapeBnd)
open KatLang.HeapInsertionProbeSettles (CellsBorn BornSusp BExpr BExprs BAlg BCtx BScope BChain BProps boundLevel)

/-! ## Written shapes -/

section Shapes
variable {n : Nat}

theorem shapeBnd_callee {shape : NeedPlan.CallShape} (h : shapeBnd n shape) : bnd n shape.callee := h.1
theorem shapeBnd_args {shape : NeedPlan.CallShape} (h : shapeBnd n shape) : bnd n shape.args := h.2.1
theorem shapeBnd_caller {shape : NeedPlan.CallShape} (h : shapeBnd n shape) : bnd n shape.caller := h.2.2.1
theorem shapeBnd_effective {shape : NeedPlan.CallShape} (r : PlanRoute) (h : shapeBnd n shape) :
    shapeBnd n (NeedPlan.effective shape r) := (HeapInsertionCellsBorn.effective_bnd h r).1
theorem shapeBnd_of_callShape {e : Expr} {c : EvalCtx} {v : ValEnv} {shape : NeedPlan.CallShape}
    (h : NeedPlan.callShape? e c v = some shape) (he : bnd n e) (hc : bnd n c) : shapeBnd n shape :=
  (HeapInsertionCellsBorn.callShape_bnd h he hc).1
theorem shapeBnd_of_suspension {susp : NeedSuspension} {shape : NeedPlan.CallShape}
    (h : NeedPlan.ofSuspension? susp = some shape) (hb : bnd n susp) : shapeBnd n shape := by
  cases susp with
  | expression e c v => exact shapeBnd_of_callShape h hb.1 hb.2
  | collector _ => cases h
  | ready _ => cases h
  | applied _ _ _ _ _ => cases h
theorem shapeBnd_of_cell {c : NeedCell} {shape : NeedPlan.CallShape}
    (h : NeedPlan.ofSuspension? c.suspension = some shape) (hb : bnd n c) : shapeBnd n shape :=
  shapeBnd_of_suspension h hb.1
theorem GotS.shapeB {st s : EvalState} (v : GotS st s) {a : Nat} {shape : NeedPlan.CallShape}
    (hs : NeedPlan.shapeAt? st.needs a = some shape) : shapeBnd s.lexicalActivations.size shape := by
  unfold NeedPlan.shapeAt? at hs
  split at hs
  · rename_i cell hcell; exact shapeBnd_of_cell hs (v.cellB hcell)
  · cases hs
theorem bnd_linkEdge_receiver {source receiver fallback : Expr} (h : linkEdge? source = some (receiver, fallback))
    (hb : bnd n source) : bnd n receiver := (HeapInsertionCellsBorn.linkEdge_bnd h hb).1
theorem bnd_linkEdge_fallback {source receiver fallback : Expr} (h : linkEdge? source = some (receiver, fallback))
    (hb : bnd n source) : bnd n fallback := (HeapInsertionCellsBorn.linkEdge_bnd h hb).2

end Shapes

attribute [bp_lemmas] shapeBnd_callee shapeBnd_args shapeBnd_caller shapeBnd_effective shapeBnd_of_callShape
  shapeBnd_of_suspension shapeBnd_of_cell GotS.shapeB bnd_linkEdge_receiver bnd_linkEdge_fallback
attribute [bp_fwd] shapeBnd_of_callShape shapeBnd_of_suspension shapeBnd_of_cell GotS.shapeB bnd_linkEdge_receiver
  bnd_linkEdge_fallback

/-! ## Callback contracts -/

/-- The computed-spread capability: Ready payloads and transported cells valid and bounded. -/
def SpreadSpec (spread : NeedSupply.SpreadEval) : Prop :=
  ∀ e ctx env, CSound (fun h => ValidCtx h ctx ∧ VEV h env ∧ Bd h e) (spread e ctx env) (fun x h => SupplyV h x)

/-- The route classifier: from a valid and bounded shape. -/
def ClassifySpec (classify : NeedPlan.CallShape → EvalM PlanRoute) : Prop :=
  ∀ shape, CSound (fun h => ShapeV h shape) (classify shape) (fun _ _ => True)

/-- A CALLABLE capability over a valid address: the identity it answers is bounded. -/
def ProjectSpec (project : Nat → EvalM (Option Algorithm)) : Prop :=
  ∀ a, CSound (fun h => a < h.needs.size) (project a) (fun r h => Bd h r)

/-- A VALUE capability over a valid address. -/
def DemandSpec (demand : Nat → EvalM CountedResult) : Prop :=
  ∀ a, CSound (fun h => a < h.needs.size) (demand a) (fun r h => CRV h r)

/-- A written-expression evaluator. -/
def EvSpec (ev : Expr → EvalCtx → ValEnv → EvalM CountedResult) : Prop :=
  ∀ e ctx env, CSound (fun h => ValidCtx h ctx ∧ VEV h env ∧ Bd h e) (ev e ctx env) (fun r h => CRV h r)

/-- A written-expression resolver. -/
def WrittenSpec (written : Expr → EvalCtx → EvalM (Option Algorithm)) : Prop :=
  ∀ e ctx, CSound (fun h => ValidCtx h ctx ∧ Bd h e) (written e ctx) (fun r h => Bd h r)

/-- An invocation-plan route. -/
structure RouteSpec (route : NeedPlan.Route) : Prop where
  target : ∀ e ctx, CSound (fun h => ValidCtx h ctx ∧ Bd h e) (route.target e ctx) (fun r h => Bd h r)
  normalize : ∀ a ctx, CSound (fun h => ValidCtx h ctx ∧ Bd h a) (route.normalize a ctx) (fun r h => Bd h r)
  dispatch : ∀ origin callee cells ctx env name,
    CSound (fun h => OriginV h origin ∧ ValidSourced h cells ∧ ValidCtx h ctx ∧ VEV h env ∧ Bd h callee)
      (route.dispatch origin callee cells ctx env name) (fun r h => CRV h r)
  spread : SpreadSpec route.spread
  classify : ClassifySpec route.classify
  project : ProjectSpec route.project

theorem SpreadSpec.app {P : EvalState → Prop} {spread : NeedSupply.SpreadEval} (hs : SpreadSpec spread)
    {e : Expr} {ctx : EvalCtx} {env : ValEnv} (hreq : ∀ h, P h → ValidCtx h ctx ∧ VEV h env ∧ Bd h e) :
    CSound P (spread e ctx env) (fun x h => SupplyV h x) :=
  CSound.weaken (hs e ctx env) hreq (by bp_hmono) (fun _ _ h => h)

theorem ClassifySpec.app {P : EvalState → Prop} {classify : NeedPlan.CallShape → EvalM PlanRoute}
    (hc : ClassifySpec classify) {shape : NeedPlan.CallShape}
    (hreq : ∀ h, P h → ShapeV h shape) :
    CSound P (classify shape) (fun _ _ => True) :=
  CSound.weaken (hc shape) hreq (by bp_hmono) (fun _ _ h => h)

theorem ProjectSpec.app {P : EvalState → Prop} {project : Nat → EvalM (Option Algorithm)}
    (hp : ProjectSpec project) {a : Nat} (hreq : ∀ h, P h → a < h.needs.size) :
    CSound P (project a) (fun r h => Bd h r) :=
  CSound.weaken (hp a) hreq (by bp_hmono) (fun _ _ h => h)

theorem DemandSpec.app {P : EvalState → Prop} {demand : Nat → EvalM CountedResult}
    (hd : DemandSpec demand) {a : Nat} (hreq : ∀ h, P h → a < h.needs.size) :
    CSound P (demand a) (fun r h => CRV h r) :=
  CSound.weaken (hd a) hreq (by bp_hmono) (fun _ _ h => h)

theorem EvSpec.app {P : EvalState → Prop} {ev : Expr → EvalCtx → ValEnv → EvalM CountedResult}
    (hev : EvSpec ev) {e : Expr} {ctx : EvalCtx} {env : ValEnv}
    (hreq : ∀ h, P h → ValidCtx h ctx ∧ VEV h env ∧ Bd h e) : CSound P (ev e ctx env) (fun r h => CRV h r) :=
  CSound.weaken (hev e ctx env) hreq (by bp_hmono) (fun _ _ h => h)

theorem WrittenSpec.app {P : EvalState → Prop} {written : Expr → EvalCtx → EvalM (Option Algorithm)}
    (hw : WrittenSpec written) {e : Expr} {ctx : EvalCtx} (hreq : ∀ h, P h → ValidCtx h ctx ∧ Bd h e) :
    CSound P (written e ctx) (fun r h => Bd h r) :=
  CSound.weaken (hw e ctx) hreq (by bp_hmono) (fun _ _ h => h)

theorem RouteSpec.target_app {P : EvalState → Prop} {route : NeedPlan.Route} (hr : RouteSpec route)
    {e : Expr} {ctx : EvalCtx} (hreq : ∀ h, P h → ValidCtx h ctx ∧ Bd h e) :
    CSound P (route.target e ctx) (fun r h => Bd h r) :=
  CSound.weaken (hr.target e ctx) hreq (by bp_hmono) (fun _ _ h => h)

theorem RouteSpec.normalize_app {P : EvalState → Prop} {route : NeedPlan.Route} (hr : RouteSpec route)
    {a : Algorithm} {ctx : EvalCtx} (hreq : ∀ h, P h → ValidCtx h ctx ∧ Bd h a) :
    CSound P (route.normalize a ctx) (fun r h => Bd h r) :=
  CSound.weaken (hr.normalize a ctx) hreq (by bp_hmono) (fun _ _ h => h)

theorem RouteSpec.dispatch_app {P : EvalState → Prop} {route : NeedPlan.Route} (hr : RouteSpec route)
    {origin : CalleeOrigin} {callee : Algorithm} {cells : List NeedSupply.Sourced} {ctx : EvalCtx}
    {env : ValEnv} {name : String}
    (hreq : ∀ h, P h → OriginV h origin ∧ ValidSourced h cells ∧ ValidCtx h ctx ∧ VEV h env ∧ Bd h callee) :
    CSound P (route.dispatch origin callee cells ctx env name) (fun r h => CRV h r) :=
  CSound.weaken (hr.dispatch origin callee cells ctx env name) hreq (by bp_hmono) (fun _ _ h => h)

theorem RouteSpec.project_app {P : EvalState → Prop} {route : NeedPlan.Route} (hr : RouteSpec route)
    {a : Nat} (hreq : ∀ h, P h → a < h.needs.size) : CSound P (route.project a) (fun r h => Bd h r) :=
  hr.project.app hreq
theorem RouteSpec.classify_app {P : EvalState → Prop} {route : NeedPlan.Route} (hr : RouteSpec route)
    {shape : NeedPlan.CallShape} (hreq : ∀ h, P h → ShapeV h shape) :
    CSound P (route.classify shape) (fun _ _ => True) :=
  hr.classify.app hreq
theorem RouteSpec.spread_app {P : EvalState → Prop} {route : NeedPlan.Route} (hr : RouteSpec route)
    {e : Expr} {ctx : EvalCtx} {env : ValEnv} (hreq : ∀ h, P h → ValidCtx h ctx ∧ VEV h env ∧ Bd h e) :
    CSound P (route.spread e ctx env) (fun x h => SupplyV h x) :=
  hr.spread.app hreq

attribute [bp_spec] SpreadSpec.app ClassifySpec.app ProjectSpec.app DemandSpec.app EvSpec.app WrittenSpec.app RouteSpec.target_app RouteSpec.normalize_app RouteSpec.dispatch_app RouteSpec.project_app RouteSpec.classify_app RouteSpec.spread_app
attribute [bp_lemmas] RouteSpec.spread RouteSpec.classify RouteSpec.project
attribute [bp_fwd] RouteSpec.spread RouteSpec.classify RouteSpec.project

/-! ## Small helpers -/

theorem decodeCallRef_spec {P : EvalState → Prop} {val : Result} (hreq : ∀ h, P h → RV h val) :
    CSound P (decodeCallRef val) (fun a h => a < h.needs.size) := by
  unfold decodeCallRef; bp_tac

attribute [bp_spec] decodeCallRef_spec

/-! ## Supply formation -/

theorem needWrittenSource_spec {P : EvalState → Prop} {a : Nat} :
    CSound P (needWrittenSource? a) (fun r h => Bd h r) :=
  fun _ => HeapInsertionCellsBorn.needWrittenSource_bsound a

theorem spreadCollectorSlice_spec {P : EvalState → Prop} {operand : Expr} {caller : EvalCtx} :
    CSound P (spreadCollectorSlice? operand caller)
      (fun r h => OptSliceV h r) := by
  refine CSound.of_readonly (fun s vs _ => ?_)
  obtain ⟨r, t, hr, ht, hfound⟩ := HeapAddressValidity.slice_run operand caller s
  rw [hr]
  refine ⟨ht, fun x hx slice hslice => ?_⟩
  subst hx hslice
  obtain ⟨a, cell, hc, hs⟩ := hfound slice rfl
  exact HeapAddressValidity.collector_members_valid vs.inv.collectors hc hs

attribute [bp_spec] needWrittenSource_spec spreadCollectorSlice_spec

theorem slot_spec {P : EvalState → Prop} {spread : NeedSupply.SpreadEval} {ctx : EvalCtx}
    {env : ValEnv} {e : Expr} (hs : SpreadSpec spread) (hreq : ∀ h, P h → ValidCtx h ctx ∧ VEV h env ∧ Bd h e) :
    CSound P (NeedSupply.slot spread ctx env e) (fun xs h => ValidSourced h xs) := by
  unfold NeedSupply.slot; bp_tac

theorem form_spec {P : EvalState → Prop} {spread : NeedSupply.SpreadEval} {ctx : EvalCtx}
    {env : ValEnv} {args : OutputBundle} (hs : SpreadSpec spread)
    (hreq : ∀ h, P h → ValidCtx h ctx ∧ VEV h env ∧ Bd h args) :
    CSound P (NeedSupply.form spread ctx env args) (fun xs h => ValidSourced h xs) := by
  induction args generalizing P with
  | nil => unfold NeedSupply.form; bp_tac
  | cons e rest ih =>
    unfold NeedSupply.form
    refine CSound.bind (slot_spec hs (fun h ph => ⟨(hreq h ph).1, (hreq h ph).2.1,
      (hreq h ph).2.2 e List.mem_cons_self⟩)) (by bp_pmono) ?_
    intro head
    refine CSound.bind (ih (fun h ph => ⟨(hreq h ph.1).1, (hreq h ph.1).2.1,
      fun x hx => (hreq h ph.1).2.2 x (List.mem_cons_of_mem _ hx)⟩)) (by bp_pmono) ?_
    intro tail
    exact CSound.pure _ (fun h ph => ⟨HeapAddressValidity.ValidSourced.append ph.1.2.1 ph.2.1,
      (bnd_append head tail).2 ⟨ph.1.2.2, ph.2.2⟩⟩)

theorem addresses_spec {P : EvalState → Prop} {spread : NeedSupply.SpreadEval} {ctx : EvalCtx}
    {env : ValEnv} {args : OutputBundle} (hs : SpreadSpec spread)
    (hreq : ∀ h, P h → ValidCtx h ctx ∧ VEV h env ∧ Bd h args) :
    CSound P (NeedSupply.addresses spread ctx env args) (fun xs h => ValidAddresses h xs) := by
  unfold NeedSupply.addresses
  refine CSound.bind (form_spec hs hreq) (by bp_pmono) ?_
  intro xs
  exact CSound.pure _ (fun h ph => ph.2.1.addresses)

attribute [bp_spec] form_spec addresses_spec

/-! ## Invocation plans -/

theorem routeOf_spec {P : EvalState → Prop} {classify : NeedPlan.CallShape → EvalM PlanRoute}
    {a : Nat} {shape : NeedPlan.CallShape} (hc : ClassifySpec classify)
    (hreq : ∀ h, P h → ShapeV h shape) :
    CSound P (NeedPlan.routeOf classify a shape) (fun _ _ => True) := by
  unfold NeedPlan.routeOf NeedPlan.setRoute; bp_tac

/-- **The plan-supply write point.** Every `.prepared (.ok cells)` stored by `prepare` is valid in the heap and
    bounded at its write (`setSupply`). -/
theorem prepare_spec {P : EvalState → Prop} {spread : NeedSupply.SpreadEval}
    {a : Nat} {shape : NeedPlan.CallShape} (hs : SpreadSpec spread)
    (hreq : ∀ h, P h → ShapeV h shape) :
    CSound P (NeedPlan.prepare spread a shape) (fun xs h => ValidSourced h xs) := by
  unfold NeedPlan.prepare NeedPlan.setSupply
  bp_tac

attribute [bp_spec] routeOf_spec prepare_spec

/-- **The callee-link write point.** -/
theorem calleeCell_spec {P : EvalState → Prop} {classify : NeedPlan.CallShape → EvalM PlanRoute}
    {a : Nat} (hc : ClassifySpec classify) :
    CSound P (NeedPlan.calleeCell classify a) (fun c h => c < h.needs.size) := by
  unfold NeedPlan.calleeCell NeedPlan.setCallee NeedPlan.supplyCallee; bp_tac

attribute [bp_spec] calleeCell_spec

/-- A callback over a context (callee resolvers, normalizers, receiver resolvers): from a bounded subject, its
    answer has the validity of its type. -/
def CtxSpec {β α : Type} [Bnd β] [Val α] (f : β → EvalCtx → EvalM α) : Prop :=
  ∀ b ctx, CSound (fun h => ValidCtx h ctx ∧ Bd h b) (f b ctx) (fun r h => Val.val h r)

theorem CtxSpec.app {P : EvalState → Prop} {β α : Type} [Bnd β] [Val α] {f : β → EvalCtx → EvalM α}
    (hf : CtxSpec f) {b : β} {ctx : EvalCtx} (hreq : ∀ h, P h → ValidCtx h ctx ∧ Bd h b) :
    CSound P (f b ctx) (fun r h => Val.val h r) :=
  CSound.weaken (hf b ctx) hreq (by bp_hmono) (fun _ _ h => h)

attribute [bp_spec] CtxSpec.app

theorem calleeAlong_spec {P : EvalState → Prop} {route : NeedPlan.Route} {a : Nat}
    {eff : NeedPlan.CallShape} {r : PlanRoute} (hr : RouteSpec route)
    (hreq : ∀ h, P h → ShapeV h eff) :
    CSound P (NeedPlan.calleeAlong route a eff r) (fun x h => Bd h x) := by
  cases r <;> (unfold NeedPlan.calleeAlong; bp_tac)

theorem dispatchName_spec {P : EvalState → Prop} {a : Nat} {eff : NeedPlan.CallShape} {r : PlanRoute} :
    CSound P (NeedPlan.dispatchName a eff r) (fun _ _ => True) := by
  unfold NeedPlan.dispatchName; bp_tac

theorem dispatchOrigin_spec {P : EvalState → Prop} {a : Nat} {eff : NeedPlan.CallShape} {r : PlanRoute}
    (hreq : ∀ h, P h → ShapeV h eff) :
    CSound P (NeedPlan.dispatchOrigin a eff r) (fun o h => OriginV h o) := by
  intro hp s vs ps
  refine ⟨vs, Grows.refl _, fun x hx => ?_⟩
  cases hx
  refine ⟨AddressInvariant.dispatchOriginIn_valid s ⟨vs.inv, Nat.le_refl _⟩ rfl (hreq _ ps).1.1, ?_⟩
  show bnd s.lexicalActivations.size (NeedPlan.dispatchOriginIn s.needs a eff r)
  cases r with
  | algorithm =>
    simp only [NeedPlan.dispatchOriginIn]
    split <;> trivial
  | call => exact ⟨(hreq _ ps).2.2.1, (hreq _ ps).1.2⟩
  | «extension» => exact ⟨(hreq _ ps).2.2.1, (hreq _ ps).1.2⟩
  | intrinsic => exact ⟨(hreq _ ps).2.2.1, (hreq _ ps).1.2⟩

attribute [bp_spec] calleeAlong_spec dispatchName_spec dispatchOrigin_spec

theorem executeAlong_spec {P : EvalState → Prop} {route : NeedPlan.Route} {a : Nat}
    {shape : NeedPlan.CallShape} {r : PlanRoute} (hr : RouteSpec route)
    (hreq : ∀ h, P h → ShapeV h shape) :
    CSound P (NeedPlan.executeAlong route a shape r) (fun x h => CRV h x) := by
  unfold NeedPlan.executeAlong; bp_tac

attribute [bp_spec] executeAlong_spec

theorem execute_spec {P : EvalState → Prop} {route : NeedPlan.Route} {a : Nat}
    {shape : NeedPlan.CallShape} (hr : RouteSpec route)
    (hreq : ∀ h, P h → ShapeV h shape) :
    CSound P (NeedPlan.execute route a shape) (fun x h => CRV h x) := by
  unfold NeedPlan.execute; bp_tac

attribute [bp_spec] execute_spec

theorem invoke_spec {P : EvalState → Prop} {route : NeedPlan.Route} {r : NeedPlan.CallReference}
    (hr : RouteSpec route) : CSound P (NeedPlan.invoke route r) (fun x h => CRV h x) := by
  unfold NeedPlan.invoke; bp_tac

theorem viewCells_spec {P : EvalState → Prop} {spread : NeedSupply.SpreadEval}
    {classify : NeedPlan.CallShape → EvalM PlanRoute} {a : Nat} (hs : SpreadSpec spread)
    (hc : ClassifySpec classify) :
    CSound P (NeedPlan.viewCells spread classify a) (fun xs h => ValidSourced h xs) := by
  unfold NeedPlan.viewCells; bp_tac

attribute [bp_spec] invoke_spec viewCells_spec

/-- **The loop setup's callee-link write point** (owner decision C2-1): the step's cell established along a
    route without recording it. -/
theorem deferredCalleeCell_spec {P : EvalState → Prop} {a : Nat} {r : PlanRoute} :
    CSound P (NeedPlan.deferredCalleeCell a r) (fun c h => c < h.needs.size) := by
  unfold NeedPlan.deferredCalleeCell NeedPlan.setCallee NeedPlan.supplyCallee; bp_tac

/-- **The loop setup's selection** (owner decision C2-1): the selected route's one preparation and callee. -/
theorem selectedViewCells_spec {P : EvalState → Prop} {spread : NeedSupply.SpreadEval}
    {selectRoute : NeedPlan.CallShape → EvalM PlanRoute} {a : Nat} (hs : SpreadSpec spread)
    (hc : ClassifySpec selectRoute) :
    CSound P (NeedPlan.selectedViewCells spread selectRoute a) (fun xs h => ValidSourced h xs) := by
  unfold NeedPlan.selectedViewCells; bp_tac

attribute [bp_spec] deferredCalleeCell_spec selectedViewCells_spec

theorem viewSupply_spec {P : EvalState → Prop} {spread : NeedSupply.SpreadEval}
    {classify : NeedPlan.CallShape → EvalM PlanRoute} {a : Nat} (hs : SpreadSpec spread)
    (hc : ClassifySpec classify) :
    CSound P (NeedPlan.viewSupply spread classify a) (fun x h => SupplyV h x) := by
  unfold NeedPlan.viewSupply; bp_tac

theorem calleeName_spec {P : EvalState → Prop} {a : Nat} :
    CSound P (NeedPlan.calleeName a) (fun _ _ => True) := by
  unfold NeedPlan.calleeName; bp_tac

theorem reify_spec {P : EvalState → Prop} {a : Nat} :
    CSound P (NeedPlan.reify a) (fun r h => r.plan < h.needs.size) := by
  intro _ s vs _
  have hrun : (NeedPlan.reify a).runState s = (.ofExcept (NeedPlan.reifyResult s.needs a), s) := by
    unfold NeedPlan.reify
    rw [KatLang.CallPlan.bind_run, KatLang.CallPlan.get_run]
    exact KatLang.CallPlan.lift_run _ _
  rw [hrun]
  refine ⟨vs, Grows.refl _, fun x hx => ?_⟩
  replace hx := EvalOutcome.ofExcept_eq_ok.1 hx
  unfold NeedPlan.reifyResult at hx
  split at hx
  · rename_i shape hsh
    cases hx
    exact AddressInvariant.GotV.shape_lt ⟨vs.inv, Nat.le_refl _⟩ hsh
  · cases hx

attribute [bp_spec] reify_spec

theorem reference_spec {P : EvalState → Prop} {a : Nat} :
    CSound P (NeedPlan.reference a) (fun r h => r < h.needs.size) := by
  unfold NeedPlan.reference; bp_tac

attribute [bp_spec] viewSupply_spec calleeName_spec reference_spec

/-! ## Links -/

theorem receiverCell_spec {P : EvalState → Prop} {a : Nat} :
    CSound P (NeedLink.receiverCell a) (fun r h => r < h.needs.size) := by
  unfold NeedLink.receiverCell NeedLink.setReceiver NeedLink.supplyReceiver; bp_tac

attribute [bp_spec] receiverCell_spec

theorem decodeCallee_spec {P : EvalState → Prop} {classify : NeedPlan.CallShape → EvalM PlanRoute}
    {demand : Nat → EvalM CountedResult} {a : Nat} (hc : ClassifySpec classify) (hd : DemandSpec demand) :
    CSound P (NeedLink.decodeCallee classify demand a) (fun r h => r < h.needs.size) := by
  unfold NeedLink.decodeCallee; bp_tac

attribute [bp_spec] decodeCallee_spec

theorem linkValue_spec {P : EvalState → Prop} {classify : NeedPlan.CallShape → EvalM PlanRoute}
    {demand : Nat → EvalM CountedResult} {a : Nat} (hc : ClassifySpec classify) (hd : DemandSpec demand) :
    CSound P (NeedLink.value classify demand a) (fun r h => CRV h r) := by
  unfold NeedLink.value; bp_tac

theorem linkCallable_spec {P : EvalState → Prop} {classify : NeedPlan.CallShape → EvalM PlanRoute}
    {demand : Nat → EvalM CountedResult} {project : Nat → EvalM (Option Algorithm)} {a : Nat}
    (hc : ClassifySpec classify) (hd : DemandSpec demand) (hp : ProjectSpec project) :
    CSound P (NeedLink.callable classify demand project a) (fun r h => Bd h r) := by
  unfold NeedLink.callable; bp_tac

attribute [bp_spec] linkValue_spec linkCallable_spec

/-! ## The VALUE and CALLABLE completion shells -/

theorem materialize_spec {P : EvalState → Prop} {demand : Nat → EvalM CountedResult}
    {slice : List Nat} (hd : DemandSpec demand) (hreq : ∀ h, P h → ValidAddresses h slice) :
    CSound P (NeedDemand.materialize demand slice) (fun r h => CRV h r) := by
  unfold NeedDemand.materialize makeCollectionListResult; bp_tac

attribute [bp_spec] materialize_spec

set_option maxHeartbeats 2000000 in
theorem suspendedValue_spec {P : EvalState → Prop} {ev : Expr → EvalCtx → ValEnv → EvalM CountedResult}
    {route : NeedPlan.Route} {demand : Nat → EvalM CountedResult} {a : Nat} {susp : NeedSuspension}
    (hev : EvSpec ev) (hr : RouteSpec route) (hd : DemandSpec demand)
    (hreq : ∀ h, P h → SuspV h susp) :
    CSound P (NeedDemand.suspendedValue ev route demand a susp) (fun r h => CRV h r) := by
  cases susp <;> (unfold NeedDemand.suspendedValue reCountValueBoundary; bp_tac)
  -- A Ready cell holding a deferred list item demands that position's cell (issue #204): the
  -- cell is inside the heap because the Ready value is valid.
  rename_i value _ cell heq
  intro h hp
  have hv : AddressInvariant.RV h.needs value.1 := (hreq h hp).1
  rw [heq] at hv
  exact AddressInvariant.RV.deferred_iff.mp hv

attribute [bp_spec] suspendedValue_spec

set_option maxHeartbeats 2000000 in
/-- **The VALUE write point.** `NeedDemand.step` stores `.evaluating`, then the outcome of the cell's
    computation, valid in the heap at that write. -/
theorem demandStep_spec {P : EvalState → Prop} {ev : Expr → EvalCtx → ValEnv → EvalM CountedResult}
    {route : NeedPlan.Route} {demand : Nat → EvalM CountedResult} {a : Nat}
    (hev : EvSpec ev) (hr : RouteSpec route) (hd : DemandSpec demand) :
    CSound P (NeedDemand.step ev route demand a) (fun r h => CRV h r) := by
  unfold NeedDemand.step; bp_tac

attribute [bp_spec] demandStep_spec

/-- A suspension-level CALLABLE computation: the identity it answers is bounded. -/
def SuspProjectSpec (project : NeedSuspension → EvalM (Option Algorithm)) : Prop :=
  ∀ susp, CSound (fun h => SuspV h susp) (project susp) (fun r h => Bd h r)

theorem SuspProjectSpec.app {P : EvalState → Prop} {project : NeedSuspension → EvalM (Option Algorithm)}
    (hp : SuspProjectSpec project) {susp : NeedSuspension} (hreq : ∀ h, P h → SuspV h susp) :
    CSound P (project susp) (fun r h => Bd h r) :=
  CSound.weaken (hp susp) hreq
    (fun _ _ g v => ⟨AddressInvariant.SuspV.mono g.1 v.1, Bnd.mono g.2 _ v.2⟩) (fun _ _ h => h)

attribute [bp_spec] SuspProjectSpec.app

theorem projSuspended_spec {written : Expr → EvalCtx → EvalM (Option Algorithm)} (hw : WrittenSpec written) :
    SuspProjectSpec (NeedProjection.suspended written) := by
  intro susp
  cases susp <;> (unfold NeedProjection.suspended; bp_tac)

/-- **The CALLABLE write point.** `NeedProjection.step` writes only `callable`, a bounded identity. -/
theorem projStep_spec {P : EvalState → Prop} {project : NeedSuspension → EvalM (Option Algorithm)}
    {a : Nat} (hp : SuspProjectSpec project) :
    CSound P (NeedProjection.step project a) (fun r h => Bd h r) := by
  unfold NeedProjection.step; bp_tac

attribute [bp_spec] projStep_spec
attribute [bp_lemmas] projSuspended_spec

/-! ## Lazy collections (issue #204) -/

@[bp_simp] theorem bnd_alg_builtin {n : Nat} (b : Builtin) : bnd n (Algorithm.builtin b) ↔ True :=
  ⟨fun _ => trivial, fun _ => trivial⟩
theorem bnd_builtin {n : Nat} (b : Builtin) : bnd n (Algorithm.builtin b) := trivial
theorem bCtx_empty {n : Nat} : bnd n EvalCtx.empty := ⟨fun _ m => (nomatch m), trivial⟩
omit [AliasDomain] in
theorem validCtx_empty {h : Array NeedCell} : HeapAddressValidity.ValidCtx h EvalCtx.empty :=
  fun _ m => nomatch m
attribute [bp_lemmas] bnd_builtin bCtx_empty validCtx_empty

theorem forcePosition_spec {P : EvalState → Prop} {demand : Nat → EvalM CountedResult} {value : Result}
    (hd : DemandSpec demand) (hreq : ∀ h, P h → RV h value) :
    CSound P (forcePosition demand value) (fun r h => RV h r) := by
  unfold forcePosition; bp_tac

attribute [bp_spec] forcePosition_spec

theorem lazyDiscover_spec {demand : Nat → EvalM CountedResult} {visit : Nat → EvalM Result}
    (hd : DemandSpec demand)
    (hv : ∀ cell, CSound (fun h => cell < h.needs.size) (visit cell) (fun r h => RV h r)) :
    ∀ {candidates : List (Nat × Nat)} {P : EvalState → Prop} {limit : Option Nat},
      (∀ h, P h → CandV h candidates) →
      CSound P (LazyList.discover demand visit limit candidates) (fun rs h => RLV h rs) := by
  intro candidates
  induction candidates with
  | nil => intro P limit hreq; unfold LazyList.discover; bp_tac
  | cons c rest ih =>
    intro P limit hreq
    obtain ⟨cell, verdictCell⟩ := c
    unfold LazyList.discover
    split
    · exact CSound.pure _ (fun _ _ => AddressInvariant.RLV.nil)
    · refine CSound.bind (hd.app (fun h ph => (AddressInvariant.CandV.head (hreq h ph)).2)) (by bp_pmono) ?_
      intro verdictValue
      refine CSound.bind (Q := fun _ _ => True) ?_ PMono.true ?_
      · unfold LazyList.verdict; bp_tac
      · intro accepted
        split
        · refine CSound.bind
            (CSound.weaken (hv cell) (fun h ph => (AddressInvariant.CandV.head (hreq h ph.1.1)).1)
              (by bp_hmono) (fun _ _ v => v))
            (by bp_pmono) ?_
          intro item
          refine CSound.bind (ih (fun h ph => AddressInvariant.CandV.tail (hreq h ph.1.1.1))) (by bp_pmono) ?_
          intro tail
          exact CSound.pure _ (fun h ph => AddressInvariant.RLV.cons ph.1.2 ph.2)
        · exact ih (fun h ph => AddressInvariant.CandV.tail (hreq h ph.1.1))

theorem lazyPositions_spec {P : EvalState → Prop} {demand : Nat → EvalM CountedResult}
    {limit : Option Nat} {candidates : List (Nat × Nat)} (hd : DemandSpec demand)
    (hreq : ∀ h, P h → CandV h candidates) :
    CSound P (LazyList.positions demand limit candidates) (fun rs h => RLV h rs) := by
  unfold LazyList.positions
  exact lazyDiscover_spec hd (fun cell => CSound.pure _ (fun _ v => AddressInvariant.RV.deferred v)) hreq

theorem lazyValues_spec {P : EvalState → Prop} {demand : Nat → EvalM CountedResult}
    {candidates : List (Nat × Nat)} (hd : DemandSpec demand) (hreq : ∀ h, P h → CandV h candidates) :
    CSound P (LazyList.values demand candidates) (fun rs h => RLV h rs) := by
  unfold LazyList.values
  exact lazyDiscover_spec hd
    (fun cell => forcePosition_spec hd (fun _ v => AddressInvariant.RV.deferred v)) hreq

/-- `lazyDiscover_spec` in the procedure's contract shape (the visit is its callback). -/
theorem lazyDiscover_app {P : EvalState → Prop} {demand : Nat → EvalM CountedResult}
    {visit : Nat → EvalM Result} {limit : Option Nat} {candidates : List (Nat × Nat)} (hd : DemandSpec demand)
    (hv : ∀ cell, CSound (fun h => cell < h.needs.size) (visit cell) (fun r h => RV h r))
    (hreq : ∀ h, P h → CandV h candidates) :
    CSound P (LazyList.discover demand visit limit candidates) (fun rs h => RLV h rs) :=
  lazyDiscover_spec hd hv hreq

attribute [bp_spec] lazyPositions_spec lazyValues_spec lazyDiscover_app

theorem discoveredPositions_spec {P : EvalState → Prop} {demand : Nat → EvalM CountedResult}
    {limit : Option Nat} {value : Result} (hd : DemandSpec demand) (hreq : ∀ h, P h → RV h value) :
    CSound P (discoveredPositions demand limit value) (fun rs h => RLV h rs) := by
  unfold discoveredPositions; bp_tac

theorem forceLevel_spec {P : EvalState → Prop} {demand : Nat → EvalM CountedResult} {value : Result}
    (hd : DemandSpec demand) (hreq : ∀ h, P h → RV h value) :
    CSound P (forceLevel demand value) (fun r h => RV h r) := by
  unfold forceLevel; bp_tac

attribute [bp_spec] discoveredPositions_spec forceLevel_spec

theorem materializeVia_spec {P : EvalState → Prop} {demand : Nat → EvalM CountedResult} {value : Result}
    {visiting : List Nat} (hd : DemandSpec demand) (hreq : ∀ h, P h → RV h value) :
    CSound P (materializeVia demand value visiting) (fun r h => RV h r) := by
  unfold materializeVia; bp_tac

attribute [bp_spec] materializeVia_spec

theorem materializePosition_spec {P : EvalState → Prop} {demand : Nat → EvalM CountedResult}
    {value : Result} {visiting : List Nat} (hd : DemandSpec demand) (hreq : ∀ h, P h → RV h value) :
    CSound P (materializePosition demand visiting value) (fun r h => RV h r) := by
  unfold materializePosition; bp_tac

attribute [bp_spec] materializePosition_spec

/-! ### The lazy stages: every cell a stage allocates is valid and bounded -/

theorem itemCell_spec {P : EvalState → Prop} {item : Result} (hreq : ∀ h, P h → RV h item) :
    CSound P (LazyList.itemCell item) (fun a h => a < h.needs.size) := by
  unfold LazyList.itemCell; bp_tac

theorem earlierPositions_spec {P : EvalState → Prop} {demand : Nat → EvalM CountedResult}
    {limit : Option Nat} {source : Result} {before : Int} (hd : DemandSpec demand)
    (hreq : ∀ h, P h → RV h source) :
    CSound P (LazyList.earlierPositions demand limit source before) (fun rs h => RLV h rs) := by
  cases source <;> unfold LazyList.earlierPositions <;> bp_tac

theorem mappedCell_spec {P : EvalState → Prop} {mapper : Nat × Option Expr} {caller : EvalCtx}
    {values : ValEnv} {item : Nat}
    (hreq : ∀ h, P h → item < h.needs.size ∧ mapper.1 < h.needs.size ∧ ValidCtx h caller ∧ VEV h values ∧
      Bd h mapper.2) :
    CSound P (LazyList.mappedCell mapper caller values item) (fun a h => a < h.needs.size) := by
  unfold LazyList.mappedCell; bp_tac

attribute [bp_spec] itemCell_spec earlierPositions_spec mappedCell_spec

theorem mapItems_spec {P : EvalState → Prop} {mapper : Nat × Option Expr} {caller : EvalCtx}
    {values : ValEnv} {items : List Result}
    (hreq : ∀ h, P h → RLV h items ∧ mapper.1 < h.needs.size ∧ ValidCtx h caller ∧ VEV h values ∧
      Bd h mapper.2) :
    CSound P (LazyList.mapItems mapper caller values items) (fun r h => RV h r) := by
  unfold LazyList.mapItems; bp_tac

theorem mapCandidates_spec {P : EvalState → Prop} {mapper : Nat × Option Expr} {caller : EvalCtx}
    {values : ValEnv} {candidates : List (Nat × Nat)}
    (hreq : ∀ h, P h → CandV h candidates ∧ mapper.1 < h.needs.size ∧ ValidCtx h caller ∧ VEV h values ∧
      Bd h mapper.2) :
    CSound P (LazyList.mapCandidates mapper caller values candidates) (fun r h => RV h r) := by
  unfold LazyList.mapCandidates; bp_tac

theorem filterItems_spec {P : EvalState → Prop} {predicate : Nat × Option Expr} {caller : EvalCtx}
    {values : ValEnv} {items : List Result}
    (hreq : ∀ h, P h → RLV h items ∧ predicate.1 < h.needs.size ∧ ValidCtx h caller ∧ VEV h values ∧
      Bd h predicate.2) :
    CSound P (LazyList.filterItems predicate caller values items) (fun r h => RV h r) := by
  unfold LazyList.filterItems; bp_tac

theorem filterCandidates_spec {P : EvalState → Prop} {predicate : Nat × Option Expr} {caller : EvalCtx}
    {values : ValEnv} {candidates : List (Nat × Nat)}
    (hreq : ∀ h, P h → CandV h candidates ∧ predicate.1 < h.needs.size ∧ ValidCtx h caller ∧ VEV h values ∧
      Bd h predicate.2) :
    CSound P (LazyList.filterCandidates predicate caller values candidates) (fun r h => RV h r) := by
  unfold LazyList.filterCandidates; bp_tac

theorem takeCandidates_spec {P : EvalState → Prop} {count : Int} {candidates : List (Nat × Nat)}
    (hreq : ∀ h, P h → CandV h candidates) :
    CSound P (LazyList.takeCandidates count candidates) (fun r h => RV h r) := by
  unfold LazyList.takeCandidates; bp_tac

attribute [bp_spec] mapItems_spec mapCandidates_spec filterItems_spec filterCandidates_spec takeCandidates_spec

end KatLang.BornPass
