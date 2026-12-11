import KatLangArityLaws.BornPassHelpers

open KatLang KatLang.EvaluatorCore
open KatLang.CallPlan (bind_run get_run pure_run modify_run throw_run lift_run evalAttempt_run)

/-!
# Born-cell pass: the per-body obligation (ledger E-18.11, E-5)

`AddressInvariantBodies.lean` over the combined triple, for the evaluator bodies outside
`HeapInsertionCellsBorn.Covered`: from an answer that keeps the combined contract (`RecOK`), each body keeps
the combined contract of its own call, `CSound (CallPre c) (EvalBody.X rec …) (CallPost c)`. The proofs are the
syntax-directed procedure `bp_tac` over the bodies as defined in `lean/KatLang.lean`, with the callback
contracts of the recursive answer discharged once (`spreadSpec_rec`, `routeSpec_rec`, `channelsSpec_rec`, …).
-/

namespace KatLang.BornPass

open KatLang.HeapInsertionCellsBorn (Reached Grows GMono BSound bnd Bnd shapeBnd)
open KatLang.HeapInsertionProbeSettles (CellsBorn BornSusp BExpr BExprs BAlg BCtx BScope BChain BProps boundLevel)

/-- A request of the recursive answer under its contract, at a contract written for the caller. -/
macro "bp_rec" hrec:term : tactic =>
  `(tactic| exact CSound.conseq (CSound.rec_call $hrec (by bp_leaf)) (by bp_leaf))

theorem shapeBnd_dot {n : Nat} {shape : NeedPlan.CallShape} {receiver fallback : Expr} {name : Ident}
    (e : shape.form = .dot receiver name fallback) (h : shapeBnd n shape) : bnd n receiver ∧ bnd n fallback := by
  have := h.2.2.2
  rw [e] at this
  exact this
theorem shapeBnd_dot_receiver {n : Nat} {shape : NeedPlan.CallShape} {receiver fallback : Expr} {name : Ident}
    (e : shape.form = .dot receiver name fallback) (h : shapeBnd n shape) : bnd n receiver := (shapeBnd_dot e h).1
theorem shapeBnd_dot_fallback {n : Nat} {shape : NeedPlan.CallShape} {receiver fallback : Expr} {name : Ident}
    (e : shape.form = .dot receiver name fallback) (h : shapeBnd n shape) : bnd n fallback := (shapeBnd_dot e h).2

attribute [bp_lemmas] shapeBnd_dot_receiver shapeBnd_dot_fallback
attribute [bp_fwd] shapeBnd_dot_receiver shapeBnd_dot_fallback

/-! ## The callback contracts of an answer that keeps the combined contract -/

section Rec
variable {rec : EvalRec}

theorem spreadSpec_rec (hrec : RecOK rec) : SpreadSpec rec.evalSupplySpread :=
  fun e ctx env => by bp_rec hrec
theorem demandSpec_rec (hrec : RecOK rec) : DemandSpec rec.demandNeedRecursive :=
  fun a => by bp_rec hrec
theorem projectSpec_rec (hrec : RecOK rec) : ProjectSpec rec.projectNeedCallable :=
  fun a => by bp_rec hrec
theorem ctxSpec_dotReceiver (hrec : RecOK rec) : CtxSpec rec.resolveDotReceiver? :=
  fun e ctx => by bp_rec hrec
theorem ctxSpec_intrinsicRoute (hrec : RecOK rec) : CtxSpec rec.algorithmIntrinsicRoute :=
  fun e ctx => by bp_rec hrec
theorem ctxSpec_resolveCalleeAlg (hrec : RecOK rec) : CtxSpec rec.resolveCalleeAlg :=
  fun e ctx => by bp_rec hrec
theorem ctxSpec_normalize (hrec : RecOK rec) : CtxSpec rec.needPlanNormalizeCallee :=
  fun e ctx => by bp_rec hrec
theorem evSpec_suppliedAt (hrec : RecOK rec) (a : Nat) : EvSpec (rec.evalSuppliedAt a) :=
  fun e ctx env => by bp_rec hrec
theorem writtenSpec_rec (hrec : RecOK rec) (a : Nat) : WrittenSpec (rec.projectNeedWrittenAt a) :=
  fun e ctx => by bp_rec hrec

theorem classifySpec_with {resolve : Expr → EvalCtx → EvalM (Option Algorithm)}
    {route : Expr → EvalCtx → EvalM Bool} (hres : CtxSpec resolve) (hroute : CtxSpec route) :
    ClassifySpec (classifyPlanRouteWith resolve route) := by
  intro shape
  unfold classifyPlanRouteWith; bp_tac

/-- D-3: the planned `.Algorithm` invocation's callee read — the production route's `project` — keeps the
    combined contract over any valid link address, and the callee it answers is bounded. -/
theorem plannedLinkCallableSpec_rec (hrec : RecOK rec) :
    ProjectSpec (EvalBody.plannedLinkCallable rec) := by
  intro link
  have hclassify : ClassifySpec (classifyPlanRouteWith rec.resolveDotReceiver? rec.algorithmIntrinsicRoute) :=
    classifySpec_with (ctxSpec_dotReceiver hrec) (ctxSpec_intrinsicRoute hrec)
  unfold EvalBody.plannedLinkCallable EvalBody.plannedReceiverValue EvalBody.invocationReceiverValue
  bp_tac

theorem routeSpec_rec (hrec : RecOK rec) : RouteSpec rec.planRoute :=
  ⟨fun e ctx => by bp_rec hrec, fun a ctx => by bp_rec hrec,
   fun origin callee cells ctx env name => by bp_rec hrec,
   spreadSpec_rec hrec, classifySpec_with (ctxSpec_dotReceiver hrec) (ctxSpec_intrinsicRoute hrec),
   plannedLinkCallableSpec_rec hrec⟩

theorem classifySpec_rec (hrec : RecOK rec) : ClassifySpec rec.planRoute.classify :=
  (routeSpec_rec hrec).classify

/-- A loop step's selection (owner decision C2-1): the production `selectPlanRouteWith`. -/
theorem selectSpec_with {resolve : Expr → EvalCtx → EvalM (Option Algorithm)} (hres : CtxSpec resolve) :
    ClassifySpec (selectPlanRouteWith resolve) := by
  intro shape
  unfold selectPlanRouteWith; bp_tac

theorem selectSpec_rec (hrec : RecOK rec) : ClassifySpec (selectPlanRouteWith rec.resolveDotReceiver?) :=
  selectSpec_with (ctxSpec_dotReceiver hrec)

theorem channelsSpec_rec (hrec : RecOK rec) : ChannelsSpec rec.bindingChannels :=
  shell_spec (evSpec_suppliedAt hrec) (routeSpec_rec hrec) (demandSpec_rec hrec) (writtenSpec_rec hrec)

end Rec

attribute [bp_lemmas] spreadSpec_rec demandSpec_rec projectSpec_rec ctxSpec_dotReceiver
  ctxSpec_intrinsicRoute ctxSpec_resolveCalleeAlg ctxSpec_normalize evSpec_suppliedAt writtenSpec_rec
  routeSpec_rec classifySpec_rec channelsSpec_rec plannedLinkCallableSpec_rec selectSpec_rec

/-! ## The bodies' local loops (generalized over the precondition) -/

section Loops
variable {rec : EvalRec} (hrec : RecOK rec)
include hrec

set_option maxHeartbeats 4000000 in
theorem explicitRowsCollect_spec (rowCtx : EvalCtx) (env : ValEnv) : ∀ (rows : List Expr) {P : EvalState → Prop}
    (_hP : GMono P) (acc : List Result)
    (_hreq : ∀ h, P h → ValidCtx h rowCtx ∧ VEV h env ∧ RLV h acc ∧ Bd h rows),
    CSound P (EvalBody.evalExplicitSequenceValueRowSlots.collect rec rowCtx env rows acc)
      (fun xs h => RLV h xs) := by
  intro rows
  induction rows with
  | nil => intro P hP acc hreq; unfold EvalBody.evalExplicitSequenceValueRowSlots.collect; bp_tac
  | cons e rest ih => intro P hP acc hreq; unfold EvalBody.evalExplicitSequenceValueRowSlots.collect; bp_tac

set_option maxHeartbeats 4000000 in
theorem sequenceConstructLoop_spec (ctx : EvalCtx) (env : ValEnv) : ∀ (leaves : List Expr) {P : EvalState → Prop}
    (_hP : GMono P) (items : List Result)
    (_hreq : ∀ h, P h → ValidCtx h ctx ∧ VEV h env ∧ RLV h items ∧ Bd h leaves),
    CSound P (EvalBody.evalSequenceConstructCounted.loop rec ctx env leaves items) (fun r h => CRV h r) := by
  intro leaves
  induction leaves with
  | nil => intro P hP items hreq; unfold EvalBody.evalSequenceConstructCounted.loop; bp_tac
  | cons e rest ih => intro P hP items hreq; unfold EvalBody.evalSequenceConstructCounted.loop; bp_tac

omit hrec in
set_option maxHeartbeats 4000000 in
theorem reduceChain_spec (stepAlg : Algorithm) (ctx : EvalCtx) (env : ValEnv) :
    ∀ (items : List CountedResult) {P : EvalState → Prop} (_hP : GMono P) (accumulator : Nat)
      (_hreq : ∀ h, P h → ValidCtx h ctx ∧ VEV h env ∧ CRLV h items ∧ accumulator < h.needs.size ∧ Bd h stepAlg),
    CSound P (EvalBody.evalReduceCounted.chain stepAlg ctx env accumulator items) (fun a h => a < h.needs.size) := by
  intro items
  induction items with
  | nil => intro P hP accumulator hreq; unfold EvalBody.evalReduceCounted.chain; bp_tac
  | cons i rest ih => intro P hP accumulator hreq; unfold EvalBody.evalReduceCounted.chain; bp_tac

set_option maxHeartbeats 4000000 in
theorem filterLoop_spec (predicateAlg : Algorithm) (ctx : EvalCtx) (env : ValEnv) :
    ∀ (items : List CountedResult) {P : EvalState → Prop} (_hP : GMono P) (index : Nat)
      (_hreq : ∀ h, P h → ValidCtx h ctx ∧ VEV h env ∧ CRLV h items ∧ Bd h predicateAlg),
    CSound P (EvalBody.evalFilterCounted.filterLoop rec predicateAlg ctx env index items) (fun xs h => RLV h xs) := by
  intro items
  induction items with
  | nil => intro P hP index hreq; unfold EvalBody.evalFilterCounted.filterLoop; bp_tac
  | cons i rest ih => intro P hP index hreq; unfold EvalBody.evalFilterCounted.filterLoop; bp_tac

set_option maxHeartbeats 4000000 in
theorem mapLoop_spec (transformAlg : Algorithm) (ctx : EvalCtx) (env : ValEnv) :
    ∀ (items : List CountedResult) {P : EvalState → Prop} (_hP : GMono P)
      (_hreq : ∀ h, P h → ValidCtx h ctx ∧ VEV h env ∧ CRLV h items ∧ Bd h transformAlg),
    CSound P (EvalBody.evalMapCounted.mapLoop rec transformAlg ctx env items) (fun xs h => RLV h xs) := by
  intro items
  induction items with
  | nil => intro P hP hreq; unfold EvalBody.evalMapCounted.mapLoop; bp_tac
  | cons i rest ih => intro P hP hreq; unfold EvalBody.evalMapCounted.mapLoop; bp_tac

set_option maxHeartbeats 4000000 in
theorem repeatLoop_spec (ctx : EvalCtx) (env : ValEnv) (step : ResolvedArgumentAlgorithm) (stepName : String) :
    ∀ (remaining : Nat) {P : EvalState → Prop} (_hP : GMono P) (cells : List NeedSupply.Sourced)
      (_hreq : ∀ h, P h → ValidCtx h ctx ∧ VEV h env ∧ RAV h step ∧ ValidSourced h cells),
    CSound P (EvalBody.applyBuiltinCounted.repeatLoop rec ctx env step stepName remaining cells)
      (fun xs h => ValidSourced h xs) := by
  intro remaining
  induction remaining with
  | zero => intro P hP cells hreq; unfold EvalBody.applyBuiltinCounted.repeatLoop; bp_tac
  | succ k ih => intro P hP cells hreq; unfold EvalBody.applyBuiltinCounted.repeatLoop; bp_tac

end Loops

/-- The loop contracts at a call site (the procedure supplies `GMono` and the requirement). -/
theorem explicitRowsCollect_app {rec : EvalRec} (hrec : RecOK rec) {rowCtx : EvalCtx} {env : ValEnv}
    {rows : List Expr} {P : EvalState → Prop} {acc : List Result}
    (hreq : ∀ h, P h → ValidCtx h rowCtx ∧ VEV h env ∧ RLV h acc ∧ Bd h rows) :
    CSound P (EvalBody.evalExplicitSequenceValueRowSlots.collect rec rowCtx env rows acc) (fun xs h => RLV h xs) :=
  fun hP => explicitRowsCollect_spec hrec rowCtx env rows hP acc hreq hP
theorem sequenceConstructLoop_app {rec : EvalRec} (hrec : RecOK rec) {ctx : EvalCtx} {env : ValEnv}
    {leaves : List Expr} {P : EvalState → Prop} {items : List Result}
    (hreq : ∀ h, P h → ValidCtx h ctx ∧ VEV h env ∧ RLV h items ∧ Bd h leaves) :
    CSound P (EvalBody.evalSequenceConstructCounted.loop rec ctx env leaves items) (fun r h => CRV h r) :=
  fun hP => sequenceConstructLoop_spec hrec ctx env leaves hP items hreq hP
theorem reduceChain_app {stepAlg : Algorithm} {ctx : EvalCtx} {env : ValEnv}
    {items : List CountedResult} {P : EvalState → Prop} {accumulator : Nat}
    (hreq : ∀ h, P h → ValidCtx h ctx ∧ VEV h env ∧ CRLV h items ∧ accumulator < h.needs.size ∧ Bd h stepAlg) :
    CSound P (EvalBody.evalReduceCounted.chain stepAlg ctx env accumulator items) (fun a h => a < h.needs.size) :=
  fun hP => reduceChain_spec stepAlg ctx env items hP accumulator hreq hP
theorem filterLoop_app {rec : EvalRec} (hrec : RecOK rec) {predicateAlg : Algorithm} {ctx : EvalCtx}
    {env : ValEnv} {items : List CountedResult} {P : EvalState → Prop} {index : Nat}
    (hreq : ∀ h, P h → ValidCtx h ctx ∧ VEV h env ∧ CRLV h items ∧ Bd h predicateAlg) :
    CSound P (EvalBody.evalFilterCounted.filterLoop rec predicateAlg ctx env index items) (fun xs h => RLV h xs) :=
  fun hP => filterLoop_spec hrec predicateAlg ctx env items hP index hreq hP
theorem mapLoop_app {rec : EvalRec} (hrec : RecOK rec) {transformAlg : Algorithm} {ctx : EvalCtx}
    {env : ValEnv} {items : List CountedResult} {P : EvalState → Prop}
    (hreq : ∀ h, P h → ValidCtx h ctx ∧ VEV h env ∧ CRLV h items ∧ Bd h transformAlg) :
    CSound P (EvalBody.evalMapCounted.mapLoop rec transformAlg ctx env items) (fun xs h => RLV h xs) :=
  fun hP => mapLoop_spec hrec transformAlg ctx env items hP hreq hP
theorem repeatLoop_app {rec : EvalRec} (hrec : RecOK rec) {ctx : EvalCtx} {env : ValEnv}
    {step : ResolvedArgumentAlgorithm} {stepName : String} {remaining : Nat} {P : EvalState → Prop}
    {cells : List NeedSupply.Sourced} (hreq : ∀ h, P h → ValidCtx h ctx ∧ VEV h env ∧ RAV h step ∧ ValidSourced h cells) :
    CSound P (EvalBody.applyBuiltinCounted.repeatLoop rec ctx env step stepName remaining cells)
      (fun xs h => ValidSourced h xs) :=
  fun hP => repeatLoop_spec hrec ctx env step stepName remaining hP cells hreq hP

attribute [bp_spec] explicitRowsCollect_app sequenceConstructLoop_app reduceChain_app filterLoop_app mapLoop_app
  repeatLoop_app

set_option maxHeartbeats 4000000 in
/-- The unpacking of an argument view (`EvalBody.unpackedHead`, issue #207). -/
theorem unpackedHead_spec {rec : EvalRec} (hrec : RecOK rec) (patterns : List NeedPattern) (cells : List Nat)
    {P : EvalState → Prop} (_hP : GMono P) (hreq : ∀ h, P h → ValidAddresses h cells) :
    CSound P (EvalBody.unpackedHead rec patterns cells) (fun r h => ValidAddresses h r.2) := by
  unfold EvalBody.unpackedHead needCardinalityGate NeedBinder.cardinalityGate
  bp_tac

theorem unpackedHead_app {rec : EvalRec} (hrec : RecOK rec) {patterns : List NeedPattern} {cells : List Nat}
    {P : EvalState → Prop} (hreq : ∀ h, P h → ValidAddresses h cells) :
    CSound P (EvalBody.unpackedHead rec patterns cells) (fun r h => ValidAddresses h r.2) :=
  fun hP => unpackedHead_spec hrec patterns cells hP hreq hP

attribute [bp_spec] unpackedHead_app

set_option maxHeartbeats 4000000 in
/-- The head binder of the ordinary call and the loop step (`EvalBody.bindUserHead`). -/
theorem bindUserHead_spec {rec : EvalRec} (hrec : RecOK rec) (patterns : List NeedPattern) (cells : List Nat)
    {P : EvalState → Prop} (_hP : GMono P) (hreq : ∀ h, P h → ValidAddresses h cells) :
    CSound P (EvalBody.bindUserHead rec patterns cells) (fun r h => HeapAddressValidity.OptEnvValid r h.needs) := by
  unfold EvalBody.bindUserHead
  bp_tac

theorem bindUserHead_app {rec : EvalRec} (hrec : RecOK rec) {patterns : List NeedPattern} {cells : List Nat}
    {P : EvalState → Prop} (hreq : ∀ h, P h → ValidAddresses h cells) :
    CSound P (EvalBody.bindUserHead rec patterns cells) (fun r h => HeapAddressValidity.OptEnvValid r h.needs) :=
  fun hP => bindUserHead_spec hrec patterns cells hP hreq hP

attribute [bp_spec] bindUserHead_app

/-- The bare read at a VALUE terminal (OD-E, M4★): one evaluator call per terminal kind. -/
theorem terminalAccess_spec {rec : EvalRec} (hrec : RecOK rec) (t : AliasTerminal) (ctx : EvalCtx)
    (env : ValEnv) {P : EvalState → Prop} (_hP : GMono P) (hreq : ∀ h, P h → ValidCtx h ctx ∧ VEV h env ∧ Bd h t) :
    CSound P (EvalBody.terminalAccess rec t ctx env) (fun r h => CRV h r) := by
  cases t <;> (unfold EvalBody.terminalAccess; bp_tac)

theorem terminalAccess_app {rec : EvalRec} (hrec : RecOK rec) {t : AliasTerminal} {ctx : EvalCtx}
    {env : ValEnv} {P : EvalState → Prop} (hreq : ∀ h, P h → ValidCtx h ctx ∧ VEV h env ∧ Bd h t) :
    CSound P (EvalBody.terminalAccess rec t ctx env) (fun r h => CRV h r) :=
  fun hP => terminalAccess_spec hrec t ctx env hP hreq hP

attribute [bp_spec] terminalAccess_app

/-! ## The retained-collector probe and the transparent collector slice

`HeapInsertionCellsBornBodies.lean` proves that the probe keeps a reached state at every fuel and from every
address (`retainedCellSlice_bsound`); E-5 proves that the slice it answers lies in the heap. Both are facts of
the same run. They ask the two contracts the per-body obligation is proved from
(`HeapInsertionCellsBorn.AddressLayer.bodyAt_of_bounds`): the answer keeps the combined contract from every
reached state with bounded arguments (`BoundedRec`), and E-5's contract (`addressContract.Rec`). -/

section Probe
open KatLang.HeapInsertionCellsBorn (addressContract addressContract_rec)
open KatLang.HeapInsertionCellsBorn.AddressLayer (BoundedRec)

variable {rec : EvalRec} (hr : BoundedRec rec) (ha : addressContract.Rec rec)

include hr in
theorem transparentRetainedCell_spec {reference : Expr} {ctx : EvalCtx} {P : EvalState → Prop}
    (hreq : ∀ h, P h → Bd h reference ∧ Bd h ctx) :
    CSound P (EvalBody.transparentRetainedCell? rec reference ctx) (fun _ _ => True) :=
  fun hp => HeapInsertionCellsBorn.transparentRetainedCell_bsound hr reference ctx hp hreq

include hr ha in
theorem retainedSliceAt_spec {address : Nat} {P : EvalState → Prop} :
    CSound P (EvalBody.retainedSliceAt? rec address) (fun r h => OptSliceV h r) := by
  intro _ s vs _
  have hb : BSound (fun _ => True) (EvalBody.retainedSliceAt? rec address) (fun _ _ => True) := by
    unfold EvalBody.retainedSliceAt?
    exact HeapInsertionCellsBorn.BSound.get_bind (fun st hst ps =>
      (HeapInsertionCellsBorn.retainedCellSlice_bsound hr st.needs.size address (P := fun _ => True)).at hst trivial)
  have hs := AddressInvariant.retainedSliceAt_spec (addressContract_rec ha) address
    (P := fun _ => True) (fun _ _ _ _ => trivial) s vs.inv trivial
  obtain ⟨v, g, _⟩ := hb s vs trivial
  exact ⟨v, g, hs.2.2⟩

theorem parameterNeedAddress_spec {P : EvalState → Prop} {name : Ident} {ctx : EvalCtx} :
    CSound P (parameterNeedAddress? name ctx) (fun _ _ => True) := by
  unfold parameterNeedAddress?; bp_tac

attribute [bp_spec] transparentRetainedCell_spec retainedSliceAt_spec parameterNeedAddress_spec

include hr ha in
theorem writtenCollectorSlice_spec {receiver : Expr} {ctx : EvalCtx}
    {P : EvalState → Prop} (hreq : ∀ h, P h → ValidCtx h ctx ∧ Bd h receiver) :
    CSound P (EvalBody.writtenCollectorSlice? rec receiver ctx) (fun r h => OptSliceV h r) := by
  unfold EvalBody.writtenCollectorSlice?; bp_tac
  all_goals exact fun _ _ _ absent => by cases absent

attribute [bp_spec] writtenCollectorSlice_spec

theorem collectorSliceAt_spec {P : EvalState → Prop} {address : Nat} :
    CSound P (collectorSliceAt? address) (fun r h => OptSliceV h r) := by
  intro _ s vs _
  have hs := AddressInvariant.collectorSliceAt_spec (P := fun _ => True) (address := address)
    (fun _ _ _ _ => trivial) s vs.inv trivial
  have hrun : ((collectorSliceAt? address).runState s).2 = s := by
    unfold collectorSliceAt?
    rw [EvalM.bind_runState, get_run]
    dsimp only
    split
    · split <;> rfl
    · rfl
  rw [hrun] at hs ⊢
  exact ⟨vs, Grows.refl _, hs.2.2⟩

attribute [bp_spec] collectorSliceAt_spec

include hr ha in
theorem transparentCollectorSlice_spec {e : Expr} {ctx : EvalCtx}
    {P : EvalState → Prop} (hreq : ∀ h, P h → ValidCtx h ctx ∧ Bd h e) :
    CSound P (EvalBody.transparentCollectorSlice? rec e ctx) (fun r h => OptSliceV h r) := by
  unfold EvalBody.transparentCollectorSlice?; bp_tac
  all_goals exact fun _ _ _ absent => by cases absent

attribute [bp_spec] transparentCollectorSlice_spec

end Probe

theorem retainedCollectorBuiltin_spec {P : EvalState → Prop} {demand : Nat → EvalM CountedResult}
    {b : Builtin} {metadata : SequenceBuiltinMetadata} {suffixArgs : List PreparedSequenceBuiltinSuffixArg}
    {slice : List Nat} (hd : DemandSpec demand) (hreq : ∀ h, P h → ValidAddresses h slice) :
    CSound P (retainedCollectorBuiltin demand b metadata suffixArgs slice) (fun r h => CRV h r) := by
  have hviews : ∀ h, P h → HeapAddressValidity.ValidSourced h.needs (retainedSourced slice) :=
    fun h ph => AddressInvariant.validSourced_retained (hreq h ph)
  unfold retainedCollectorBuiltin argumentViewBuiltin; bp_tac

attribute [bp_spec] retainedCollectorBuiltin_spec

/-! ## The publication origin of a callee (CACHE-PUB-1): identity reads, each answering a bounded binding -/

section Origin
variable {rec : EvalRec} (hrec : RecOK rec)
include hrec

theorem publicationBinding_spec {owner : Algorithm} {binding : PropDef} {wired : Algorithm} {ctx : EvalCtx}
    {P : EvalState → Prop} (hreq : ∀ h, P h → ValidCtx h ctx ∧ Bd h owner ∧ Bd h binding ∧ Bd h wired) :
    CSound P (EvalBody.publicationBinding? rec owner binding wired ctx) (fun r h => Bd h r) := by
  unfold EvalBody.publicationBinding?; bp_tac

attribute [bp_spec] publicationBinding_spec

theorem writtenCalleeBinding_spec {callee : Expr} {caller : EvalCtx}
    {P : EvalState → Prop} (hreq : ∀ h, P h → ValidCtx h caller ∧ Bd h callee) :
    CSound P (EvalBody.writtenCalleeBinding? rec callee caller) (fun r h => Bd h r) := by
  unfold EvalBody.writtenCalleeBinding?; bp_tac

attribute [bp_spec] writtenCalleeBinding_spec

theorem cellCalleeBinding_spec {address : Nat} {P : EvalState → Prop} :
    CSound P (EvalBody.cellCalleeBinding? rec address) (fun r h => Bd h r) := by
  unfold EvalBody.cellCalleeBinding?; bp_tac

attribute [bp_spec] cellCalleeBinding_spec

theorem originBinding_spec {origin : CalleeOrigin} {ctx : EvalCtx}
    {P : EvalState → Prop} (hreq : ∀ h, P h → OriginV h origin ∧ ValidCtx h ctx) :
    CSound P (EvalBody.originBinding? rec origin ctx) (fun r h => Bd h r) := by
  unfold EvalBody.originBinding?; bp_tac

attribute [bp_spec] originBinding_spec

end Origin

/-! ## The bodies

One theorem per evaluator body outside the fully covered ones of `HeapInsertionCellsBorn.Covered`: the 44 request
kinds with no earlier proof and the 6 proved earlier for stated argument shapes only, here for every argument.
Each is the procedure over the body as `lean/KatLang.lean` defines it. The two bodies that read a retained
collector's slice through the probe (`evalSupplySpread`, and the selection arm of `evalCounted`) ask the two
contracts `retainedSliceAt_spec` asks. -/

section Bodies
open KatLang.HeapInsertionCellsBorn (addressContract)
open KatLang.HeapInsertionCellsBorn.AddressLayer (BoundedRec)

set_option maxHeartbeats 4000000 in
theorem EvalBody.whileLoop_sound (rec : EvalRec) (hrec : RecOK rec) (step : ResolvedArgumentAlgorithm) (ctx : EvalCtx) (env : ValEnv) (stepName : String) (cells : List NeedSupply.Sourced) :
    CSound (CallPre (.whileLoop step ctx env stepName cells)) (EvalBody.whileLoop rec step ctx env stepName cells) (CallPost (.whileLoop step ctx env stepName cells)) := by
  unfold EvalBody.whileLoop; bp_tac

set_option maxHeartbeats 4000000 in
theorem EvalBody.aliasValue_sound (rec : EvalRec) (hrec : RecOK rec) (wired : Algorithm) (ctx : EvalCtx) (env : ValEnv) :
    CSound (CallPre (.aliasValue wired ctx env)) (EvalBody.aliasValue rec wired ctx env) (CallPost (.aliasValue wired ctx env)) := by
  unfold EvalBody.aliasValue; bp_tac

set_option maxHeartbeats 4000000 in
theorem EvalBody.aliasOriginBinding?_sound (rec : EvalRec) (hrec : RecOK rec) (a : Algorithm) (ctx : EvalCtx) :
    CSound (CallPre (.aliasOriginBinding? a ctx)) (EvalBody.aliasOriginBinding? rec a ctx) (CallPost (.aliasOriginBinding? a ctx)) := by
  unfold EvalBody.aliasOriginBinding?; bp_tac

set_option maxHeartbeats 4000000 in
theorem EvalBody.linkCallable_sound (rec : EvalRec) (hrec : RecOK rec) (address : Nat) :
    CSound (CallPre (.linkCallable address)) (EvalBody.linkCallable rec address) (CallPost (.linkCallable address)) := by
  unfold EvalBody.linkCallable; bp_tac

set_option maxHeartbeats 4000000 in
theorem EvalBody.expectPreparedSequenceBuiltinAlgorithmSuffixArg_sound (rec : EvalRec) (hrec : RecOK rec) (b : Builtin) (descriptors : List SequenceBuiltinSuffixArgDescriptor) (args : List PreparedSequenceBuiltinSuffixArg) (index : Nat) :
    CSound (CallPre (.expectPreparedSequenceBuiltinAlgorithmSuffixArg b descriptors args index)) (EvalBody.expectPreparedSequenceBuiltinAlgorithmSuffixArg rec b descriptors args index) (CallPost (.expectPreparedSequenceBuiltinAlgorithmSuffixArg b descriptors args index)) := by
  unfold EvalBody.expectPreparedSequenceBuiltinAlgorithmSuffixArg; bp_tac

set_option maxHeartbeats 4000000 in
theorem EvalBody.resolveDotReceiver?_sound (rec : EvalRec) (hrec : RecOK rec) (e : Expr) (ctx : EvalCtx) :
    CSound (CallPre (.resolveDotReceiver? e ctx)) (EvalBody.resolveDotReceiver? rec e ctx) (CallPost (.resolveDotReceiver? e ctx)) := by
  unfold EvalBody.resolveDotReceiver?; bp_tac

set_option maxHeartbeats 4000000 in
theorem EvalBody.resolveDotReceiver_sound (rec : EvalRec) (hrec : RecOK rec) (e : Expr) (ctx : EvalCtx) :
    CSound (CallPre (.resolveDotReceiver e ctx)) (EvalBody.resolveDotReceiver rec e ctx) (CallPost (.resolveDotReceiver e ctx)) := by
  unfold EvalBody.resolveDotReceiver; bp_tac

set_option maxHeartbeats 4000000 in
theorem EvalBody.algorithmIntrinsicRoute_sound (rec : EvalRec) (hrec : RecOK rec) (receiver : Expr) (ctx : EvalCtx) :
    CSound (CallPre (.algorithmIntrinsicRoute receiver ctx)) (EvalBody.algorithmIntrinsicRoute rec receiver ctx) (CallPost (.algorithmIntrinsicRoute receiver ctx)) := by
  unfold EvalBody.algorithmIntrinsicRoute; bp_tac

set_option maxHeartbeats 4000000 in
theorem EvalBody.linkValue_sound (rec : EvalRec) (hrec : RecOK rec) (address : Nat) :
    CSound (CallPre (.linkValue address)) (EvalBody.linkValue rec address) (CallPost (.linkValue address)) := by
  unfold EvalBody.linkValue; bp_tac

set_option maxHeartbeats 4000000 in
theorem EvalBody.algorithmOfValue_sound (rec : EvalRec) (hrec : RecOK rec) (val : Result) (argsOpt : Option OutputBundle) (ctx : EvalCtx) (env : ValEnv) :
    CSound (CallPre (.algorithmOfValue val argsOpt ctx env)) (EvalBody.algorithmOfValue rec val argsOpt ctx env) (CallPost (.algorithmOfValue val argsOpt ctx env)) := by
  unfold EvalBody.algorithmOfValue; bp_tac

set_option maxHeartbeats 4000000 in
theorem EvalBody.capturedCallee_sound (rec : EvalRec) (hrec : RecOK rec) (callee : Nat) :
    CSound (CallPre (.capturedCallee callee)) (EvalBody.capturedCallee rec callee) (CallPost (.capturedCallee callee)) := by
  unfold EvalBody.capturedCallee; bp_tac

set_option maxHeartbeats 4000000 in
theorem EvalBody.referenceReceiverValue_sound (rec : EvalRec) (hrec : RecOK rec) (target : Expr) (targetAlg : Algorithm) (ctx : EvalCtx) (env : ValEnv) :
    CSound (CallPre (.referenceReceiverValue target targetAlg ctx env)) (EvalBody.referenceReceiverValue rec target targetAlg ctx env) (CallPost (.referenceReceiverValue target targetAlg ctx env)) := by
  unfold EvalBody.referenceReceiverValue; bp_tac

set_option maxHeartbeats 4000000 in
theorem EvalBody.algorithmCalleeOf_sound (rec : EvalRec) (hrec : RecOK rec) (receiver : Expr) (ctx : EvalCtx) (env : ValEnv) :
    CSound (CallPre (.algorithmCalleeOf receiver ctx env)) (EvalBody.algorithmCalleeOf rec receiver ctx env) (CallPost (.algorithmCalleeOf receiver ctx env)) := by
  unfold EvalBody.algorithmCalleeOf; bp_tac

set_option maxHeartbeats 4000000 in
theorem EvalBody.evalSuppliedCallCounted_sound (rec : EvalRec) (hrec : RecOK rec) (origin : CalleeOrigin) (callee : Algorithm) (cells : List NeedSupply.Sourced) (ctx : EvalCtx) (env : ValEnv) (calleeName : String) :
    CSound (CallPre (.evalSuppliedCallCounted origin callee cells ctx env calleeName)) (EvalBody.evalSuppliedCallCounted rec origin callee cells ctx env calleeName) (CallPost (.evalSuppliedCallCounted origin callee cells ctx env calleeName)) := by
  unfold EvalBody.evalSuppliedCallCounted; bp_tac

set_option maxHeartbeats 4000000 in
theorem EvalBody.evalNeedUserSupply_sound (rec : EvalRec) (hrec : RecOK rec) (callee : Algorithm) (cells : List Nat) (ctx : EvalCtx) (env : ValEnv) :
    CSound (CallPre (.evalNeedUserSupply callee cells ctx env)) (EvalBody.evalNeedUserSupply rec callee cells ctx env) (CallPost (.evalNeedUserSupply callee cells ctx env)) := by
  unfold EvalBody.evalNeedUserSupply; bp_tac

set_option maxHeartbeats 4000000 in
theorem EvalBody.evalNeedFamilySupply_sound (rec : EvalRec) (hrec : RecOK rec) (callee : Algorithm) (cells : List Nat) (ctx : EvalCtx) (env : ValEnv) (calleeName : String) :
    CSound (CallPre (.evalNeedFamilySupply callee cells ctx env calleeName)) (EvalBody.evalNeedFamilySupply rec callee cells ctx env calleeName) (CallPost (.evalNeedFamilySupply callee cells ctx env calleeName)) := by
  unfold EvalBody.evalNeedFamilySupply; bp_tac

set_option maxHeartbeats 4000000 in
theorem EvalBody.invokeNeed_sound (rec : EvalRec) (hrec : RecOK rec) (arg : ResolvedArgumentAlgorithm) :
    CSound (CallPre (.invokeNeed arg)) (EvalBody.invokeNeed rec arg) (CallPost (.invokeNeed arg)) := by
  unfold EvalBody.invokeNeed; bp_tac

set_option maxHeartbeats 4000000 in
theorem EvalBody.argumentNeed_sound (rec : EvalRec) (hrec : RecOK rec) (arg : ResolvedArgumentAlgorithm) (ctx : EvalCtx) (env : ValEnv) :
    CSound (CallPre (.argumentNeed arg ctx env)) (EvalBody.argumentNeed rec arg ctx env) (CallPost (.argumentNeed arg ctx env)) := by
  unfold EvalBody.argumentNeed; bp_tac

set_option maxHeartbeats 4000000 in
theorem EvalBody.runNeedStepSlots_sound (rec : EvalRec) (hrec : RecOK rec) (step : Algorithm) (ctx : EvalCtx) (env : ValEnv) (cells : List NeedSupply.Sourced) (stepName : String) :
    CSound (CallPre (.runNeedStepSlots step ctx env cells stepName)) (EvalBody.runNeedStepSlots rec step ctx env cells stepName) (CallPost (.runNeedStepSlots step ctx env cells stepName)) := by
  unfold EvalBody.runNeedStepSlots EvalBody.runNeedStepWith; bp_tac

set_option maxHeartbeats 4000000 in
theorem EvalBody.runNeedWhileRound_sound (rec : EvalRec) (hrec : RecOK rec) (step : Algorithm) (ctx : EvalCtx) (env : ValEnv) (cells : List NeedSupply.Sourced) (stepName : String) :
    CSound (CallPre (.runNeedWhileRound step ctx env cells stepName)) (EvalBody.runNeedWhileRound rec step ctx env cells stepName) (CallPost (.runNeedWhileRound step ctx env cells stepName)) := by
  unfold EvalBody.runNeedWhileRound EvalBody.runNeedStepWith; bp_tac

set_option maxHeartbeats 4000000 in
theorem EvalBody.evalAlgOutputSlots_sound (rec : EvalRec) (hrec : RecOK rec) (a : Algorithm) (ctx : EvalCtx) (env : ValEnv) :
    CSound (CallPre (.evalAlgOutputSlots a ctx env)) (EvalBody.evalAlgOutputSlots rec a ctx env) (CallPost (.evalAlgOutputSlots a ctx env)) := by
  unfold EvalBody.evalAlgOutputSlots ActivatedBody.readRows; bp_tac

set_option maxHeartbeats 4000000 in
theorem EvalBody.formOutputRow_sound (rec : EvalRec) (hrec : RecOK rec) (ctx : EvalCtx) (env : ValEnv) (e : Expr) :
    CSound (CallPre (.formOutputRow ctx env e)) (EvalBody.formOutputRow rec ctx env e) (CallPost (.formOutputRow ctx env e)) := by
  unfold EvalBody.formOutputRow; bp_tac

set_option maxHeartbeats 4000000 in
theorem EvalBody.whileVerdictSlots_sound (rec : EvalRec) (hrec : RecOK rec) (a : Algorithm) (ctx : EvalCtx) (env : ValEnv) :
    CSound (CallPre (.whileVerdictSlots a ctx env)) (EvalBody.whileVerdictSlots rec a ctx env) (CallPost (.whileVerdictSlots a ctx env)) := by
  unfold EvalBody.whileVerdictSlots ActivatedBody.readRows; bp_tac

set_option maxHeartbeats 4000000 in
theorem EvalBody.evalZeroArgumentDemandOutputCounted_sound (rec : EvalRec) (hrec : RecOK rec) (a : Algorithm) (ctx : EvalCtx) (env : ValEnv) :
    CSound (CallPre (.evalZeroArgumentDemandOutputCounted a ctx env)) (EvalBody.evalZeroArgumentDemandOutputCounted rec a ctx env) (CallPost (.evalZeroArgumentDemandOutputCounted a ctx env)) := by
  unfold EvalBody.evalZeroArgumentDemandOutputCounted; bp_tac

set_option maxHeartbeats 4000000 in
theorem EvalBody.evalArgumentValueCounted_sound (rec : EvalRec) (hrec : RecOK rec) (arg : ResolvedArgumentAlgorithm) (ctx : EvalCtx) (env : ValEnv) :
    CSound (CallPre (.evalArgumentValueCounted arg ctx env)) (EvalBody.evalArgumentValueCounted rec arg ctx env) (CallPost (.evalArgumentValueCounted arg ctx env)) := by
  unfold EvalBody.evalArgumentValueCounted; bp_tac

set_option maxHeartbeats 4000000 in
theorem EvalBody.evalConditionalCallbackCallCounted_sound (rec : EvalRec) (hrec : RecOK rec) (callee : Algorithm) (args : List CountedResult) (ctx : EvalCtx) (env : ValEnv) (calleeName : String) :
    CSound (CallPre (.evalConditionalCallbackCallCounted callee args ctx env calleeName)) (EvalBody.evalConditionalCallbackCallCounted rec callee args ctx env calleeName) (CallPost (.evalConditionalCallbackCallCounted callee args ctx env calleeName)) := by
  unfold EvalBody.evalConditionalCallbackCallCounted; bp_tac

set_option maxHeartbeats 4000000 in
theorem EvalBody.evalUserCallbackCallCounted_sound (rec : EvalRec) (hrec : RecOK rec) (callee : Algorithm) (args : List CountedResult) (ctx : EvalCtx) (env : ValEnv) :
    CSound (CallPre (.evalUserCallbackCallCounted callee args ctx env)) (EvalBody.evalUserCallbackCallCounted rec callee args ctx env) (CallPost (.evalUserCallbackCallCounted callee args ctx env)) := by
  unfold EvalBody.evalUserCallbackCallCounted; bp_tac

set_option maxHeartbeats 4000000 in
theorem EvalBody.evalResolvedCallbackCallCounted_sound (rec : EvalRec) (hrec : RecOK rec) (callee : Algorithm) (args : List CountedResult) (ctx : EvalCtx) (env : ValEnv) (calleeName : String) :
    CSound (CallPre (.evalResolvedCallbackCallCounted callee args ctx env calleeName)) (EvalBody.evalResolvedCallbackCallCounted rec callee args ctx env calleeName) (CallPost (.evalResolvedCallbackCallCounted callee args ctx env calleeName)) := by
  unfold EvalBody.evalResolvedCallbackCallCounted; bp_tac

set_option maxHeartbeats 4000000 in
theorem EvalBody.evalReduceCounted_sound (rec : EvalRec) (hrec : RecOK rec) (collection : List CountedResult) (stepAlg : Algorithm) (start : NeedSupply.Sourced) (ctx : EvalCtx) (env : ValEnv) :
    CSound (CallPre (.evalReduceCounted collection stepAlg start ctx env)) (EvalBody.evalReduceCounted rec collection stepAlg start ctx env) (CallPost (.evalReduceCounted collection stepAlg start ctx env)) := by
  unfold EvalBody.evalReduceCounted; bp_tac

set_option maxHeartbeats 4000000 in
theorem EvalBody.evalFilterCounted_sound (rec : EvalRec) (hrec : RecOK rec) (start : Nat) (items : List CountedResult) (predicateAlg : Algorithm) (ctx : EvalCtx) (env : ValEnv) :
    CSound (CallPre (.evalFilterCounted start items predicateAlg ctx env)) (EvalBody.evalFilterCounted rec start items predicateAlg ctx env) (CallPost (.evalFilterCounted start items predicateAlg ctx env)) := by
  unfold EvalBody.evalFilterCounted; bp_tac

set_option maxHeartbeats 4000000 in
theorem EvalBody.evalMapCounted_sound (rec : EvalRec) (hrec : RecOK rec) (collection : List CountedResult) (transformAlg : Algorithm) (ctx : EvalCtx) (env : ValEnv) :
    CSound (CallPre (.evalMapCounted collection transformAlg ctx env)) (EvalBody.evalMapCounted rec collection transformAlg ctx env) (CallPost (.evalMapCounted collection transformAlg ctx env)) := by
  unfold EvalBody.evalMapCounted; bp_tac

set_option maxHeartbeats 4000000 in
theorem EvalBody.applyBuiltinCountedSequence_sound (rec : EvalRec) (hrec : RecOK rec) (b : Builtin) (metadata : SequenceBuiltinMetadata) (args : List ResolvedArgumentAlgorithm) (ctx : EvalCtx) (env : ValEnv) :
    CSound (CallPre (.applyBuiltinCountedSequence b metadata args ctx env)) (EvalBody.applyBuiltinCountedSequence rec b metadata args ctx env) (CallPost (.applyBuiltinCountedSequence b metadata args ctx env)) := by
  unfold EvalBody.applyBuiltinCountedSequence; bp_tac

set_option maxHeartbeats 4000000 in
theorem EvalBody.applyBuiltinCounted_sound (rec : EvalRec) (hrec : RecOK rec) (b : Builtin) (args : List ResolvedArgumentAlgorithm) (ctx : EvalCtx) (env : ValEnv) :
    CSound (CallPre (.applyBuiltinCounted b args ctx env)) (EvalBody.applyBuiltinCounted rec b args ctx env) (CallPost (.applyBuiltinCounted b args ctx env)) := by
  unfold EvalBody.applyBuiltinCounted; bp_tac

set_option maxHeartbeats 4000000 in
theorem EvalBody.evalExplicitSequenceValueItems_sound (rec : EvalRec) (hrec : RecOK rec) (a : Algorithm) (ctx : EvalCtx) (env : ValEnv) :
    CSound (CallPre (.evalExplicitSequenceValueItems a ctx env)) (EvalBody.evalExplicitSequenceValueItems rec a ctx env) (CallPost (.evalExplicitSequenceValueItems a ctx env)) := by
  unfold EvalBody.evalExplicitSequenceValueItems; bp_tac

set_option maxHeartbeats 4000000 in
theorem EvalBody.evalExplicitSequenceValueRowSlots_sound (rec : EvalRec) (hrec : RecOK rec) (rows : OutputBundle) (rowCtx : EvalCtx) (env : ValEnv) :
    CSound (CallPre (.evalExplicitSequenceValueRowSlots rows rowCtx env)) (EvalBody.evalExplicitSequenceValueRowSlots rec rows rowCtx env) (CallPost (.evalExplicitSequenceValueRowSlots rows rowCtx env)) := by
  unfold EvalBody.evalExplicitSequenceValueRowSlots; bp_tac

set_option maxHeartbeats 4000000 in
theorem EvalBody.evalExplicitSequenceValueExprSlots_sound (rec : EvalRec) (hrec : RecOK rec) (expr : Expr) (ctx : EvalCtx) (env : ValEnv) :
    CSound (CallPre (.evalExplicitSequenceValueExprSlots expr ctx env)) (EvalBody.evalExplicitSequenceValueExprSlots rec expr ctx env) (CallPost (.evalExplicitSequenceValueExprSlots expr ctx env)) := by
  unfold EvalBody.evalExplicitSequenceValueExprSlots; bp_tac

set_option maxHeartbeats 4000000 in
theorem EvalBody.callLexicalWithReceiverCounted_sound (rec : EvalRec) (hrec : RecOK rec) (name : Ident) (receiver : Expr) (fallback : Expr) (extraArgs : Option OutputBundle) (ctx : EvalCtx) (env : ValEnv) :
    CSound (CallPre (.callLexicalWithReceiverCounted name receiver fallback extraArgs ctx env)) (EvalBody.callLexicalWithReceiverCounted rec name receiver fallback extraArgs ctx env) (CallPost (.callLexicalWithReceiverCounted name receiver fallback extraArgs ctx env)) := by
  unfold EvalBody.callLexicalWithReceiverCounted; bp_tac

set_option maxHeartbeats 4000000 in
theorem EvalBody.rejectDotStringIntrinsicArguments_sound (rec : EvalRec) (hrec : RecOK rec) (argsOpt : Option OutputBundle) (ctx : EvalCtx) (env : ValEnv) :
    CSound (CallPre (.rejectDotStringIntrinsicArguments argsOpt ctx env)) (EvalBody.rejectDotStringIntrinsicArguments rec argsOpt ctx env) (CallPost (.rejectDotStringIntrinsicArguments argsOpt ctx env)) := by
  unfold EvalBody.rejectDotStringIntrinsicArguments; bp_tac

set_option maxHeartbeats 4000000 in
theorem EvalBody.evalDotStringReceiverValue_sound (rec : EvalRec) (hrec : RecOK rec) (target : Expr) (targetAlg : Algorithm) (ctx : EvalCtx) (env : ValEnv) :
    CSound (CallPre (.evalDotStringReceiverValue target targetAlg ctx env)) (EvalBody.evalDotStringReceiverValue rec target targetAlg ctx env) (CallPost (.evalDotStringReceiverValue target targetAlg ctx env)) := by
  unfold EvalBody.evalDotStringReceiverValue; bp_tac

set_option maxHeartbeats 4000000 in
theorem EvalBody.evalDotCallCounted_sound (rec : EvalRec) (hrec : RecOK rec) (target : Expr) (name : Ident) (fallback : Expr) (argsOpt : Option OutputBundle) (ctx : EvalCtx) (env : ValEnv) :
    CSound (CallPre (.evalDotCallCounted target name fallback argsOpt ctx env)) (EvalBody.evalDotCallCounted rec target name fallback argsOpt ctx env) (CallPost (.evalDotCallCounted target name fallback argsOpt ctx env)) := by
  unfold EvalBody.evalDotCallCounted; bp_tac

set_option maxHeartbeats 4000000 in
theorem EvalBody.rejectInvokeIntrinsicArguments_sound (rec : EvalRec) (hrec : RecOK rec) (argsOpt : Option OutputBundle) (ctx : EvalCtx) (env : ValEnv) :
    CSound (CallPre (.rejectInvokeIntrinsicArguments argsOpt ctx env)) (EvalBody.rejectInvokeIntrinsicArguments rec argsOpt ctx env) (CallPost (.rejectInvokeIntrinsicArguments argsOpt ctx env)) := by
  unfold EvalBody.rejectInvokeIntrinsicArguments; bp_tac

set_option maxHeartbeats 4000000 in
theorem EvalBody.invokeCallReferenceValue_sound (rec : EvalRec) (hrec : RecOK rec) (val : Result) :
    CSound (CallPre (.invokeCallReferenceValue val)) (EvalBody.invokeCallReferenceValue rec val) (CallPost (.invokeCallReferenceValue val)) := by
  unfold EvalBody.invokeCallReferenceValue; bp_tac

set_option maxHeartbeats 4000000 in
theorem EvalBody.argumentViewCells_sound (rec : EvalRec) (hrec : RecOK rec) (a : Nat) :
    CSound (CallPre (.argumentViewCells a)) (EvalBody.argumentViewCells rec a) (CallPost (.argumentViewCells a)) := by
  unfold EvalBody.argumentViewCells; bp_tac

set_option maxHeartbeats 4000000 in
theorem EvalBody.evalArgumentViewBuiltin_sound (rec : EvalRec) (hrec : RecOK rec) (b : Builtin) (a : Nat) :
    CSound (CallPre (.evalArgumentViewBuiltin b a)) (EvalBody.evalArgumentViewBuiltin rec b a) (CallPost (.evalArgumentViewBuiltin b a)) := by
  unfold EvalBody.evalArgumentViewBuiltin; bp_tac

set_option maxHeartbeats 4000000 in
theorem EvalBody.evalSequenceSpreadOperandValue_sound (rec : EvalRec) (hrec : RecOK rec) (e : Expr) (ctx : EvalCtx) (env : ValEnv) :
    CSound (CallPre (.evalSequenceSpreadOperandValue e ctx env)) (EvalBody.evalSequenceSpreadOperandValue rec e ctx env) (CallPost (.evalSequenceSpreadOperandValue e ctx env)) := by
  unfold EvalBody.evalSequenceSpreadOperandValue; bp_tac

set_option maxHeartbeats 4000000 in
theorem EvalBody.evalSequenceSpreadCounted_sound (rec : EvalRec) (hrec : RecOK rec) (e : Expr) (ctx : EvalCtx) (env : ValEnv) :
    CSound (CallPre (.evalSequenceSpreadCounted e ctx env)) (EvalBody.evalSequenceSpreadCounted rec e ctx env) (CallPost (.evalSequenceSpreadCounted e ctx env)) := by
  unfold EvalBody.evalSequenceSpreadCounted; bp_tac

set_option maxHeartbeats 4000000 in
theorem EvalBody.evalSupplySpread_sound (rec : EvalRec) (hr : BoundedRec rec) (ha : addressContract.Rec rec) (e : Expr) (ctx : EvalCtx) (env : ValEnv) :
    CSound (CallPre (.evalSupplySpread e ctx env)) (EvalBody.evalSupplySpread rec e ctx env) (CallPost (.evalSupplySpread e ctx env)) := by
  have hrec : RecOK rec := HeapInsertionCellsBorn.rec_of_bounded hr
  unfold EvalBody.evalSupplySpread; bp_tac

set_option maxHeartbeats 4000000 in
theorem EvalBody.evalSequenceConstructCounted_sound (rec : EvalRec) (hrec : RecOK rec) (e : Expr) (ctx : EvalCtx) (env : ValEnv) :
    CSound (CallPre (.evalSequenceConstructCounted e ctx env)) (EvalBody.evalSequenceConstructCounted rec e ctx env) (CallPost (.evalSequenceConstructCounted e ctx env)) := by
  unfold EvalBody.evalSequenceConstructCounted; bp_tac

set_option maxHeartbeats 4000000 in
theorem EvalBody.evalComparisonLinksCounted_sound (rec : EvalRec) (hrec : RecOK rec) (previousExpr : Expr) (previous : Result) (holds : Bool) (links : List ComparisonLink) (ctx : EvalCtx) (env : ValEnv) :
    CSound (CallPre (.evalComparisonLinksCounted previousExpr previous holds links ctx env)) (EvalBody.evalComparisonLinksCounted rec previousExpr previous holds links ctx env) (CallPost (.evalComparisonLinksCounted previousExpr previous holds links ctx env)) := by
  unfold EvalBody.evalComparisonLinksCounted; bp_tac

set_option maxHeartbeats 4000000 in
theorem EvalBody.evalCounted_sound (rec : EvalRec) (hr : BoundedRec rec) (ha : addressContract.Rec rec) (e : Expr) (ctx : EvalCtx) (env : ValEnv) :
    CSound (CallPre (.evalCounted e ctx env)) (EvalBody.evalCounted rec e ctx env) (CallPost (.evalCounted e ctx env)) := by
  have hrec : RecOK rec := HeapInsertionCellsBorn.rec_of_bounded hr
  unfold EvalBody.evalCounted; bp_tac

end Bodies

end KatLang.BornPass
