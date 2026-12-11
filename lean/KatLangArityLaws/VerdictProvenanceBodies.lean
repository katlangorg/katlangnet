import KatLangArityLaws.VerdictProvenanceHelpers
import KatLangArityLaws.LazyStepVerdicts

open KatLang KatLang.NeedControl.Allocation KatLang.HeapAddressValidity KatLang.VerdictProvenance
open KatLang.CallPlan (bind_run get_run pure_run modify_run throw_run lift_run evalAttempt_run)

/-!
# The verdict invariant (copy of `AddressInvariantBodies`): the per-body obligation

The verdict-invariant copy of E-5's per-body pass (`VerdictProvenance`): the same procedure over every body. Changed:
the builtin application's contract adds THE VERDICT LAW (`applyBuiltinCounted_verdict`, from `LazyStepVerdicts`,
combined by `SoundI.and_ok`), and the supplied-call dispatch forwards it for a builtin callee
(`EvalBody.evalSuppliedCallCounted_sound`); `_crv` names the copied proofs of their address part. The account below
is E-5's.

For EVERY evaluator body `EvalBody.X` (one per `EvalCall` constructor, one case per arm of `evalStep`;
a DERIVED answer — a projection of its twin's answer or a pure forward, such as `rec.eval …` — has
no body and no contract: the procedure unfolds it to its twin's call), from an answer
`rec` that keeps the call contract (`RecSound rec`), the body keeps the contract of its own call:
`SoundI (CallPre c) (EvalBody.X rec …) (CallPost c)` (`EvalBody.X_sound`), hence
`evalStep_sound : BodySound`. The proofs are the syntax-directed procedure `vt_tac`
(`AddressInvariantTactic`) over the bodies as defined in `lean/KatLang.lean`, with the callback
contracts of the recursive answer discharged here once (`spreadSpec_rec`, `routeSpec_rec`,
`channelsSpec_rec`, …) and the bodies with state-reading/writing control proved with the same
combinators by hand where noted.

The pure helpers the bodies reach (`peelSequenceSpreadLayers`, `sequenceConstructLeavesLoop`,
`requiredParameterOwner?` through `capturedParameterActivation?`, `scopeChainContains`, `reprStr`
keys, `activeDeclaration?` — total since E-6 Tier 3, formerly opaque `partial` helpers) return
address-free data; every proof here holds for ARBITRARY values of them (no equation about them is
used).
-/

namespace KatLang.VerdictProvenance

set_option hygiene false in
macro_rules | `(tactic| vmono_atom $g) => `(tactic| exact callPre_mono _ _ _ $g ‹_›)
set_option hygiene false in
macro_rules | `(tactic| vmono_atom $g) => `(tactic| exact callPost_mono _ _ _ _ $g ‹_›)

set_option hygiene false in
macro_rules | `(tactic| vmono_atom $g) => `(tactic| exact ExcV.mono (callPost_mono _) _ _ _ $g ‹_›)
-- An ATTEMPTED derived answer (`evalAttempt (rec.evalSequenceCallbackCall …)`, `evalAttempt (rec.eval …)`):
-- its postcondition is the `RV` of its trailing `pure` (the validity of its result type), not a `CallPost`.
set_option hygiene false in
macro_rules | `(tactic| vmono_atom $g) => `(tactic| exact ExcV.mono (Q := fun r h => RV h r) (fun _ _ _ g' v => RV.mono g' v) _ _ _ $g ‹_›)

theorem ItemLV.head' {h : Array NeedCell} {x : CallableCallItem} {xs : List CallableCallItem}
    (v : ItemLV h (x :: xs)) : ItemV h x := v x List.mem_cons_self
theorem ItemLV.tail' {h : Array NeedCell} {x : CallableCallItem} {xs : List CallableCallItem}
    (v : ItemLV h (x :: xs)) : ItemLV h xs := fun y m => v y (List.mem_cons_of_mem _ m)
theorem ItemLV.cons' {h : Array NeedCell} {x : CallableCallItem} {xs : List CallableCallItem}
    (v : ItemV h x) (vs : ItemLV h xs) : ItemLV h (x :: xs) := by
  intro y m
  rcases List.mem_cons.mp m with rfl | m
  · exact v
  · exact vs y m
theorem ItemLV.nil' {h : Array NeedCell} : ItemLV h [] := fun _ m => by cases m
attribute [vt_lemmas] ItemLV.head' ItemLV.tail' ItemLV.cons' ItemLV.nil'
attribute [vt_fwd] ItemLV.head' ItemLV.tail'

theorem SuffixV.of_need {h : Array NeedCell} {a : Nat} (v : a < h.size) : SuffixV h (.needAlgorithm a) := v
theorem SuffixV.of_value {h : Array NeedCell} {r : Result} (v : RV h r) : SuffixV h (.value r) := v
theorem SuffixV.of_algorithm {h : Array NeedCell} {a : Algorithm} : SuffixV h (.algorithm a) := trivial
theorem SuffixV.of_whole {h : Array NeedCell} {n : Int} : SuffixV h (.wholeNumber n) := trivial
theorem SuffixV.of_deferred {h : Array NeedCell} {item : CallableCallItem} (v : ItemV h item) :
    SuffixV h (.deferred item) := v
attribute [vt_lemmas] SuffixV.of_need SuffixV.of_value SuffixV.of_algorithm SuffixV.of_whole SuffixV.of_deferred CRV.rv

theorem ItemV.with_value {h : Array NeedCell} {item : CallableCallItem} {r : Result} (v : ItemV h item)
    (hv : RV h r) : ItemV h { item with value? := some r } :=
  ⟨v.1, fun x e => by cases e; exact hv⟩
theorem ItemV.with_error {h : Array NeedCell} {item : CallableCallItem} {e : Error} (v : ItemV h item) :
    ItemV h { item with error? := some e } := ⟨v.1, v.2⟩
theorem ItemV.with_error_callable {h : Array NeedCell} {item : CallableCallItem} {e : Error}
    {c : Option Algorithm} (v : ItemV h item) : ItemV h { item with error? := some e, callable? := c } :=
  ⟨v.1, v.2⟩
theorem collectItems_valid {h : Array NeedCell} {args : List ResolvedArgumentAlgorithm} (v : RALV h args) :
    ItemLV h (collectSequenceCallableCallItems args) := by
  intro y m
  unfold collectSequenceCallableCallItems at m
  obtain ⟨x, mx, rfl⟩ := List.mem_map.mp m
  exact ⟨v x mx, fun _ e => by cases e⟩
theorem ItemLV.of_eq {h : Array NeedCell} {xs ys : List CallableCallItem} (v : ItemLV h xs) (e : xs = ys) :
    ItemLV h ys := e ▸ v
/-- Each alternative of a binding (ledger E-33) is valid from its own components. -/
theorem BoundV.ordinary' {h : Array NeedCell} {p : PreparedSequenceBuiltinInput}
    {sa : List PreparedSequenceBuiltinSuffixArg} (v1 : RLV h p.items) (v2 : SuffixLV h sa) :
    BoundV h (.ordinary p sa) := ⟨v1, v2⟩
theorem BoundV.argumentView' {h : Array NeedCell} {a : Nat} (v : a < h.size) : BoundV h (.argumentView a) := v
theorem BoundV.retainedSlice' {h : Array NeedCell} {slice : List Nat} {sa : List PreparedSequenceBuiltinSuffixArg}
    (v1 : ValidAddresses h slice) (v2 : SuffixLV h sa) : BoundV h (.retainedSlice slice sa) := ⟨v1, v2⟩
/-- A pending list bound as the collection of a lazy stage (issue #204). -/
theorem BoundV.pendingCandidates' {h : Array NeedCell} {candidates : List (Nat × Nat)}
    {sa : List PreparedSequenceBuiltinSuffixArg} (v1 : CandV h candidates) (v2 : SuffixLV h sa) :
    BoundV h (.pendingCandidates candidates sa) := ⟨v1, v2⟩
/-- The callback control a pipeline step invokes is a valid prepared control. -/
theorem callbackSlot_valid {h : Array NeedCell} {slot : ResolvedArgumentAlgorithm} (v : RAV h slot) :
    SuffixLV h [LazyList.callbackSlot slot] := by
  intro x m
  simp only [List.mem_singleton] at m
  subst m
  unfold LazyList.callbackSlot
  split
  · rename_i address e
    show address < h.size
    exact v address e
  · trivial
theorem pendingStageCandidates_valid {h : Array NeedCell} {b : Builtin} {value : Result}
    {candidates : List (Nat × Nat)} (e : pendingStageCandidates? b value = some candidates) (v : RV h value) :
    CandV h candidates := by
  unfold pendingStageCandidates? at e
  split at e
  · split at e
    · cases e; exact RV.pending_cand v
    · cases e
  · cases e
theorem OptSliceV.nothing {h : Array NeedCell} : OptSliceV h none := fun _ e => by cases e
theorem OptSliceV.of_valid {h : Array NeedCell} {slice : List Nat} (v : ValidAddresses h slice) :
    OptSliceV h (Option.some slice) := fun _ e => by cases e; exact v
theorem RLV.takePrefix' {h : Array NeedCell} {xs : List Result} {count : Int} (v : RLV h xs) :
    RLV h (takePrefix xs count) := by
  intro x m
  unfold takePrefix at m
  split at m
  · cases m
  · exact v x (List.mem_of_mem_take m)
attribute [vt_lemmas] BoundV.ordinary' BoundV.argumentView' BoundV.retainedSlice' BoundV.pendingCandidates'
  OptSliceV.nothing OptSliceV.of_valid RLV.takePrefix' pendingStageCandidates_valid callbackSlot_valid
attribute [vt_fwd] pendingStageCandidates_valid
attribute [vt_lemmas] ItemV.with_value ItemV.with_error ItemV.with_error_callable collectItems_valid ItemLV.of_eq
attribute [vt_fwd] collectItems_valid ItemLV.of_eq

/-! ## The callback contracts of a sound answer -/

section Rec
variable {rec : EvalRec}

theorem spreadSpec_rec (hrec : RecSound rec) : SpreadSpec rec.evalSupplySpread :=
  fun e ctx env => hrec.calls (.evalSupplySpread e ctx env)
theorem demandSpec_rec (hrec : RecSound rec) : DemandSpec rec.demandNeedRecursive :=
  fun a => (hrec.calls (.demandNeedRecursive a)).weaken (fun _ _ => trivial) (callPre_mono _) (fun _ _ h => h)
theorem projectSpec_rec (hrec : RecSound rec) : ProjectSpec rec.projectNeedCallable :=
  fun a => (hrec.calls (.projectNeedCallable a)).weaken (fun _ _ => trivial) (callPre_mono _) (fun _ _ h => h)
theorem ctxSpec_dotReceiver (hrec : RecSound rec) : CtxSpec rec.resolveDotReceiver? :=
  fun e ctx => hrec.calls (.resolveDotReceiver? e ctx)
theorem ctxSpec_intrinsicRoute (hrec : RecSound rec) : CtxSpec rec.algorithmIntrinsicRoute :=
  fun e ctx => hrec.calls (.algorithmIntrinsicRoute e ctx)
theorem ctxSpec_resolveCalleeAlg (hrec : RecSound rec) : CtxSpec rec.resolveCalleeAlg :=
  fun e ctx => hrec.calls (.resolveCalleeAlg e ctx)
theorem ctxSpec_normalize (hrec : RecSound rec) : CtxSpec rec.needPlanNormalizeCallee :=
  fun e ctx => hrec.calls (.needPlanNormalizeCallee e ctx)
theorem evSpec_suppliedAt (hrec : RecSound rec) (a : Nat) : EvSpec (rec.evalSuppliedAt a) :=
  fun e ctx env => hrec.calls (.evalSuppliedAt a e ctx env)
theorem writtenSpec_rec (hrec : RecSound rec) (a : Nat) : WrittenSpec (rec.projectNeedWrittenAt a) :=
  fun e ctx => hrec.calls (.projectNeedWrittenAt a e ctx)

theorem classifySpec_with {resolve : Expr → EvalCtx → EvalM (Option Algorithm)}
    {route : Expr → EvalCtx → EvalM Bool} (hres : CtxSpec resolve) (hroute : CtxSpec route) :
    ClassifySpec (classifyPlanRouteWith resolve route) := by
  intro shape
  unfold classifyPlanRouteWith; vt_tac

/-- D-3 (E-18 receiver-read correction): the planned `.Algorithm` invocation's callee read — the
    production route's `project` — keeps the address invariant over any valid link address: the
    link's receiver cell, the receiver VALUE (the retained cell's, or the invocation receiver read of
    a parameter receiver in the link's own — valid — caller context), the decoded plan's callee cell
    and its CALLABLE. -/
theorem plannedLinkCallableSpec_rec (hrec : RecSound rec) :
    ProjectSpec (EvalBody.plannedLinkCallable rec) := by
  intro link
  have hclassify : ClassifySpec (classifyPlanRouteWith rec.resolveDotReceiver? rec.algorithmIntrinsicRoute) :=
    classifySpec_with (ctxSpec_dotReceiver hrec) (ctxSpec_intrinsicRoute hrec)
  unfold EvalBody.plannedLinkCallable EvalBody.plannedReceiverValue EvalBody.invocationReceiverValue
  vt_tac

theorem routeSpec_rec (hrec : RecSound rec) : RouteSpec rec.planRoute :=
  ⟨fun e ctx => hrec.calls (.resolveCalleeAlg e ctx), fun a ctx => hrec.calls (.needPlanNormalizeCallee a ctx),
   fun origin callee cells ctx env name => hrec.calls (.evalSuppliedCallCounted origin callee cells ctx env name),
   spreadSpec_rec hrec, classifySpec_with (ctxSpec_dotReceiver hrec) (ctxSpec_intrinsicRoute hrec),
   plannedLinkCallableSpec_rec hrec, hrec.dispatch⟩

theorem classifySpec_rec (hrec : RecSound rec) : ClassifySpec rec.planRoute.classify :=
  (routeSpec_rec hrec).classify

theorem channelsSpec_rec (hrec : RecSound rec) : ChannelsSpec rec.bindingChannels :=
  shell_spec (evSpec_suppliedAt hrec) (routeSpec_rec hrec) (demandSpec_rec hrec) (writtenSpec_rec hrec)

end Rec

attribute [vt_lemmas] spreadSpec_rec demandSpec_rec projectSpec_rec ctxSpec_dotReceiver
  ctxSpec_intrinsicRoute ctxSpec_resolveCalleeAlg ctxSpec_normalize evSpec_suppliedAt writtenSpec_rec
  routeSpec_rec classifySpec_rec channelsSpec_rec

/-! ## Reading the auxiliary validity predicates -/

section Aux
variable {h : Array NeedCell}
theorem PreparedV.counted' {p : PreparedAlgorithmOutput} (v : PreparedV h p) : CRV h p.counted := v.1
theorem PreparedV.slots {p : PreparedAlgorithmOutput} (v : PreparedV h p) : RLV h p.outputSlots := v.2
theorem PreparedV.mk' {c : CountedResult} {xs : List Result} (v1 : CRV h c) (v2 : RLV h xs) :
    PreparedV h { counted := c, outputSlots := xs } := ⟨v1, v2⟩
theorem RAV.need {arg : ResolvedArgumentAlgorithm} {a : Nat} (v : RAV h arg) (e : arg.need? = some a) :
    a < h.size := v a e
theorem RAV.mk {arg : ResolvedArgumentAlgorithm} (v : OptAddr h arg.need?) : RAV h arg := v
theorem ItemV.need {x : CallableCallItem} {a : Nat} (v : ItemV h x) (e : x.need? = some a) : a < h.size := v.1 a e
theorem ItemV.value {x : CallableCallItem} {r : Result} (v : ItemV h x) (e : x.value? = some r) : RV h r := v.2 r e
theorem ItemV.mk' {x : CallableCallItem} (v1 : OptAddr h x.need?) (v2 : ∀ r, x.value? = some r → RV h r) :
    ItemV h x := ⟨v1, v2⟩
theorem BoundV.items {p : PreparedSequenceBuiltinInput} {sa : List PreparedSequenceBuiltinSuffixArg}
    (v : BoundV h (.ordinary p sa)) : RLV h p.items := v.1
/-- The fold's counted view is valid with the prepared items it is derived from. -/
theorem BoundV.iteration {p : PreparedSequenceBuiltinInput} {sa : List PreparedSequenceBuiltinSuffixArg}
    (v : BoundV h (.ordinary p sa)) : CRLV h p.iterationItems :=
  CRLV.ones v.1
theorem BoundV.suffix {p : PreparedSequenceBuiltinInput} {sa : List PreparedSequenceBuiltinSuffixArg}
    (v : BoundV h (.ordinary p sa)) : SuffixLV h sa := v.2
theorem BoundV.view {a : Nat} (v : BoundV h (.argumentView a)) : a < h.size := v
theorem BoundV.slice {slice : List Nat} {sa : List PreparedSequenceBuiltinSuffixArg}
    (v : BoundV h (.retainedSlice slice sa)) : ValidAddresses h slice := v.1
theorem BoundV.sliceSuffix {slice : List Nat} {sa : List PreparedSequenceBuiltinSuffixArg}
    (v : BoundV h (.retainedSlice slice sa)) : SuffixLV h sa := v.2
theorem BoundV.pending {candidates : List (Nat × Nat)} {sa : List PreparedSequenceBuiltinSuffixArg}
    (v : BoundV h (.pendingCandidates candidates sa)) : CandV h candidates := v.1
theorem BoundV.pendingSuffix {candidates : List (Nat × Nat)} {sa : List PreparedSequenceBuiltinSuffixArg}
    (v : BoundV h (.pendingCandidates candidates sa)) : SuffixLV h sa := v.2
theorem SuffixLV.nil' : SuffixLV h [] := fun _ m => by cases m
theorem SuffixLV.cons' {x : PreparedSequenceBuiltinSuffixArg} {xs : List PreparedSequenceBuiltinSuffixArg}
    (v : SuffixV h x) (vs : SuffixLV h xs) : SuffixLV h (x :: xs) := by
  intro y m
  rcases List.mem_cons.mp m with rfl | m
  · exact v
  · exact vs y m
theorem SuffixLV.getElem? {xs : List PreparedSequenceBuiltinSuffixArg} {i : Nat}
    {x : PreparedSequenceBuiltinSuffixArg} (v : SuffixLV h xs) (e : xs[i]? = some x) : SuffixV h x :=
  v x (List.mem_of_getElem? e)
theorem SuffixV.need {a : Nat} (v : SuffixV h (.needAlgorithm a)) : a < h.size := v
theorem SuffixV.value {r : Result} (v : SuffixV h (.value r)) : RV h r := v
theorem SuffixV.deferred {item : CallableCallItem} (v : SuffixV h (.deferred item)) : ItemV h item := v
theorem OptRLV.some' {xs : List Result} (v : OptRLV h (some xs)) : RLV h xs := v xs rfl
theorem OptRLV.nothing : OptRLV h none := fun _ e => by cases e
theorem OptRLV.of_rlv {xs : List Result} (v : RLV h xs) : OptRLV h (some xs) := fun _ e => by cases e; exact v
theorem OriginV.cell' {a : Nat} (v : a < h.size) : OriginV h (.cell a) := v
theorem OriginV.written' {e : Expr} {c : EvalCtx} (v : ValidCtx h c) : OriginV h (.written e c) := v
theorem OriginV.none' : OriginV h .none := trivial
theorem OriginV.bound' {o : Algorithm} {p : PropDef} : OriginV h (.bound o p) := trivial
theorem CRLV.map_ready {xs : List Result} (v : RLV h xs) :
    CRLV h (xs.map fun value => (value, Result.valueCount value)) := by
  intro p m
  obtain ⟨x, mx, rfl⟩ := List.mem_map.mp m
  exact v x mx
end Aux

attribute [vt_lemmas] PreparedV.counted' PreparedV.slots PreparedV.mk' RAV.need RAV.mk ItemV.need
  ItemV.value ItemV.mk' SuffixLV.nil'
  SuffixLV.cons' SuffixLV.getElem? SuffixV.need SuffixV.value SuffixV.deferred OptRLV.some' OptRLV.nothing OptRLV.of_rlv
  OriginV.cell' OriginV.written' OriginV.none' OriginV.bound' CRLV.map_ready
-- The components of a binding's alternative are FORWARD facts only: once the consumer's `match` has
-- split a binding, its hypothesis names the alternative (`BoundV h (.ordinary p sa)`, …) and the leaf's
-- forward saturation adds every component. As backward lemmas their conclusions (`SuffixLV h sa`,
-- `a < h.size`, …) would match every such goal and loop through the alternative's introduction.
attribute [vt_fwd] PreparedV.counted' PreparedV.slots RAV.need ItemV.need ItemV.value BoundV.items
  BoundV.iteration BoundV.suffix BoundV.view BoundV.slice BoundV.sliceSuffix BoundV.pending BoundV.pendingSuffix
  SuffixLV.getElem? SuffixV.deferred OptRLV.some'

theorem RALV.map_need {h : Array NeedCell} {α : Type} {xs : List α} {f : α → ResolvedArgumentAlgorithm}
    (v : ∀ x ∈ xs, OptAddr h (f x).need?) : RALV h (xs.map f) := by
  intro y m
  obtain ⟨x, mx, rfl⟩ := List.mem_map.mp m
  exact v x mx

theorem GotV.susp_map {st : EvalState} {h : Array NeedCell} (v : GotV st h) {i : Nat} {src : Expr}
    {caller : EvalCtx} {vals : ValEnv}
    (e : Option.map NeedCell.suspension st.needs[i]? = some (.expression src caller vals)) :
    ValidCtx h caller := by
  cases hc : st.needs[i]? with
  | none => rw [hc] at e; cases e
  | some c =>
    rw [hc] at e
    simp only [Option.map_some, Option.some.injEq] at e
    exact (v.cell hc).expr_ctx e

attribute [vt_lemmas] RALV.map_need GotV.susp_map
attribute [vt_fwd] GotV.susp_map

/-! ## The bodies' local loops (generalized over the precondition) -/

/-- Cells with no written slot — a retained collector's slice, a loop round's fresh Ready cells —
    are a valid sourced supply. -/
theorem validSourced_retained {h : Array NeedCell} {slice : List Nat} (v : ValidAddresses h slice) :
    ValidSourced h (retainedSourced slice) := by
  intro x m
  obtain ⟨a, ma, rfl⟩ := List.mem_map.mp m
  exact v a ma

attribute [vt_lemmas] validSourced_retained

section Loops
variable {rec : EvalRec} (hrec : RecSound rec)
include hrec

theorem outputRowsCollect_spec (rowCtx : EvalCtx) (env : ValEnv) : ∀ (rows : List Expr) {P : Array NeedCell → Prop}
    (_hP : HMono P) (acc : List Result) (emitted : Nat)
    (_hreq : ∀ h, P h → ValidCtx h rowCtx ∧ VEV h env ∧ RLV h acc),
    SoundI P (EvalBody.evalOutputRowsPreparedCore.collect rec rowCtx env rows acc emitted)
      (fun p h => PreparedV h p) := by
  intro rows
  induction rows with
  | nil => intro P hP acc emitted hreq; unfold EvalBody.evalOutputRowsPreparedCore.collect; vt_tac
  | cons e rest ih => intro P hP acc emitted hreq; unfold EvalBody.evalOutputRowsPreparedCore.collect; vt_tac

theorem explicitRowsCollect_spec (rowCtx : EvalCtx) (env : ValEnv) : ∀ (rows : List Expr) {P : Array NeedCell → Prop}
    (_hP : HMono P) (acc : List Result) (_hreq : ∀ h, P h → ValidCtx h rowCtx ∧ VEV h env ∧ RLV h acc),
    SoundI P (EvalBody.evalExplicitSequenceValueRowSlots.collect rec rowCtx env rows acc)
      (fun xs h => RLV h xs) := by
  intro rows
  induction rows with
  | nil => intro P hP acc hreq; unfold EvalBody.evalExplicitSequenceValueRowSlots.collect; vt_tac
  | cons e rest ih => intro P hP acc hreq; unfold EvalBody.evalExplicitSequenceValueRowSlots.collect; vt_tac

theorem listLiteralCollect_spec (ctx : EvalCtx) (env : ValEnv) : ∀ (elements : List Expr) {P : Array NeedCell → Prop}
    (_hP : HMono P) (acc : List Result) (_hreq : ∀ h, P h → ValidCtx h ctx ∧ VEV h env ∧ RLV h acc),
    SoundI P (EvalBody.evalListLiteralCounted.collect rec ctx env elements acc) (fun xs h => RLV h xs) := by
  intro elements
  induction elements with
  | nil => intro P hP acc hreq; unfold EvalBody.evalListLiteralCounted.collect; vt_tac
  | cons e rest ih => intro P hP acc hreq; unfold EvalBody.evalListLiteralCounted.collect; vt_tac

theorem sequenceConstructLoop_spec (ctx : EvalCtx) (env : ValEnv) : ∀ (leaves : List Expr) {P : Array NeedCell → Prop}
    (_hP : HMono P) (items : List Result) (_hreq : ∀ h, P h → ValidCtx h ctx ∧ VEV h env ∧ RLV h items),
    SoundI P (EvalBody.evalSequenceConstructCounted.loop rec ctx env leaves items) (fun r h => CRV h r) := by
  intro leaves
  induction leaves with
  | nil => intro P hP items hreq; unfold EvalBody.evalSequenceConstructCounted.loop; vt_tac
  | cons e rest ih => intro P hP items hreq; unfold EvalBody.evalSequenceConstructCounted.loop; vt_tac

theorem prepareControls_spec (b : Builtin) (ctx : EvalCtx) (env : ValEnv) :
    ∀ (descriptors : List SequenceBuiltinSuffixArgDescriptor) {P : Array NeedCell → Prop} (_hP : HMono P)
      (items : List CallableCallItem) (_hreq : ∀ h, P h → ValidCtx h ctx ∧ VEV h env ∧ ItemLV h items),
    SoundI P (EvalBody.bindSequenceBuiltinArguments.prepareControls rec b ctx env descriptors items)
      (fun xs h => SuffixLV h xs) := by
  intro descriptors
  induction descriptors with
  | nil =>
    intro P hP items hreq
    cases items <;> (unfold EvalBody.bindSequenceBuiltinArguments.prepareControls; vt_tac)
  | cons d rest ih =>
    intro P hP items hreq
    cases items <;> (unfold EvalBody.bindSequenceBuiltinArguments.prepareControls; vt_tac)

omit hrec in
theorem reduceChain_spec (stepAlg : Algorithm) (ctx : EvalCtx) (env : ValEnv) :
    ∀ (items : List CountedResult) {P : Array NeedCell → Prop} (_hP : HMono P) (accumulator : Nat)
      (_hreq : ∀ h, P h → ValidCtx h ctx ∧ VEV h env ∧ CRLV h items ∧ accumulator < h.size),
    SoundI P (EvalBody.evalReduceCounted.chain stepAlg ctx env accumulator items) (fun a h => a < h.size) := by
  intro items
  induction items with
  | nil => intro P hP accumulator hreq; unfold EvalBody.evalReduceCounted.chain; vt_tac
  | cons i rest ih => intro P hP accumulator hreq; unfold EvalBody.evalReduceCounted.chain; vt_tac

theorem filterLoop_spec (predicateAlg : Algorithm) (ctx : EvalCtx) (env : ValEnv) :
    ∀ (items : List CountedResult) {P : Array NeedCell → Prop} (_hP : HMono P) (index : Nat)
      (_hreq : ∀ h, P h → ValidCtx h ctx ∧ VEV h env ∧ CRLV h items),
    SoundI P (EvalBody.evalFilterCounted.filterLoop rec predicateAlg ctx env index items) (fun xs h => RLV h xs) := by
  intro items
  induction items with
  | nil => intro P hP index hreq; unfold EvalBody.evalFilterCounted.filterLoop; vt_tac
  | cons i rest ih => intro P hP index hreq; unfold EvalBody.evalFilterCounted.filterLoop; vt_tac

theorem mapLoop_spec (transformAlg : Algorithm) (ctx : EvalCtx) (env : ValEnv) :
    ∀ (items : List CountedResult) {P : Array NeedCell → Prop} (_hP : HMono P)
      (_hreq : ∀ h, P h → ValidCtx h ctx ∧ VEV h env ∧ CRLV h items),
    SoundI P (EvalBody.evalMapCounted.mapLoop rec transformAlg ctx env items) (fun xs h => RLV h xs) := by
  intro items
  induction items with
  | nil => intro P hP hreq; unfold EvalBody.evalMapCounted.mapLoop; vt_tac
  | cons i rest ih => intro P hP hreq; unfold EvalBody.evalMapCounted.mapLoop; vt_tac

theorem repeatLoop_spec (ctx : EvalCtx) (env : ValEnv) (step : ResolvedArgumentAlgorithm) (stepName : String) :
    ∀ (remaining : Nat) {P : Array NeedCell → Prop} (_hP : HMono P) (cells : List NeedSupply.Sourced)
      (_hreq : ∀ h, P h → ValidCtx h ctx ∧ VEV h env ∧ RAV h step ∧ ValidSourced h cells),
    SoundI P (EvalBody.applyBuiltinCounted.repeatLoop rec ctx env step stepName remaining cells)
      (fun xs h => ValidSourced h xs) := by
  intro remaining
  induction remaining with
  | zero => intro P hP cells hreq; unfold EvalBody.applyBuiltinCounted.repeatLoop; vt_tac
  | succ k ih => intro P hP cells hreq; unfold EvalBody.applyBuiltinCounted.repeatLoop; vt_tac

end Loops

/-- The loop contracts at a call site (the procedure supplies `HMono` and the requirement). -/
theorem outputRowsCollect_app {rec : EvalRec} (hrec : RecSound rec) {rowCtx : EvalCtx} {env : ValEnv}
    {rows : List Expr} {P : Array NeedCell → Prop} {acc : List Result} {emitted : Nat}
    (hreq : ∀ h, P h → ValidCtx h rowCtx ∧ VEV h env ∧ RLV h acc) :
    SoundI P (EvalBody.evalOutputRowsPreparedCore.collect rec rowCtx env rows acc emitted) (fun p h => PreparedV h p) :=
  fun hP => outputRowsCollect_spec hrec rowCtx env rows hP acc emitted hreq hP
theorem explicitRowsCollect_app {rec : EvalRec} (hrec : RecSound rec) {rowCtx : EvalCtx} {env : ValEnv}
    {rows : List Expr} {P : Array NeedCell → Prop} {acc : List Result}
    (hreq : ∀ h, P h → ValidCtx h rowCtx ∧ VEV h env ∧ RLV h acc) :
    SoundI P (EvalBody.evalExplicitSequenceValueRowSlots.collect rec rowCtx env rows acc) (fun xs h => RLV h xs) :=
  fun hP => explicitRowsCollect_spec hrec rowCtx env rows hP acc hreq hP
theorem listLiteralCollect_app {rec : EvalRec} (hrec : RecSound rec) {ctx : EvalCtx} {env : ValEnv}
    {elements : List Expr} {P : Array NeedCell → Prop} {acc : List Result}
    (hreq : ∀ h, P h → ValidCtx h ctx ∧ VEV h env ∧ RLV h acc) :
    SoundI P (EvalBody.evalListLiteralCounted.collect rec ctx env elements acc) (fun xs h => RLV h xs) :=
  fun hP => listLiteralCollect_spec hrec ctx env elements hP acc hreq hP
theorem sequenceConstructLoop_app {rec : EvalRec} (hrec : RecSound rec) {ctx : EvalCtx} {env : ValEnv}
    {leaves : List Expr} {P : Array NeedCell → Prop} {items : List Result}
    (hreq : ∀ h, P h → ValidCtx h ctx ∧ VEV h env ∧ RLV h items) :
    SoundI P (EvalBody.evalSequenceConstructCounted.loop rec ctx env leaves items) (fun r h => CRV h r) :=
  fun hP => sequenceConstructLoop_spec hrec ctx env leaves hP items hreq hP
theorem prepareControls_app {rec : EvalRec} (hrec : RecSound rec) {b : Builtin} {ctx : EvalCtx} {env : ValEnv}
    {descriptors : List SequenceBuiltinSuffixArgDescriptor} {P : Array NeedCell → Prop} {items : List CallableCallItem}
    (hreq : ∀ h, P h → ValidCtx h ctx ∧ VEV h env ∧ ItemLV h items) :
    SoundI P (EvalBody.bindSequenceBuiltinArguments.prepareControls rec b ctx env descriptors items)
      (fun xs h => SuffixLV h xs) :=
  fun hP => prepareControls_spec hrec b ctx env descriptors hP items hreq hP
theorem reduceChain_app {stepAlg : Algorithm} {ctx : EvalCtx} {env : ValEnv}
    {items : List CountedResult} {P : Array NeedCell → Prop} {accumulator : Nat}
    (hreq : ∀ h, P h → ValidCtx h ctx ∧ VEV h env ∧ CRLV h items ∧ accumulator < h.size) :
    SoundI P (EvalBody.evalReduceCounted.chain stepAlg ctx env accumulator items) (fun a h => a < h.size) :=
  fun hP => reduceChain_spec stepAlg ctx env items hP accumulator hreq hP
theorem filterLoop_app {rec : EvalRec} (hrec : RecSound rec) {predicateAlg : Algorithm} {ctx : EvalCtx}
    {env : ValEnv} {items : List CountedResult} {P : Array NeedCell → Prop} {index : Nat}
    (hreq : ∀ h, P h → ValidCtx h ctx ∧ VEV h env ∧ CRLV h items) :
    SoundI P (EvalBody.evalFilterCounted.filterLoop rec predicateAlg ctx env index items) (fun xs h => RLV h xs) :=
  fun hP => filterLoop_spec hrec predicateAlg ctx env items hP index hreq hP
theorem mapLoop_app {rec : EvalRec} (hrec : RecSound rec) {transformAlg : Algorithm} {ctx : EvalCtx}
    {env : ValEnv} {items : List CountedResult} {P : Array NeedCell → Prop}
    (hreq : ∀ h, P h → ValidCtx h ctx ∧ VEV h env ∧ CRLV h items) :
    SoundI P (EvalBody.evalMapCounted.mapLoop rec transformAlg ctx env items) (fun xs h => RLV h xs) :=
  fun hP => mapLoop_spec hrec transformAlg ctx env items hP hreq hP
theorem repeatLoop_app {rec : EvalRec} (hrec : RecSound rec) {ctx : EvalCtx} {env : ValEnv}
    {step : ResolvedArgumentAlgorithm} {stepName : String} {remaining : Nat} {P : Array NeedCell → Prop}
    {cells : List NeedSupply.Sourced} (hreq : ∀ h, P h → ValidCtx h ctx ∧ VEV h env ∧ RAV h step ∧ ValidSourced h cells) :
    SoundI P (EvalBody.applyBuiltinCounted.repeatLoop rec ctx env step stepName remaining cells)
      (fun xs h => ValidSourced h xs) :=
  fun hP => repeatLoop_spec hrec ctx env step stepName remaining hP cells hreq hP

attribute [vt_spec] outputRowsCollect_app explicitRowsCollect_app listLiteralCollect_app
  sequenceConstructLoop_app prepareControls_app reduceChain_app filterLoop_app mapLoop_app repeatLoop_app

/-- The bare read at a VALUE terminal (OD-E, M4★): one evaluator call per terminal kind, each with the
    terminal's own context and environment. -/
theorem terminalAccess_spec {rec : EvalRec} (hrec : RecSound rec) (t : AliasTerminal) (ctx : EvalCtx)
    (env : ValEnv) {P : Array NeedCell → Prop} (_hP : HMono P) (hreq : ∀ h, P h → ValidCtx h ctx ∧ VEV h env) :
    SoundI P (EvalBody.terminalAccess rec t ctx env) (fun r h => CRV h r) := by
  cases t <;> (unfold EvalBody.terminalAccess; vt_tac)

theorem terminalAccess_app {rec : EvalRec} (hrec : RecSound rec) {t : AliasTerminal} {ctx : EvalCtx}
    {env : ValEnv} {P : Array NeedCell → Prop} (hreq : ∀ h, P h → ValidCtx h ctx ∧ VEV h env) :
    SoundI P (EvalBody.terminalAccess rec t ctx env) (fun r h => CRV h r) :=
  fun hP => terminalAccess_spec hrec t ctx env hP hreq hP

attribute [vt_spec] terminalAccess_app

/-- A source of a pattern level holds only supplied cells. -/
theorem needSourceAt_items_mem {α : Type} (collector? : Option Nat) (extra : Nat) (cells : List α) (index : Nat) :
    ∀ x ∈ (needSourceAt collector? extra cells index).items, x ∈ cells := by
  intro x m
  unfold needSourceAt at m
  split at m
  · exact List.mem_of_mem_drop (List.mem_of_mem_take m)
  · split at m
    · rename_i cell hcell
      simp only [NeedSource.items, List.mem_singleton] at m
      subst m
      exact List.mem_of_getElem? hcell
    · cases m

/-- WHAT AN UNPACKED ARGUMENT VIEW BINDS ITS TARGETS FROM IS VALID (issue #207): every value
    `viewTargetValues` allocates mentions only the view's positions — one as a deferred item, or a
    collector's slice of them as one list. -/
theorem viewTargetValues_valid {h : Array NeedCell} {positions : List Nat} (v : ValidAddresses h positions)
    (targets : List NeedPattern) : CRLV h (viewTargetValues targets positions) := by
  intro x m
  unfold viewTargetValues needLevelSources at m
  obtain ⟨source, ms, hx⟩ := List.mem_filterMap.mp m
  obtain ⟨i, _, rfl⟩ := List.mem_map.mp ms
  have hitems := needSourceAt_items_mem
    (List.findIdx? NeedPattern.isCollecting targets)
    ((positions.map Result.deferred).length + 1 - targets.length) (positions.map Result.deferred) i
  have hdef : ∀ y, y ∈ positions.map Result.deferred → RV h y := by
    intro y my
    obtain ⟨c, mc, rfl⟩ := List.mem_map.mp my
    exact RV.deferred (v c mc)
  cases hs : needSourceAt (List.findIdx? NeedPattern.isCollecting targets)
      ((positions.map Result.deferred).length + 1 - targets.length) (positions.map Result.deferred) i with
  | cell item =>
    rw [hs] at hx hitems
    cases hx
    exact hdef item (hitems item (by simp [NeedSource.items]))
  | collector slice =>
    rw [hs] at hx hitems
    cases hx
    exact RV.list (fun y my => hdef y (hitems y (by simpa [NeedSource.items] using my)))
  | missing =>
    rw [hs] at hx
    cases hx

attribute [vt_lemmas] viewTargetValues_valid

/-- The unpacking of an argument view (`EvalBody.unpackedHead`, issue #207): from valid supplied
    cells, a valid supply — the cells themselves, or the Ready cells of the view's positions. -/
theorem unpackedHead_spec {rec : EvalRec} (hrec : RecSound rec) (patterns : List NeedPattern) (cells : List Nat)
    {P : Array NeedCell → Prop} (_hP : HMono P) (hreq : ∀ h, P h → ValidAddresses h cells) :
    SoundI P (EvalBody.unpackedHead rec patterns cells) (fun r h => ValidAddresses h r.2) := by
  unfold EvalBody.unpackedHead needCardinalityGate NeedBinder.cardinalityGate
  vt_tac

theorem unpackedHead_app {rec : EvalRec} (hrec : RecSound rec) {patterns : List NeedPattern} {cells : List Nat}
    {P : Array NeedCell → Prop} (hreq : ∀ h, P h → ValidAddresses h cells) :
    SoundI P (EvalBody.unpackedHead rec patterns cells) (fun r h => ValidAddresses h r.2) :=
  fun hP => unpackedHead_spec hrec patterns cells hP hreq hP

attribute [vt_spec] unpackedHead_app

/-- The head binder of the ordinary call and the loop step (`EvalBody.bindUserHead`): from valid
    supplied cells, a valid callee need environment. -/
theorem bindUserHead_spec {rec : EvalRec} (hrec : RecSound rec) (patterns : List NeedPattern) (cells : List Nat)
    {P : Array NeedCell → Prop} (_hP : HMono P) (hreq : ∀ h, P h → ValidAddresses h cells) :
    SoundI P (EvalBody.bindUserHead rec patterns cells) (fun r h => OptEnvValid r h) := by
  unfold EvalBody.bindUserHead
  vt_tac

theorem bindUserHead_app {rec : EvalRec} (hrec : RecSound rec) {patterns : List NeedPattern} {cells : List Nat}
    {P : Array NeedCell → Prop} (hreq : ∀ h, P h → ValidAddresses h cells) :
    SoundI P (EvalBody.bindUserHead rec patterns cells) (fun r h => OptEnvValid r h) :=
  fun hP => bindUserHead_spec hrec patterns cells hP hreq hP

attribute [vt_spec] bindUserHead_app

theorem RALV.head' {h : Array NeedCell} {x : ResolvedArgumentAlgorithm} {xs : List ResolvedArgumentAlgorithm}
    (v : RALV h (x :: xs)) : RAV h x := v x List.mem_cons_self
theorem RALV.tail' {h : Array NeedCell} {x : ResolvedArgumentAlgorithm} {xs : List ResolvedArgumentAlgorithm}
    (v : RALV h (x :: xs)) : RALV h xs := fun y m => v y (List.mem_cons_of_mem _ m)
attribute [vt_lemmas] RALV.head' RALV.tail'
attribute [vt_fwd] RALV.head' RALV.tail'

theorem GotV.cache_lookup {st : EvalState} {h : Array NeedCell} (v : GotV st h) {key : ZeroArgPropertyCacheKey}
    {c : CountedResult} (e : ZeroArgPropertyCache.lookup st.zeroArgPropertyCache key = some c) : CRV h c := by
  have : ∀ (cache : ZeroArgPropertyCache), (∀ p ∈ cache, CRV st.needs p.2) →
      ZeroArgPropertyCache.lookup cache key = some c → CRV st.needs c := by
    intro cache
    induction cache with
    | nil => intro _ e; simp [ZeroArgPropertyCache.lookup] at e
    | cons p rest ih =>
      intro hv e
      obtain ⟨k, w⟩ := p
      simp only [ZeroArgPropertyCache.lookup] at e
      split at e
      · cases e; exact hv _ List.mem_cons_self
      · exact ih (fun q m => hv q (List.mem_cons_of_mem _ m)) e
  exact CRV.mono v.2 (this _ v.1.cache e)
attribute [vt_lemmas] GotV.cache_lookup
attribute [vt_fwd] GotV.cache_lookup

theorem set_run' (t s : EvalState) : (MonadStateOf.set t : EvalM PUnit).runState s = (.ok ⟨⟩, t) := rfl

theorem zeroArgPropertyCalc_spec {rec : EvalRec} (hrec : RecSound rec) {P : Array NeedCell → Prop}
    {request : ZeroArgPropertyRequest} {a : Algorithm} {ctx : EvalCtx} {env : ValEnv}
    (hreq : ∀ h, P h → ValidCtx h ctx ∧ VEV h env) :
    SoundI P (EvalBody.zeroArgPropertyCalculation rec request a ctx env) (fun r h => CRV h r) := by
  unfold EvalBody.zeroArgPropertyCalculation EvalBody.evalPropertyDemandCounted EvalBody.evalNeedUserSupplyOutput
  vt_tac

theorem RLV.of_eq {h : Array NeedCell} {xs ys : List Result} (v : RLV h xs) (e : xs = ys) : RLV h ys := e ▸ v
theorem SuffixLV.of_eq {h : Array NeedCell} {xs ys : List PreparedSequenceBuiltinSuffixArg} (v : SuffixLV h xs)
    (e : xs = ys) : SuffixLV h ys := e ▸ v
theorem SuffixLV.drop' {h : Array NeedCell} {xs : List PreparedSequenceBuiltinSuffixArg} (v : SuffixLV h xs)
    (n : Nat) : SuffixLV h (xs.drop n) := fun x m => v x (List.mem_of_mem_drop m)
theorem SuffixLV.head' {h : Array NeedCell} {x : PreparedSequenceBuiltinSuffixArg}
    {xs : List PreparedSequenceBuiltinSuffixArg} (v : SuffixLV h (x :: xs)) : SuffixV h x := v x List.mem_cons_self
theorem SuffixLV.tail' {h : Array NeedCell} {x : PreparedSequenceBuiltinSuffixArg}
    {xs : List PreparedSequenceBuiltinSuffixArg} (v : SuffixLV h (x :: xs)) : SuffixLV h xs :=
  fun y m => v y (List.mem_cons_of_mem _ m)
theorem SuffixLV.drop_eq {h : Array NeedCell} {xs ys : List PreparedSequenceBuiltinSuffixArg} {n : Nat}
    (v : SuffixLV h xs) (e : xs.drop n = ys) : SuffixLV h ys := e ▸ SuffixLV.drop' v n
theorem RLV.head_eq {h : Array NeedCell} {xs ys : List Result} {x : Result} (v : RLV h xs) (e : xs = x :: ys) :
    RV h x := (e ▸ v) x List.mem_cons_self
attribute [vt_lemmas] RLV.of_eq SuffixLV.of_eq SuffixLV.drop' SuffixLV.head' SuffixLV.tail' SuffixLV.drop_eq RLV.head_eq
attribute [vt_fwd] RLV.of_eq SuffixLV.drop_eq SuffixLV.head' SuffixLV.tail' RLV.head_eq

/-! ## The bodies -/

theorem EvalBody.whileLoop_sound (rec : EvalRec) (hrec : RecSound rec) (step : ResolvedArgumentAlgorithm) (ctx : EvalCtx) (env : ValEnv) (stepName : String) (cells : List NeedSupply.Sourced) :
    SoundI (CallPre (.whileLoop step ctx env stepName cells)) (EvalBody.whileLoop rec step ctx env stepName cells) (CallPost (.whileLoop step ctx env stepName cells)) := by
  unfold EvalBody.whileLoop; vt_tac

theorem EvalBody.aliasStepIsRuntime_sound (rec : EvalRec) (hrec : RecSound rec) (step : Algorithm) (target : Expr) (ctx : EvalCtx) (visited : List AliasChaseKey) :
    SoundI (CallPre (.aliasStepIsRuntime step target ctx visited)) (EvalBody.aliasStepIsRuntime rec step target ctx visited) (CallPost (.aliasStepIsRuntime step target ctx visited)) := by
  unfold EvalBody.aliasStepIsRuntime; vt_tac

theorem EvalBody.aliasValue_sound (rec : EvalRec) (hrec : RecSound rec) (wired : Algorithm) (ctx : EvalCtx) (env : ValEnv) :
    SoundI (CallPre (.aliasValue wired ctx env)) (EvalBody.aliasValue rec wired ctx env) (CallPost (.aliasValue wired ctx env)) := by
  unfold EvalBody.aliasValue; vt_tac

theorem EvalBody.resolveAliasChase_sound (rec : EvalRec) (hrec : RecSound rec) (followCarriers projectRuntime : Bool) (a : Algorithm) (ctx : EvalCtx) (visited : List AliasChaseKey) (last : Option (Algorithm × PropDef)) :
    SoundI (CallPre (.resolveAliasChase followCarriers projectRuntime a ctx visited last)) (EvalBody.resolveAliasChase rec followCarriers projectRuntime a ctx visited last) (CallPost (.resolveAliasChase followCarriers projectRuntime a ctx visited last)) := by
  unfold EvalBody.resolveAliasChase; vt_tac

theorem EvalBody.resolveAliasTarget_sound (rec : EvalRec) (hrec : RecSound rec) (a : Algorithm) (ctx : EvalCtx) :
    SoundI (CallPre (.resolveAliasTarget a ctx)) (EvalBody.resolveAliasTarget rec a ctx) (CallPost (.resolveAliasTarget a ctx)) := by
  unfold EvalBody.resolveAliasTarget; vt_tac

theorem EvalBody.resolveAliasStructure_sound (rec : EvalRec) (hrec : RecSound rec) (a : Algorithm) (ctx : EvalCtx) :
    SoundI (CallPre (.resolveAliasStructure a ctx)) (EvalBody.resolveAliasStructure rec a ctx) (CallPost (.resolveAliasStructure a ctx)) := by
  unfold EvalBody.resolveAliasStructure; vt_tac

theorem EvalBody.aliasOriginBinding?_sound (rec : EvalRec) (hrec : RecSound rec) (a : Algorithm) (ctx : EvalCtx) :
    SoundI (CallPre (.aliasOriginBinding? a ctx)) (EvalBody.aliasOriginBinding? rec a ctx) (CallPost (.aliasOriginBinding? a ctx)) := by
  unfold EvalBody.aliasOriginBinding?; vt_tac

theorem EvalBody.resolveAliasValueTarget_sound (rec : EvalRec) (hrec : RecSound rec) (a : Algorithm) (ctx : EvalCtx) :
    SoundI (CallPre (.resolveAliasValueTarget a ctx)) (EvalBody.resolveAliasValueTarget rec a ctx) (CallPost (.resolveAliasValueTarget a ctx)) := by
  unfold EvalBody.resolveAliasValueTarget; vt_tac

theorem EvalBody.lookupLexicalProperty_sound (rec : EvalRec) (hrec : RecSound rec) (a : Algorithm) (name : Ident) (ctx : EvalCtx) :
    SoundI (CallPre (.lookupLexicalProperty a name ctx)) (EvalBody.lookupLexicalProperty rec a name ctx) (CallPost (.lookupLexicalProperty a name ctx)) := by
  unfold EvalBody.lookupLexicalProperty; vt_tac

theorem EvalBody.lookupLexicalValueProperty_sound (rec : EvalRec) (hrec : RecSound rec) (a : Algorithm) (name : Ident) (ctx : EvalCtx) :
    SoundI (CallPre (.lookupLexicalValueProperty a name ctx)) (EvalBody.lookupLexicalValueProperty rec a name ctx) (CallPost (.lookupLexicalValueProperty a name ctx)) := by
  unfold EvalBody.lookupLexicalValueProperty; vt_tac

theorem EvalBody.needPlanNormalizeCallee_sound (rec : EvalRec) (hrec : RecSound rec) (callee : Algorithm) (ctx : EvalCtx) :
    SoundI (CallPre (.needPlanNormalizeCallee callee ctx)) (EvalBody.needPlanNormalizeCallee rec callee ctx) (CallPost (.needPlanNormalizeCallee callee ctx)) := by
  unfold EvalBody.needPlanNormalizeCallee; vt_tac

theorem EvalBody.resolveAlg_sound (rec : EvalRec) (hrec : RecSound rec) (e : Expr) (ctx : EvalCtx) :
    SoundI (CallPre (.resolveAlg e ctx)) (EvalBody.resolveAlg rec e ctx) (CallPost (.resolveAlg e ctx)) := by
  unfold EvalBody.resolveAlg; vt_tac

theorem EvalBody.projectNeedCallable_sound (rec : EvalRec) (hrec : RecSound rec) (address : Nat) :
    SoundI (CallPre (.projectNeedCallable address)) (EvalBody.projectNeedCallable rec address) (CallPost (.projectNeedCallable address)) := by
  unfold EvalBody.projectNeedCallable; vt_tac

theorem EvalBody.projectNeedWrittenAt_sound (rec : EvalRec) (hrec : RecSound rec) (address : Nat) (source : Expr) (caller : EvalCtx) :
    SoundI (CallPre (.projectNeedWrittenAt address source caller)) (EvalBody.projectNeedWrittenAt rec address source caller) (CallPost (.projectNeedWrittenAt address source caller)) := by
  unfold EvalBody.projectNeedWrittenAt; vt_tac

theorem EvalBody.linkCallable_sound (rec : EvalRec) (hrec : RecSound rec) (address : Nat) :
    SoundI (CallPre (.linkCallable address)) (EvalBody.linkCallable rec address) (CallPost (.linkCallable address)) := by
  unfold EvalBody.linkCallable; vt_tac

theorem EvalBody.projectParameterCallable_sound (rec : EvalRec) (hrec : RecSound rec) (x : Ident) (ctx : EvalCtx) :
    SoundI (CallPre (.projectParameterCallable x ctx)) (EvalBody.projectParameterCallable rec x ctx) (CallPost (.projectParameterCallable x ctx)) := by
  unfold EvalBody.projectParameterCallable; vt_tac

theorem EvalBody.projectNeedWritten_sound (rec : EvalRec) (hrec : RecSound rec) (source : Expr) (caller : EvalCtx) :
    SoundI (CallPre (.projectNeedWritten source caller)) (EvalBody.projectNeedWritten rec source caller) (CallPost (.projectNeedWritten source caller)) := by
  unfold EvalBody.projectNeedWritten; vt_tac

theorem EvalBody.projectNeedStructuralMember_sound (rec : EvalRec) (hrec : RecSound rec) (source : Expr) (ctx : EvalCtx) :
    SoundI (CallPre (.projectNeedStructuralMember source ctx)) (EvalBody.projectNeedStructuralMember rec source ctx) (CallPost (.projectNeedStructuralMember source ctx)) := by
  unfold EvalBody.projectNeedStructuralMember; vt_tac

theorem EvalBody.resolveCalleeAlg_sound (rec : EvalRec) (hrec : RecSound rec) (f : Expr) (ctx : EvalCtx) :
    SoundI (CallPre (.resolveCalleeAlg f ctx)) (EvalBody.resolveCalleeAlg rec f ctx) (CallPost (.resolveCalleeAlg f ctx)) := by
  unfold EvalBody.resolveCalleeAlg; vt_tac

theorem EvalBody.expectPreparedSequenceBuiltinAlgorithmSuffixArg_sound (rec : EvalRec) (hrec : RecSound rec) (b : Builtin) (descriptors : List SequenceBuiltinSuffixArgDescriptor) (args : List PreparedSequenceBuiltinSuffixArg) (index : Nat) :
    SoundI (CallPre (.expectPreparedSequenceBuiltinAlgorithmSuffixArg b descriptors args index)) (EvalBody.expectPreparedSequenceBuiltinAlgorithmSuffixArg rec b descriptors args index) (CallPost (.expectPreparedSequenceBuiltinAlgorithmSuffixArg b descriptors args index)) := by
  unfold EvalBody.expectPreparedSequenceBuiltinAlgorithmSuffixArg; vt_tac

theorem EvalBody.resolveDotReceiver?_sound (rec : EvalRec) (hrec : RecSound rec) (e : Expr) (ctx : EvalCtx) :
    SoundI (CallPre (.resolveDotReceiver? e ctx)) (EvalBody.resolveDotReceiver? rec e ctx) (CallPost (.resolveDotReceiver? e ctx)) := by
  unfold EvalBody.resolveDotReceiver?; vt_tac

theorem EvalBody.resolveDotReceiver_sound (rec : EvalRec) (hrec : RecSound rec) (e : Expr) (ctx : EvalCtx) :
    SoundI (CallPre (.resolveDotReceiver e ctx)) (EvalBody.resolveDotReceiver rec e ctx) (CallPost (.resolveDotReceiver e ctx)) := by
  unfold EvalBody.resolveDotReceiver; vt_tac

theorem EvalBody.algorithmIntrinsicRoute_sound (rec : EvalRec) (hrec : RecSound rec) (receiver : Expr) (ctx : EvalCtx) :
    SoundI (CallPre (.algorithmIntrinsicRoute receiver ctx)) (EvalBody.algorithmIntrinsicRoute rec receiver ctx) (CallPost (.algorithmIntrinsicRoute receiver ctx)) := by
  unfold EvalBody.algorithmIntrinsicRoute; vt_tac

theorem EvalBody.demandNeedRecursive_sound (rec : EvalRec) (hrec : RecSound rec) (address : Nat) :
    SoundI (CallPre (.demandNeedRecursive address)) (EvalBody.demandNeedRecursive rec address) (CallPost (.demandNeedRecursive address)) := by
  unfold EvalBody.demandNeedRecursive; vt_tac

theorem EvalBody.evalSuppliedAt_sound (rec : EvalRec) (hrec : RecSound rec) (address : Nat) (e : Expr) (ctx : EvalCtx) (env : ValEnv) :
    SoundI (CallPre (.evalSuppliedAt address e ctx env)) (EvalBody.evalSuppliedAt rec address e ctx env) (CallPost (.evalSuppliedAt address e ctx env)) := by
  unfold EvalBody.evalSuppliedAt; vt_tac

theorem EvalBody.linkValue_sound (rec : EvalRec) (hrec : RecSound rec) (address : Nat) :
    SoundI (CallPre (.linkValue address)) (EvalBody.linkValue rec address) (CallPost (.linkValue address)) := by
  unfold EvalBody.linkValue; vt_tac

theorem EvalBody.algorithmOfValue_sound (rec : EvalRec) (hrec : RecSound rec) (val : Result) (argsOpt : Option OutputBundle) (ctx : EvalCtx) (env : ValEnv) :
    SoundI (CallPre (.algorithmOfValue val argsOpt ctx env)) (EvalBody.algorithmOfValue rec val argsOpt ctx env) (CallPost (.algorithmOfValue val argsOpt ctx env)) := by
  unfold EvalBody.algorithmOfValue; vt_tac

theorem EvalBody.capturedCallee_sound (rec : EvalRec) (hrec : RecSound rec) (callee : Nat) :
    SoundI (CallPre (.capturedCallee callee)) (EvalBody.capturedCallee rec callee) (CallPost (.capturedCallee callee)) := by
  unfold EvalBody.capturedCallee; vt_tac

theorem EvalBody.referenceReceiverValue_sound (rec : EvalRec) (hrec : RecSound rec) (target : Expr) (targetAlg : Algorithm) (ctx : EvalCtx) (env : ValEnv) :
    SoundI (CallPre (.referenceReceiverValue target targetAlg ctx env)) (EvalBody.referenceReceiverValue rec target targetAlg ctx env) (CallPost (.referenceReceiverValue target targetAlg ctx env)) := by
  unfold EvalBody.referenceReceiverValue; vt_tac

theorem EvalBody.algorithmCalleeOf_sound (rec : EvalRec) (hrec : RecSound rec) (receiver : Expr) (ctx : EvalCtx) (env : ValEnv) :
    SoundI (CallPre (.algorithmCalleeOf receiver ctx env)) (EvalBody.algorithmCalleeOf rec receiver ctx env) (CallPost (.algorithmCalleeOf receiver ctx env)) := by
  unfold EvalBody.algorithmCalleeOf; vt_tac

theorem EvalBody.evalSuppliedCallCounted_crv (rec : EvalRec) (hrec : RecSound rec) (origin : CalleeOrigin) (callee : Algorithm) (cells : List NeedSupply.Sourced) (ctx : EvalCtx) (env : ValEnv) (calleeName : String) :
    SoundI (CallPre (.evalSuppliedCallCounted origin callee cells ctx env calleeName)) (EvalBody.evalSuppliedCallCounted rec origin callee cells ctx env calleeName) (fun r h => CRV h r) := by
  unfold EvalBody.evalSuppliedCallCounted; vt_tac

/-- The supplied-call dispatch forwards a builtin callee's VERDICT contract: a verdict callee is invoked as the
    builtin application over the supplied cells. -/
theorem EvalBody.evalSuppliedCallCounted_sound (rec : EvalRec) (hrec : RecSound rec) (origin : CalleeOrigin) (callee : Algorithm) (cells : List NeedSupply.Sourced) (ctx : EvalCtx) (env : ValEnv) (calleeName : String) :
    SoundI (CallPre (.evalSuppliedCallCounted origin callee cells ctx env calleeName)) (EvalBody.evalSuppliedCallCounted rec origin callee cells ctx env calleeName) (CallPost (.evalSuppliedCallCounted origin callee cells ctx env calleeName)) := by
  cases callee
  case builtin b =>
    refine SoundI.rec_call hrec (c := .applyBuiltinCounted b (cells.map fun (address, source?) =>
        ({ algorithm := Algorithm.ofExpr (.emptySequence 0), need? := some address, source? := source? } :
          ResolvedArgumentAlgorithm)) ctx env) (fun h ph => ?_)
    obtain ⟨_, hcells, hctx, henv⟩ := ph
    refine ⟨RALV.map_need (fun p mp => ?_), hctx, henv⟩
    obtain ⟨address, src⟩ := p
    exact OptAddr.mk (hcells _ mp)
  all_goals
    exact SoundI.conseq (EvalBody.evalSuppliedCallCounted_crv rec hrec origin _ cells ctx env calleeName)
      (fun _ _ _ hx => ⟨hx, fun hc => False.elim hc⟩)

theorem EvalBody.evalNeedUserSupply_sound (rec : EvalRec) (hrec : RecSound rec) (callee : Algorithm) (cells : List Nat) (ctx : EvalCtx) (env : ValEnv) :
    SoundI (CallPre (.evalNeedUserSupply callee cells ctx env)) (EvalBody.evalNeedUserSupply rec callee cells ctx env) (CallPost (.evalNeedUserSupply callee cells ctx env)) := by
  unfold EvalBody.evalNeedUserSupply; vt_tac

theorem EvalBody.evalNeedFamilySupply_sound (rec : EvalRec) (hrec : RecSound rec) (callee : Algorithm) (cells : List Nat) (ctx : EvalCtx) (env : ValEnv) (calleeName : String) :
    SoundI (CallPre (.evalNeedFamilySupply callee cells ctx env calleeName)) (EvalBody.evalNeedFamilySupply rec callee cells ctx env calleeName) (CallPost (.evalNeedFamilySupply callee cells ctx env calleeName)) := by
  unfold EvalBody.evalNeedFamilySupply; vt_tac

theorem EvalBody.invokeNeed_sound (rec : EvalRec) (hrec : RecSound rec) (arg : ResolvedArgumentAlgorithm) :
    SoundI (CallPre (.invokeNeed arg)) (EvalBody.invokeNeed rec arg) (CallPost (.invokeNeed arg)) := by
  unfold EvalBody.invokeNeed; vt_tac

theorem EvalBody.argumentNeed_sound (rec : EvalRec) (hrec : RecSound rec) (arg : ResolvedArgumentAlgorithm) (ctx : EvalCtx) (env : ValEnv) :
    SoundI (CallPre (.argumentNeed arg ctx env)) (EvalBody.argumentNeed rec arg ctx env) (CallPost (.argumentNeed arg ctx env)) := by
  unfold EvalBody.argumentNeed; vt_tac

theorem EvalBody.runNeedStepSlots_sound (rec : EvalRec) (hrec : RecSound rec) (step : Algorithm) (ctx : EvalCtx) (env : ValEnv) (cells : List NeedSupply.Sourced) (stepName : String) :
    SoundI (CallPre (.runNeedStepSlots step ctx env cells stepName)) (EvalBody.runNeedStepSlots rec step ctx env cells stepName) (CallPost (.runNeedStepSlots step ctx env cells stepName)) := by
  unfold EvalBody.runNeedStepSlots EvalBody.runNeedStepWith; vt_tac

theorem EvalBody.runNeedWhileRound_sound (rec : EvalRec) (hrec : RecSound rec) (step : Algorithm) (ctx : EvalCtx) (env : ValEnv) (cells : List NeedSupply.Sourced) (stepName : String) :
    SoundI (CallPre (.runNeedWhileRound step ctx env cells stepName)) (EvalBody.runNeedWhileRound rec step ctx env cells stepName) (CallPost (.runNeedWhileRound step ctx env cells stepName)) := by
  unfold EvalBody.runNeedWhileRound EvalBody.runNeedStepWith; vt_tac

theorem EvalBody.evalAlgOutputSlots_sound (rec : EvalRec) (hrec : RecSound rec) (a : Algorithm) (ctx : EvalCtx) (env : ValEnv) :
    SoundI (CallPre (.evalAlgOutputSlots a ctx env)) (EvalBody.evalAlgOutputSlots rec a ctx env) (CallPost (.evalAlgOutputSlots a ctx env)) := by
  unfold EvalBody.evalAlgOutputSlots ActivatedBody.readRows; vt_tac

theorem EvalBody.formOutputRow_sound (rec : EvalRec) (hrec : RecSound rec) (ctx : EvalCtx) (env : ValEnv) (e : Expr) :
    SoundI (CallPre (.formOutputRow ctx env e)) (EvalBody.formOutputRow rec ctx env e) (CallPost (.formOutputRow ctx env e)) := by
  unfold EvalBody.formOutputRow; vt_tac

theorem EvalBody.whileVerdictSlots_sound (rec : EvalRec) (hrec : RecSound rec) (a : Algorithm) (ctx : EvalCtx) (env : ValEnv) :
    SoundI (CallPre (.whileVerdictSlots a ctx env)) (EvalBody.whileVerdictSlots rec a ctx env) (CallPost (.whileVerdictSlots a ctx env)) := by
  unfold EvalBody.whileVerdictSlots ActivatedBody.readRows; vt_tac

theorem EvalBody.evalAlgOutputPreparedCore_sound (rec : EvalRec) (hrec : RecSound rec) (a : Algorithm) (ctx : EvalCtx) (env : ValEnv) :
    SoundI (CallPre (.evalAlgOutputPreparedCore a ctx env)) (EvalBody.evalAlgOutputPreparedCore rec a ctx env) (CallPost (.evalAlgOutputPreparedCore a ctx env)) := by
  unfold EvalBody.evalAlgOutputPreparedCore; vt_tac

theorem EvalBody.evalOutputRowsPreparedCore_sound (rec : EvalRec) (hrec : RecSound rec) (rows : OutputBundle) (rowCtx : EvalCtx) (env : ValEnv) :
    SoundI (CallPre (.evalOutputRowsPreparedCore rows rowCtx env)) (EvalBody.evalOutputRowsPreparedCore rec rows rowCtx env) (CallPost (.evalOutputRowsPreparedCore rows rowCtx env)) := by
  unfold EvalBody.evalOutputRowsPreparedCore; vt_tac

theorem EvalBody.evalAlgOutputCountedCore_sound (rec : EvalRec) (hrec : RecSound rec) (a : Algorithm) (ctx : EvalCtx) (env : ValEnv) :
    SoundI (CallPre (.evalAlgOutputCountedCore a ctx env)) (EvalBody.evalAlgOutputCountedCore rec a ctx env) (CallPost (.evalAlgOutputCountedCore a ctx env)) := by
  unfold EvalBody.evalAlgOutputCountedCore; vt_tac

theorem EvalBody.evalZeroArgumentDemandOutputCounted_sound (rec : EvalRec) (hrec : RecSound rec) (a : Algorithm) (ctx : EvalCtx) (env : ValEnv) :
    SoundI (CallPre (.evalZeroArgumentDemandOutputCounted a ctx env)) (EvalBody.evalZeroArgumentDemandOutputCounted rec a ctx env) (CallPost (.evalZeroArgumentDemandOutputCounted a ctx env)) := by
  unfold EvalBody.evalZeroArgumentDemandOutputCounted; vt_tac

theorem EvalBody.evalArgumentValueCounted_sound (rec : EvalRec) (hrec : RecSound rec) (arg : ResolvedArgumentAlgorithm) (ctx : EvalCtx) (env : ValEnv) :
    SoundI (CallPre (.evalArgumentValueCounted arg ctx env)) (EvalBody.evalArgumentValueCounted rec arg ctx env) (CallPost (.evalArgumentValueCounted arg ctx env)) := by
  unfold EvalBody.evalArgumentValueCounted; vt_tac

theorem EvalBody.evalConditionalCallbackCallCounted_sound (rec : EvalRec) (hrec : RecSound rec) (callee : Algorithm) (args : List CountedResult) (ctx : EvalCtx) (env : ValEnv) (calleeName : String) :
    SoundI (CallPre (.evalConditionalCallbackCallCounted callee args ctx env calleeName)) (EvalBody.evalConditionalCallbackCallCounted rec callee args ctx env calleeName) (CallPost (.evalConditionalCallbackCallCounted callee args ctx env calleeName)) := by
  unfold EvalBody.evalConditionalCallbackCallCounted; vt_tac

theorem EvalBody.evalUserCallbackCallCounted_sound (rec : EvalRec) (hrec : RecSound rec) (callee : Algorithm) (args : List CountedResult) (ctx : EvalCtx) (env : ValEnv) :
    SoundI (CallPre (.evalUserCallbackCallCounted callee args ctx env)) (EvalBody.evalUserCallbackCallCounted rec callee args ctx env) (CallPost (.evalUserCallbackCallCounted callee args ctx env)) := by
  unfold EvalBody.evalUserCallbackCallCounted; vt_tac

theorem EvalBody.evalResolvedCallbackCallCounted_sound (rec : EvalRec) (hrec : RecSound rec) (callee : Algorithm) (args : List CountedResult) (ctx : EvalCtx) (env : ValEnv) (calleeName : String) :
    SoundI (CallPre (.evalResolvedCallbackCallCounted callee args ctx env calleeName)) (EvalBody.evalResolvedCallbackCallCounted rec callee args ctx env calleeName) (CallPost (.evalResolvedCallbackCallCounted callee args ctx env calleeName)) := by
  unfold EvalBody.evalResolvedCallbackCallCounted; vt_tac

theorem EvalBody.demandSequenceBuiltinCallItemValue_sound (rec : EvalRec) (hrec : RecSound rec) (item : CallableCallItem) (ctx : EvalCtx) (env : ValEnv) :
    SoundI (CallPre (.demandSequenceBuiltinCallItemValue item ctx env)) (EvalBody.demandSequenceBuiltinCallItemValue rec item ctx env) (CallPost (.demandSequenceBuiltinCallItemValue item ctx env)) := by
  unfold EvalBody.demandSequenceBuiltinCallItemValue; vt_tac

theorem staticReferenceTerminal_spec {rec : EvalRec} (hrec : RecSound rec) (owner : Algorithm) (reference : Expr) (ctx : EvalCtx)
    {P : Array NeedCell → Prop} (hreq : ∀ h, P h → ValidCtx h ctx) :
    SoundI P (EvalBody.staticReferenceTerminal rec owner reference ctx) (fun _ _ => True) := by
  unfold EvalBody.staticReferenceTerminal; vt_tac

attribute [vt_spec] staticReferenceTerminal_spec

theorem parameterNeedAddress_spec {P : Array NeedCell → Prop} {name : Ident} {ctx : EvalCtx} :
    SoundI P (parameterNeedAddress? name ctx) (fun _ _ => True) := by
  unfold parameterNeedAddress?; vt_tac

attribute [vt_spec] parameterNeedAddress_spec

theorem transparentRetainedCell_spec {rec : EvalRec} (hrec : RecSound rec) (reference : Expr) (ctx : EvalCtx)
    {P : Array NeedCell → Prop} (hreq : ∀ h, P h → ValidCtx h ctx) :
    SoundI P (EvalBody.transparentRetainedCell? rec reference ctx) (fun _ _ => True) := by
  unfold EvalBody.transparentRetainedCell?; vt_tac

attribute [vt_spec] transparentRetainedCell_spec

/-- **The retained slice is inside the heap**, whatever cell the chain starts from: a read of a stored
    collector cell's slice, or of a stored reference's target through its stored caller context. -/
theorem retainedCellSlice_spec {rec : EvalRec} (hrec : RecSound rec) (fuel address : Nat)
    {P : Array NeedCell → Prop} :
    SoundI P (EvalBody.retainedCellSlice? rec fuel address) (fun r h => OptSliceV h r) := by
  induction fuel generalizing address P with
  | zero =>
    unfold EvalBody.retainedCellSlice?
    exact SoundI.pure none (fun _ _ _ e => by cases e)
  | succ n ih =>
    unfold EvalBody.retainedCellSlice?
    apply SoundI.get_bind
    intro hp st vs ps
    cases hc : st.needs[address]? with
    | none =>
      simp only
      exact SoundAt.pure (Q := fun r h => OptSliceV h r) none vs (fun _ e => by cases e)
    | some cell =>
      have hcell := (vs.cells address cell hc).susp
      simp only
      cases hs : cell.suspension with
      | collector slice =>
        rw [hs] at hcell
        simp only
        exact SoundAt.pure (Q := fun r h => OptSliceV h r) (some slice) vs (fun _ e => by cases e; exact hcell)
      | ready _ =>
        simp only
        exact SoundAt.pure (Q := fun r h => OptSliceV h r) none vs (fun _ e => by cases e)
      | applied _ _ _ _ _ =>
        simp only
        exact SoundAt.pure (Q := fun r h => OptSliceV h r) none vs (fun _ e => by cases e)
      | expression source caller values =>
        rw [hs] at hcell
        simp only
        have hm : HMono (fun h => ValidCtx h caller) := fun _ _ g v => ValidCtx.mono g.le v
        refine SoundAt.of_soundI (P := fun h => ValidCtx h caller)
          (SoundI.bind (transparentRetainedCell_spec hrec source caller (fun _ v => v))
            (fun _ _ _ _ _ => trivial) (fun next => ?_)) hm vs hcell.1
        cases next with
        | none => exact SoundI.pure none (fun _ _ _ e => by cases e)
        | some a => exact ih a

theorem retainedSliceAt_spec {rec : EvalRec} (hrec : RecSound rec) (address : Nat) {P : Array NeedCell → Prop} :
    SoundI P (EvalBody.retainedSliceAt? rec address) (fun r h => OptSliceV h r) := by
  unfold EvalBody.retainedSliceAt?
  apply SoundI.get_bind
  intro hp st vs ps
  exact SoundAt.of_soundI (retainedCellSlice_spec hrec st.needs.size address) hp vs ps

attribute [vt_spec] retainedSliceAt_spec

theorem writtenCollectorSlice_spec {rec : EvalRec} (hrec : RecSound rec) (receiver : Expr) (ctx : EvalCtx)
    {P : Array NeedCell → Prop} (hreq : ∀ h, P h → ValidCtx h ctx) :
    SoundI P (EvalBody.writtenCollectorSlice? rec receiver ctx) (fun r h => OptSliceV h r) := by
  unfold EvalBody.writtenCollectorSlice?; vt_tac
  all_goals exact fun _ _ _ absent => by cases absent

attribute [vt_spec] writtenCollectorSlice_spec

theorem validAddresses_takePrefix {h : Array NeedCell} {slice : List Nat} {count : Int}
    (v : ValidAddresses h slice) : ValidAddresses h (takePrefix slice count) := by
  intro a m
  unfold takePrefix at m
  split at m
  · cases m
  · exact v a (List.mem_of_mem_take m)

theorem retainedCollectorBuiltin_spec {P : Array NeedCell → Prop} {demand : Nat → EvalM CountedResult}
    {b : Builtin} {metadata : SequenceBuiltinMetadata} {suffixArgs : List PreparedSequenceBuiltinSuffixArg}
    {slice : List Nat} (hd : DemandSpec demand) (hreq : ∀ h, P h → ValidAddresses h slice) :
    SoundI P (retainedCollectorBuiltin demand b metadata suffixArgs slice) (fun r h => CRV h r) := by
  have hprefix : ∀ count, ∀ h, P h → ValidAddresses h (takePrefix slice count) :=
    fun _ h ph => validAddresses_takePrefix (hreq h ph)
  have hviews : ∀ h, P h → ValidSourced h (retainedSourced slice) :=
    fun h ph => validSourced_retained (hreq h ph)
  unfold retainedCollectorBuiltin argumentViewBuiltin; vt_tac
  all_goals exact fun h ph => hprefix _ h ph.1

attribute [vt_spec] retainedCollectorBuiltin_spec

set_option maxHeartbeats 2000000 in
theorem EvalBody.bindSequenceBuiltinArguments_sound (rec : EvalRec) (hrec : RecSound rec) (b : Builtin) (metadata : SequenceBuiltinMetadata) (args : List ResolvedArgumentAlgorithm) (ctx : EvalCtx) (env : ValEnv) :
    SoundI (CallPre (.bindSequenceBuiltinArguments b metadata args ctx env)) (EvalBody.bindSequenceBuiltinArguments rec b metadata args ctx env) (CallPost (.bindSequenceBuiltinArguments b metadata args ctx env)) := by
  unfold EvalBody.bindSequenceBuiltinArguments; vt_tac

theorem EvalBody.evalReduceCounted_sound (rec : EvalRec) (hrec : RecSound rec) (collection : List CountedResult) (stepAlg : Algorithm) (start : NeedSupply.Sourced) (ctx : EvalCtx) (env : ValEnv) :
    SoundI (CallPre (.evalReduceCounted collection stepAlg start ctx env)) (EvalBody.evalReduceCounted rec collection stepAlg start ctx env) (CallPost (.evalReduceCounted collection stepAlg start ctx env)) := by
  unfold EvalBody.evalReduceCounted; vt_tac

theorem EvalBody.evalFilterCounted_sound (rec : EvalRec) (hrec : RecSound rec) (start : Nat) (items : List CountedResult) (predicateAlg : Algorithm) (ctx : EvalCtx) (env : ValEnv) :
    SoundI (CallPre (.evalFilterCounted start items predicateAlg ctx env)) (EvalBody.evalFilterCounted rec start items predicateAlg ctx env) (CallPost (.evalFilterCounted start items predicateAlg ctx env)) := by
  unfold EvalBody.evalFilterCounted; vt_tac

theorem EvalBody.evalMapCounted_sound (rec : EvalRec) (hrec : RecSound rec) (collection : List CountedResult) (transformAlg : Algorithm) (ctx : EvalCtx) (env : ValEnv) :
    SoundI (CallPre (.evalMapCounted collection transformAlg ctx env)) (EvalBody.evalMapCounted rec collection transformAlg ctx env) (CallPost (.evalMapCounted collection transformAlg ctx env)) := by
  unfold EvalBody.evalMapCounted; vt_tac

set_option maxHeartbeats 2000000 in
theorem EvalBody.applyBuiltinCountedSequence_sound (rec : EvalRec) (hrec : RecSound rec) (b : Builtin) (metadata : SequenceBuiltinMetadata) (args : List ResolvedArgumentAlgorithm) (ctx : EvalCtx) (env : ValEnv) :
    SoundI (CallPre (.applyBuiltinCountedSequence b metadata args ctx env)) (EvalBody.applyBuiltinCountedSequence rec b metadata args ctx env) (CallPost (.applyBuiltinCountedSequence b metadata args ctx env)) := by
  unfold EvalBody.applyBuiltinCountedSequence; vt_tac

-- The loop arm's setup selection (owner decision C2-1) needs more time under `vt_tac`.
set_option maxHeartbeats 8000000 in
theorem EvalBody.applyBuiltinCounted_crv (rec : EvalRec) (hrec : RecSound rec) (b : Builtin) (args : List ResolvedArgumentAlgorithm) (ctx : EvalCtx) (env : ValEnv) :
    SoundI (CallPre (.applyBuiltinCounted b args ctx env)) (EvalBody.applyBuiltinCounted rec b args ctx env) (fun r h => CRV h r) := by
  unfold EvalBody.applyBuiltinCounted; vt_tac

/-- A contract and a property of every completed outcome combine. -/
theorem SoundI.and_ok {α : Type} {P : Array NeedCell → Prop} {m : EvalM α} {Q : α → Array NeedCell → Prop}
    {R : α → Prop} (hm : SoundI P m Q) (hr : ∀ s x t, m.runState s = (.ok x, t) → R x) :
    SoundI P m (fun x h => Q x h ∧ R x) := by
  intro hp s vs ps
  obtain ⟨v, g, r⟩ := hm hp s vs ps
  exact ⟨v, g, fun x hx => ⟨r x hx, hr s x _ (Prod.ext hx rfl)⟩⟩

/-- THE VERDICT LAW at the builtin application (ledger E-24 (viii), `LazyStepVerdicts`): a completed
    `keptBuiltin` or `takenBuiltin` step is a Boolean at count one, for EVERY recursive answer. -/
theorem applyBuiltinCounted_verdict (rec : EvalRec) (b : Builtin) (args : List ResolvedArgumentAlgorithm)
    (ctx : EvalCtx) (env : ValEnv) (s : EvalState) (x : CountedResult) (t : EvalState)
    (hrun : (EvalBody.applyBuiltinCounted rec b args ctx env).runState s = (.ok x, t)) (hb : VerdictBuiltin b) :
    VerdictValue x := by
  rcases hb with rfl | rfl
  · exact KatLang.LazyStepVerdicts.kept_verdict rec args ctx env s x t hrun
  · exact KatLang.LazyStepVerdicts.taken_verdict rec args ctx env s x t hrun

theorem EvalBody.applyBuiltinCounted_sound (rec : EvalRec) (hrec : RecSound rec) (b : Builtin) (args : List ResolvedArgumentAlgorithm) (ctx : EvalCtx) (env : ValEnv) :
    SoundI (CallPre (.applyBuiltinCounted b args ctx env)) (EvalBody.applyBuiltinCounted rec b args ctx env) (CallPost (.applyBuiltinCounted b args ctx env)) :=
  SoundI.and_ok (EvalBody.applyBuiltinCounted_crv rec hrec b args ctx env)
    (fun s x t hrun hb => applyBuiltinCounted_verdict rec b args ctx env s x t hrun hb)

theorem EvalBody.evalExplicitSequenceValueItems_sound (rec : EvalRec) (hrec : RecSound rec) (a : Algorithm) (ctx : EvalCtx) (env : ValEnv) :
    SoundI (CallPre (.evalExplicitSequenceValueItems a ctx env)) (EvalBody.evalExplicitSequenceValueItems rec a ctx env) (CallPost (.evalExplicitSequenceValueItems a ctx env)) := by
  unfold EvalBody.evalExplicitSequenceValueItems; vt_tac

theorem EvalBody.evalExplicitSequenceValueRowSlots_sound (rec : EvalRec) (hrec : RecSound rec) (rows : OutputBundle) (rowCtx : EvalCtx) (env : ValEnv) :
    SoundI (CallPre (.evalExplicitSequenceValueRowSlots rows rowCtx env)) (EvalBody.evalExplicitSequenceValueRowSlots rec rows rowCtx env) (CallPost (.evalExplicitSequenceValueRowSlots rows rowCtx env)) := by
  unfold EvalBody.evalExplicitSequenceValueRowSlots; vt_tac

theorem EvalBody.evalExplicitSequenceValueExprSlots_sound (rec : EvalRec) (hrec : RecSound rec) (expr : Expr) (ctx : EvalCtx) (env : ValEnv) :
    SoundI (CallPre (.evalExplicitSequenceValueExprSlots expr ctx env)) (EvalBody.evalExplicitSequenceValueExprSlots rec expr ctx env) (CallPost (.evalExplicitSequenceValueExprSlots expr ctx env)) := by
  unfold EvalBody.evalExplicitSequenceValueExprSlots; vt_tac

theorem EvalBody.evalUserCallCounted_sound (rec : EvalRec) (hrec : RecSound rec) (callee : Algorithm) (args : OutputBundle) (ctx : EvalCtx) (env : ValEnv) :
    SoundI (CallPre (.evalUserCallCounted callee args ctx env)) (EvalBody.evalUserCallCounted rec callee args ctx env) (CallPost (.evalUserCallCounted callee args ctx env)) := by
  unfold EvalBody.evalUserCallCounted; vt_tac

theorem EvalBody.evalConditionalCallCounted_sound (rec : EvalRec) (hrec : RecSound rec) (callee : Algorithm) (args : OutputBundle) (ctx : EvalCtx) (env : ValEnv) (calleeName : String) :
    SoundI (CallPre (.evalConditionalCallCounted callee args ctx env calleeName)) (EvalBody.evalConditionalCallCounted rec callee args ctx env calleeName) (CallPost (.evalConditionalCallCounted callee args ctx env calleeName)) := by
  unfold EvalBody.evalConditionalCallCounted; vt_tac

theorem EvalBody.evalResolvedCallCounted_sound (rec : EvalRec) (hrec : RecSound rec) (callee : Algorithm) (args : OutputBundle) (ctx : EvalCtx) (env : ValEnv) (calleeName : String) (origin : CalleeOrigin) :
    SoundI (CallPre (.evalResolvedCallCounted callee args ctx env calleeName origin)) (EvalBody.evalResolvedCallCounted rec callee args ctx env calleeName origin) (CallPost (.evalResolvedCallCounted callee args ctx env calleeName origin)) := by
  unfold EvalBody.evalResolvedCallCounted; vt_tac

theorem EvalBody.evalCallCountedExpr_sound (rec : EvalRec) (hrec : RecSound rec) (f : Expr) (args : OutputBundle) (ctx : EvalCtx) (env : ValEnv) :
    SoundI (CallPre (.evalCallCountedExpr f args ctx env)) (EvalBody.evalCallCountedExpr rec f args ctx env) (CallPost (.evalCallCountedExpr f args ctx env)) := by
  unfold EvalBody.evalCallCountedExpr; vt_tac

theorem EvalBody.callLexicalWithReceiverCounted_sound (rec : EvalRec) (hrec : RecSound rec) (name : Ident) (receiver : Expr) (fallback : Expr) (extraArgs : Option OutputBundle) (ctx : EvalCtx) (env : ValEnv) :
    SoundI (CallPre (.callLexicalWithReceiverCounted name receiver fallback extraArgs ctx env)) (EvalBody.callLexicalWithReceiverCounted rec name receiver fallback extraArgs ctx env) (CallPost (.callLexicalWithReceiverCounted name receiver fallback extraArgs ctx env)) := by
  unfold EvalBody.callLexicalWithReceiverCounted; vt_tac

theorem EvalBody.rejectDotStringIntrinsicArguments_sound (rec : EvalRec) (hrec : RecSound rec) (argsOpt : Option OutputBundle) (ctx : EvalCtx) (env : ValEnv) :
    SoundI (CallPre (.rejectDotStringIntrinsicArguments argsOpt ctx env)) (EvalBody.rejectDotStringIntrinsicArguments rec argsOpt ctx env) (CallPost (.rejectDotStringIntrinsicArguments argsOpt ctx env)) := by
  unfold EvalBody.rejectDotStringIntrinsicArguments; vt_tac

theorem EvalBody.evalDotStringReceiverValue_sound (rec : EvalRec) (hrec : RecSound rec) (target : Expr) (targetAlg : Algorithm) (ctx : EvalCtx) (env : ValEnv) :
    SoundI (CallPre (.evalDotStringReceiverValue target targetAlg ctx env)) (EvalBody.evalDotStringReceiverValue rec target targetAlg ctx env) (CallPost (.evalDotStringReceiverValue target targetAlg ctx env)) := by
  unfold EvalBody.evalDotStringReceiverValue; vt_tac

set_option maxHeartbeats 2000000 in
theorem EvalBody.evalDotCallCounted_sound (rec : EvalRec) (hrec : RecSound rec) (target : Expr) (name : Ident) (fallback : Expr) (argsOpt : Option OutputBundle) (ctx : EvalCtx) (env : ValEnv) :
    SoundI (CallPre (.evalDotCallCounted target name fallback argsOpt ctx env)) (EvalBody.evalDotCallCounted rec target name fallback argsOpt ctx env) (CallPost (.evalDotCallCounted target name fallback argsOpt ctx env)) := by
  unfold EvalBody.evalDotCallCounted; vt_tac

theorem EvalBody.rejectInvokeIntrinsicArguments_sound (rec : EvalRec) (hrec : RecSound rec) (argsOpt : Option OutputBundle) (ctx : EvalCtx) (env : ValEnv) :
    SoundI (CallPre (.rejectInvokeIntrinsicArguments argsOpt ctx env)) (EvalBody.rejectInvokeIntrinsicArguments rec argsOpt ctx env) (CallPost (.rejectInvokeIntrinsicArguments argsOpt ctx env)) := by
  unfold EvalBody.rejectInvokeIntrinsicArguments; vt_tac

theorem EvalBody.invokeCallReferenceValue_sound (rec : EvalRec) (hrec : RecSound rec) (val : Result) :
    SoundI (CallPre (.invokeCallReferenceValue val)) (EvalBody.invokeCallReferenceValue rec val) (CallPost (.invokeCallReferenceValue val)) := by
  unfold EvalBody.invokeCallReferenceValue; vt_tac

theorem EvalBody.argumentViewCells_sound (rec : EvalRec) (hrec : RecSound rec) (a : Nat) :
    SoundI (CallPre (.argumentViewCells a)) (EvalBody.argumentViewCells rec a) (CallPost (.argumentViewCells a)) := by
  unfold EvalBody.argumentViewCells; vt_tac

theorem EvalBody.evalArgumentViewBuiltin_sound (rec : EvalRec) (hrec : RecSound rec) (b : Builtin) (a : Nat) :
    SoundI (CallPre (.evalArgumentViewBuiltin b a)) (EvalBody.evalArgumentViewBuiltin rec b a) (CallPost (.evalArgumentViewBuiltin b a)) := by
  unfold EvalBody.evalArgumentViewBuiltin; vt_tac

theorem EvalBody.evalSequenceSpreadOperandValue_sound (rec : EvalRec) (hrec : RecSound rec) (e : Expr) (ctx : EvalCtx) (env : ValEnv) :
    SoundI (CallPre (.evalSequenceSpreadOperandValue e ctx env)) (EvalBody.evalSequenceSpreadOperandValue rec e ctx env) (CallPost (.evalSequenceSpreadOperandValue e ctx env)) := by
  unfold EvalBody.evalSequenceSpreadOperandValue; vt_tac
theorem EvalBody.evalRunValue_sound (rec : EvalRec) (hrec : RecSound rec) (e : Expr) (ctx : EvalCtx) (env : ValEnv) :
    SoundI (CallPre (.evalRunValue e ctx env)) (EvalBody.evalRunValue rec e ctx env) (CallPost (.evalRunValue e ctx env)) := by
  unfold EvalBody.evalRunValue; vt_tac

theorem EvalBody.evalSequenceSpreadCounted_sound (rec : EvalRec) (hrec : RecSound rec) (e : Expr) (ctx : EvalCtx) (env : ValEnv) :
    SoundI (CallPre (.evalSequenceSpreadCounted e ctx env)) (EvalBody.evalSequenceSpreadCounted rec e ctx env) (CallPost (.evalSequenceSpreadCounted e ctx env)) := by
  unfold EvalBody.evalSequenceSpreadCounted; vt_tac

theorem collectorSliceAt_spec {P : Array NeedCell → Prop} {address : Nat} :
    SoundI P (collectorSliceAt? address) (fun r h => OptSliceV h r) := by
  unfold collectorSliceAt?
  apply SoundI.get_bind
  intro hp st vs ps
  cases hc : st.needs[address]? with
  | none =>
    simp only
    exact SoundAt.throw _ vs
  | some cell =>
    have hcell := (vs.cells address cell hc).susp
    simp only
    cases hs : cell.suspension with
    | collector slice =>
      rw [hs] at hcell
      simp only
      exact SoundAt.pure (Q := fun r h => OptSliceV h r) (some slice) vs (fun _ e => by cases e; exact hcell)
    | ready _ =>
      simp only
      exact SoundAt.pure (Q := fun r h => OptSliceV h r) none vs (fun _ e => by cases e)
    | applied _ _ _ _ _ =>
      simp only
      exact SoundAt.pure (Q := fun r h => OptSliceV h r) none vs (fun _ e => by cases e)
    | expression _ _ _ =>
      simp only
      exact SoundAt.pure (Q := fun r h => OptSliceV h r) none vs (fun _ e => by cases e)

attribute [vt_spec] collectorSliceAt_spec

theorem transparentCollectorSlice_spec {rec : EvalRec} (hrec : RecSound rec) (e : Expr) (ctx : EvalCtx)
    {P : Array NeedCell → Prop} (hreq : ∀ h, P h → ValidCtx h ctx) :
    SoundI P (EvalBody.transparentCollectorSlice? rec e ctx) (fun r h => OptSliceV h r) := by
  unfold EvalBody.transparentCollectorSlice?; vt_tac
  all_goals exact fun _ _ _ absent => by cases absent

attribute [vt_spec] transparentCollectorSlice_spec

theorem EvalBody.evalSupplySpread_sound (rec : EvalRec) (hrec : RecSound rec) (e : Expr) (ctx : EvalCtx) (env : ValEnv) :
    SoundI (CallPre (.evalSupplySpread e ctx env)) (EvalBody.evalSupplySpread rec e ctx env) (CallPost (.evalSupplySpread e ctx env)) := by
  unfold EvalBody.evalSupplySpread; vt_tac

theorem EvalBody.evalListLiteralCounted_sound (rec : EvalRec) (hrec : RecSound rec) (elements : List Expr) (ctx : EvalCtx) (env : ValEnv) :
    SoundI (CallPre (.evalListLiteralCounted elements ctx env)) (EvalBody.evalListLiteralCounted rec elements ctx env) (CallPost (.evalListLiteralCounted elements ctx env)) := by
  unfold EvalBody.evalListLiteralCounted; vt_tac

theorem EvalBody.evalSequenceConstructCounted_sound (rec : EvalRec) (hrec : RecSound rec) (e : Expr) (ctx : EvalCtx) (env : ValEnv) :
    SoundI (CallPre (.evalSequenceConstructCounted e ctx env)) (EvalBody.evalSequenceConstructCounted rec e ctx env) (CallPost (.evalSequenceConstructCounted e ctx env)) := by
  unfold EvalBody.evalSequenceConstructCounted; vt_tac

theorem EvalBody.evalUnaryCounted_sound (rec : EvalRec) (hrec : RecSound rec) (op : UnaryOp) (operand : Expr) (ctx : EvalCtx) (env : ValEnv) :
    SoundI (CallPre (.evalUnaryCounted op operand ctx env)) (EvalBody.evalUnaryCounted rec op operand ctx env) (CallPost (.evalUnaryCounted op operand ctx env)) := by
  unfold EvalBody.evalUnaryCounted; vt_tac

theorem EvalBody.evalBinaryCounted_sound (rec : EvalRec) (hrec : RecSound rec) (op : BinaryOp) (a : Expr) (b : Expr) (ctx : EvalCtx) (env : ValEnv) :
    SoundI (CallPre (.evalBinaryCounted op a b ctx env)) (EvalBody.evalBinaryCounted rec op a b ctx env) (CallPost (.evalBinaryCounted op a b ctx env)) := by
  unfold EvalBody.evalBinaryCounted; vt_tac

theorem EvalBody.evalComparisonCounted_sound (rec : EvalRec) (hrec : RecSound rec) (first : Expr) (links : List ComparisonLink) (ctx : EvalCtx) (env : ValEnv) :
    SoundI (CallPre (.evalComparisonCounted first links ctx env)) (EvalBody.evalComparisonCounted rec first links ctx env) (CallPost (.evalComparisonCounted first links ctx env)) := by
  unfold EvalBody.evalComparisonCounted; vt_tac

theorem EvalBody.evalComparisonLinksCounted_sound (rec : EvalRec) (hrec : RecSound rec) (previousExpr : Expr) (previous : Result) (holds : Bool) (links : List ComparisonLink) (ctx : EvalCtx) (env : ValEnv) :
    SoundI (CallPre (.evalComparisonLinksCounted previousExpr previous holds links ctx env)) (EvalBody.evalComparisonLinksCounted rec previousExpr previous holds links ctx env) (CallPost (.evalComparisonLinksCounted previousExpr previous holds links ctx env)) := by
  unfold EvalBody.evalComparisonLinksCounted; vt_tac

set_option maxHeartbeats 2000000 in
theorem EvalBody.evalCounted_sound (rec : EvalRec) (hrec : RecSound rec) (e : Expr) (ctx : EvalCtx) (env : ValEnv) :
    SoundI (CallPre (.evalCounted e ctx env)) (EvalBody.evalCounted rec e ctx env) (CallPost (.evalCounted e ctx env)) := by
  unfold EvalBody.evalCounted; vt_tac

/-- **The property-cache publication write point** (`EvalBody.zeroArgPropertyPublication`, the law
    `evalZeroArgPropertyAccessCounted` runs): a published counted result is valid in the heap at its
    publication; marking a key active changes no address. The law keeps the call contract over ANY
    precondition that validates the context and values it runs in (EXPORTED-DETACHED: the access
    runs it in the accessing context or in the detached one). -/
theorem EvalBody.zeroArgPropertyPublication_sound (rec : EvalRec) (hrec : RecSound rec) {P : Array NeedCell → Prop} (accessKind : ZeroArgPropertyAccessKind) (owner : Algorithm) (binding : PropDef) (resolvedAlgorithm : Algorithm) (ctx : EvalCtx) (env : ValEnv) (request : ZeroArgPropertyRequest)
    (hreq : ∀ h, P h → ValidCtx h ctx ∧ VEV h env) :
    SoundI P (EvalBody.zeroArgPropertyPublication rec accessKind owner binding resolvedAlgorithm ctx env request) (fun r h => CRV h r) := by
  have hcalc : SoundI P
      (EvalBody.zeroArgPropertyCalculation rec request resolvedAlgorithm ctx env) (fun r h => CRV h r) :=
    zeroArgPropertyCalc_spec hrec hreq
  unfold EvalBody.zeroArgPropertyPublication
  split
  · intro hp s vs ps
    rw [EvalM.bind_runState, get_run]
    dsimp only
    generalize zeroArgPropertyCacheKey accessKind owner binding ctx env
      (propertyOwnerBindingContext resolvedAlgorithm.parent s) (propertyOwnerInvocation resolvedAlgorithm.parent s) = key
    cases hl : s.zeroArgPropertyCache.lookup key with
    | some cached =>
      simp only []
      cases request with
      | read =>
        exact ⟨vs, HeapExt.refl _, fun x hx => by
          cases hx; exact GotV.cache_lookup ⟨vs, HeapExt.refl _⟩ hl⟩
      | invoke name => exact hcalc hp s vs ps
    | none =>
      simp only []
      split
      · exact hcalc hp s vs ps
      · rw [EvalM.bind_runState, set_run']
        dsimp only
        have vt1 : Inv { s with activeZeroArgProperties := key :: s.activeZeroArgProperties } :=
          inv_of_fields vs rfl rfl rfl rfl
        have pt1 := ps
        rw [EvalM.bind_runState]
        obtain ⟨v2, g2, r2⟩ := SoundI.attempt hcalc hp _ vt1 pt1
        revert v2 g2 r2
        rcases (evalAttempt (EvalBody.zeroArgPropertyCalculation rec request resolvedAlgorithm ctx env)).runState
          { s with activeZeroArgProperties := key :: s.activeZeroArgProperties } with ⟨o2, t2⟩
        intro v2 g2 r2
        cases o2 with
        | error e => exact ⟨v2, g2, fun _ hx => by cases hx⟩
        | ok outcome =>
          dsimp only
          rw [EvalM.bind_runState, get_run]
          dsimp only
          cases outcome with
          | ok counted =>
            dsimp only
            rw [EvalM.bind_runState, set_run']
            have hc : CRV t2.needs counted := r2 _ rfl counted rfl
            refine ⟨inv_of_fields (inv_cache_insert v2 key counted hc) rfl rfl rfl rfl, g2, ?_⟩
            intro x hx; cases hx; exact hc
          | error err =>
            dsimp only
            rw [EvalM.bind_runState, set_run']
            exact ⟨inv_of_fields v2 rfl rfl rfl rfl, g2, fun _ hx => by cases hx⟩
  · exact hcalc

/-- The access keeps the call contract: an exported binding runs the publication law over the detached
    context, whose need tier and values are empty; a refused local-only read writes nothing; every other
    request runs the law in its own context. -/
theorem EvalBody.evalZeroArgPropertyAccessCounted_sound (rec : EvalRec) (hrec : RecSound rec) (accessKind : ZeroArgPropertyAccessKind) (owner : Algorithm) (binding : PropDef) (resolvedAlgorithm : Algorithm) (ctx : EvalCtx) (env : ValEnv) (request : ZeroArgPropertyRequest) :
    SoundI (CallPre (.evalZeroArgPropertyAccessCounted accessKind owner binding resolvedAlgorithm ctx env request)) (EvalBody.evalZeroArgPropertyAccessCounted rec accessKind owner binding resolvedAlgorithm ctx env request) (CallPost (.evalZeroArgPropertyAccessCounted accessKind owner binding resolvedAlgorithm ctx env request)) := by
  unfold EvalBody.evalZeroArgPropertyAccessCounted
  split
  · -- Exported: the publication law over the detached context, whose need tier and values are empty.
    intro hp s vs ps
    rw [EvalM.bind_runState, get_run]
    -- The request is served (ledger R-1): the served evaluation keeps the publication law's contract.
    exact SoundI.servingDetached _ (EvalBody.zeroArgPropertyPublication_sound rec hrec accessKind owner binding
      resolvedAlgorithm (ctx.detach s.lexicalActivations.size (chainActivations resolvedAlgorithm.parent)) [] request
      (P := CallPre (.evalZeroArgPropertyAccessCounted accessKind owner binding resolvedAlgorithm ctx env request))
      (fun _ _ => ⟨fun _ hm => (by cases hm), fun _ hm => (by cases hm)⟩)) hp s vs ps
  · split
    · exact SoundI.throw _
    · -- An admitted read notes its input first (ledger R-1): no address is written.
      have hsplit : ((do
          if request.isRead then noteLocalOnlyRead binding resolvedAlgorithm ctx
          EvalBody.zeroArgPropertyPublication rec accessKind owner binding resolvedAlgorithm ctx env request) :
            EvalM CountedResult)
          = ((if request.isRead then noteLocalOnlyRead binding resolvedAlgorithm ctx else pure ()) >>= fun _ =>
              EvalBody.zeroArgPropertyPublication rec accessKind owner binding resolvedAlgorithm ctx env request) := by
        split <;> rfl
      rw [hsplit]
      refine SoundI.bind (Q := fun _ _ => True) ?_ (fun _ _ _ _ _ => trivial) (fun _ => ?_)
      · split
        · exact noteLocalOnlyRead_spec
        · exact SoundI.pure () (fun _ _ => trivial)
      · exact EvalBody.zeroArgPropertyPublication_sound rec hrec accessKind owner binding resolvedAlgorithm
          ctx env request (fun _ ph => ph.1)

/-- **THE PER-BODY OBLIGATION** (M3): every evaluator body keeps the call contract whenever its
    recursive answer does. -/
theorem evalStep_sound : BodySound := by
  intro rec hrec c
  cases c with
  | whileLoop step ctx env stepName cells => exact EvalBody.whileLoop_sound rec hrec step ctx env stepName cells
  | aliasStepIsRuntime step target ctx visited => exact EvalBody.aliasStepIsRuntime_sound rec hrec step target ctx visited
  | aliasValue wired ctx env => exact EvalBody.aliasValue_sound rec hrec wired ctx env
  | resolveAliasChase followCarriers projectRuntime a ctx visited last => exact EvalBody.resolveAliasChase_sound rec hrec followCarriers projectRuntime a ctx visited last
  | resolveAliasStructure a ctx => exact EvalBody.resolveAliasStructure_sound rec hrec a ctx
  | aliasOriginBinding? a ctx => exact EvalBody.aliasOriginBinding?_sound rec hrec a ctx
  | resolveAliasTarget a ctx => exact EvalBody.resolveAliasTarget_sound rec hrec a ctx
  | resolveAliasValueTarget a ctx => exact EvalBody.resolveAliasValueTarget_sound rec hrec a ctx
  | lookupLexicalProperty a name ctx => exact EvalBody.lookupLexicalProperty_sound rec hrec a name ctx
  | lookupLexicalValueProperty a name ctx => exact EvalBody.lookupLexicalValueProperty_sound rec hrec a name ctx
  | needPlanNormalizeCallee callee ctx => exact EvalBody.needPlanNormalizeCallee_sound rec hrec callee ctx
  | resolveAlg e ctx => exact EvalBody.resolveAlg_sound rec hrec e ctx
  | projectNeedCallable address => exact EvalBody.projectNeedCallable_sound rec hrec address
  | projectNeedWrittenAt address source caller => exact EvalBody.projectNeedWrittenAt_sound rec hrec address source caller
  | linkCallable address => exact EvalBody.linkCallable_sound rec hrec address
  | projectParameterCallable x ctx => exact EvalBody.projectParameterCallable_sound rec hrec x ctx
  | projectNeedWritten source caller => exact EvalBody.projectNeedWritten_sound rec hrec source caller
  | projectNeedStructuralMember source ctx => exact EvalBody.projectNeedStructuralMember_sound rec hrec source ctx
  | resolveCalleeAlg f ctx => exact EvalBody.resolveCalleeAlg_sound rec hrec f ctx
  | expectPreparedSequenceBuiltinAlgorithmSuffixArg b descriptors args index => exact EvalBody.expectPreparedSequenceBuiltinAlgorithmSuffixArg_sound rec hrec b descriptors args index
  | resolveDotReceiver? e ctx => exact EvalBody.resolveDotReceiver?_sound rec hrec e ctx
  | resolveDotReceiver e ctx => exact EvalBody.resolveDotReceiver_sound rec hrec e ctx
  | algorithmIntrinsicRoute receiver ctx => exact EvalBody.algorithmIntrinsicRoute_sound rec hrec receiver ctx
  | demandNeedRecursive address => exact EvalBody.demandNeedRecursive_sound rec hrec address
  | evalSuppliedAt address e ctx env => exact EvalBody.evalSuppliedAt_sound rec hrec address e ctx env
  | linkValue address => exact EvalBody.linkValue_sound rec hrec address
  | algorithmOfValue val argsOpt ctx env => exact EvalBody.algorithmOfValue_sound rec hrec val argsOpt ctx env
  | capturedCallee callee => exact EvalBody.capturedCallee_sound rec hrec callee
  | referenceReceiverValue target targetAlg ctx env => exact EvalBody.referenceReceiverValue_sound rec hrec target targetAlg ctx env
  | algorithmCalleeOf receiver ctx env => exact EvalBody.algorithmCalleeOf_sound rec hrec receiver ctx env
  | evalSuppliedCallCounted origin callee cells ctx env calleeName => exact EvalBody.evalSuppliedCallCounted_sound rec hrec origin callee cells ctx env calleeName
  | evalNeedUserSupply callee cells ctx env => exact EvalBody.evalNeedUserSupply_sound rec hrec callee cells ctx env
  | evalNeedFamilySupply callee cells ctx env calleeName => exact EvalBody.evalNeedFamilySupply_sound rec hrec callee cells ctx env calleeName
  | invokeNeed arg => exact EvalBody.invokeNeed_sound rec hrec arg
  | argumentNeed arg ctx env => exact EvalBody.argumentNeed_sound rec hrec arg ctx env
  | runNeedStepSlots step ctx env cells stepName => exact EvalBody.runNeedStepSlots_sound rec hrec step ctx env cells stepName
  | runNeedWhileRound step ctx env cells stepName => exact EvalBody.runNeedWhileRound_sound rec hrec step ctx env cells stepName
  | evalAlgOutputSlots a ctx env => exact EvalBody.evalAlgOutputSlots_sound rec hrec a ctx env
  | formOutputRow ctx env e => exact EvalBody.formOutputRow_sound rec hrec ctx env e
  | whileVerdictSlots a ctx env => exact EvalBody.whileVerdictSlots_sound rec hrec a ctx env
  | evalAlgOutputPreparedCore a ctx env => exact EvalBody.evalAlgOutputPreparedCore_sound rec hrec a ctx env
  | evalOutputRowsPreparedCore rows rowCtx env => exact EvalBody.evalOutputRowsPreparedCore_sound rec hrec rows rowCtx env
  | evalAlgOutputCountedCore a ctx env => exact EvalBody.evalAlgOutputCountedCore_sound rec hrec a ctx env
  | evalZeroArgumentDemandOutputCounted a ctx env => exact EvalBody.evalZeroArgumentDemandOutputCounted_sound rec hrec a ctx env
  | evalArgumentValueCounted arg ctx env => exact EvalBody.evalArgumentValueCounted_sound rec hrec arg ctx env
  | evalZeroArgPropertyAccessCounted accessKind owner binding resolvedAlgorithm ctx env request => exact EvalBody.evalZeroArgPropertyAccessCounted_sound rec hrec accessKind owner binding resolvedAlgorithm ctx env request
  | evalConditionalCallbackCallCounted callee args ctx env calleeName => exact EvalBody.evalConditionalCallbackCallCounted_sound rec hrec callee args ctx env calleeName
  | evalUserCallbackCallCounted callee args ctx env => exact EvalBody.evalUserCallbackCallCounted_sound rec hrec callee args ctx env
  | evalResolvedCallbackCallCounted callee args ctx env calleeName => exact EvalBody.evalResolvedCallbackCallCounted_sound rec hrec callee args ctx env calleeName
  | demandSequenceBuiltinCallItemValue item ctx env => exact EvalBody.demandSequenceBuiltinCallItemValue_sound rec hrec item ctx env
  | bindSequenceBuiltinArguments b metadata args ctx env => exact EvalBody.bindSequenceBuiltinArguments_sound rec hrec b metadata args ctx env
  | evalReduceCounted collection stepAlg start ctx env => exact EvalBody.evalReduceCounted_sound rec hrec collection stepAlg start ctx env
  | evalFilterCounted start items predicateAlg ctx env => exact EvalBody.evalFilterCounted_sound rec hrec start items predicateAlg ctx env
  | evalMapCounted collection transformAlg ctx env => exact EvalBody.evalMapCounted_sound rec hrec collection transformAlg ctx env
  | applyBuiltinCountedSequence b metadata args ctx env => exact EvalBody.applyBuiltinCountedSequence_sound rec hrec b metadata args ctx env
  | applyBuiltinCounted b args ctx env => exact EvalBody.applyBuiltinCounted_sound rec hrec b args ctx env
  | evalExplicitSequenceValueItems a ctx env => exact EvalBody.evalExplicitSequenceValueItems_sound rec hrec a ctx env
  | evalExplicitSequenceValueRowSlots rows rowCtx env => exact EvalBody.evalExplicitSequenceValueRowSlots_sound rec hrec rows rowCtx env
  | evalExplicitSequenceValueExprSlots expr ctx env => exact EvalBody.evalExplicitSequenceValueExprSlots_sound rec hrec expr ctx env
  | evalUserCallCounted callee args ctx env => exact EvalBody.evalUserCallCounted_sound rec hrec callee args ctx env
  | evalConditionalCallCounted callee args ctx env calleeName => exact EvalBody.evalConditionalCallCounted_sound rec hrec callee args ctx env calleeName
  | evalResolvedCallCounted callee args ctx env calleeName origin => exact EvalBody.evalResolvedCallCounted_sound rec hrec callee args ctx env calleeName origin
  | evalCallCountedExpr f args ctx env => exact EvalBody.evalCallCountedExpr_sound rec hrec f args ctx env
  | callLexicalWithReceiverCounted name receiver fallback extraArgs ctx env => exact EvalBody.callLexicalWithReceiverCounted_sound rec hrec name receiver fallback extraArgs ctx env
  | rejectDotStringIntrinsicArguments argsOpt ctx env => exact EvalBody.rejectDotStringIntrinsicArguments_sound rec hrec argsOpt ctx env
  | evalDotStringReceiverValue target targetAlg ctx env => exact EvalBody.evalDotStringReceiverValue_sound rec hrec target targetAlg ctx env
  | evalDotCallCounted target name fallback argsOpt ctx env => exact EvalBody.evalDotCallCounted_sound rec hrec target name fallback argsOpt ctx env
  | rejectInvokeIntrinsicArguments argsOpt ctx env => exact EvalBody.rejectInvokeIntrinsicArguments_sound rec hrec argsOpt ctx env
  | invokeCallReferenceValue val => exact EvalBody.invokeCallReferenceValue_sound rec hrec val
  | argumentViewCells a => exact EvalBody.argumentViewCells_sound rec hrec a
  | evalArgumentViewBuiltin b a => exact EvalBody.evalArgumentViewBuiltin_sound rec hrec b a
  | evalSequenceSpreadOperandValue e ctx env => exact EvalBody.evalSequenceSpreadOperandValue_sound rec hrec e ctx env
  | evalRunValue e ctx env => exact EvalBody.evalRunValue_sound rec hrec e ctx env
  | evalSequenceSpreadCounted e ctx env => exact EvalBody.evalSequenceSpreadCounted_sound rec hrec e ctx env
  | evalSupplySpread e ctx env => exact EvalBody.evalSupplySpread_sound rec hrec e ctx env
  | evalListLiteralCounted elements ctx env => exact EvalBody.evalListLiteralCounted_sound rec hrec elements ctx env
  | evalSequenceConstructCounted e ctx env => exact EvalBody.evalSequenceConstructCounted_sound rec hrec e ctx env
  | evalUnaryCounted op operand ctx env => exact EvalBody.evalUnaryCounted_sound rec hrec op operand ctx env
  | evalBinaryCounted op a b ctx env => exact EvalBody.evalBinaryCounted_sound rec hrec op a b ctx env
  | evalComparisonCounted first links ctx env => exact EvalBody.evalComparisonCounted_sound rec hrec first links ctx env
  | evalComparisonLinksCounted previousExpr previous holds links ctx env => exact EvalBody.evalComparisonLinksCounted_sound rec hrec previousExpr previous holds links ctx env
  | evalCounted e ctx env => exact EvalBody.evalCounted_sound rec hrec e ctx env

end KatLang.VerdictProvenance
