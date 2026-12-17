import KatLangArityLaws.HeapInsertionInvariant
import KatLangArityLaws.BreakpointReplay
import KatLangArityLaws.PlanConservativityAdmissible

open KatLang KatLang.CallPlan KatLang.EvaluatorCore KatLang.AlgorithmProjectionLaws

/-!
# E-18.11: the value-level `Unrecorded` obligation at the decode sites (December 2026)

`HeapInsertionCalleeRecords.lean` proves that every evaluator body keeps a heap relation `R` whenever its
recursive answers do, given a permission `W` at EVERY address (`evalStep_disc`). The 68 record-free
bodies need no permission. The 14 recording bodies reach `NeedPlan.calleeCell` — or, at a loop setup that
records no route (owner decision C2-1, 2026-12-10), `NeedPlan.deferredCalleeCell` through
`NeedPlan.loopCalleeCell` and `NeedPlan.loopViewCells` — the only writers of a callee record, at addresses
taken from two kinds of source:

* **the VALUE shell's own cell.** `NeedDemand.step` executes a SUSPENDED cell's plan (`suspendedValue`,
  `executeAlong`) and, on the `.algorithm` route, records that cell's callee. It writes `evaluating`
  first, and a cell that is `evaluating` or `completed` is answered (`demandCycle`, the memo) with no
  write. The shell runs as a request (`demandNeedRecursive`) and inline as the binder's VALUE channel
  (`NeedChannels.shell`, in `evalNeedUserSupply`, `evalNeedFamilySupply`, `runNeedStepSlots`,
  `runNeedWhileRound`, `evalZeroArgumentDemandOutputCounted`, the property-access calculation);
* **a decoded call reference.** `decodeCallRef` turns a VALUE `.callRef p` into the plan `p`, then
  `calleeCell` records at `p`. These are the decode sites of the brief:
  - `NeedLink.decodeCallee` (`linkValue`, `linkCallable`, `aliasOriginBinding?`): the link's receiver
    cell's VALUE, read by `demandNeedRecursive`;
  - `EvalBody.plannedLinkCallable` (the production route's `project`, reached from every plan
    execution on the `.algorithm` route): `plannedReceiverValue`, which is a `demandNeedRecursive`
    answer or, for a parameter receiver, the invocation receiver read;
  - `EvalBody.algorithmCalleeOf`: the invocation receiver read `invocationReceiverValue`, which is an
    `evalCounted` answer (`rec.eval`) or a `referenceReceiverValue` answer;
  - `metaLoopCaptureSourced` (the `while`/`repeat` setup in `applyBuiltinCounted`, whose step is
    `NeedPlan.loopCalleeCell` and whose view, `NeedPlan.loopViewCells`, may establish it,
    `NeedPlan.selectedViewCells`): the adapter's VALUE, read by `demandNeedRecursive`;
  - the ARGUMENT of `algorithmOfValue` and of `invokeCallReferenceValue` (`NeedPlan.invoke` executes
    the referenced plan and records at it on the `.algorithm` route, whatever its VALUE state).

So the recorded address is bounded by three facts: the answers of `demandNeedRecursive`, `evalCounted`
and `referenceReceiverValue` name no forbidden plan (`ValSafe`), the arguments of `algorithmOfValue`
and `invokeCallReferenceValue` name none (`Names`), and a shell is never entered at a forbidden cell
that is still `suspended`. This module proves exactly that, per body, over the interface (§ 1–3,
`evalStep_safe`), then instantiates it at the relation `Protects plan` (§ 4): "if the plan cell is not
`suspended` at entry, it is not `suspended` at exit and no callee record is made at it". The VALUE
state only moves away from `suspended` (`Records.stateWrite`), so the first fact is a heap invariant.

§ 5 states the remaining premise as a breakpoint (`BreakpointReplay.openBreakAt`) at the HAZARDS
`hazardB plan`: a call of `algorithmOfValue`/`invokeCallReferenceValue` whose argument names the plan,
or a call of `demandNeedRecursive`/`evalCounted`/`referenceReceiverValue` whose production answer names
it. A derivation that avoids every hazard keeps `Protects plan` (`avoiding_protects`), so a production
run whose replay completes keeps `Unrecorded plan` and `Framed` from every state in which the plan cell
is not `suspended` (`production_unrecorded`, `production_framed`). An `evaluating` plan cell (E-18.3,
`PlanConservativityAdmissible.Active`) is such a state: a demand-triggered flight.

The answer test is sufficient even without storing how each returned value was used: it tests every
answer of the three named kinds. The replay's Boolean test is for one fuel; `HazardFree` asks for a
completed replay at some fuel.

What is NOT claimed: that hazards never occur. They do in reachable states — the self-observation
witness of `PlanRouteBridgeGuards.SelfObservation` returns the plan cell's own reference from
`Capture(R.Arguments*)` — and the hostile-answer counterexamples of `HeapInsertionInvariantGuards`
show that no statement over arbitrary recursive answers holds. `HeapInsertionUnrecordedSitesGuards`
decides both on concrete states.
-/

namespace KatLang.UnrecordedSites

open KatLang.CalleeRecords
open KatLang.HeapInsertionInvariant (RecHeapKept Framed stay run_stay unrecorded_of_recorded framed_of_recorded)
open KatLang.PlanAlgorithmBridge (Unrecorded KeepsOn)
open KatLang.EvaluatorDialogue (body body_run)
open KatLang.HeapInsertionBinderExits (isIncomplete_eq_false)
open KatLang.BreakpointReplay

/-! ## 1. Shells at unpermitted cells, and values that name plans -/

/-- **A relation that holds from every heap in which an unpermitted cell is still `suspended`.** The
    relation makes no claim about such a start. It is the one fact the VALUE shell needs: a shell at an
    unpermitted cell either finds it not `suspended` (and writes nothing), or starts from such a heap. -/
class Vacuous (R : Array NeedCell → Array NeedCell → Prop) (W : Nat → Prop) : Prop where
  vacuous : ∀ h h' a (c : NeedCell), h[a]? = some c → c.state = .suspended → ¬ W a → R h h'

/-- Every plan a VALUE names is permitted. -/
def Names (W : Nat → Prop) (v : Result) : Prop := ∀ p, v = .callRef p → W p

/-- **A computation whose completed values name only permitted plans**, read through `sel` (`id` for a
    `Result`, `Prod.fst` for a counted result). -/
def ValSafe {α : Type} (W : Nat → Prop) (sel : α → Result) (m : EvalM α) : Prop :=
  ∀ s x t, m.runState s = (.ok x, t) → Names W (sel x)

section Values
variable {W : Nat → Prop}

theorem ValSafe.bind {α β : Type} {sel : β → Result} {m : EvalM α} {f : α → EvalM β}
    (hf : ∀ x, ValSafe W sel (f x)) : ValSafe W sel (m >>= f) := by
  intro s y t h
  rw [bind_run] at h
  rcases hm : m.runState s with ⟨_ | x, u⟩ <;> rw [hm] at h
  · cases h
  · exact hf x u y t h
  · cases h

theorem ValSafe.map {α β : Type} {sel : β → Result} {f : α → β} {m : EvalM α}
    (hm : ValSafe W (fun x => sel (f x)) m) : ValSafe W sel (f <$> m) := by
  intro s y t h
  rw [map_run] at h
  rcases hr : m.runState s with ⟨_ | x, u⟩ <;> rw [hr] at h
  · cases h
  · cases h
    exact hm s x _ hr
  · cases h

theorem ValSafe.bind_pure {α : Type} {sel : α → Result} {m : EvalM α} (hm : ValSafe W sel m) :
    ValSafe W id (m >>= fun x => pure (sel x)) := by
  intro s y t h
  rw [bind_run] at h
  rcases hr : m.runState s with ⟨_ | x, u⟩ <;> rw [hr] at h
  · cases h
  · cases h
    exact hm s x _ hr
  · cases h

/-- A missing output is marked nested; nothing else changes (`SupplyCorrespondence.nested_run`). -/
theorem nested_runState {α : Type} (m : EvalM α) (s : EvalState) :
    (KatLang.withNestedMissingOutput m).runState s =
      (match m.runState s with
       | (.ok value, t) => (.ok value, t)
       | (.error err, t) => (.error err.nestMissingOutput, t)
       | (.incomplete, t) => (.incomplete, t)) := by
  simp only [KatLang.withNestedMissingOutput, bind_run, evalAttempt_run]
  rcases m.runState s with ⟨out, t⟩
  cases out <;> rfl

theorem ValSafe.withNestedMissingOutput {α : Type} {sel : α → Result} {m : EvalM α}
    (hm : ValSafe W sel m) : ValSafe W sel (KatLang.withNestedMissingOutput m) := by
  intro s y t h
  rw [nested_runState] at h
  rcases hr : m.runState s with ⟨_ | x | _, u⟩ <;> rw [hr] at h
  · cases h
  · cases h
    exact hm s _ _ hr
  · cases h

end Values

variable {R : Array NeedCell → Array NeedCell → Prop} {W : Nat → Prop} [inst : Records R W]
  [vac : Vacuous R W]
include inst

omit vac in
/-- A value read whose completed values name only permitted plans, followed by a continuation that is
    disciplined at such values. -/
theorem Disc.bind_safe {α β : Type} {sel : α → Result} {m : EvalM α} {f : α → EvalM β}
    (hm : Disc R m) (hs : ValSafe W sel m) (hf : ∀ x, Names W (sel x) → Disc R (f x)) :
    Disc R (m >>= f) := by
  intro s
  rw [bind_run]
  have k := hm s
  rcases hr : m.runState s with ⟨_ | x, t⟩ <;> rw [hr] at k
  · exact k
  · exact Records.trans k (hf x (hs s x t hr) t)
  · exact k

omit vac in
/-- **THE DECODE**: a value that names only permitted plans decodes to a permitted plan, or fails with no
    write. -/
theorem disc_decodeCallRef_bind {β : Type} {f : Nat → EvalM β} (v : Result) (hv : Names W v)
    (hf : ∀ p, W p → Disc R (f p)) : Disc R (decodeCallRef v >>= f) := by
  cases v <;> first
    | exact Disc.error_bind _ _
    | exact Disc.pure_bind _ (hf _ (hv _ rfl))

/-! ## 2. The VALUE shell and the decode sites -/

include vac in
/-- **THE VALUE SHELL NEEDS NO PERMISSION.** At a permitted cell it is `disc_step`. At an unpermitted
    cell a `completed` or `evaluating` state is answered with no write, and a `suspended` one is a start
    the relation makes no claim about (`Vacuous`). -/
theorem disc_step_shell (ev : Expr → EvalCtx → ValEnv → EvalM CountedResult)
    (route : NeedPlan.Route) (demand : Nat → EvalM CountedResult)
    (hev : ∀ e c v, Disc R (ev e c v))
    (hspread : ∀ e c v, Disc R (route.spread e c v))
    (htarget : ∀ f c, Disc R (route.target f c))
    (hnormal : ∀ g c, Disc R (route.normalize g c))
    (hdispatch : ∀ o g cells c v n, Disc R (route.dispatch o g cells c v n))
    (hclassify : ∀ shape, Disc R (route.classify shape))
    (hproject : ∀ c, Disc R (route.project c))
    (hdemand : ∀ b, Disc R (demand b)) (a : Nat) :
    Disc R (NeedDemand.step ev route demand a) := by
  by_cases hW : W a
  · exact disc_step ev route demand hev hspread htarget hnormal hdispatch hclassify hproject hdemand a hW
  · unfold NeedDemand.step
    apply cr_get_bind
    intro st
    split
    · rename_i cell hcell
      split
      · exact At.of_disc (disc_lift _)
      · exact At.of_disc (disc_throw _)
      · rename_i hst
        exact Vacuous.vacuous _ _ a cell hcell hst hW
    · exact At.of_disc (disc_throw _)

omit vac in
/-- **THE LINK DECODER** records at the plan its receiver VALUE names: permitted when the demand's
    values name only permitted plans. -/
theorem disc_decodeCallee_safe (classify : NeedPlan.CallShape → EvalM PlanRoute)
    (hclassify : ∀ shape, Disc R (classify shape))
    (demand : Nat → EvalM CountedResult) (hdemand : ∀ a, Disc R (demand a))
    (hsafe : ∀ a, ValSafe W Prod.fst (demand a)) (a : Nat) :
    Disc R (NeedLink.decodeCallee classify demand a) := by
  unfold NeedLink.decodeCallee
  refine Disc.bind (disc_receiverCell a) (fun receiver => ?_)
  refine Disc.bind_safe (hdemand receiver) (hsafe receiver) (fun x hx => ?_)
  rcases x with ⟨value, n⟩
  exact disc_decodeCallRef_bind value hx (fun p hp => disc_calleeCell classify hclassify p hp)

omit vac in
theorem disc_linkValue_safe (classify : NeedPlan.CallShape → EvalM PlanRoute)
    (hclassify : ∀ shape, Disc R (classify shape))
    (demand : Nat → EvalM CountedResult) (hdemand : ∀ a, Disc R (demand a))
    (hsafe : ∀ a, ValSafe W Prod.fst (demand a)) (a : Nat) :
    Disc R (NeedLink.value classify demand a) :=
  Disc.bind (disc_decodeCallee_safe classify hclassify demand hdemand hsafe a) hdemand

omit vac in
theorem disc_linkCallable_safe (classify : NeedPlan.CallShape → EvalM PlanRoute)
    (hclassify : ∀ shape, Disc R (classify shape))
    (demand : Nat → EvalM CountedResult) (hdemand : ∀ a, Disc R (demand a))
    (hsafe : ∀ a, ValSafe W Prod.fst (demand a))
    (project : Nat → EvalM (Option Algorithm)) (hproject : ∀ a, Disc R (project a)) (a : Nat) :
    Disc R (NeedLink.callable classify demand project a) :=
  Disc.bind (disc_decodeCallee_safe classify hclassify demand hdemand hsafe a) hproject

omit vac in
/-- **THE LOOP SETUP** records at the plan its adapter's VALUE names: permitted when the read's values
    name only permitted plans. -/
theorem disc_metaLoopCaptureSourced_safe (classify : NeedPlan.CallShape → EvalM PlanRoute)
    (hclassify : ∀ shape, Disc R (classify shape))
    (read : Nat → EvalM CountedResult) (hread : ∀ a, Disc R (read a))
    (hsafe : ∀ a, ValSafe W Prod.fst (read a))
    (view : Nat → EvalM (List NeedSupply.Sourced)) (hview : ∀ a, W a → Disc R (view a)) (adapter : Nat) :
    Disc R (metaLoopCaptureSourced classify read view adapter) := by
  unfold metaLoopCaptureSourced
  refine Disc.bind_safe (hread adapter) (hsafe adapter) (fun x hx => ?_)
  rcases x with ⟨reference, n⟩
  exact disc_decodeCallRef_bind reference hx (fun p hp =>
    Disc.bind (hview p hp) (fun _ => Disc.bind (disc_loopCalleeCell classify hclassify p hp) (fun _ => disc_pure _)))

/-! ## 3. The recording bodies, given safe answers -/

section Bodies
variable (rec : EvalRec) (hrec : ∀ c, Disc R (rec c))
include hrec

omit vac in
theorem EvalBody.invocationReceiverValue_disc (receiver : Expr) (ctx : EvalCtx) (env : ValEnv) :
    Disc R (EvalBody.invocationReceiverValue rec receiver ctx env) := by
  unfold EvalBody.invocationReceiverValue; cr_tac

omit vac in
theorem EvalBody.plannedReceiverValue_disc (link : NeedCell) (cell : Nat) :
    Disc R (EvalBody.plannedReceiverValue rec link cell) := by
  unfold EvalBody.plannedReceiverValue EvalBody.invocationReceiverValue; cr_tac

omit inst hrec in
/-- **THE INVOCATION RECEIVER READ** returns an `evalCounted` answer or a `referenceReceiverValue` answer. -/
theorem valSafe_invocationReceiverValue
    (hse : ∀ e ctx env, ValSafe W Prod.fst (rec (.evalCounted e ctx env)))
    (hsr : ∀ t g ctx env, ValSafe W id (rec (.referenceReceiverValue t g ctx env)))
    (receiver : Expr) (ctx : EvalCtx) (env : ValEnv) :
    ValSafe W id (EvalBody.invocationReceiverValue rec receiver ctx env) := by
  unfold EvalBody.invocationReceiverValue
  refine ValSafe.bind (fun o => ?_)
  cases o with
  | none =>
    exact ValSafe.withNestedMissingOutput (ValSafe.bind_pure (hse receiver ctx env))
  | some g => exact hsr receiver g ctx env

omit inst hrec in
/-- **THE PLANNED RECEIVER READ** returns a `demandNeedRecursive` answer or the invocation receiver read. -/
theorem valSafe_plannedReceiverValue
    (hsd : ∀ a, ValSafe W Prod.fst (rec (.demandNeedRecursive a)))
    (hse : ∀ e ctx env, ValSafe W Prod.fst (rec (.evalCounted e ctx env)))
    (hsr : ∀ t g ctx env, ValSafe W id (rec (.referenceReceiverValue t g ctx env)))
    (link : NeedCell) (cell : Nat) :
    ValSafe W id (EvalBody.plannedReceiverValue rec link cell) := by
  have hd : ValSafe W id (Prod.fst <$> rec (.demandNeedRecursive cell)) := ValSafe.map (hsd cell)
  unfold EvalBody.plannedReceiverValue
  split
  · split
    · exact valSafe_invocationReceiverValue rec hse hsr _ _ _
    · exact hd
  · exact hd

variable (hsd : ∀ a, ValSafe W Prod.fst (rec (.demandNeedRecursive a)))
  (hse : ∀ e ctx env, ValSafe W Prod.fst (rec (.evalCounted e ctx env)))
  (hsr : ∀ t g ctx env, ValSafe W id (rec (.referenceReceiverValue t g ctx env)))
include hsd hse hsr

omit vac in
/-- **D-3: THE PLANNED CALLEE READ** (the production route's `project`) records at the plan its receiver
    VALUE names. -/
theorem EvalBody.plannedLinkCallable_safe (link : Nat) :
    Disc R (EvalBody.plannedLinkCallable rec link) := by
  unfold EvalBody.plannedLinkCallable
  refine Disc.bind (disc_receiverCell link) (fun cell => ?_)
  apply cr_get_bind
  intro st
  split
  · rename_i linkCell _
    refine At.of_disc (Disc.bind_safe (EvalBody.plannedReceiverValue_disc rec hrec linkCell cell)
      (valSafe_plannedReceiverValue rec hsd hse hsr linkCell cell) (fun value hv => ?_))
    refine disc_decodeCallRef_bind value hv (fun p hp => ?_)
    refine Disc.bind (disc_calleeCell _ (by cr_tac) p hp) (fun callee => ?_)
    exact hrec _
  · exact At.of_disc (disc_throw _)

include vac in
/-- **THE VALUE DEMAND** needs no permission: its shell is `disc_step_shell`, and its plan execution's
    callee read is the planned callee read. -/
theorem EvalBody.demandNeedRecursive_safe (address : Nat) :
    Disc R (EvalBody.demandNeedRecursive rec address) := by
  unfold EvalBody.demandNeedRecursive
  refine disc_step_shell _ _ _ ?_ ?_ ?_ ?_ ?_ ?_
    (fun link => EvalBody.plannedLinkCallable_safe rec hrec hsd hse hsr link) ?_ address
  all_goals cr_tac

omit vac hsd in
/-- **THE `.Algorithm` CALLEE** records at the plan the invocation receiver read names. -/
theorem EvalBody.algorithmCalleeOf_safe (receiver : Expr) (ctx : EvalCtx) (env : ValEnv) :
    Disc R (EvalBody.algorithmCalleeOf rec receiver ctx env) := by
  unfold EvalBody.algorithmCalleeOf
  refine Disc.bind_safe (EvalBody.invocationReceiverValue_disc rec hrec receiver ctx env)
    (valSafe_invocationReceiverValue rec hse hsr receiver ctx env) (fun value hv => ?_)
  refine disc_decodeCallRef_bind value hv (fun p hp => ?_)
  refine Disc.bind (disc_calleeCell _ (by cr_tac) p hp) (fun cell => ?_)
  cr_tac

omit vac hsd hse hsr in
/-- **THE `.Algorithm` INTRINSIC** records at the plan its ARGUMENT names (`algorithmOfValue_disc_at`). -/
theorem EvalBody.algorithmOfValue_safe (val : Result) (argsOpt : Option OutputBundle) (ctx : EvalCtx)
    (env : ValEnv) (hval : Names W val) :
    Disc R (EvalBody.algorithmOfValue rec val argsOpt ctx env) :=
  EvalBody.algorithmOfValue_disc_at rec hrec val argsOpt ctx env hval

omit vac in
/-- **`Invoke`** executes the plan its ARGUMENT names, recording at it on the `.algorithm` route whatever
    its VALUE state; the plan execution's callee read is the planned callee read. -/
theorem EvalBody.invokeCallReferenceValue_safe (val : Result) (hval : Names W val) :
    Disc R (EvalBody.invokeCallReferenceValue rec val) := by
  unfold EvalBody.invokeCallReferenceValue
  cases val <;> first
    | exact disc_evalError _
    | exact disc_invoke _ (by cr_tac) (by cr_tac) (by cr_tac) (by cr_tac) (by cr_tac)
        (fun link => EvalBody.plannedLinkCallable_safe rec hrec hsd hse hsr link) _ (hval _ rfl)

set_option hygiene false in
/-- `cr_tac` (`HeapInsertionCalleeRecords.lean`) with NO permission: the lemmas that record at a given or
    decoded address (`disc_calleeCell`, `disc_deferredCalleeCell`, `disc_step`, `disc_execute`, `disc_invoke`,
    `disc_decodeCallee` and its two channels, `bindUserHead_disc`) are removed, and their safe forms take their place:
    the VALUE shell `disc_step_shell`, the decoder and loop setup over safe reads (whose `ValSafe`
    premises close from `hsd`), the planned callee read and the user head; `disc_deferredCalleeCell` applies
    only where a permission for its address is in context, as the loop setup grants its view
    (`disc_metaLoopCaptureSourced_safe`, owner decision C2-1). An inline `calleeCell` that
    no safe form covers is left unsolved, so a body proved by this procedure records only where the
    safe forms permit. -/
macro "ur_tac" : tactic => `(tactic| without_info_trees ((try cr_unfold_rec) <;> repeat' (first
  | cr_rec
  | cr_hyp
  | cr_absurd
  | (with_reducible apply cr_get_bind)
  | (with_reducible apply At.bind)
  | (with_reducible apply At.set; exact Records.refl _)
  | (with_reducible apply Disc.withCtx)
  | (with_reducible apply Disc.captureMeta)
  | (with_reducible apply Disc.attempt)
  | (with_reducible apply Disc.map)
  | (with_reducible apply Disc.bind)
  | (with_reducible apply disc_pure)
  | (with_reducible apply disc_get)
  | (with_reducible apply disc_throw)
  | (with_reducible apply disc_evalError)
  | (with_reducible apply disc_lift)
  | (with_reducible apply disc_allocate)
  | (with_reducible apply disc_allocateAs)
  | (with_reducible apply disc_supply)
  | (with_reducible apply disc_mapM)
  | (with_reducible apply disc_form)
  | (with_reducible apply disc_slot)
  | (with_reducible apply disc_prepare)
  | (with_reducible apply disc_routeOf)
  | (with_reducible apply disc_projectionStep)
  | (with_reducible apply disc_receiverCell)
  | (with_reducible apply disc_linkCallable_safe)
  | (with_reducible apply disc_linkValue_safe)
  | (with_reducible apply disc_decodeCallee_safe)
  | (with_reducible apply disc_metaLoopCaptureSourced_safe)
  | (with_reducible apply disc_deferredCalleeCell; assumption)
  | (with_reducible apply disc_step_shell)
  | (with_reducible apply disc_reify)
  | (with_reducible apply disc_reference)
  | (with_reducible apply disc_viewCells)
  | (with_reducible apply cr_modify; intro s; exact Records.refl _)
  | (with_reducible apply cr_forIn)
  | (with_reducible apply cr_forM)
  | (with_reducible apply cr_foldlM)
  | (with_reducible apply cr_formLeftToRight)
  | (with_reducible apply cr_discover)
  | (with_reducible apply cr_selectWith)
  | (with_reducible apply cr_selectViewWith)
  | (with_reducible apply cr_lazyDiscover)
  | (with_reducible apply cr_selectPositionsWith)
  | (with_reducible apply cr_peelSpreadLayers)
  | (with_reducible apply cr_bindPatterns)
  | (with_reducible apply cr_selectFamily)
  | (with_reducible apply cr_collectSingleAtomicNumbers)
  | (with_reducible apply cr_minLoop)
  | (with_reducible apply cr_maxLoop)
  | (with_reducible apply cr_resolveAlgForOpen)
  | (with_reducible apply cr_openStructure)
  | (with_reducible apply cr_resolveAliasStepWith)
  | (with_reducible apply cr_staticPathSelectWith)
  | (with_reducible apply cr_aliasRouteIsIntrinsicWith)
  | (with_reducible apply cr_lookupOpenProperties)
  | (with_reducible apply cr_lookupOpenPropertiesInParentChain)
  | (with_reducible apply KatLang.CalleeRecords.EvalBody.terminalAccess_disc rec hrec)
  | (with_reducible apply KatLang.CalleeRecords.EvalBody.unpackedHead_disc rec hrec)
  | (with_reducible apply KatLang.UnrecordedSites.EvalBody.bindUserHead_safe rec hrec hsd hse hsr)
  | (with_reducible apply KatLang.UnrecordedSites.EvalBody.plannedLinkCallable_safe rec hrec hsd hse hsr)
  | (with_reducible apply KatLang.CalleeRecords.EvalBody.staticReferenceTerminal_disc rec hrec)
  | (with_reducible apply KatLang.CalleeRecords.EvalBody.transparentCollectorSlice_disc rec hrec)
  | (with_reducible apply KatLang.CalleeRecords.EvalBody.transparentRetainedCell_disc rec hrec)
  | (with_reducible apply KatLang.CalleeRecords.EvalBody.retainedSliceAt_disc rec hrec)
  | (with_reducible apply KatLang.CalleeRecords.EvalBody.writtenCollectorSlice_disc rec hrec)
  | (with_reducible apply retainedCollectorBuiltin_disc rec hrec)
  | (with_reducible apply cr_outputRowsCollect rec hrec)
  | (with_reducible apply cr_explicitRowsCollect rec hrec)
  | (with_reducible apply cr_listLiteralCollect rec hrec)
  | (with_reducible apply cr_sequenceConstructLoop rec hrec)
  | (with_reducible apply cr_prepareControls rec hrec)
  | (with_reducible apply cr_reduceChain)
  | (with_reducible apply cr_filterLoop rec hrec)
  | (with_reducible apply cr_mapLoop rec hrec)
  | (with_reducible apply cr_repeatLoop rec hrec)
  | (with_reducible apply cr_capabilities)
  | (with_reducible apply CapsDisc.mk)

  | split
  | cr_intro_syntactic
  | cr_zeta
  | cr_whnf_core
  | cr_unfold_head
  | (with_reducible apply At.of_disc)
  | (cr_unfold_rec; cr_hyp))))

/-- The head of a user algorithm: the unpacked head, then the binder over the VALUE shell. -/
theorem EvalBody.bindUserHead_safe (patterns : List NeedPattern) (cells : List Nat) :
    Disc R (EvalBody.bindUserHead rec patterns cells) := by
  unfold EvalBody.bindUserHead; ur_tac

omit vac hse hsr in
theorem EvalBody.aliasOriginBinding?_safe (a : Algorithm) (ctx : EvalCtx) :
    Disc R (EvalBody.aliasOriginBinding? rec a ctx) := by
  unfold EvalBody.aliasOriginBinding?; ur_tac

omit vac hse hsr in
theorem EvalBody.linkCallable_safe (address : Nat) :
    Disc R (EvalBody.linkCallable rec address) := by
  unfold EvalBody.linkCallable; ur_tac

omit vac hse hsr in
theorem EvalBody.linkValue_safe (address : Nat) :
    Disc R (EvalBody.linkValue rec address) := by
  unfold EvalBody.linkValue; ur_tac

theorem EvalBody.evalNeedUserSupply_safe (callee : Algorithm) (cells : List Nat) (ctx : EvalCtx) (env : ValEnv) :
    Disc R (EvalBody.evalNeedUserSupply rec callee cells ctx env) := by
  unfold EvalBody.evalNeedUserSupply; ur_tac

theorem EvalBody.evalNeedFamilySupply_safe (callee : Algorithm) (cells : List Nat) (ctx : EvalCtx) (env : ValEnv)
    (calleeName : String) :
    Disc R (EvalBody.evalNeedFamilySupply rec callee cells ctx env calleeName) := by
  unfold EvalBody.evalNeedFamilySupply; ur_tac

theorem EvalBody.runNeedStepSlots_safe (step : Algorithm) (ctx : EvalCtx) (env : ValEnv)
    (cells : List NeedSupply.Sourced) (stepName : String) :
    Disc R (EvalBody.runNeedStepSlots rec step ctx env cells stepName) := by
  unfold EvalBody.runNeedStepSlots EvalBody.runNeedStepWith; ur_tac

theorem EvalBody.runNeedWhileRound_safe (step : Algorithm) (ctx : EvalCtx) (env : ValEnv)
    (cells : List NeedSupply.Sourced) (stepName : String) :
    Disc R (EvalBody.runNeedWhileRound rec step ctx env cells stepName) := by
  unfold EvalBody.runNeedWhileRound EvalBody.runNeedStepWith; ur_tac

theorem EvalBody.evalZeroArgumentDemandOutputCounted_safe (a : Algorithm) (ctx : EvalCtx) (env : ValEnv) :
    Disc R (EvalBody.evalZeroArgumentDemandOutputCounted rec a ctx env) := by
  unfold EvalBody.evalZeroArgumentDemandOutputCounted; ur_tac

theorem EvalBody.zeroArgPropertyCalculation_safe (request : ZeroArgPropertyRequest) (resolvedAlgorithm : Algorithm)
    (ctx : EvalCtx) (env : ValEnv) :
    Disc R (EvalBody.zeroArgPropertyCalculation rec request resolvedAlgorithm ctx env) := by
  unfold EvalBody.zeroArgPropertyCalculation; ur_tac

theorem EvalBody.zeroArgPropertyPublication_safe (accessKind : ZeroArgPropertyAccessKind) (owner : Algorithm)
    (binding : PropDef) (resolvedAlgorithm : Algorithm) (ctx : EvalCtx) (env : ValEnv)
    (request : ZeroArgPropertyRequest) :
    Disc R (EvalBody.zeroArgPropertyPublication rec accessKind owner binding resolvedAlgorithm ctx env request) := by
  have hcalc : ∀ q, Disc R (EvalBody.zeroArgPropertyCalculation rec q resolvedAlgorithm ctx env) :=
    fun q => EvalBody.zeroArgPropertyCalculation_safe rec hrec hsd hse hsr q resolvedAlgorithm ctx env
  unfold EvalBody.zeroArgPropertyPublication; ur_tac

theorem EvalBody.evalZeroArgPropertyAccessCounted_safe (accessKind : ZeroArgPropertyAccessKind) (owner : Algorithm)
    (binding : PropDef) (resolvedAlgorithm : Algorithm) (ctx : EvalCtx) (env : ValEnv)
    (request : ZeroArgPropertyRequest) :
    Disc R (EvalBody.evalZeroArgPropertyAccessCounted rec accessKind owner binding resolvedAlgorithm ctx env request) := by
  have hpub : ∀ c e, Disc R (EvalBody.zeroArgPropertyPublication rec accessKind owner binding resolvedAlgorithm c e request) :=
    fun c e => EvalBody.zeroArgPropertyPublication_safe rec hrec hsd hse hsr accessKind owner binding resolvedAlgorithm c e request
  unfold EvalBody.evalZeroArgPropertyAccessCounted; ur_tac

-- The same body needs the same time under `cr_tac` (META-S3-3).
set_option maxHeartbeats 1600000 in
theorem EvalBody.applyBuiltinCounted_safe (b : Builtin) (args : List ResolvedArgumentAlgorithm) (ctx : EvalCtx)
    (env : ValEnv) :
    Disc R (EvalBody.applyBuiltinCounted rec b args ctx env) := by
  unfold EvalBody.applyBuiltinCounted; ur_tac

end Bodies

/-- The argument a request decodes as a call reference: `algorithmOfValue`'s and
    `invokeCallReferenceValue`'s; no other request decodes one of its arguments. -/
def decodedArg? : EvalCall → Option Result
  | .algorithmOfValue v _ _ _ => some v
  | .invokeCallReferenceValue v => some v
  | _ => none

include vac in
/-- **EVERY EVALUATOR BODY, WITH NO PERMISSION AT ANY GIVEN ADDRESS.** It keeps the relation whenever its
    recursive answers do, the answers of `demandNeedRecursive`, `evalCounted` and `referenceReceiverValue`
    name only permitted plans, and so does the argument it decodes. The 68 record-free bodies need none of
    this (`evalStep_disc_of_recordFree`); the 14 recording bodies are § 2–3. -/
theorem evalStep_safe (rec : EvalRec) (hrec : ∀ c, Disc R (rec c))
    (hsd : ∀ a, ValSafe W Prod.fst (rec (.demandNeedRecursive a)))
    (hse : ∀ e ctx env, ValSafe W Prod.fst (rec (.evalCounted e ctx env)))
    (hsr : ∀ t g ctx env, ValSafe W id (rec (.referenceReceiverValue t g ctx env)))
    (c : EvalCall) (hc : ∀ v, decodedArg? c = some v → Names W v) : Disc R (evalStep rec c) := by
  by_cases hfree : RecordFree c
  · exact evalStep_disc_of_recordFree rec hrec c hfree
  · cases c with
    | aliasOriginBinding? a ctx => exact EvalBody.aliasOriginBinding?_safe rec hrec hsd a ctx
    | linkCallable address => exact EvalBody.linkCallable_safe rec hrec hsd address
    | demandNeedRecursive address => exact EvalBody.demandNeedRecursive_safe rec hrec hsd hse hsr address
    | linkValue address => exact EvalBody.linkValue_safe rec hrec hsd address
    | algorithmOfValue val argsOpt ctx env =>
      exact EvalBody.algorithmOfValue_safe rec hrec val argsOpt ctx env (hc val rfl)
    | algorithmCalleeOf receiver ctx env => exact EvalBody.algorithmCalleeOf_safe rec hrec hse hsr receiver ctx env
    | evalNeedUserSupply callee cells ctx env =>
      exact EvalBody.evalNeedUserSupply_safe rec hrec hsd hse hsr callee cells ctx env
    | evalNeedFamilySupply callee cells ctx env calleeName =>
      exact EvalBody.evalNeedFamilySupply_safe rec hrec hsd hse hsr callee cells ctx env calleeName
    | runNeedStepSlots step ctx env cells stepName =>
      exact EvalBody.runNeedStepSlots_safe rec hrec hsd hse hsr step ctx env cells stepName
    | runNeedWhileRound step ctx env cells stepName =>
      exact EvalBody.runNeedWhileRound_safe rec hrec hsd hse hsr step ctx env cells stepName
    | evalZeroArgumentDemandOutputCounted a ctx env =>
      exact EvalBody.evalZeroArgumentDemandOutputCounted_safe rec hrec hsd hse hsr a ctx env
    | evalZeroArgPropertyAccessCounted accessKind owner binding resolvedAlgorithm ctx env request =>
      exact EvalBody.evalZeroArgPropertyAccessCounted_safe rec hrec hsd hse hsr accessKind owner binding
        resolvedAlgorithm ctx env request
    | applyBuiltinCounted b args ctx env => exact EvalBody.applyBuiltinCounted_safe rec hrec hsd hse hsr b args ctx env
    | invokeCallReferenceValue val =>
      exact EvalBody.invokeCallReferenceValue_safe rec hrec hsd hse hsr val (hc val rfl)
    | _ => exact absurd rfl hfree

end KatLang.UnrecordedSites

/-! ## 4. The protected plan cell -/

namespace KatLang.UnrecordedSites

open KatLang.CalleeRecords (Records Disc)
open KatLang.HeapInsertionInvariant (RecHeapKept Framed stay run_stay unrecorded_of_recorded framed_of_recorded)
open KatLang.PlanAlgorithmBridge (Unrecorded KeepsOn)
open KatLang.EvaluatorDialogue (body body_run)
open KatLang.HeapInsertionBinderExits (isIncomplete_eq_false)
open KatLang.BreakpointReplay

/-- The plan cell exists and is not `suspended`: it has been demanded (`evaluating` or `completed`). -/
def Unsuspended (plan : Nat) (h : Array NeedCell) : Prop := ∃ c, h[plan]? = some c ∧ c.state ≠ .suspended

/-- **THE RELATION OF THIS PASS.** From a heap in which the plan cell is not `suspended`, it is still not
    `suspended`, and every callee record made is at another cell: `RecHeapKept` at the permission
    "any address but the plan". From any other heap it claims nothing. -/
def Protects (plan : Nat) (h h' : Array NeedCell) : Prop :=
  Unsuspended plan h → Unsuspended plan h' ∧ RecHeapKept (· ≠ plan) h h'

theorem Unsuspended.push {plan : Nat} {h : Array NeedCell} (c : NeedCell) (hu : Unsuspended plan h) :
    Unsuspended plan (h.push c) := by
  obtain ⟨d, hd, hs⟩ := hu
  refine ⟨d, ?_, hs⟩
  rw [Array.getElem?_push, ite_eq_right (Nat.ne_of_lt (valid_of_get hd))]
  exact hd

theorem Unsuspended.modify {plan : Nat} {h : Array NeedCell} (a : Nat) (g : NeedCell → NeedCell)
    (hg : ∀ c : NeedCell, c.state ≠ .suspended → (g c).state ≠ .suspended) (hu : Unsuspended plan h) :
    Unsuspended plan (h.modify a g) := by
  obtain ⟨d, hd, hs⟩ := hu
  by_cases hab : a = plan
  · subst hab
    exact ⟨g d, by rw [modify_get, ite_eq_left rfl, hd]; rfl, hg d hs⟩
  · exact ⟨d, by rw [modify_get, ite_eq_right hab]; exact hd, hs⟩

/-- `Protects plan` meets the interface at the permission "any address but the plan": the VALUE shell writes
    only `evaluating` and `completed`, so a demanded plan cell stays demanded. -/
instance (plan : Nat) : Records (Protects plan) (· ≠ plan) where
  refl := fun h hu => ⟨hu, RecHeapKept.refl _ h⟩
  trans := fun k1 k2 hu => ⟨(k2 (k1 hu).1).1, (k1 hu).2.trans (k2 (k1 hu).1).2⟩
  push := fun h c hc hu => ⟨hu.push c, RecHeapKept.push _ h c hc⟩
  frame := fun h a g hs hc hst hu =>
    ⟨hu.modify a g (fun c hc' => by rw [hst c]; exact hc'), RecHeapKept.frame _ h a g hs hc⟩
  stateWrite := fun h a _ hst hu =>
    ⟨hu.modify a _ (fun _ _ => hst), RecHeapKept.frame _ h a _ (fun _ => rfl) (fun _ => rfl)⟩
  record := fun a k c0 hc0 hnone hplan hW k01 hu =>
    ⟨(k01 hu).1.modify a _ (fun _ hc => hc), RecHeapKept.record a k c0 hc0 hnone hplan hW (k01 hu).2⟩

/-- A shell at the plan cell while it is `suspended` starts from a heap `Protects plan` claims nothing about. -/
instance (plan : Nat) : Vacuous (Protects plan) (· ≠ plan) where
  vacuous := fun h h' a c hc hst hW hu => by
    have hap : a = plan := Classical.byContradiction (fun hne => hW hne)
    subst hap
    obtain ⟨d, hd, hs⟩ := hu
    rw [hc] at hd
    cases hd
    exact absurd hst hs

/-- **E-18.3's evaluating mark** gives the premise: at a demand-triggered flight the plan cell is
    `evaluating` (`PlanConservativityAdmissible.Active`). -/
theorem unsuspended_of_active {a : Nat} {s : EvalState} (h : KatLang.PlanConservativityAdmissible.Active a s) :
    Unsuspended a s.needs := by
  obtain ⟨c, hc, hst⟩ := h
  exact ⟨c, hc, by rw [hst]; intro h; cases h⟩

/-! ## 5. The remaining premise: runs that meet no hazard -/

/-- The value is a reference to the plan cell. -/
def namesB (plan : Nat) : Result → Bool
  | .callRef p => p == plan
  | _ => false

/-- The request decodes a reference to the plan cell from its own argument. -/
def decodesArgB (plan : Nat) (c : EvalCall) : Bool :=
  match decodedArg? c with
  | some v => namesB plan v
  | none => false

/-- The request is one whose answer a decode site reads, and its PRODUCTION answer from `s` is a reference to
    the plan cell. -/
def answerNamesB (plan : Nat) : (c : EvalCall) → EvalState → Bool
  | .demandNeedRecursive a, s =>
    match ((evalUnbounded (.demandNeedRecursive a)).runState s).1 with
    | .ok v => namesB plan v.1
    | .error _ => false
    | .incomplete => false
  | .evalCounted e ctx env, s =>
    match ((evalUnbounded (.evalCounted e ctx env)).runState s).1 with
    | .ok v => namesB plan v.1
    | .error _ => false
    | .incomplete => false
  | .referenceReceiverValue t g ctx env, s =>
    match ((evalUnbounded (.referenceReceiverValue t g ctx env)).runState s).1 with
    | .ok v => namesB plan v
    | .error _ => false
    | .incomplete => false
  | _, _ => false

/-- **THE HAZARDS** of the plan cell: a request entered at `s` that decodes a reference to the plan from its
    argument, or whose production answer a decode site would read as one. -/
def hazardB (plan : Nat) (c : EvalCall) (s : EvalState) : Bool :=
  decodesArgB plan c || answerNamesB plan c s

/-- **HAZARD-FREE**: the breakpoint replay at the plan's hazards completes at some fuel, i.e. the production
    derivation of `c` from `s` enters no hazard (`BreakpointReplay.openBreakAt_prefix`). -/
def HazardFree (plan : Nat) (c : EvalCall) (s : EvalState) : Prop :=
  ∃ n, Completes (openBreakAt (hazardB plan) n c) s

/-- Hazard-freedom at one fuel, decided by running the replay (the compiled evaluator decides it on guard
    states). -/
def hazardFreeAtB (plan n : Nat) (c : EvalCall) (s : EvalState) : Bool :=
  !((openBreakAt (hazardB plan) n c).runState s).1.isIncomplete

theorem hazardFree_of_hazardFreeAtB {plan n : Nat} {c : EvalCall} {s : EvalState}
    (h : hazardFreeAtB plan n c s = true) : HazardFree plan c s := by
  refine ⟨n, fun hi => ?_⟩
  unfold EvalM.IsIncompleteAt at hi
  simp only [hazardFreeAtB, hi] at h
  cases h

theorem names_of_namesB {plan : Nat} {v : Result} (h : namesB plan v = false) : Names (· ≠ plan) v := by
  intro p hp hpe
  subst hp hpe
  simp [namesB] at h

theorem stop_false_of_avoiding {stop : EvalCall → EvalState → Bool} {n : Nat} {c : EvalCall} {s : EvalState}
    {r : EvalOutcome c.Ret × EvalState} (h : AvoidingDerives stop n c s r) : stop c s = false := by
  cases h with
  | step _ _ _ _ _ hstop _ => exact hstop

/-- An avoiding derivation's result is the production answer. -/
theorem production_of_avoiding {stop : EvalCall → EvalState → Bool} {n : Nat} {c : EvalCall} {s : EvalState}
    {r : EvalOutcome c.Ret × EvalState} (h : AvoidingDerives stop n c s r) : (evalUnbounded c).runState s = r := by
  obtain ⟨hfuel, hcomp⟩ := (derives_iff_fuel n c s r).1 (avoidingDerives_derives h)
  exact ((production_completes_iff c s r).2 ⟨n, hfuel, hcomp⟩).1

/-- **EVERY DERIVATION THAT AVOIDS THE HAZARDS KEEPS THE PLAN CELL PROTECTED.** At each node, the completed
    recursive answers are derivations that avoid the hazards too, so they are production answers that name
    no plan (each node's own entry is no hazard), and the node's arguments decode no reference to it. -/
theorem avoiding_protects {plan n : Nat} {c : EvalCall} {s : EvalState} {r : EvalOutcome c.Ret × EvalState}
    (h : AvoidingDerives (hazardB plan) n c s r) : Protects plan s.needs r.2.needs := by
  induction h with
  | step n rec hrec c s hstop hc ih =>
    have hcompl : ∀ c' s', ((rec c').runState s').1.isIncomplete = false → Completes (rec c') s' := by
      intro c' s' hinc hi
      unfold EvalM.IsIncompleteAt at hi
      rw [hi] at hinc
      cases hinc
    have hstay_off : ∀ c' s', ((rec c').runState s').1.isIncomplete = true →
        (stay rec c').runState s' = (.incomplete, s') := by
      intro c' s' hinc
      simp only [stay, hinc]
      rfl
    have hstay_on : ∀ c' s', ¬ ((rec c').runState s').1.isIncomplete = true →
        (stay rec c').runState s' = (rec c').runState s' := by
      intro c' s' hinc
      simp only [stay, hinc]
      rfl
    have hdisc : ∀ c', Disc (Protects plan) (stay rec c') := by
      intro c' s'
      by_cases hinc : ((rec c').runState s').1.isIncomplete = true
      · rw [hstay_off c' s' hinc]
        exact Records.refl (R := Protects plan) _
      · rw [hstay_on c' s' hinc]
        exact ih c' s' (hcompl c' s' (Bool.eq_false_iff.mpr hinc))
    have hans : ∀ c' s' x t, (stay rec c').runState s' = (.ok x, t) →
        answerNamesB plan c' s' = false ∧ (evalUnbounded c').runState s' = (.ok x, t) := by
      intro c' s' x t hr
      by_cases hinc : ((rec c').runState s').1.isIncomplete = true
      · rw [hstay_off c' s' hinc] at hr
        cases hr
      · rw [hstay_on c' s' hinc] at hr
        have hd := hrec c' s' (hcompl c' s' (Bool.eq_false_iff.mpr hinc))
        have hz := stop_false_of_avoiding hd
        simp only [hazardB, Bool.or_eq_false_iff] at hz
        exact ⟨hz.2, (production_of_avoiding hd).trans hr⟩
    have hsd : ∀ a, ValSafe (· ≠ plan) Prod.fst (stay rec (.demandNeedRecursive a)) := by
      intro a s' x t hr
      obtain ⟨hz, he⟩ := hans (.demandNeedRecursive a) s' x t hr
      simp only [answerNamesB, he] at hz
      exact names_of_namesB hz
    have hse : ∀ e ctx env, ValSafe (· ≠ plan) Prod.fst (stay rec (.evalCounted e ctx env)) := by
      intro e ctx env s' x t hr
      obtain ⟨hz, he⟩ := hans (.evalCounted e ctx env) s' x t hr
      simp only [answerNamesB, he] at hz
      exact names_of_namesB hz
    have hsr : ∀ t g ctx env, ValSafe (· ≠ plan) id (stay rec (.referenceReceiverValue t g ctx env)) := by
      intro tg g ctx env s' x t hr
      obtain ⟨hz, he⟩ := hans (.referenceReceiverValue tg g ctx env) s' x t hr
      simp only [answerNamesB, he] at hz
      exact names_of_namesB hz
    have hdec : ∀ v, decodedArg? c = some v → Names (· ≠ plan) v := by
      intro v hv
      apply names_of_namesB
      simp only [hazardB, Bool.or_eq_false_iff, decodesArgB, hv] at hstop
      exact hstop.1
    have hkeep := evalStep_safe (stay rec) hdisc hsd hse hsr c hdec s
    have hne : ((evalStep rec c).runState s).1 ≠ .incomplete := fun he =>
      hc (normalize_of_incomplete _ s he)
    have hrun : (evalStep (stay rec) c).runState s = (evalStep rec c).runState s := by
      rw [← body_run, ← body_run]
      refine run_stay rec (body c s) ?_
      rw [body_run]
      exact isIncomplete_eq_false hne
    rw [hrun] at hkeep
    rw [normalize_of_complete _ s hne]
    exact hkeep

/-- A completed replay at the hazards: production keeps the plan cell protected. -/
theorem replay_protects {plan n : Nat} {c : EvalCall} {s : EvalState}
    (h : Completes (openBreakAt (hazardB plan) n c) s) :
    Protects plan s.needs ((evalUnbounded c).runState s).2.needs := by
  have hd := (avoidingDerives_iff (hazardB plan) n c s _).2 ⟨rfl, h⟩
  rw [production_of_avoiding hd]
  exact avoiding_protects hd

/-- **THE PRODUCTION THEOREM.** Every production evaluator operation that is hazard-free whenever it completes
    keeps the plan cell protected: from a state in which the plan cell is not `suspended`, it stays so and no
    callee record is made at it. A run that never completes returns its entry state. -/
theorem production_protects (plan : Nat) (c : EvalCall) (s : EvalState)
    (hfree : ProductionCompletes (evalUnbounded c) s → HazardFree plan c s) :
    Protects plan s.needs ((evalUnbounded c).runState s).2.needs := by
  by_cases hp : ProductionCompletes (evalUnbounded c) s
  · obtain ⟨n, hn⟩ := hfree hp
    exact replay_protects hn
  · rw [production_incomplete_state c s hp]
    exact Records.refl (R := Protects plan) _

/-- **`Unrecorded plan` IS KEPT** by every hazard-free production operation from a state in which the plan
    cell is not `suspended` and holds no callee record. -/
theorem production_unrecorded {plan : Nat} (c : EvalCall) (s : EvalState)
    (hu : Unsuspended plan s.needs) (hs : Unrecorded plan s)
    (hfree : ProductionCompletes (evalUnbounded c) s → HazardFree plan c s) :
    Unrecorded plan ((evalUnbounded c).runState s).2 := by
  obtain ⟨_, k⟩ := production_protects plan c s hfree hu
  obtain ⟨d, hd, _⟩ := hu
  exact unrecorded_of_recorded k (fun h => h rfl) (valid_of_get hd) hs

/-- A production run that has recorded the demanded plan refutes hazard-freedom at every replay fuel. -/
theorem not_hazardFree_of_recorded {plan : Nat} {c : EvalCall} {s : EvalState}
    (hu : Unsuspended plan s.needs) (hs : Unrecorded plan s)
    (hr : ¬ Unrecorded plan ((evalUnbounded c).runState s).2) : ¬ HazardFree plan c s :=
  fun hfree => hr (production_unrecorded c s hu hs (fun _ => hfree))

/-- **THE INVARIANT `Framed` IS KEPT** by every hazard-free production operation from a state in which the
    plan cell is not `suspended` (`HeapInsertionInvariant.framed_of_recorded`). -/
theorem production_framed {base plan : Nat} (c : EvalCall) (s : EvalState)
    (hu : Unsuspended plan s.needs) (hs : Framed base plan s)
    (hfree : ProductionCompletes (evalUnbounded c) s → HazardFree plan c s) :
    Framed base plan ((evalUnbounded c).runState s).2 := by
  obtain ⟨_, k⟩ := production_protects plan c s hfree hu
  exact framed_of_recorded hs k (fun h => h rfl)

/-- The preservation obligation `KeepsOn D (Unrecorded plan)` of a production operation, on a domain of
    states where the plan cell is demanded and unrecorded and the run is hazard-free. -/
theorem keepsOn_unrecorded_production {plan : Nat} {D : EvalState → Prop} (c : EvalCall)
    (hD : ∀ s, D s → Unsuspended plan s.needs ∧ Unrecorded plan s ∧
      (ProductionCompletes (evalUnbounded c) s → HazardFree plan c s)) :
    KeepsOn D (Unrecorded plan) (evalUnbounded c) :=
  fun s hs _ => (hD s hs).2.2 |> production_unrecorded c s (hD s hs).1 (hD s hs).2.1

/-- **THE TAIL OBLIGATION `ktail`** of the `.Algorithm` bridges (`HeapInsertionInvariant.algorithm_bridge_*`)
    for one receiver VALUE: the tail `algorithmOfValue v (some args)` is one production operation. Its own
    entry is a hazard exactly when `v` is the plan cell's reference (the self-observation witness). -/
theorem keepsOn_unrecorded_tail {plan : Nat} {D : EvalState → Prop} (v : Result) (args : OutputBundle)
    (ctx : EvalCtx) (env : ValEnv)
    (hD : ∀ s, D s → Unsuspended plan s.needs ∧ Unrecorded plan s ∧
      (ProductionCompletes (evalUnbounded (.algorithmOfValue v (some args) ctx env)) s →
        HazardFree plan (.algorithmOfValue v (some args) ctx env) s)) :
    KeepsOn D (Unrecorded plan) (algorithmOfValue v (some args) ctx env) :=
  keepsOn_unrecorded_production (.algorithmOfValue v (some args) ctx env) hD

/-- The request the invocation receiver read makes after its probe. -/
def readTail (receiver : Expr) (ctx : EvalCtx) (env : ValEnv) : Option Algorithm → EvalCall
  | none => .evalCounted receiver ctx env
  | some g => .referenceReceiverValue receiver g ctx env

/-- **THE RECEIVER READ** (`invocationReceiverValue`, the obligation `kread` of the bridges) is two production
    operations: the probe `resolveDotReceiver?`, then the value read `readTail`. Each keeps the plan cell
    protected when it is hazard-free from the state it is entered in. -/
theorem receiverRead_protects (plan : Nat) (receiver : Expr) (ctx : EvalCtx) (env : ValEnv) (s : EvalState)
    (h1 : ProductionCompletes (evalUnbounded (.resolveDotReceiver? receiver ctx)) s →
      HazardFree plan (.resolveDotReceiver? receiver ctx) s)
    (h2 : ∀ o t, (evalUnbounded (.resolveDotReceiver? receiver ctx)).runState s = (.ok o, t) →
      ProductionCompletes (evalUnbounded (readTail receiver ctx env o)) t →
        HazardFree plan (readTail receiver ctx env o) t) :
    Protects plan s.needs ((invocationReceiverValue receiver ctx env).runState s).2.needs := by
  have k1 := production_protects plan _ s h1
  show Protects plan s.needs ((EvalBody.invocationReceiverValue evalUnbounded receiver ctx env).runState s).2.needs
  unfold EvalBody.invocationReceiverValue
  rw [bind_run]
  rcases hr : (EvalRec.resolveDotReceiver? evalUnbounded receiver ctx).runState s with ⟨e | o, t⟩
  · have hr' : (evalUnbounded (.resolveDotReceiver? receiver ctx)).runState s = (.error e, t) := hr
    rw [hr'] at k1
    exact k1
  · have hr' : (evalUnbounded (.resolveDotReceiver? receiver ctx)).runState s = (.ok o, t) := hr
    rw [hr'] at k1
    have k2 := production_protects plan _ t (h2 o t hr')
    cases o with
    | none =>
      show Protects plan s.needs ((KatLang.withNestedMissingOutput
        (evalUnbounded (.evalCounted receiver ctx env) >>= fun out => pure out.fst)).runState t).2.needs
      rw [nested_runState, bind_run]
      rcases hq : (evalUnbounded (.evalCounted receiver ctx env)).runState t with ⟨_ | x, u⟩
      · rw [show readTail receiver ctx env none = .evalCounted receiver ctx env from rfl, hq] at k2
        exact Records.trans (R := Protects plan) k1 k2
      · rw [show readTail receiver ctx env none = .evalCounted receiver ctx env from rfl, hq] at k2
        exact Records.trans (R := Protects plan) k1 k2
      · rw [show readTail receiver ctx env none = .evalCounted receiver ctx env from rfl, hq] at k2
        exact Records.trans (R := Protects plan) k1 k2
    | some g => exact Records.trans (R := Protects plan) k1 k2
  · have hr' : (evalUnbounded (.resolveDotReceiver? receiver ctx)).runState s = (.incomplete, t) := hr
    rw [hr'] at k1
    exact k1

/-- The receiver read keeps `Unrecorded plan` under the same premises, from a demanded, unrecorded plan cell. -/
theorem receiverRead_unrecorded {plan : Nat} (receiver : Expr) (ctx : EvalCtx) (env : ValEnv) (s : EvalState)
    (hu : Unsuspended plan s.needs) (hs : Unrecorded plan s)
    (h1 : ProductionCompletes (evalUnbounded (.resolveDotReceiver? receiver ctx)) s →
      HazardFree plan (.resolveDotReceiver? receiver ctx) s)
    (h2 : ∀ o t, (evalUnbounded (.resolveDotReceiver? receiver ctx)).runState s = (.ok o, t) →
      ProductionCompletes (evalUnbounded (readTail receiver ctx env o)) t →
        HazardFree plan (readTail receiver ctx env o) t) :
    Unrecorded plan ((invocationReceiverValue receiver ctx env).runState s).2 := by
  obtain ⟨_, k⟩ := receiverRead_protects plan receiver ctx env s h1 h2 hu
  obtain ⟨d, hd, _⟩ := hu
  exact unrecorded_of_recorded k (fun h => h rfl) (valid_of_get hd) hs

end KatLang.UnrecordedSites
