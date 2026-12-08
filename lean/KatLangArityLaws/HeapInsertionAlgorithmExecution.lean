import KatLangArityLaws.HeapInsertionConsumerBodies
import KatLangArityLaws.HeapInsertionUnrecordedSites

open KatLang KatLang.CallPlan KatLang.EvaluatorCore

/-!
# The `.Algorithm` route's execution under the heap insertion (ledger E-18.11)

`HeapInsertionConsumerBodies` proves the consumer's bodies with one remaining premise: the `.Algorithm` route's
execution at the cells a demand computes (`AlgorithmExecutionReached`). At each such cell it is `AlgorithmExecutionAt`,
from the states where the demand has marked the cell `evaluating` and the cell's shape has selected that route. This
module proves it.

* AT A CELL OTHER THAN THE PLAN CELL (`algorithmExecutionAt_of`, over `sim_executeAlgorithm`). The callee phase
  (`sim_calleeAlong_algorithm`) first takes the cell's callee link (`sim_calleeCell`): a recorded link is read back,
  otherwise the link is supplied and recorded. At a cell other than the plan cell that record is production's,
  shifted (`sim_setCallee`). The phase then establishes the link's receiver cell (`sim_receiverCell`) and reads the
  receiver VALUE (`sim_plannedReceiverValue`): a parameter receiver's invocation receiver read, otherwise the retained
  receiver cell's demand. It decodes that VALUE and reads the decoded plan's callee cell and CALLABLE
  (`sim_plannedLinkCallable`). The dispatch's name and origin are heap reads through the link's receiver
  (`dispatchNameIn_embed`, `dispatchOriginIn_embed`). Normalization, the plan's one supply and the dispatch are those
  of a written route.
* THE PLAN CELL (`algorithmExecutionReached_of`). `embed` records the plan cell's callee, so executing the plan cell
  diverges (`HeapInsertionConsumerBodiesGuards.algorithm_unrelated`). Once the plan cell has been demanded
  (`Demanded`: `UnrecordedSites.Unsuspended` at every state of `P`), a demand of it is the cycle refusal or its memo,
  never its execution. The bodies keep it demanded: `WriteClosed.frame` admits only writes that never return a cell to
  `suspended`, and every frame write of the bodies meets that (`WriteClosed.unsuspended`).

THE PREMISES, on the production answers alone:
* `hrecs`: every completed answer keeps every cell's suspension and callee record (`RecHeapKept (fun _ => True)`;
  production: `HeapInsertionInvariant.evalUnbounded_recorded`, `evalFuel_recorded`). The route classification between
  the callee read and the callee record therefore keeps the cell a written invocation (`answers_planCellAt`), and `P`
  survives the record (`RecordClosed`, `recordClosed_framed`).
* `ReceiverAt`: the receiver VALUE read at a reached callee link does not name the protected plan, whose callee
  record only the plan side holds. `receiverAt_of_valSafe` consumes the safety result of
  `HeapInsertionUnrecordedSites` for answers that satisfy its `ValSafe` premises. The production-facing consumer
  theorem asks for safety at these reads, since arbitrary heaps can contain memos that return the protected reference.
* `OriginAt`, THE REMAINING GAP: after a completed callee phase, the link does not resolve to the plan cell through
  its receiver's completed memo (`OriginAway`). The dispatch's origin reads that memo, not the VALUE the callee phase
  read. For a retained receiver cell the two agree when the demand's answer is the memo it completes. For a parameter
  receiver the memo is the parameter cell's own. Without the premise the outcomes diverge
  (`HeapInsertionAlgorithmExecutionGuards.origin_unrelated`).

`consumer_after_bodies_demanded` is the demanded-state form of `HeapInsertionConsumerBodies.consumer_after_bodies`
without `hexec`. It allows a domain stronger than `FramedDemanded` so its premises can speak about a particular
family of flights. `hexec` is replaced by `hrecs`, `ReceiverAt` and `OriginAt`, over `ExecutionCalls`
(`BodyCalls` with the receiver read's value and reference reads). `consumer_after_bodies_born_demanded`
discharges `hrecs` and the probe's fuel premise for the evaluator's own answers.
E-18.3's evaluating mark gives `Demanded` at a demand-triggered flight
(`UnrecordedSites.unsuspended_of_active`); an entry before the plan's first demand is not covered. The demand body over
`embedPaths` (E-18.11's numeric materialization path) is a separate obligation. The shift tables, the frozen layers
and the evaluator are unchanged.
-/

namespace KatLang.HeapInsertionAlgorithmExecution

open KatLang.HeapInsertion
open KatLang.PlanAlgorithmBridge (embedCell_suspension embedCell_state)
open KatLang.HeapInsertionBinderExits (SimOn Sim Answers sim_pure sim_error sim_pure_eq sim_throw sim_get
  simOn_pure simOn_error)
open KatLang.HeapInsertionConsumerBodies (WriteClosed embed_cell embed_modify shiftShape effective_shift
  embedCell_invocation sim_write sim_allocateAs sim_supplyNeed sim_routeOf sim_classify sim_prepare
  AlgorithmEntry AlgorithmExecutionAt AlgorithmExecutionReached BodyCalls)
open KatLang.HeapInsertionInvariant (Framed RecHeapKept)
open KatLang.UnrecordedSites (Unsuspended ValSafe Names valSafe_plannedReceiverValue)

/-! ## 1. The demanded plan cell -/

/-- The plan cell has been demanded at every state of `D`. -/
def Demanded (plan : Nat) (P : EvalState → Prop) : Prop := ∀ s, P s → Unsuspended plan s.needs

/-- **The bodies' writes keep a demanded cell demanded**: `WriteClosed` carries over to `P` together with
    `Unsuspended plan`. -/
theorem WriteClosed.unsuspended {P : EvalState → Prop} (hw : WriteClosed P) (plan : Nat) :
    WriteClosed (fun s => P s ∧ Unsuspended plan s.needs) where
  push s c hc hs := ⟨hw.push s c hc hs.1, hs.2.push c⟩
  frame s a g hsusp hcal hst hs := ⟨hw.frame s a g hsusp hcal hst hs.1, hs.2.modify a g hst⟩
  inputs _ inputs hs := ⟨hw.inputs _ inputs hs.1, hs.2⟩

/-- `SimOn` from an empty domain. -/
theorem SimOn.vacuous {α β : Type} {D P : EvalState → Prop} {ι : Insertion} {f : α → β} {mp : EvalM β}
    {mo : EvalM α} (h : ∀ s, ¬ D s) : SimOn D P ι f mp mo :=
  ⟨fun s hs => absurd hs (h s), fun s hs => absurd hs (h s)⟩

/-! ## 2. The callee and receiver records at a cell other than the plan cell -/

/-- `P` survives a callee record written at a cell other than the plan cell that holds a written invocation: the
    one write of `NeedPlan.calleeCell` (`NeedPlan.setCallee`). -/
def RecordClosed (P : EvalState → Prop) (plan : Nat) : Prop :=
  ∀ s a k (c : NeedCell), s.needs[a]? = some c → (NeedPlan.ofSuspension? c.suspension).isSome → a ≠ plan → P s →
    P { s with needs := s.needs.modify a (fun cell => { cell with callee := some k }) }

/-- The heap insertion's invariant survives such a record, even over a record made meanwhile. -/
theorem recordClosed_framed (base plan : Nat) : RecordClosed (Framed base plan) plan := by
  intro s a k c hc hplan hne hs
  refine ⟨⟨hs.1.1, by simpa only [Array.size_modify] using hs.1.2.1, ?_⟩, ?_⟩
  · show ((s.needs.modify a _)[plan]?).bind NeedCell.callee = none
    rw [KatLang.CallPlan.modify_get, ite_eq_right hne]
    exact hs.1.2.2
  · intro b cell hb hsome
    rw [KatLang.CallPlan.modify_get] at hb
    by_cases hab : a = b
    · subst hab
      rw [ite_eq_left rfl, hc] at hb
      cases hb
      exact hplan
    · rw [ite_eq_right hab] at hb
      exact hs.2 b cell hb hsome

/-- The record closure carries over to a demanded plan cell: a callee record does not touch a cell's state. -/
theorem RecordClosed.unsuspended {P : EvalState → Prop} {plan : Nat} (hrc : RecordClosed P plan) :
    RecordClosed (fun s => P s ∧ Unsuspended plan s.needs) plan :=
  fun s a k c hc hsh hne hs => ⟨hrc s a k c hc hsh hne hs.1, hs.2.modify a _ (fun _ h => h)⟩

/-- The cell `x` holds a written invocation. -/
def PlanCellAt (x : Nat) (s : EvalState) : Prop :=
  ∃ c, s.needs[x]? = some c ∧ (NeedPlan.ofSuspension? c.suspension).isSome

theorem PlanCellAt.push {x : Nat} {s : EvalState} (c : NeedCell) (h : PlanCellAt x s) :
    PlanCellAt x { s with needs := s.needs.push c } := by
  obtain ⟨d, hd, hs⟩ := h
  refine ⟨d, ?_, hs⟩
  show (s.needs.push c)[x]? = some d
  rw [Array.getElem?_push, ite_eq_right (Nat.ne_of_lt (KatLang.CallPlan.valid_of_get hd))]
  exact hd

theorem PlanCellAt.modify {x : Nat} {s : EvalState} (a : Nat) (g : NeedCell → NeedCell)
    (hg : ∀ c, (g c).suspension = c.suspension) (h : PlanCellAt x s) :
    PlanCellAt x { s with needs := s.needs.modify a g } := by
  obtain ⟨d, hd, hs⟩ := h
  by_cases hax : a = x
  · subst hax
    exact ⟨g d, by show (s.needs.modify a g)[a]? = _; rw [KatLang.CallPlan.modify_get, ite_eq_left rfl, hd]; rfl,
      by rw [hg d]; exact hs⟩
  · exact ⟨d, by show (s.needs.modify a g)[x]? = _; rw [KatLang.CallPlan.modify_get, ite_eq_right hax]; exact hd, hs⟩

/-- The bodies' writes keep a written invocation where it is. -/
theorem WriteClosed.planCellAt {P : EvalState → Prop} (hw : WriteClosed P) (x : Nat) :
    WriteClosed (fun s => P s ∧ PlanCellAt x s) where
  push s c hc hs := ⟨hw.push s c hc hs.1, hs.2.push c⟩
  frame s a g hsusp hcal hst hs := ⟨hw.frame s a g hsusp hcal hst hs.1, hs.2.modify a g hsusp⟩
  inputs _ inputs hs := ⟨hw.inputs _ inputs hs.1, hs.2⟩

/-- **Answers that keep every cell's suspension** on their completed runs (production:
    `HeapInsertionInvariant.evalUnbounded_recorded`, `evalFuel_recorded`) keep a written invocation where it is. -/
theorem answers_planCellAt {Q : EvalCall → Prop} {P : EvalState → Prop} {ι : Insertion} {recp reco : EvalRec}
    (hans : Answers Q P ι recp reco)
    (hrecs : ∀ c, Q c → ∀ s, ((reco c).runState s).1 ≠ .error .fuelExhausted →
      RecHeapKept (fun _ => True) s.needs ((reco c).runState s).2.needs) (x : Nat) :
    Answers Q (fun s => P s ∧ PlanCellAt x s) ι recp reco := by
  intro c hc
  refine ⟨fun s hs => (hans c hc).1 s hs.1, fun s hs hne => ⟨(hans c hc).2 s hs.1 hne, ?_⟩⟩
  obtain ⟨d, hd, hsh⟩ := hs.2
  obtain ⟨d', hd', kd⟩ := (hrecs c hc s hne).1 x d hd
  exact ⟨d', hd', by rw [kd.suspension]; exact hsh⟩

section Cells

variable (ι : Insertion)

theorem embedCell_of_ne {x : Nat} (hx : x ≠ ι.plan) (c : NeedCell) : embedCell ι x c = shiftCell ι.site c := by
  unfold embedCell
  rw [ite_eq_right (fun h => hx h.symm)]

theorem embedCell_callee {x : Nat} (hx : x ≠ ι.plan) (c : NeedCell) :
    (embedCell ι x c).callee = c.callee.map ι.site.addr := by
  rw [embedCell_of_ne ι hx]; rfl

theorem embedCell_receiver (x : Nat) (c : NeedCell) : (embedCell ι x c).receiver = c.receiver.map ι.site.addr := by
  unfold embedCell shiftCell; split <;> rfl

theorem embedCell_setCallee {x : Nat} (hx : x ≠ ι.plan) (c : NeedCell) (k : Nat) :
    embedCell ι x { c with callee := some k } = { embedCell ι x c with callee := some (ι.site.addr k) } := by
  rw [embedCell_of_ne ι hx, embedCell_of_ne ι hx]; rfl

theorem embedCell_setReceiver (x : Nat) (c : NeedCell) (r : Nat) :
    embedCell ι x { c with receiver := some r } = { embedCell ι x c with receiver := some (ι.site.addr r) } := by
  unfold embedCell shiftCell; split <;> rfl

/-- A callee record read at a cell other than the plan cell: the production record, shifted. -/
theorem callee_embed (s : EvalState) (hb : ι.base ≤ s.needs.size) {x : Nat} (hx : x ≠ ι.plan) :
    ((embed ι s).needs[ι.site.addr x]?).bind NeedCell.callee =
      ((s.needs[x]?).bind NeedCell.callee).map ι.site.addr := by
  rw [embed_cell ι s hb x]
  cases s.needs[x]? with
  | none => rfl
  | some c => exact embedCell_callee ι hx c

end Cells

/-! ## 3. The two record writes, the callee read and the receiver read -/

section Records

variable {P : EvalState → Prop} (ι : Insertion) (hw : WriteClosed P) (hb : ∀ s, P s → ι.base ≤ s.needs.size)
  (hplan : ι.plan < ι.base)

include hb in
/-- **The callee record at a cell other than the plan cell** (`NeedPlan.setCallee`): the record, shifted, at the
    shifted address. `P` survives it while the cell holds a written invocation (`RecordClosed`). -/
theorem sim_setCallee (hrc : RecordClosed P ι.plan) {x : Nat} (hx : x ≠ ι.plan) (k : Nat) :
    SimOn (fun s => P s ∧ PlanCellAt x s) P ι id
      (NeedPlan.setCallee (ι.site.addr x) (ι.site.addr k)) (NeedPlan.setCallee x k) := by
  refine ⟨fun s hs => ?_, fun s hs _ => ?_⟩
  · unfold NeedPlan.setCallee
    rw [EvalM.modify_runState, EvalM.modify_runState]
    refine ⟨⟨fun h => (nomatch h), fun h => (nomatch h)⟩, fun _ => ⟨rfl, ?_⟩⟩
    exact (embed_modify ι s (hb s hs.1) x _ _ (fun c => embedCell_setCallee ι hx c k)).symm
  · obtain ⟨c, hc, hsh⟩ := hs.2
    unfold NeedPlan.setCallee
    rw [EvalM.modify_runState]
    exact hrc s x k c hc hsh hx hs.1

include hw hb in
/-- **The receiver record** (`NeedLink.setReceiver`) at any cell, the plan cell included: `embed` sets only the plan
    cell's callee record. -/
theorem sim_setReceiver (l r : Nat) :
    Sim P ι id (NeedLink.setReceiver (ι.site.addr l) (ι.site.addr r)) (NeedLink.setReceiver l r) :=
  sim_write ι hw hb l _ _ (fun c => embedCell_setReceiver ι l c r) (fun _ => rfl) (fun _ => rfl) (fun _ h => h)

include hw hb hplan in
/-- A route's callee supply (`NeedPlan.supplyCallee`): the `.Algorithm` route's link cell, or the ONE supply. -/
theorem sim_supplyCallee (eff : NeedPlan.CallShape) (r : PlanRoute) :
    Sim P ι ι.site.addr (NeedPlan.supplyCallee (shiftShape ι.site eff) r) (NeedPlan.supplyCallee eff r) := by
  unfold NeedPlan.supplyCallee
  dsimp only [shiftShape]
  by_cases h : (r == .algorithm && (linkEdge? eff.callee).isSome) = true
  · simp only [h, ↓reduceIte]
    exact sim_allocateAs ι hw hb hplan .link (.expression eff.callee eff.caller eff.values)
  · simp only [h, ↓reduceIte, Bool.false_eq_true]
    exact sim_supplyNeed ι hw hb hplan eff.callee eff.caller eff.values

include hw hb hplan in
/-- A link's receiver supply (`NeedLink.supplyReceiver`): the invocation receiver cell, or the ONE supply. -/
theorem sim_supplyReceiver (role : NeedInvocationRole) (source receiver : Expr) (caller : EvalCtx)
    (values : ValEnv) :
    Sim P ι ι.site.addr
      (NeedLink.supplyReceiver role source receiver (shiftCtx ι.site caller) (shiftValEnv ι.site values))
      (NeedLink.supplyReceiver role source receiver caller values) := by
  unfold NeedLink.supplyReceiver
  split
  · exact sim_allocateAs ι hw hb hplan .receiver (.expression source caller values)
  · exact sim_supplyNeed ι hw hb hplan receiver caller values

include hw hb hplan in
/-- **THE CALLEE READ at a cell other than the plan cell** (`NeedPlan.calleeCell`): a recorded callee is read back
    shifted; otherwise the route (recorded, or classified now) and the route's callee, supplied at the shifted address
    and recorded. Production keeps `P` across the record because the cell still holds its written invocation: every
    step between the read and the record keeps suspensions (`hc` on `P ∧ PlanCellAt x`). -/
theorem sim_calleeCell (hrc : RecordClosed P ι.plan) {cp co : NeedPlan.CallShape → EvalM PlanRoute} {x : Nat}
    (hx : x ≠ ι.plan)
    (hc : ∀ shape, SimOn (fun s => P s ∧ PlanCellAt x s) (fun s => P s ∧ PlanCellAt x s) ι
      (id : PlanRoute → PlanRoute) (cp (shiftShape ι.site shape)) (co shape)) :
    Sim P ι ι.site.addr (NeedPlan.calleeCell cp (ι.site.addr x)) (NeedPlan.calleeCell co x) := by
  have hw' := WriteClosed.planCellAt hw x
  have hb' : ∀ s, (P s ∧ PlanCellAt x s) → ι.base ≤ s.needs.size := fun s hs => hb s hs.1
  unfold NeedPlan.calleeCell
  refine sim_get ι (fun s hs => ?_)
  rw [embed_cell ι s (hb s hs) x]
  cases hcx : s.needs[x]? with
  | none => exact (sim_throw ι _ _).mono (fun t ht => ht ▸ hs)
  | some c =>
    simp only [Option.map_some]
    rw [embedCell_callee ι hx, embedCell_suspension, KatLang.HeapInsertionConsumerBodies.ofSuspension?_shift]
    cases hcal : c.callee with
    | some k => exact (sim_pure ι ι.site.addr k).mono (fun t ht => ht ▸ hs)
    | none =>
      cases hsh : NeedPlan.ofSuspension? c.suspension with
      | none => exact (sim_throw ι _ _).mono (fun t ht => ht ▸ hs)
      | some shape =>
        simp only [Option.map_none, Option.map_some]
        have hs' : P s ∧ PlanCellAt x s := ⟨hs, c, hcx, by rw [hsh]; rfl⟩
        refine SimOn.mono (D := fun s => P s ∧ PlanCellAt x s) ?_ (fun t ht => ht ▸ hs')
        refine (sim_routeOf ι hw' hb' hc x shape).bindAfter (fun _ h => h.1) (fun r => ?_)
        rw [id_eq, effective_shift]
        split
        · exact simOn_error (fun _ h => h.1.1) ι _ _
        · refine ((sim_supplyCallee ι hw' hb' hplan (NeedPlan.effective shape r) r).mono
            (fun _ h => h.1)).bindAfter (fun _ h => h.1) (fun k => ?_)
          exact ((sim_setCallee ι hb hrc hx k).mono (fun _ h => h.1)).bind (fun _ => sim_pure ι ι.site.addr k)

include hw hb hplan in
/-- **THE RECEIVER READ of a link at any cell** (`NeedLink.receiverCell`): a recorded receiver is read back shifted;
    otherwise the link's receiver is supplied at the shifted address and recorded. -/
theorem sim_receiverCell (l : Nat) :
    Sim P ι ι.site.addr (NeedLink.receiverCell (ι.site.addr l)) (NeedLink.receiverCell l) := by
  unfold NeedLink.receiverCell
  refine sim_get ι (fun s hs => ?_)
  rw [embed_cell ι s (hb s hs) l]
  cases s.needs[l]? with
  | none => exact (sim_throw ι _ _).mono (fun t ht => ht ▸ hs)
  | some c =>
    simp only [Option.map_some]
    rw [embedCell_receiver, embedCell_suspension, embedCell_invocation]
    refine SimOn.mono ?_ (fun t ht => ht ▸ hs)
    rcases c with ⟨susp, st, cl, pl, rt, ce, rv, inv⟩
    cases rv with
    | some r => exact sim_pure ι ι.site.addr r
    | none =>
      cases susp with
      | expression source caller values =>
        dsimp only [shiftSuspension, Option.map_none]
        split
        · rename_i receiver fallback _
          exact (sim_supplyReceiver ι hw hb hplan inv source receiver caller values).bind
            (fun r => (sim_setReceiver ι hw hb l r).bind (fun _ => sim_pure ι ι.site.addr r))
        · exact sim_throw ι _ _
      | _ => exact sim_throw ι _ _

end Records

/-! ## 4. The planned callee read (`EvalBody.plannedLinkCallable`) -/

/-- The requests the invocation receiver read makes: the receiver's identity, its value read and its reference read,
    and the retained receiver cell's VALUE demand. -/
structure ReceiverCalls (Q : EvalCall → Prop) : Prop where
  receiver : ∀ e ctx, Q (.resolveDotReceiver? e ctx)
  eval : ∀ e ctx env, Q (.evalCounted e ctx env)
  reference : ∀ t g ctx env, Q (.referenceReceiverValue t g ctx env)
  demand : ∀ a, Q (.demandNeedRecursive a)

/-- A completed decode is of a call reference. -/
theorem decodeCallRef_ok {v : Result} {p : Nat} {s t : EvalState} (h : (decodeCallRef v).runState s = (.ok p, t)) :
    v = .callRef p := by
  cases v
  case callRef a =>
    have hr : (decodeCallRef (.callRef a)).runState s = (.ok a, s) := rfl
    rw [hr] at h
    cases h
    rfl
  all_goals (simp only [decodeCallRef] at h; exact absurd h (fun h' => by cases h'))

theorem decodeCallRef_other (v : Result) (h : ∀ p, v ≠ .callRef p) :
    decodeCallRef v = EvalM.error (Error.typeMismatch (algorithmRequiresCallReferenceMessage v)) := by
  cases v <;> first | rfl | exact absurd rfl (h _)

section Reads

variable {Q : EvalCall → Prop} {P : EvalState → Prop} (ι : Insertion) {recp reco : EvalRec}
  (hans : Answers Q P ι recp reco)
include hans

/-- **THE INVOCATION RECEIVER READ** (`EvalBody.invocationReceiverValue`): the receiver's identity, then its value
    (nested) or its reference read. -/
theorem sim_invocationReceiverValue (rc : ReceiverCalls Q) (receiver : Expr) (ctx : EvalCtx) (env : ValEnv) :
    Sim P ι (shiftResult ι.site)
      (EvalBody.invocationReceiverValue recp receiver (shiftCtx ι.site ctx) (shiftValEnv ι.site env))
      (EvalBody.invocationReceiverValue reco receiver ctx env) := by
  unfold EvalBody.invocationReceiverValue
  refine (show Sim P ι (id : Option Algorithm → Option Algorithm)
      (recp.resolveDotReceiver? receiver (shiftCtx ι.site ctx)) (reco.resolveDotReceiver? receiver ctx)
    from hans _ (rc.receiver receiver ctx)).bind (fun o => ?_)
  cases o with
  | none =>
    refine KatLang.HeapInsertionConsumerBodies.SimOn.nested' ?_
    unfold EvalRec.eval
    exact (show Sim P ι (shiftCounted ι.site) (recp.evalCounted receiver (shiftCtx ι.site ctx) (shiftValEnv ι.site env))
        (reco.evalCounted receiver ctx env) from hans _ (rc.eval receiver ctx env)).bind
      (fun out => sim_pure ι (shiftResult ι.site) out.fst)
  | some g => exact hans _ (rc.reference receiver g ctx env)

/-- **THE PLANNED RECEIVER READ** (`EvalBody.plannedReceiverValue`) over the plan side's image of the link cell: a
    parameter receiver's invocation receiver read, otherwise the retained receiver cell's VALUE. -/
theorem sim_plannedReceiverValue (rc : ReceiverCalls Q) (l : Nat) (c : NeedCell) (r : Nat) :
    Sim P ι (shiftResult ι.site) (EvalBody.plannedReceiverValue recp (embedCell ι l c) (ι.site.addr r))
      (EvalBody.plannedReceiverValue reco c r) := by
  have hd : Sim P ι (shiftResult ι.site) (Prod.fst <$> recp.demandNeedRecursive (ι.site.addr r))
      (Prod.fst <$> reco.demandNeedRecursive r) :=
    (hans _ (rc.demand r)).map (kp := Prod.fst) (ko := Prod.fst) (g := shiftResult ι.site) (fun _ => rfl)
  unfold EvalBody.plannedReceiverValue
  rw [embedCell_suspension]
  rcases c with ⟨susp, st, cl, pl, rt, ce, rv, inv⟩
  cases susp with
  | expression source caller values =>
    dsimp only [shiftSuspension]
    split
    · exact sim_invocationReceiverValue ι hans rc _ caller values
    · exact hd
  | _ => exact hd

omit hans in
/-- The decode of the plan side's image of a value: the shifted plan, or the same kind rejection. -/
theorem sim_decodeCallRef (v : Result) :
    Sim P ι ι.site.addr (decodeCallRef (shiftResult ι.site v)) (decodeCallRef v) := by
  by_cases hv : ∃ p, v = .callRef p
  · obtain ⟨p, rfl⟩ := hv
    exact sim_pure ι ι.site.addr p
  · have h1 : ∀ p, v ≠ .callRef p := fun p h => hv ⟨p, h⟩
    have h2 : ∀ p, shiftResult ι.site v ≠ .callRef p := fun p h => by
      obtain ⟨q, hq, _⟩ := shiftResult_callRef_inv ι.site v p h
      exact h1 q hq
    rw [decodeCallRef_other _ h2, decodeCallRef_other _ h1]
    unfold algorithmRequiresCallReferenceMessage
    rw [KatLang.HeapInsertionPendingCandidates.operandDescription_shift]
    exact sim_error ι _ _

end Reads

/-! ## 5. The dispatch's name and origin: heap reads through the link's receiver -/

/-- The plan a completed VALUE references (`NeedPlan.linkedPlanIn?`'s second read). -/
def memoRef? (c : NeedCell) : Option Nat :=
  match c.state with
  | .completed (.ok (.callRef p, _)) => some p
  | _ => none

theorem linkedPlanIn?_eq (needs : Array NeedCell) (l : Nat) :
    NeedPlan.linkedPlanIn? needs l =
      ((needs[l]?).bind NeedCell.receiver).bind (fun r => (needs[r]?).bind memoRef?) := by
  unfold NeedPlan.linkedPlanIn?
  cases needs[l]? with
  | none => rfl
  | some c =>
    rcases c with ⟨susp, st, cl, pl, rt, ce, rv, inv⟩
    cases rv with
    | none => rfl
    | some r =>
      simp only [Option.bind_some]
      cases needs[r]? with
      | none => rfl
      | some d =>
        rcases d with ⟨susp', st', cl', pl', rt', ce', rv', inv'⟩
        simp only [Option.bind_some, memoRef?]
        cases st' with
        | completed o =>
          cases o with
          | ok v =>
            rcases v with ⟨v, n⟩
            cases v <;> rfl
          | error e => rfl
        | _ => rfl

theorem memoRef?_embed (ι : Insertion) (x : Nat) (c : NeedCell) :
    memoRef? (embedCell ι x c) = (memoRef? c).map ι.site.addr := by
  unfold memoRef?
  rw [embedCell_state]
  cases c.state with
  | completed o =>
    cases o with
    | ok v =>
      rcases v with ⟨v, n⟩
      cases v <;> rfl
    | error e => rfl
  | _ => rfl

section Dispatch

variable (ι : Insertion)

/-- **THE LINKED PLAN** at the plan side's image of any cell, the plan cell included: the production plan, shifted.
    `embed` changes only the plan cell's callee record, and a link is read through its receiver record and its
    receiver's completed VALUE. -/
theorem linkedPlanIn?_embed (s : EvalState) (hb : ι.base ≤ s.needs.size) (l : Nat) :
    NeedPlan.linkedPlanIn? (embed ι s).needs (ι.site.addr l) = (NeedPlan.linkedPlanIn? s.needs l).map ι.site.addr := by
  rw [linkedPlanIn?_eq, linkedPlanIn?_eq, embed_cell ι s hb l]
  cases s.needs[l]? with
  | none => rfl
  | some c =>
    simp only [Option.map_some, Option.bind_some]
    rw [embedCell_receiver]
    cases c.receiver with
    | none => rfl
    | some r =>
      simp only [Option.map_some, Option.bind_some]
      rw [embed_cell ι s hb r]
      cases s.needs[r]? with
      | none => rfl
      | some d =>
        simp only [Option.map_some, Option.bind_some]
        exact memoRef?_embed ι r d

/-- The callee name a plan gives (`NeedPlan.calleeNameIn?`) at the plan side's image of any cell: the same. -/
theorem calleeNameIn?_embed (s : EvalState) (hb : ι.base ≤ s.needs.size) (p : Nat) :
    NeedPlan.calleeNameIn? (embed ι s).needs (ι.site.addr p) = NeedPlan.calleeNameIn? s.needs p := by
  unfold NeedPlan.calleeNameIn?
  rw [KatLang.HeapInsertionConsumerBodies.shapeAt?_embed ι s hb p, embed_cell ι s hb p]
  cases NeedPlan.shapeAt? s.needs p with
  | none => rfl
  | some shape =>
    simp only [Option.map_some]
    cases s.needs[p]? with
    | none => rfl
    | some c =>
      simp only [Option.map_some]
      have hr := KatLang.HeapInsertionConsumerBodies.embedCell_route ι p c
      generalize embedCell ι p c = d at hr ⊢
      rcases c with ⟨susp, st, cl, pl, rt, ce, rv, inv⟩
      rcases d with ⟨dsusp, dst, dcl, dpl, drt, dce, drv, dinv⟩
      simp only at hr
      subst hr
      cases drt with
      | none => rfl
      | some r => simp only [effective_shift]; rfl

/-- **The dispatch's name on the `.Algorithm` route** at a cell other than the plan cell: the same on both sides. -/
theorem dispatchNameIn_embed (s : EvalState) (hb : ι.base ≤ s.needs.size) {a : Nat} (ha : a ≠ ι.plan)
    (eff : NeedPlan.CallShape) :
    NeedPlan.dispatchNameIn (embed ι s).needs (ι.site.addr a) (shiftShape ι.site eff) .algorithm =
      NeedPlan.dispatchNameIn s.needs a eff .algorithm := by
  unfold NeedPlan.dispatchNameIn
  rw [callee_embed ι s hb ha]
  cases (s.needs[a]?).bind NeedCell.callee with
  | none => rfl
  | some l =>
    simp only [Option.map_some, Option.bind_some]
    rw [linkedPlanIn?_embed ι s hb l]
    cases NeedPlan.linkedPlanIn? s.needs l with
    | none => rfl
    | some p =>
      simp only [Option.map_some, Option.bind_some]
      rw [calleeNameIn?_embed ι s hb p]
      rfl

/-- **THE ORIGIN READ'S CONDITION** at the cell `a`: its callee link does not resolve to the plan cell through its
    receiver's completed VALUE. -/
def OriginAway (plan a : Nat) (s : EvalState) : Prop :=
  ((s.needs[a]?).bind NeedCell.callee).bind (NeedPlan.linkedPlanIn? s.needs) ≠ some plan

/-- **The dispatch's origin on the `.Algorithm` route** at a cell other than the plan cell: the production origin,
    shifted, unless the link resolves to the plan cell, whose callee record only the plan side holds. -/
theorem dispatchOriginIn_embed (s : EvalState) (hb : ι.base ≤ s.needs.size) {a : Nat} (ha : a ≠ ι.plan)
    (ho : OriginAway ι.plan a s) (eff : NeedPlan.CallShape) :
    NeedPlan.dispatchOriginIn (embed ι s).needs (ι.site.addr a) (shiftShape ι.site eff) .algorithm =
      shiftOrigin ι.site (NeedPlan.dispatchOriginIn s.needs a eff .algorithm) := by
  unfold NeedPlan.dispatchOriginIn
  unfold OriginAway at ho
  rw [callee_embed ι s hb ha]
  cases hcl : (s.needs[a]?).bind NeedCell.callee with
  | none => rfl
  | some l =>
    rw [hcl, Option.bind_some] at ho
    simp only [Option.map_some, Option.bind_some]
    rw [linkedPlanIn?_embed ι s hb l]
    cases hp : NeedPlan.linkedPlanIn? s.needs l with
    | none => rfl
    | some p =>
      have hpne : p ≠ ι.plan := fun h => ho (by rw [hp, h])
      simp only [Option.map_some, Option.bind_some]
      rw [callee_embed ι s hb hpne]
      cases (s.needs[p]?).bind NeedCell.callee <;> rfl

/-- The dispatch's name read on the `.Algorithm` route: a state read, from any domain. -/
theorem sim_dispatchName_algorithm {D : EvalState → Prop} (hbD : ∀ s, D s → ι.base ≤ s.needs.size) {a : Nat}
    (ha : a ≠ ι.plan) (eff : NeedPlan.CallShape) :
    SimOn D D ι (id : String → String) (NeedPlan.dispatchName (ι.site.addr a) (shiftShape ι.site eff) .algorithm)
      (NeedPlan.dispatchName a eff .algorithm) := by
  unfold NeedPlan.dispatchName
  refine sim_get ι (fun s hs => ?_)
  rw [dispatchNameIn_embed ι s (hbD s hs) ha]
  exact simOn_pure (fun t ht => ht ▸ hs) ι id _

/-- The dispatch's origin read on the `.Algorithm` route, where the link does not resolve to the plan cell. -/
theorem sim_dispatchOrigin_algorithm {P : EvalState → Prop} (hb : ∀ s, P s → ι.base ≤ s.needs.size) {a : Nat}
    (ha : a ≠ ι.plan) (eff : NeedPlan.CallShape) :
    SimOn (fun s => P s ∧ OriginAway ι.plan a s) P ι (shiftOrigin ι.site)
      (NeedPlan.dispatchOrigin (ι.site.addr a) (shiftShape ι.site eff) .algorithm)
      (NeedPlan.dispatchOrigin a eff .algorithm) := by
  unfold NeedPlan.dispatchOrigin
  refine sim_get ι (fun s hs => ?_)
  rw [dispatchOriginIn_embed ι s (hb s hs.1) ha hs.2]
  exact simOn_pure (fun t ht => ht ▸ hs.1) ι (shiftOrigin ι.site) _

end Dispatch

/-! ## 6. The `.Algorithm` callee phase at a cell other than the plan cell -/

/-- The VALUE read reached by establishing the receiver cell of link `l` cannot name the protected plan. -/
def ReceiverAwayAt (plan : Nat) (rec : EvalRec) (l : Nat) (s : EvalState) : Prop :=
  ∀ r t link v u, (NeedLink.receiverCell l).runState s = (.ok r, t) → t.needs[l]? = some link →
    (EvalBody.plannedReceiverValue rec link r).runState t = (.ok v, u) → Names (· ≠ plan) v

/-- The receiver read at the link actually returned by the outer callee-cell operation. -/
def CalleeReceiverAwayAt (plan : Nat) (rec : EvalRec) (a : Nat) (s : EvalState) : Prop :=
  ∀ l t, (NeedPlan.calleeCell rec.planRoute.classify a).runState s = (.ok l, t) → ReceiverAwayAt plan rec l t

section Callee

variable {Q : EvalCall → Prop} {P : EvalState → Prop} (ι : Insertion) {recp reco : EvalRec}
  (hans : Answers Q P ι recp reco) (hw : WriteClosed P) (hb : ∀ s, P s → ι.base ≤ s.needs.size)
  (hplan : ι.plan < ι.base) (hrc : RecordClosed P ι.plan)
  (hrecs : ∀ c, Q c → ∀ s, ((reco c).runState s).1 ≠ .error .fuelExhausted →
    RecHeapKept (fun _ => True) s.needs ((reco c).runState s).2.needs)
  (rc : ReceiverCalls Q) (halg : ∀ e ctx, Q (.algorithmIntrinsicRoute e ctx))
  (hproj : ∀ a, Q (.projectNeedCallable a))
include hans hw hb hplan hrc hrecs rc halg

omit hb hplan hrc in
/-- The route classification keeps a written invocation where it is. -/
theorem sim_classify_at (x : Nat) (shape : NeedPlan.CallShape) :
    SimOn (fun s => P s ∧ PlanCellAt x s) (fun s => P s ∧ PlanCellAt x s) ι (id : PlanRoute → PlanRoute)
      (classifyPlanRouteWith recp.resolveDotReceiver? recp.algorithmIntrinsicRoute (shiftShape ι.site shape))
      (classifyPlanRouteWith reco.resolveDotReceiver? reco.algorithmIntrinsicRoute shape) :=
  sim_classify ι (answers_planCellAt hans hrecs x) (WriteClosed.planCellAt hw x) rc.receiver halg shape

include hproj in
/-- **THE PLANNED CALLEE READ** (`EvalBody.plannedLinkCallable`) of any link: its receiver cell, its receiver VALUE,
    the decoded plan's callee cell and that cell's CALLABLE. The receiver VALUE read at this link cannot name the
    plan cell, whose callee record only the plan side holds. -/
theorem sim_plannedLinkCallable (l : Nat) {D : EvalState → Prop} (hD : ∀ s, D s → P s)
    (hsafe : ∀ s, D s → ReceiverAwayAt ι.plan reco l s) :
    SimOn D P ι (id : Option Algorithm → Option Algorithm)
      (EvalBody.plannedLinkCallable recp (ι.site.addr l)) (EvalBody.plannedLinkCallable reco l) := by
  unfold EvalBody.plannedLinkCallable
  refine ((sim_receiverCell ι hw hb hplan l).mono hD).bindAfter (fun _ h => h) (fun r => ?_)
  refine sim_get ι (fun s hs => ?_)
  rw [embed_cell ι s (hb s hs.1) l]
  cases hcell : s.needs[l]? with
  | none => exact (sim_throw ι _ _).mono (fun t ht => ht ▸ hs.1)
  | some c =>
    simp only [Option.map_some]
    refine ((sim_plannedReceiverValue ι hans rc l c r).mono
      (D' := (· = s)) (fun t ht => ht ▸ hs.1)).bindAfter (fun _ h => h) (fun v => ?_)
    by_cases hn : Names (· ≠ ι.plan) v
    · refine ((sim_decodeCallRef (P := P) ι v).mono (fun _ h => h.1)).bindAfter (fun _ h => h) (fun p => ?_)
      by_cases hp : p = ι.plan
      · refine SimOn.vacuous (fun t ht => ?_)
        obtain ⟨_, _, hrun⟩ := ht.2
        exact hn p (decodeCallRef_ok hrun) hp
      · refine SimOn.mono (D := P) ?_ (fun _ h => h.1)
        refine (sim_calleeCell ι hw hb hplan hrc hp (sim_classify_at ι hans hw hrecs rc halg p)).bind (fun k => ?_)
        exact hans _ (hproj k)
    · refine SimOn.vacuous (fun t ht => ?_)
      obtain ⟨readState, hreadState, hrun⟩ := ht.2
      subst readState
      obtain ⟨entry, hentry, hreceiver⟩ := hs.2
      exact hn (hsafe entry hentry r s c v t hreceiver hcell hrun)

include hproj in
/-- **THE `.Algorithm` CALLEE PHASE** (`NeedPlan.calleeAlong`) at a cell other than the plan cell: its callee link,
    read from the cell's record or supplied and recorded there (`NeedPlan.calleeCell`), then the link's planned callee
    read. -/
theorem sim_calleeAlong_algorithm {a : Nat} (ha : a ≠ ι.plan) (eff : NeedPlan.CallShape)
    {D : EvalState → Prop} (hD : ∀ s, D s → P s)
    (hsafe : ∀ s, D s → CalleeReceiverAwayAt ι.plan reco a s) :
    SimOn D P ι (id : Algorithm → Algorithm)
      (NeedPlan.calleeAlong recp.planRoute (ι.site.addr a) (shiftShape ι.site eff) .algorithm)
      (NeedPlan.calleeAlong reco.planRoute a eff .algorithm) := by
  unfold NeedPlan.calleeAlong
  refine ((sim_calleeCell ι hw hb hplan hrc ha (sim_classify_at ι hans hw hrecs rc halg a)).mono hD).bindAfter
    (fun _ h => h) (fun l => ?_)
  refine (sim_plannedLinkCallable ι hans hw hb hplan hrc hrecs rc halg hproj l (fun _ h => h.1)
    (fun t ht => by obtain ⟨s, hs, hrun⟩ := ht.2; exact hsafe s hs l t hrun)).bind (fun o => ?_)
  cases o with
  | some alg => exact sim_pure ι id alg
  | none => exact sim_throw ι id _

end Callee

/-! ## 7. One `.Algorithm` execution at a cell other than the plan cell -/

/-- The requests one `.Algorithm` execution makes beyond the bodies' (`BodyCalls`): the invocation receiver read's
    value and reference reads. -/
structure ExecutionCalls (Q : EvalCall → Prop) : Prop extends BodyCalls Q where
  eval : ∀ e ctx env, Q (.evalCounted e ctx env)
  reference : ∀ t g ctx env, Q (.referenceReceiverValue t g ctx env)

theorem ExecutionCalls.receiverCalls {Q : EvalCall → Prop} (ec : ExecutionCalls Q) : ReceiverCalls Q :=
  ⟨ec.receiver, ec.eval, ec.reference, ec.demand⟩

/-- The receiver VALUE read inside a reached `.Algorithm` branch is away from the plan cell. -/
def ReceiverAt (P : EvalState → Prop) (ι : Insertion) (reco : EvalRec) (a : Nat) : Prop :=
  ∀ susp shape, NeedPlan.ofSuspension? susp = some shape → ∀ s,
    AlgorithmEntry P reco a susp shape s → CalleeReceiverAwayAt ι.plan reco a s

/-- The protected-plan receiver safety theorem supplies this premise for answers that satisfy its `ValSafe`
    hypotheses, as in the hazard-free replay argument. -/
theorem receiverAt_of_valSafe {P : EvalState → Prop} {ι : Insertion} {reco : EvalRec} {a : Nat}
    (hsd : ∀ a, ValSafe (· ≠ ι.plan) Prod.fst (reco (.demandNeedRecursive a)))
    (hse : ∀ e ctx env, ValSafe (· ≠ ι.plan) Prod.fst (reco (.evalCounted e ctx env)))
    (hsr : ∀ t g ctx env, ValSafe (· ≠ ι.plan) id (reco (.referenceReceiverValue t g ctx env))) :
    ReceiverAt P ι reco a := by
  intro _ _ _ s _ l t _
  intro r u link v w _ _ hread
  exact valSafe_plannedReceiverValue reco hsd hse hsr link r u v w hread

/-- **THE ORIGIN READ** at the cell `a`, on production runs alone. From every reached
    `.Algorithm` entry (the domain of `AlgorithmExecutionAt`), a completed callee phase leaves a heap in which the
    callee link does not resolve to the plan cell through its receiver's completed VALUE (`OriginAway`). The callee
    phase itself never decodes the plan cell (`sim_plannedLinkCallable`). The dispatch's origin reads the receiver
    cell's memo instead, which for a parameter receiver need not be the value the callee phase read. -/
def OriginAt (P : EvalState → Prop) (ι : Insertion) (reco : EvalRec) (a : Nat) : Prop :=
  ∀ susp shape, NeedPlan.ofSuspension? susp = some shape → ∀ s alg t, AlgorithmEntry P reco a susp shape s →
    (withCtx shape.ctxMsg
        (NeedPlan.calleeAlong reco.planRoute a (NeedPlan.effective shape .algorithm) .algorithm)).runState s =
      (.ok alg, t) →
    OriginAway ι.plan a t

section Execution

variable {Q : EvalCall → Prop} {P : EvalState → Prop} (ι : Insertion) {recp reco : EvalRec}
  (hans : Answers Q P ι recp reco) (hw : WriteClosed P) (hb : ∀ s, P s → ι.base ≤ s.needs.size)
  (hplan : ι.plan < ι.base) (hrc : RecordClosed P ι.plan)
  (hrecs : ∀ c, Q c → ∀ s, ((reco c).runState s).1 ≠ .error .fuelExhausted →
    RecHeapKept (fun _ => True) s.needs ((reco c).runState s).2.needs)
  (ec : ExecutionCalls Q)
include hans hw hb hplan hrc hrecs ec

/-- **ONE `.Algorithm` EXECUTION** (`NeedPlan.executeAlong`) at a cell other than the plan cell. On the entry domain
    `D`, the receiver decode and dispatch origin read stay away from the plan cell. The simulation includes the
    callee phase, the dispatch name and origin, normalization, supply and dispatch. -/
theorem sim_executeAlgorithm {a : Nat} (ha : a ≠ ι.plan) (shape : NeedPlan.CallShape) {D : EvalState → Prop}
    (hD : ∀ s, D s → P s)
    (hsafe : ∀ s, D s → CalleeReceiverAwayAt ι.plan reco a s)
    (horigin : ∀ s alg t, D s → (withCtx shape.ctxMsg
        (NeedPlan.calleeAlong reco.planRoute a (NeedPlan.effective shape .algorithm) .algorithm)).runState s =
      (.ok alg, t) → OriginAway ι.plan a t) :
    SimOn D P ι (shiftCounted ι.site)
      (NeedPlan.executeAlong recp.planRoute (ι.site.addr a) (shiftShape ι.site shape) .algorithm)
      (NeedPlan.executeAlong reco.planRoute a shape .algorithm) := by
  unfold NeedPlan.executeAlong
  dsimp only
  rw [effective_shift]
  refine (KatLang.HeapInsertionConsumerBodies.SimOn.withCtx shape.ctxMsg
      (sim_calleeAlong_algorithm ι hans hw hb hplan hrc hrecs ec.receiverCalls ec.algorithmRoute ec.project
        ha (NeedPlan.effective shape .algorithm) hD hsafe)).bindAfter (fun _ h => h) (fun callee => ?_)
  refine SimOn.mono (D := fun t => P t ∧ OriginAway ι.plan a t) ?_
    (fun t ht => ⟨ht.1, by obtain ⟨s, hs, hrun⟩ := ht.2; exact horigin s callee t hs hrun⟩)
  refine (sim_dispatchName_algorithm ι (fun s hs => hb s hs.1) ha (NeedPlan.effective shape .algorithm)).bindAfter
    (fun _ h => h.1) (fun name => ?_)
  refine ((sim_dispatchOrigin_algorithm ι hb ha (NeedPlan.effective shape .algorithm)).mono
    (fun _ h => h.1)).bind (fun origin => ?_)
  refine (KatLang.HeapInsertionConsumerBodies.SimOn.withCtx _ ?_).bind
    (fun result => sim_pure_eq ι (reCount_shift ι.site result))
  refine (show Sim P ι (id : Algorithm → Algorithm)
      (recp.needPlanNormalizeCallee callee (shiftCtx ι.site (NeedPlan.effective shape .algorithm).caller))
      (reco.needPlanNormalizeCallee callee (NeedPlan.effective shape .algorithm).caller)
    from hans _ (ec.normalize _ _)).bind (fun normal => ?_)
  refine (sim_prepare ι hans hw hb hplan ec.spread a (NeedPlan.effective shape .algorithm)).bind (fun cells => ?_)
  exact hans _ (ec.dispatch origin normal cells _ _ name)

/-- **`AlgorithmExecutionAt` AT A CELL OTHER THAN THE PLAN CELL**, from premises on the answers and the origin read. -/
theorem algorithmExecutionAt_of {a : Nat} (ha : a ≠ ι.plan) (hsafe : ReceiverAt P ι reco a)
    (horigin : OriginAt P ι reco a) :
    AlgorithmExecutionAt P ι recp reco a :=
  fun susp shape hshape =>
    sim_executeAlgorithm ι hans hw hb hplan hrc hrecs ec ha shape (fun _ h => h.1)
      (hsafe susp shape hshape) (horigin susp shape hshape)

/-- **THE EXECUTING-PLAN CASE SEPARATED**: once the plan cell has been demanded (`Demanded`), a demand never computes
    it — it is `evaluating` (a cycle, refused alike on both sides) or `completed` (its memo read back) — so the
    `.Algorithm` premise is asked only at other cells. -/
theorem algorithmExecutionReached_of (hdem : Demanded ι.plan P)
    (hsafe : ∀ a, a ≠ ι.plan → ReceiverAt P ι reco a) (horigin : ∀ a, a ≠ ι.plan → OriginAt P ι reco a) :
    AlgorithmExecutionReached P ι recp reco := by
  intro a hsusp
  have ha : a ≠ ι.plan := by
    rintro rfl
    obtain ⟨s, c, hs, hc, hst⟩ := hsusp
    obtain ⟨d, hd, hd'⟩ := hdem s hs
    rw [hc] at hd
    cases hd
    exact hd' hst
  exact algorithmExecutionAt_of ι hans hw hb hplan hrc hrecs ec ha (hsafe a ha) (horigin a ha)

end Execution

/-! ## 8. The consumer without the `.Algorithm` execution premise -/

/-- The heap insertion's invariant with the plan cell demanded. -/
def FramedDemanded (base plan : Nat) (s : EvalState) : Prop := Framed base plan s ∧ Unsuspended plan s.needs

theorem writeClosed_framedDemanded (base plan : Nat) : WriteClosed (FramedDemanded base plan) :=
  WriteClosed.unsuspended (KatLang.HeapInsertionConsumerBodies.writeClosed_framed base plan) plan

theorem recordClosed_framedDemanded (base plan : Nat) : RecordClosed (FramedDemanded base plan) plan :=
  (recordClosed_framed base plan).unsuspended

theorem consumerAdmissible_framedDemanded (base plan : Nat) :
    KatLang.HeapInsertionConsumerExits.ConsumerAdmissible (FramedDemanded base plan) where
  materialize s v hs hl := by
    refine ⟨(KatLang.HeapInsertionInvariant.consumerAdmissible_framed base plan).materialize s v hs.1 hl, ?_⟩
    show Unsuspended plan (KatLang.RecursiveMapWholeRead.matAlloc s v []).needs
    rw [KatLang.HeapInsertionPrivatePaths.matAlloc_needs]
    exact ((hs.2.push _).push _).push _
  ready s c hs := ⟨(KatLang.HeapInsertionInvariant.consumerAdmissible_framed base plan).ready s c hs.1, hs.2.push _⟩

/-- A production answer preserves the demanded frame when its completed run avoids the protected-plan hazards. -/
theorem keeps_framedDemanded_of_hazardFree {base plan : Nat} {c : EvalCall} {s : EvalState}
    (hs : FramedDemanded base plan s)
    (hfree : ProductionCompletes (evalUnbounded c) s → KatLang.UnrecordedSites.HazardFree plan c s) :
    FramedDemanded base plan ((evalUnbounded c).runState s).2 := by
  obtain ⟨hu, hr⟩ := KatLang.UnrecordedSites.production_protects plan c s hfree hs.2
  exact ⟨KatLang.HeapInsertionInvariant.framed_of_recorded hs.1 hr (fun h => h rfl), hu⟩

/-- **`consumer_after_bodies` WITHOUT `hexec`** on a domain that keeps the plan cell demanded. The answers keep
    written suspensions, and each reached callee phase avoids the plan cell at the receiver decode and origin read.
    The demand and write premises may hold on a smaller invariant than `FramedDemanded`. -/
theorem consumer_after_bodies_demanded (ι : Insertion) (Q : EvalCall → Prop) (P : EvalState → Prop)
    (recp reco : EvalRec) (hans : Answers Q P ι recp reco)
    (ec : ExecutionCalls Q)
    (hw : WriteClosed P) (hrc : RecordClosed P ι.plan) (hdem : Demanded ι.plan P)
    (hrecs : ∀ c, Q c → ∀ s, ((reco c).runState s).1 ≠ .error .fuelExhausted →
      RecHeapKept (fun _ => True) s.needs ((reco c).runState s).2.needs)
    (hsafe : ∀ a, a ≠ ι.plan → ReceiverAt P ι reco a) (horigin : ∀ a, a ≠ ι.plan → OriginAt P ι reco a)
    (b : Builtin) (metadata : SequenceBuiltinMetadata) (args : List ResolvedArgumentAlgorithm) (ctx : EvalCtx)
    (env : ValEnv) (hbinder : KatLang.HeapInsertionBinderExits.BinderCalls Q b metadata args ctx env)
    (hplan : ι.plan < ι.base) (hb : ∀ s, P s → ι.base ≤ s.needs.size)
    (hadm : KatLang.HeapInsertionConsumerExits.ConsumerAdmissible P) :
    SimOn (fun s => P s ∧ KatLang.HeapInsertionBinderExits.ProbeFuel reco b args ι.cells.length s)
      KatLang.HeapInsertionConsumerExits.AnyState ι (shiftCounted ι.site)
      (evalStep (evalStep recp) (shiftCall ι.site (.applyBuiltinCountedSequence b metadata args ctx env)))
      (evalStep (evalStep reco) (.applyBuiltinCountedSequence b metadata args ctx env)) := by
  exact KatLang.HeapInsertionConsumerBodies.consumer_after_bodies ι Q P recp reco
    (fun c hc => (hans c hc).2) (fun c hc => (hans c hc).1) ec.toBodyCalls
    (algorithmExecutionReached_of ι hans hw hb hplan hrc hrecs ec hdem hsafe horigin)
    hw b metadata args ctx env hbinder hplan hb hadm (fun _ => hw.inputs)

/-- On born entry states, with the evaluator's own answers: the retained-collector probe's fuel premise and `hrecs`
    are discharged (`HeapInsertionInvariant.evalUnbounded_recorded`, `evalFuel_recorded`). -/
theorem consumer_after_bodies_born_demanded (ι : Insertion) (Q : EvalCall → Prop) (P : EvalState → Prop)
    (recp reco : EvalRec)
    (hreco : reco = evalUnbounded ∨ ∃ n, reco = evalFuel n)
    (hans : Answers Q P ι recp reco) (ec : ExecutionCalls Q)
    (hw : WriteClosed P) (hrc : RecordClosed P ι.plan) (hdem : Demanded ι.plan P)
    (hsafe : ∀ a, a ≠ ι.plan → ReceiverAt P ι reco a) (horigin : ∀ a, a ≠ ι.plan → OriginAt P ι reco a)
    (b : Builtin) (metadata : SequenceBuiltinMetadata) (args : List ResolvedArgumentAlgorithm) (ctx : EvalCtx)
    (env : ValEnv) (hbinder : KatLang.HeapInsertionBinderExits.BinderCalls Q b metadata args ctx env)
    (hplan : ι.plan < ι.base) (hb : ∀ s, P s → ι.base ≤ s.needs.size)
    (hadm : KatLang.HeapInsertionConsumerExits.ConsumerAdmissible P) :
    SimOn (fun s => P s ∧ KatLang.HeapInsertionProbeSettles.CellsBorn s)
      KatLang.HeapInsertionConsumerExits.AnyState ι (shiftCounted ι.site)
      (evalStep (evalStep recp) (shiftCall ι.site (.applyBuiltinCountedSequence b metadata args ctx env)))
      (evalStep (evalStep reco) (.applyBuiltinCountedSequence b metadata args ctx env)) := by
  have hrecs : ∀ c, Q c → ∀ s, ((reco c).runState s).1 ≠ .error .fuelExhausted →
      RecHeapKept (fun _ => True) s.needs ((reco c).runState s).2.needs := by
    intro c _ s hne
    rcases hreco with rfl | ⟨n, rfl⟩
    · exact KatLang.HeapInsertionInvariant.evalUnbounded_recorded c s
    · exact KatLang.HeapInsertionInvariant.evalFuel_recorded n c s ((evalFuel_completes_iff n c s).2 hne)
  have h := consumer_after_bodies_demanded ι Q P recp reco hans ec hw hrc hdem
    hrecs hsafe horigin b metadata args ctx env hbinder hplan hb hadm
  refine h.mono (fun _ hs => ⟨hs.1, ?_⟩)
  rcases hreco with rfl | ⟨n, rfl⟩
  · exact KatLang.HeapInsertionProbeSettles.probeFuel_evalUnbounded hs.2 b args ι.cells.length
  · exact KatLang.HeapInsertionProbeSettles.probeFuel_evalFuel n hs.2 b args ι.cells.length

end KatLang.HeapInsertionAlgorithmExecution
