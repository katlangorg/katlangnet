import Lean
import KatLangArityLaws.EvaluatorDiscipline
import KatLangArityLaws.AlgorithmProjection

open KatLang KatLang.CallPlan KatLang.EvaluatorCore KatLang.AlgorithmProjectionLaws

/-!
# E-18.11: which evaluator bodies write a callee record (`NeedCell.callee`)

The heap insertion relation (`HeapInsertion.lean`) and the `.Algorithm` bridges
(`PlanAlgorithmBridge.lean`) ask three facts of the production heap: the insertion base lies within
it, production holds no callee record for the plan cell (`Unrecorded`, the third conjunct of
`HeapInsertion.Frame`), and a recorded callee belongs to a written invocation (`PlanCallees`).
All three depend on the heap through two fields only: a cell's SUSPENSION and its CALLEE RECORD.

The evaluator's nine heap writes fall into seven groups. They are the allocation
`allocateNeedAs`, which pushes a cell without a callee record; the CALLABLE
memo (`NeedProjection.step`, two writes); the plan record (`NeedPlan.setSupply`); the route
(`NeedPlan.setRoute`); the receiver record (`NeedLink.setReceiver`); the VALUE state
(`NeedDemand.step`, two writes); and the callee record (`NeedPlan.setCallee`), which only
`NeedPlan.calleeCell` and, for a loop setup that records no route (owner decision C2-1, 2026-12-10),
`NeedPlan.deferredCalleeCell` perform, each on a cell it read as an unrecorded written
invocation.
The first six groups keep the suspensions and callee records of all existing cells.

This module runs the per-body procedure of `EvaluatorMemoLinks.lean` and `PlanActiveCells.lean`
(their framework and syntax-directed tactic) ONCE, over an ABSTRACT heap relation `R` with the
interface `Records R W`:

* `refl`, `trans`;
* `push`: a pushed cell without a callee record;
* `frame`: a write at one address that keeps the cell's suspension, VALUE state and callee record;
* `stateWrite`: the VALUE shell's write of a state other than `suspended` at one address (the shell
  writes `evaluating` and `completed` only);
* `record`: the callee record of a cell that was an unrecorded written invocation at the entry of the
  computation, at an address `W` permits.

These two clauses cover the evaluator's uses of the former frame clause. A relation may now track
whether a cell is still `suspended` (`HeapInsertionUnrecordedSites.lean`: once demanded, a cell
never returns to `suspended`).

`Disc R m` says that `m` relates EVERY entry heap to its exit heap by `R`, whatever its outcome.

* A body proved WITHOUT a permission (`EvalBody.…_disc` with no `hW` premise) never uses `record`:
  its own code performs no callee-record write. It keeps every relation of the interface whenever
  its recursive answers do, for every `W`, the empty one included.
* A body proved WITH `hW : ∀ a, W a` reaches `NeedPlan.calleeCell` (or, in a loop's setup,
  `NeedPlan.deferredCalleeCell`) in its own code. The lemmas of
  the shared operations name the address: `disc_calleeCell`, `disc_deferredCalleeCell`, `disc_execute`, `disc_step` and
  `disc_invoke` record at the cell they are given; `disc_decodeCallee` records at the plan a
  receiver VALUE names, an address the proof cannot bound.
* `evalStep_disc` covers every evaluator body given `hW`; `evalFuel_disc` and
  `evalUnbounded_disc` transfer it to every completed fuel run and every production operation.

`HeapInsertionInvariant.lean` instantiates the interface: at the relation that tracks callee
records (`RecHeapKept`), which gives the whole-run facts, and at `PH h → PH h'` for a heap predicate
closed under `push` and `frame`, which gives the per-body keeping statement of the bodies proved
without a permission.

THE CLAIM IS ABOUT HEAP WRITES. It says nothing about the values a body returns or stores, so it
does not decide whether a run records the callee of ONE given cell: that depends on the references
the run decodes (ledger E-18.3, E-18.4). The four state-only passes E-2, E-3, E-18.3 and E-18.8 are
unchanged; this one treats the fields they track as frames.
-/

namespace KatLang.CalleeRecords

/-! ## The interface -/

/-- **A heap relation every evaluator write respects**: reflexive, transitive, holding across the
    push of a cell without a callee record, across a write at one address that keeps the cell's
    suspension, VALUE state and callee record, across the VALUE shell's write of a non-`suspended`
    state, and across the callee record of a cell that was an unrecorded written invocation at the
    entry `h0` of the computation, at an address `W` permits. -/
class Records (R : Array NeedCell → Array NeedCell → Prop) (W : outParam (Nat → Prop)) : Prop where
  refl : ∀ h, R h h
  trans : ∀ {h1 h2 h3}, R h1 h2 → R h2 h3 → R h1 h3
  push : ∀ h (c : NeedCell), c.callee = none → R h (h.push c)
  frame : ∀ h a (g : NeedCell → NeedCell), (∀ c, (g c).suspension = c.suspension) →
    (∀ c, (g c).callee = c.callee) → (∀ c, (g c).state = c.state) → R h (h.modify a g)
  stateWrite : ∀ h a (st : NeedState), st ≠ .suspended → R h (h.modify a (fun c => { c with state := st }))
  record : ∀ {h0 h1 : Array NeedCell} (a k : Nat) (c0 : NeedCell), h0[a]? = some c0 → c0.callee = none →
    (NeedPlan.ofSuspension? c0.suspension).isSome → W a → R h0 h1 →
    R h0 (h1.modify a (fun c => { c with callee := some k }))

/-- `m` relates EVERY entry heap to its exit heap by `R`, whatever its outcome (value or ordinary
    error; the state of both is `runState`'s). -/
def Disc (R : Array NeedCell → Array NeedCell → Prop) {α : Type} (m : EvalM α) : Prop :=
  ∀ s, R s.needs (m.runState s).2.needs

/-- `m` relates the entry heap of `st` to its exit heap by `R`: the form a read followed by a write
    is met in. -/
def At (R : Array NeedCell → Array NeedCell → Prop) {α : Type} (st : EvalState) (m : EvalM α) : Prop :=
  R st.needs (m.runState st).2.needs

/-- Capabilities whose every field is disciplined. -/
structure CapsDisc (R : Array NeedCell → Array NeedCell → Prop) (caps : NeedCapabilities EvalM) : Prop where
  value : ∀ a, Disc R (caps.value a)
  callable : ∀ a, Disc R (caps.callable a)
  allocate : ∀ s, Disc R (caps.allocate s)
  reference : ∀ a, Disc R (caps.reference a)
  positions : ∀ a, Disc R (caps.positions a)
  whole : ∀ a, Disc R (caps.whole a)

variable {R : Array NeedCell → Array NeedCell → Prop} {W : Nat → Prop} [inst : Records R W]
include inst

theorem disc_of_needs {α : Type} (m : EvalM α)
    (h : ∀ s, (m.runState s).2.needs = s.needs) : Disc R m := by
  intro s; rw [h s]; exact Records.refl _

theorem Disc.bind {α β : Type} {m : EvalM α} {f : α → EvalM β}
    (hm : Disc R m) (hf : ∀ x, Disc R (f x)) : Disc R (m >>= f) := by
  intro s
  rw [bind_run]
  have k := hm s
  cases hr : m.runState s with
  | mk out t =>
    rw [hr] at k
    cases out with
    | error e => exact k
    | ok x => exact Records.trans k (hf x t)

omit inst in
theorem Disc.map {α β : Type} {m : EvalM α} (f : α → β) (hm : Disc R m) : Disc R (f <$> m) := by
  intro s
  rw [map_run]
  have k := hm s
  cases hr : m.runState s with
  | mk out t => rw [hr] at k; cases out <;> exact k

theorem disc_pure {α : Type} (a : α) : Disc R (pure a : EvalM α) := disc_of_needs _ (fun _ => rfl)
theorem disc_get : Disc R (get : EvalM EvalState) := disc_of_needs _ (fun _ => rfl)
theorem disc_throw {α : Type} (e : Error) : Disc R (throw e : EvalM α) := disc_of_needs _ (fun _ => rfl)
theorem disc_evalError {α : Type} (e : Error) : Disc R (EvalM.error e : EvalM α) :=
  disc_of_needs _ (fun _ => rfl)
theorem disc_lift {α : Type} (o : Except Error α) : Disc R (monadLift o : EvalM α) :=
  disc_of_needs _ (fun s => by rw [lift_run])

omit inst in
theorem Disc.attempt {α : Type} {m : EvalM α} (hm : Disc R m) : Disc R (evalAttempt m) := by
  intro s; rw [evalAttempt_run]; split <;> exact hm s

theorem Disc.withCtx {α : Type} {m : EvalM α} (c : String) (hm : Disc R m) : Disc R (withCtx c m) := by
  unfold KatLang.withCtx
  refine Disc.bind hm.attempt (fun r => ?_)
  cases r with
  | ok x => exact disc_pure x
  | error e => exact disc_evalError _

theorem Disc.withNestedMissingOutput {α : Type} {m : EvalM α} (hm : Disc R m) :
    Disc R (withNestedMissingOutput m) := by
  unfold KatLang.withNestedMissingOutput
  refine Disc.bind hm.attempt (fun r => ?_)
  cases r with
  | ok x => exact disc_pure x
  | error e => exact disc_evalError _

omit inst in
theorem Disc.captureMeta (name : Ident) {m : EvalM Nat} (hm : Disc R m) :
    Disc R (NeedBinder.captureMeta name m) := by
  intro s
  have k := hm s
  show R s.needs ((NeedBinder.captureMeta name m).runState s).2.needs
  rw [NeedBinder.captureMeta_runState]
  revert k
  rcases m.runState s with ⟨r, t⟩
  intro k
  cases r <;> exact k

/-- THE ALLOCATION: a cell allocated BORN with its invocation role (`allocateNeedAs`) is one push of a cell
    without a callee record. -/
theorem disc_allocateAs (role : NeedInvocationRole) (suspension : NeedSuspension) :
    Disc R (allocateNeedAs role suspension) := by
  intro s; rw [KatLang.NeedControl.Allocation.allocateAs_run]; exact Records.push _ _ rfl

theorem disc_allocate (suspension : NeedSuspension) : Disc R (allocateNeed suspension) :=
  disc_allocateAs .supplied suspension

theorem disc_supply (source : Expr) (caller : EvalCtx) (values : ValEnv) :
    Disc R (supplyNeed source caller values) := by
  intro s
  rcases supply_cases source caller values s with h | h <;> rw [h]
  · exact Records.refl _
  · exact Records.push _ _ rfl

theorem disc_mapM {α β : Type} (f : α → EvalM β) (hf : ∀ x, Disc R (f x)) (xs : List α) :
    Disc R (xs.mapM f) := by
  suffices h : ∀ (acc : List β), Disc R (List.mapM.loop f xs acc) from h []
  induction xs with
  | nil => intro acc; exact disc_pure _
  | cons x rest ih => intro acc; exact Disc.bind (hf x) (fun y => ih (y :: acc))

omit inst in
/-- A state write whose entry and exit heaps are related. -/
theorem cr_modify (f : EvalState → EvalState) (h : ∀ s : EvalState, R s.needs (f s).needs) :
    Disc R (modify f : EvalM Unit) := fun s => h s

/-! ## D-3: the cells of a planned `.Algorithm` invocation's callee read

The two suppliers of the E-18 receiver-read correction allocate the callee link and its retained
receiver cell BORN with their invocation role (`allocateNeedAs`): each is the ONE supply or ONE such
push, of a cell without a callee record. -/

theorem disc_supplyCallee (eff : NeedPlan.CallShape) (r : PlanRoute) :
    Disc R (NeedPlan.supplyCallee eff r) := by
  unfold NeedPlan.supplyCallee
  split
  · exact disc_allocateAs _ _
  · exact disc_supply _ _ _

theorem disc_supplyReceiver (role : NeedInvocationRole) (source receiver : Expr) (caller : EvalCtx)
    (values : ValEnv) : Disc R (NeedLink.supplyReceiver role source receiver caller values) := by
  unfold NeedLink.supplyReceiver
  split
  · exact disc_allocateAs _ _
  · exact disc_supply _ _ _

/-! ## Reads followed by writes (entry-anchored) -/

omit inst in
theorem cr_get_bind {β : Type} (f : EvalState → EvalM β) (h : ∀ st, At R st (f st)) :
    Disc R (get >>= f) := by
  intro s; rw [bind_run, get_run]; exact h s

omit inst in
theorem At.of_disc {α : Type} {st : EvalState} {m : EvalM α} (h : Disc R m) : At R st m := h st

theorem At.bind {α β : Type} {st : EvalState} {m : EvalM α} {f : α → EvalM β}
    (hm : At R st m) (hf : ∀ x, Disc R (f x)) : At R st (m >>= f) := by
  unfold At at *
  rw [bind_run]
  cases hr : m.runState st with
  | mk out t =>
    rw [hr] at hm
    cases out with
    | error e => exact hm
    | ok x => exact Records.trans hm (hf x t)

omit inst in
theorem At.set {st t : EvalState} (h : R st.needs t.needs) : At R st (set t : EvalM PUnit) := h

/-! ## Loops -/

theorem cr_forIn'_loop {α β : Type} (as : List α) (f : (a : α) → a ∈ as → β → EvalM (ForInStep β))
    (hf : ∀ a h b, Disc R (f a h b)) :
    ∀ (as' : List α) (b : β) (h : ∃ bs, bs ++ as' = as), Disc R (List.forIn'.loop as f as' b h)
  | [], b, h => by unfold List.forIn'.loop; exact disc_pure _
  | a :: as', b, h => by
    unfold List.forIn'.loop
    apply Disc.bind (hf _ _ _)
    intro r
    cases r with
    | done b => exact disc_pure _
    | yield b => exact cr_forIn'_loop as f hf as' b _

theorem cr_forIn {α β : Type} (xs : List α) (init : β) (f : α → β → EvalM (ForInStep β))
    (h : ∀ a b, Disc R (f a b)) : Disc R (forIn xs init f) :=
  cr_forIn'_loop xs (fun a _ b => f a b) (fun a _ b => h a b) xs init ⟨[], rfl⟩

theorem cr_forM {α : Type} (xs : List α) (f : α → EvalM PUnit) (h : ∀ a, Disc R (f a)) :
    Disc R (xs.forM f) := by
  induction xs with
  | nil => exact disc_pure _
  | cons x xs ih => unfold List.forM; exact Disc.bind (h x) (fun _ => ih)

theorem cr_foldlM {α β : Type} (f : β → α → EvalM β) (h : ∀ b a, Disc R (f b a))
    (init : β) (xs : List α) : Disc R (xs.foldlM f init) := by
  induction xs generalizing init with
  | nil => exact disc_pure _
  | cons x xs ih => unfold List.foldlM; exact Disc.bind (h _ _) (fun b => ih b)

/-! ## Supply formation, preparation, routes (frame writes) -/

theorem disc_slice (operand : Expr) (ctx : EvalCtx) : Disc R (spreadCollectorSlice? operand ctx) :=
  disc_of_needs _ (fun s => by rw [spread_slice_readonly])

theorem disc_source (a : Nat) : Disc R (needWrittenSource? a) :=
  disc_of_needs _ (fun s => by rw [KatLang.NeedControl.Provenance.source_run])

theorem disc_slot (ev : NeedSupply.SpreadEval) (hev : ∀ e c v, Disc R (ev e c v))
    (ctx : EvalCtx) (env : ValEnv) (e : Expr) : Disc R (NeedSupply.slot ev ctx env e) := by
  cases e with
  | sequenceSpread operand =>
    refine Disc.bind (disc_slice operand ctx) (fun known => ?_)
    cases known with
    | some slice =>
      exact disc_mapM _ (fun a => Disc.bind (disc_source a) (fun _ => disc_pure _)) slice
    | none =>
      refine Disc.bind (hev _ _ _) (fun supplied => ?_)
      cases supplied with
      | items values =>
        exact disc_mapM _ (fun v => Disc.bind (disc_allocate _) (fun _ => disc_pure _)) values
      | cells cells => exact disc_pure _
  | _ => exact Disc.bind (disc_supply _ _ _) (fun _ => disc_pure _)

theorem disc_form (ev : NeedSupply.SpreadEval) (hev : ∀ e c v, Disc R (ev e c v))
    (ctx : EvalCtx) (env : ValEnv) (args : OutputBundle) : Disc R (NeedSupply.form ev ctx env args) := by
  induction args with
  | nil => exact disc_pure _
  | cons e rest ih =>
    exact Disc.bind (disc_slot ev hev ctx env e) (fun _ => Disc.bind ih (fun _ => disc_pure _))

theorem cr_frame (a : Nat) (g : NeedCell → NeedCell)
    (hs : ∀ c, (g c).suspension = c.suspension) (hg : ∀ c, (g c).callee = c.callee)
    (hst : ∀ c, (g c).state = c.state) :
    Disc R (modify fun s => { s with needs := s.needs.modify a g } : EvalM Unit) :=
  cr_modify _ (fun _ => Records.frame _ a _ hs hg hst)

theorem disc_setSupply (a : Nat) (p : NeedPlanSupply) : Disc R (NeedPlan.setSupply a p) :=
  cr_frame a _ (fun _ => rfl) (fun _ => rfl) (fun _ => rfl)

theorem disc_setRoute (a : Nat) (r : PlanRoute) : Disc R (NeedPlan.setRoute a r) :=
  cr_frame a _ (fun _ => rfl) (fun _ => rfl) (fun _ => rfl)

/-- Preparation writes only the plan record: a frame over its formation. -/
theorem disc_prepare (ev : NeedSupply.SpreadEval) (hev : ∀ e c v, Disc R (ev e c v))
    (a : Nat) (shape : NeedPlan.CallShape) : Disc R (NeedPlan.prepare ev a shape) := by
  unfold NeedPlan.prepare
  refine Disc.bind disc_get (fun st => ?_)
  split
  · split
    · exact disc_lift _
    · exact disc_throw _
    · exact Disc.bind (disc_setSupply _ _) (fun _ =>
        Disc.bind (disc_form ev hev _ _ _).attempt (fun _ =>
          Disc.bind (disc_setSupply _ _) (fun _ => disc_lift _)))
  · exact disc_throw _

theorem disc_routeOf (classify : NeedPlan.CallShape → EvalM PlanRoute)
    (hclassify : ∀ shape, Disc R (classify shape)) (a : Nat) (shape : NeedPlan.CallShape) :
    Disc R (NeedPlan.routeOf classify a shape) := by
  unfold NeedPlan.routeOf
  refine Disc.bind disc_get (fun st => ?_)
  split
  · split
    · exact disc_pure _
    · exact Disc.bind (hclassify _) (fun r => Disc.bind disc_get (fun _ => by
        split
        · exact disc_pure _
        · exact Disc.bind (disc_setRoute _ _) (fun _ => disc_pure _)))
  · exact disc_throw _

/-! ## The three guarded writers: the CALLABLE memo and the receiver record (frames), and the callee record -/

/-- **CALLABLE publication is a frame.** It writes only the CALLABLE state of `a`, over the callback's
    final state. -/
theorem disc_projectionStep (project : NeedSuspension → EvalM (Option Algorithm))
    (hp : ∀ x, Disc R (project x)) (a : Nat) : Disc R (NeedProjection.step project a) := by
  intro s
  cases hc : s.needs[a]? with
  | none =>
    rw [KatLang.NeedControl.Projection.invalid_address project a s hc]; exact Records.refl _
  | some cell =>
    cases hs : cell.callable with
    | projected o =>
      rw [KatLang.NeedControl.Projection.projected_sticky project a s cell o hc hs]
      exact Records.refl _
    | projecting =>
      rw [KatLang.NeedControl.Projection.projecting_reentry_cycle project a s cell hc hs]
      exact Records.refl _
    | unprojected =>
      -- the `projecting` mark, a frame
      have k1 : R s.needs (KatLang.NeedControl.Projection.setCallable a .projecting s).needs :=
        Records.frame (R := R) s.needs a (fun c => { c with callable := .projecting }) (fun _ => rfl) (fun _ => rfl)
          (fun _ => rfl)
      have k2 := hp cell.suspension (KatLang.NeedControl.Projection.setCallable a .projecting s)
      generalize hr : (project cell.suspension).runState
        (KatLang.NeedControl.Projection.setCallable a .projecting s) = r at k2
      rcases r with ⟨outcome, t⟩
      have k12 := Records.trans k1 k2
      cases hinc : outcome.isIncomplete with
      | false =>
        rw [KatLang.NeedControl.Projection.unprojected_publishes project a s t cell outcome hc hs hr hinc]
        exact Records.trans k12 (Records.frame (R := R) t.needs a
          (fun c => { c with callable := .projected outcome }) (fun _ => rfl) (fun _ => rfl) (fun _ => rfl))
      | true =>
        have hrun : (NeedProjection.step project a).runState s = (.error .fuelExhausted, t) := by
          simp only [NeedProjection.step, bind_run, get_run, hc, hs, EvalM.modify_runState]
          simp only [KatLang.NeedControl.Projection.setCallable] at hr
          rw [evalAttempt_run, hr]
          simp only [hinc, ite_true]
        rw [hrun]; exact k12

/-- **THE ONE WRITER OF A CALLEE RECORD.** A recorded callee is returned with no write; an unrecorded one
    is established after the route and the one supply, on the cell `a` that was read as a written
    invocation with no callee record at the entry: `Records.record`, at the permission `W a`. The record
    overwrites at most a callee recorded DURING that work, which is no entry fact. -/
theorem disc_calleeCell (classify : NeedPlan.CallShape → EvalM PlanRoute)
    (hclassify : ∀ shape, Disc R (classify shape)) (a : Nat) (hW : W a) :
    Disc R (NeedPlan.calleeCell classify a) := by
  intro s
  cases hc : s.needs[a]? with
  | none =>
    have : (NeedPlan.calleeCell classify a).runState s = (.error (.illegalInEval "invalid need address"), s) := by
      simp only [NeedPlan.calleeCell, bind_run, get_run, hc]; rfl
    rw [this]; exact Records.refl _
  | some cell =>
    cases hcal : cell.callee with
    | some x => rw [calleeCell_recorded classify a x s cell hc hcal]; exact Records.refl _
    | none =>
      cases hshape : NeedPlan.ofSuspension? cell.suspension with
      | none =>
        have : (NeedPlan.calleeCell classify a).runState s = (.error NeedPlan.metaRefusal, s) := by
          simp only [NeedPlan.calleeCell, bind_run, get_run, hc, hcal, hshape]; rfl
        rw [this]; exact Records.refl _
      | some shape =>
        rw [calleeCell_unrecorded classify a s cell shape hc hcal hshape]
        have k1 := disc_routeOf classify hclassify a shape s
        rcases hro : (NeedPlan.routeOf classify a shape).runState s with ⟨_ | r, t⟩ <;> rw [hro] at k1
        · exact k1
        · dsimp only
          split
          · exact k1
          · have k2 := disc_supplyCallee (R := R) (NeedPlan.effective shape r) r t
            rcases hsu : (NeedPlan.supplyCallee (NeedPlan.effective shape r) r).runState t
              with ⟨_ | x, u⟩ <;> rw [hsu] at k2
            · exact Records.trans k1 k2
            · exact Records.record a _ cell hc hcal (by rw [hshape]; rfl) hW (Records.trans k1 k2)

/-- **THE OTHER WRITER OF A CALLEE RECORD: a loop setup's step established without recording a route**
    (owner decision C2-1, 2026-12-10). A recorded callee is returned with no write; an unrecorded one is
    route `r`'s callee, supplied without recording `r` and recorded on the cell `a` that was read as a
    written invocation with no callee record at the entry: `Records.record`, at the permission `W a`,
    exactly as `disc_calleeCell`. -/
theorem disc_deferredCalleeCell (a : Nat) (r : PlanRoute) (hW : W a) : Disc R (NeedPlan.deferredCalleeCell a r) := by
  intro s
  cases hc : s.needs[a]? with
  | none => rw [deferredCalleeCell_invalid a r s hc]; exact Records.refl _
  | some cell =>
    cases hcal : cell.callee with
    | some x => rw [deferredCalleeCell_recorded a x r s cell hc hcal]; exact Records.refl _
    | none =>
      cases hshape : NeedPlan.ofSuspension? cell.suspension with
      | none => rw [deferredCalleeCell_unshaped a r s cell hc hcal hshape]; exact Records.refl _
      | some shape =>
        rw [deferredCalleeCell_unrecorded a r s cell shape hc hcal hshape]
        have k2 := disc_supplyCallee (R := R) (NeedPlan.effective shape r) r s
        rcases hsu : (NeedPlan.supplyCallee (NeedPlan.effective shape r) r).runState s
          with ⟨_ | x, u⟩ <;> rw [hsu] at k2
        · exact k2
        · exact Records.record a _ cell hc hcal (by rw [hshape]; rfl) hW k2

/-- **The loop setup's step** (`NeedPlan.loopCalleeCell`): after the state read that decides it
    (`NeedPlan.loopDefersRoute`, which writes nothing), `disc_deferredCalleeCell` when the step's supply
    does not depend on its selection and `disc_calleeCell` otherwise, both at the permission `W a`. -/
theorem disc_loopCalleeCell (classify : NeedPlan.CallShape → EvalM PlanRoute)
    (hclassify : ∀ shape, Disc R (classify shape)) (a : Nat) (hW : W a) :
    Disc R (NeedPlan.loopCalleeCell classify a) := by
  intro s
  have hread : (NeedPlan.loopDefersRoute a).runState s = (.ok (NeedPlan.loopDefersRouteIn s a), s) := rfl
  have h : (NeedPlan.loopCalleeCell classify a).runState s =
      if NeedPlan.loopDefersRouteIn s a then (NeedPlan.deferredCalleeCell a .algorithm).runState s
      else (NeedPlan.calleeCell classify a).runState s := by
    simp only [NeedPlan.loopCalleeCell, bind_run, hread]
    cases NeedPlan.loopDefersRouteIn s a <;> rfl
  rw [h]
  cases NeedPlan.loopDefersRouteIn s a
  · exact disc_calleeCell classify hclassify a hW s
  · exact disc_deferredCalleeCell a .algorithm hW s

/-- **Receiver establishment is a frame**: the one supply between the read and the receiver record. -/
theorem disc_receiverCell (a : Nat) : Disc R (NeedLink.receiverCell a) := by
  intro s
  cases hc : s.needs[a]? with
  | none =>
    have : (NeedLink.receiverCell a).runState s = (.error (.illegalInEval "invalid need address"), s) := by
      simp only [NeedLink.receiverCell, bind_run, get_run, hc]; rfl
    rw [this]; exact Records.refl _
  | some cell =>
    cases hrec : cell.receiver with
    | some x => rw [receiverCell_recorded a x s cell hc hrec]; exact Records.refl _
    | none =>
      have hother : ∀ (e : Error), (NeedLink.receiverCell a).runState s = (.error e, s) →
          R s.needs ((NeedLink.receiverCell a).runState s).2.needs := by
        intro e h; rw [h]; exact Records.refl _
      cases hsusp : cell.suspension with
      | expression source caller values =>
        cases hl : linkEdge? source with
        | none =>
          apply hother (.illegalInEval "not a link")
          simp only [NeedLink.receiverCell, bind_run, get_run, hc, hrec, hsusp, hl]; rfl
        | some p =>
          rcases p with ⟨receiver, fallback⟩
          rw [receiverCell_establishes a s cell source receiver fallback caller values hc hrec hsusp hl]
          have k := disc_supplyReceiver (R := R) cell.invocation source receiver caller values s
          rcases hsu : (NeedLink.supplyReceiver cell.invocation source receiver caller values).runState s
            with ⟨_ | x, u⟩ <;> rw [hsu] at k
          · exact k
          · exact Records.trans k (Records.frame (R := R) u.needs a
              (fun cell => { cell with receiver := some x }) (fun _ => rfl) (fun _ => rfl) (fun _ => rfl))
      | ready v =>
        apply hother (.illegalInEval "not a link")
        simp only [NeedLink.receiverCell, bind_run, get_run, hc, hrec, hsusp]; rfl
      | collector sl =>
        apply hother (.illegalInEval "not a link")
        simp only [NeedLink.receiverCell, bind_run, get_run, hc, hrec, hsusp]; rfl
      | applied _ _ _ _ _ =>
        apply hother (.illegalInEval "not a link")
        simp only [NeedLink.receiverCell, bind_run, get_run, hc, hrec, hsusp]; rfl


/-! ## The shared link decoder and its two channels -/

/-- **THE LINK DECODER RECORDS AT THE PLAN ITS RECEIVER VALUE NAMES.** Both link channels go through it:
    the receiver cell's VALUE through `demand`, decoded, then that plan's callee cell. The plan is a
    returned value, so the permission is asked at EVERY address. -/
theorem disc_decodeCallee (classify : NeedPlan.CallShape → EvalM PlanRoute)
    (hclassify : ∀ shape, Disc R (classify shape))
    (demand : Nat → EvalM CountedResult) (hdemand : ∀ a, Disc R (demand a)) (a : Nat) (hW : ∀ p, W p) :
    Disc R (NeedLink.decodeCallee classify demand a) := by
  unfold NeedLink.decodeCallee
  refine Disc.bind (disc_receiverCell a) (fun receiver => ?_)
  refine Disc.bind (hdemand receiver) (fun value => ?_)
  refine Disc.bind ?_ (fun plan => disc_calleeCell classify hclassify plan (hW plan))
  cases value.1 <;> first | exact disc_pure _ | exact disc_evalError _

/-- The VALUE link channel adds only the callee's VALUE demand to the shared decoder. -/
theorem disc_linkValue (classify : NeedPlan.CallShape → EvalM PlanRoute)
    (hclassify : ∀ shape, Disc R (classify shape))
    (demand : Nat → EvalM CountedResult) (hdemand : ∀ a, Disc R (demand a)) (a : Nat) (hW : ∀ p, W p) :
    Disc R (NeedLink.value classify demand a) :=
  Disc.bind (disc_decodeCallee classify hclassify demand hdemand a hW) hdemand

/-- The CALLABLE link channel adds only the callee's CALLABLE projection to the shared decoder. -/
theorem disc_linkCallable (classify : NeedPlan.CallShape → EvalM PlanRoute)
    (hclassify : ∀ shape, Disc R (classify shape))
    (demand : Nat → EvalM CountedResult) (hdemand : ∀ a, Disc R (demand a))
    (project : Nat → EvalM (Option Algorithm)) (hproject : ∀ a, Disc R (project a)) (a : Nat)
    (hW : ∀ p, W p) : Disc R (NeedLink.callable classify demand project a) :=
  Disc.bind (disc_decodeCallee classify hclassify demand hdemand a hW) hproject

/-! ## Plan execution, the VALUE shell, META, invocation, capture and the argument view -/

theorem disc_calleeAlong (route : NeedPlan.Route)
    (htarget : ∀ f c, Disc R (route.target f c))
    (hclassify : ∀ shape, Disc R (route.classify shape))
    (hproject : ∀ c, Disc R (route.project c))
    (a : Nat) (eff : NeedPlan.CallShape) (r : PlanRoute) (hW : W a) :
    Disc R (NeedPlan.calleeAlong route a eff r) := by
  cases r with
  | algorithm =>
    simp only [NeedPlan.calleeAlong]
    refine Disc.bind (disc_calleeCell route.classify hclassify a hW) (fun c => ?_)
    refine Disc.bind (hproject c) (fun o => ?_)
    cases o with
    | some _ => exact disc_pure _
    | none => exact disc_throw _
  | intrinsic => exact disc_throw _
  | call => exact htarget _ _
  | extension => exact htarget _ _

theorem disc_executeAlong (route : NeedPlan.Route)
    (hspread : ∀ e c v, Disc R (route.spread e c v))
    (htarget : ∀ f c, Disc R (route.target f c))
    (hnormal : ∀ g c, Disc R (route.normalize g c))
    (hdispatch : ∀ o g cells c v n, Disc R (route.dispatch o g cells c v n))
    (hclassify : ∀ shape, Disc R (route.classify shape))
    (hproject : ∀ c, Disc R (route.project c))
    (a : Nat) (shape : NeedPlan.CallShape) (r : PlanRoute) (hW : W a) :
    Disc R (NeedPlan.executeAlong route a shape r) := by
  unfold NeedPlan.executeAlong NeedPlan.dispatchName NeedPlan.dispatchOrigin
  exact Disc.bind (Disc.withCtx _ (disc_calleeAlong route htarget hclassify hproject a _ r hW)) (fun _ =>
    Disc.bind (Disc.bind disc_get (fun _ => disc_pure _)) (fun _ =>
    Disc.bind (Disc.bind disc_get (fun _ => disc_pure _)) (fun _ =>
    Disc.bind (Disc.withCtx _ (Disc.bind (hnormal _ _) (fun _ =>
      Disc.bind (disc_prepare route.spread hspread a _) (fun _ => hdispatch _ _ _ _ _ _))))
      (fun _ => disc_pure _))))

theorem disc_execute (route : NeedPlan.Route)
    (hspread : ∀ e c v, Disc R (route.spread e c v))
    (htarget : ∀ f c, Disc R (route.target f c))
    (hnormal : ∀ g c, Disc R (route.normalize g c))
    (hdispatch : ∀ o g cells c v n, Disc R (route.dispatch o g cells c v n))
    (hclassify : ∀ shape, Disc R (route.classify shape))
    (hproject : ∀ c, Disc R (route.project c))
    (a : Nat) (shape : NeedPlan.CallShape) (hW : W a) :
    Disc R (NeedPlan.execute route a shape) := by
  unfold NeedPlan.execute
  refine Disc.bind (Disc.withCtx _ (disc_routeOf route.classify hclassify a shape)) (fun r => ?_)
  cases r with
  | intrinsic => exact disc_throw _
  | _ => exact disc_executeAlong route hspread htarget hnormal hdispatch hclassify hproject a shape _ hW

theorem disc_suspendedValue (ev : Expr → EvalCtx → ValEnv → EvalM CountedResult)
    (route : NeedPlan.Route) (demand : Nat → EvalM CountedResult)
    (hev : ∀ e c v, Disc R (ev e c v))
    (hspread : ∀ e c v, Disc R (route.spread e c v))
    (htarget : ∀ f c, Disc R (route.target f c))
    (hnormal : ∀ g c, Disc R (route.normalize g c))
    (hdispatch : ∀ o g cells c v n, Disc R (route.dispatch o g cells c v n))
    (hclassify : ∀ shape, Disc R (route.classify shape))
    (hproject : ∀ c, Disc R (route.project c))
    (hdemand : ∀ b, Disc R (demand b)) (a : Nat) (suspension : NeedSuspension) (hW : W a) :
    Disc R (NeedDemand.suspendedValue ev route demand a suspension) := by
  cases suspension with
  | ready value =>
    -- A Ready cell holding a deferred list item is that position's demand (issue #204).
    simp only [NeedDemand.suspendedValue]
    split
    · exact hdemand _
    · exact disc_pure _
  | expression e c v =>
    simp only [NeedDemand.suspendedValue]
    split
    · refine Disc.bind (Disc.withCtx _ (disc_routeOf route.classify hclassify a _)) (fun r => ?_)
      cases r with
      | intrinsic => exact Disc.map _ (hev e c v)
      | _ => exact disc_executeAlong route hspread htarget hnormal hdispatch hclassify hproject a _ _ hW
    · exact Disc.map _ (hev e c v)
  | collector slice =>
    exact Disc.withNestedMissingOutput
      (Disc.bind (disc_mapM _ (fun b => Disc.map _ (hdemand b)) slice)
        (fun _ => disc_pure _))
  | applied callee cells caller values calleeName =>
    -- A deferred application is the route's dispatch of its formed supply.
    exact Disc.map _ (Disc.withNestedMissingOutput (hdispatch _ _ _ _ _ _))

/-- The VALUE completion shell writes only the VALUE state: two frames around its computation, which records
    at the shell's own cell `a` when it executes a plan on the `.Algorithm` route. -/
theorem disc_step (ev : Expr → EvalCtx → ValEnv → EvalM CountedResult)
    (route : NeedPlan.Route) (demand : Nat → EvalM CountedResult)
    (hev : ∀ e c v, Disc R (ev e c v))
    (hspread : ∀ e c v, Disc R (route.spread e c v))
    (htarget : ∀ f c, Disc R (route.target f c))
    (hnormal : ∀ g c, Disc R (route.normalize g c))
    (hdispatch : ∀ o g cells c v n, Disc R (route.dispatch o g cells c v n))
    (hclassify : ∀ shape, Disc R (route.classify shape))
    (hproject : ∀ c, Disc R (route.project c))
    (hdemand : ∀ b, Disc R (demand b)) (a : Nat) (hW : W a) :
    Disc R (NeedDemand.step ev route demand a) := by
  unfold NeedDemand.step
  apply cr_get_bind
  intro st
  split
  · rename_i cell hcell
    split
    · exact At.of_disc (disc_lift _)
    · exact At.of_disc (disc_throw _)
    · -- both writes are VALUE-state writes of a state other than `suspended` (`Records.stateWrite`)
      have hX := (disc_suspendedValue ev route demand hev hspread htarget hnormal hdispatch
          hclassify hproject hdemand a cell.suspension hW).attempt
      unfold At
      simp only [bind_run, EvalM.modify_runState]
      have k1 : R st.needs (st.needs.modify a (fun cell => { cell with state := .evaluating })) :=
        Records.stateWrite _ a .evaluating (by nofun)
      have k2 := hX { st with needs := st.needs.modify a (fun cell => { cell with state := .evaluating }) }
      generalize (evalAttempt (NeedDemand.suspendedValue ev route demand a cell.suspension)).runState
        { st with needs := st.needs.modify a (fun cell => { cell with state := .evaluating }) } = r at k2 ⊢
      rcases r with ⟨o, t⟩
      cases o with
      | error e => exact Records.trans k1 k2
      | ok outcome =>
        dsimp only
        rw [lift_run]
        exact Records.trans (Records.trans k1 k2)
          (Records.stateWrite (R := R) t.needs a (.completed outcome) (by nofun))
  · exact At.of_disc (disc_throw _)
theorem disc_reify (a : Nat) : Disc R (NeedPlan.reify a) :=
  disc_of_needs _ (fun s => by rw [reify_inert])

theorem disc_invoke (route : NeedPlan.Route)
    (hspread : ∀ e c v, Disc R (route.spread e c v))
    (htarget : ∀ f c, Disc R (route.target f c))
    (hnormal : ∀ g c, Disc R (route.normalize g c))
    (hdispatch : ∀ o g cells c v n, Disc R (route.dispatch o g cells c v n))
    (hclassify : ∀ shape, Disc R (route.classify shape))
    (hproject : ∀ c, Disc R (route.project c))
    (r : NeedPlan.CallReference) (hW : W r.plan) : Disc R (NeedPlan.invoke route r) := by
  unfold NeedPlan.invoke
  refine Disc.bind disc_get (fun st => ?_)
  split
  · exact disc_execute route hspread htarget hnormal hdispatch hclassify hproject _ _ hW
  · exact disc_throw _

theorem disc_reference (a : Nat) : Disc R (NeedPlan.reference a) := by
  intro s
  rw [KatLang.CallReferenceLaws.reference_run]
  cases NeedPlan.reifyResult s.needs a with
  | error e => exact Records.refl _
  | ok r => exact Records.push _ _ rfl

theorem disc_viewCells (sp : NeedSupply.SpreadEval) (hsp : ∀ e c v, Disc R (sp e c v))
    (classify : NeedPlan.CallShape → EvalM PlanRoute) (hclassify : ∀ shape, Disc R (classify shape))
    (a : Nat) : Disc R (NeedPlan.viewCells sp classify a) := by
  unfold NeedPlan.viewCells
  refine Disc.bind disc_get (fun st => ?_)
  split
  · refine Disc.bind (disc_routeOf classify hclassify a _) (fun r => ?_)
    split
    · exact Disc.bind (disc_throw _) (fun _ => disc_prepare sp hsp a _)
    · exact disc_prepare sp hsp a _
  · exact disc_throw _

/-! ## The input records (ledger R-1) are no heap -/

theorem disc_cellInputsStep {α : Type} (step : CellRecords → Except Error (α × CellRecords)) :
    Disc R (cellInputsStep step) :=
  disc_of_needs _ (fun s => by rw [cellInputsStep_run]; cases step s.cellInputs <;> rfl)

/-- The same step from a fixed entry state: the form a body proof meets it in. -/
theorem at_cellInputsStep {α : Type} {st : EvalState} (step : CellRecords → Except Error (α × CellRecords)) :
    At R st (cellInputsStep step) :=
  At.of_disc (disc_cellInputsStep step)

theorem disc_noteCellInput (ctx : EvalCtx) (activation : Nat) (refusal : Error) :
    Disc R (noteCellInput ctx activation refusal) :=
  disc_of_needs _ (fun s => by rw [noteCellInput_run]; split <;> simp)

/-- An admitted member access inside a retained cell's computation is a note (ledger R-1). -/
theorem disc_noteMemberAccess (ctx : EvalCtx) (reads : List Nat) (refusal : Error) :
    Disc R (noteMemberAccess ctx reads refusal) := by
  unfold noteMemberAccess
  split
  · exact disc_pure ()
  · exact disc_cellInputsStep _

/-- An admitted `open`-target step a consumed selection depended on is a note (ledger R-1, the
    `open`-target rule). -/
theorem disc_noteOpenAdmission (ctx : EvalCtx) (admission : OpenAdmission) :
    Disc R (noteOpenAdmission ctx admission) := by
  unfold noteOpenAdmission
  split
  · exact disc_pure ()
  · exact disc_cellInputsStep _

/-- The judgment of a reuse is a step of the input records: a refusal in the starting state, or the
    admission of the reader. -/
theorem disc_judgeRetainedCellReuse (cell : Nat) (ctx : EvalCtx) :
    Disc R (judgeRetainedCellReuse cell ctx) :=
  disc_cellInputsStep _

/-! ## The syntax-directed per-body procedure (the `EvaluatorDiscipline` procedure over `Disc R`) -/

open Lean Meta Elab Tactic in
/-- Unfolds the head constant of the computation in a `Disc R` goal (a total helper with
    no lemma of its own), so the syntax-directed procedure can continue inside it. -/
elab "cr_unfold_head" : tactic => do
  let goal ← getMainGoal
  goal.withContext do
    let ty ← instantiateMVars (← goal.getType)
    let_expr KatLang.CalleeRecords.Disc _ _ m := ty | throwError "cr_unfold_head: not a discipline goal"
    let m := m.headBeta
    let some c := m.getAppFn.constName? | throwError "cr_unfold_head: no head constant"
    if c ∈ [``Bind.bind, ``Pure.pure, ``Functor.map, ``KatLang.evalAttempt, ``ForIn.forIn,
        ``MonadState.get, ``MonadStateOf.get, ``MonadState.set, ``MonadStateOf.set,
        ``MonadState.modifyGet, ``modify, ``get, ``set, ``List.forM, ``List.mapM, ``List.foldlM] then
      throwError "cr_unfold_head: combinator"
    let g' ← Lean.Meta.unfoldTarget goal c
    let ty' ← instantiateMVars (← g'.getType)
    if (ty'.find? (fun e => e.isConstOf c)).isSome then
      throwError "cr_unfold_head: recursive definition"
    replaceMainGoal [g']

open Lean Meta Elab Tactic in
/-- Closes `Disc R (rec c)` from a hypothesis `∀ c, Disc R (rec c)`. -/
elab "cr_rec" : tactic => do
  let goal ← getMainGoal
  goal.withContext do
    let ty ← instantiateMVars (← goal.getType)
    let_expr KatLang.CalleeRecords.Disc _ _ m := ty | throwError "cr_rec: not a discipline goal"
    let m := m.headBeta
    unless m.isApp && m.appFn!.isFVar do throwError "cr_rec: not a recursive call"
    let f := m.appFn!
    for d in (← getLCtx) do
      unless d.isImplementationDetail do
        let t ← instantiateMVars d.type
        if t.isForall then
          let body := t.bindingBody!
          if let some (_, _, m') := body.app3? ``KatLang.CalleeRecords.Disc then
            if m'.isApp && m'.appFn! == f && m'.appArg! == .bvar 0 then
              goal.assign (mkApp d.toExpr m.appArg!)
              return
    throwError "cr_rec: no hypothesis"

open Lean Meta Elab Tactic in
/-- Closes a goal from a local hypothesis, instantiating its leading universal binders, at
    reducible transparency (cheap: never evaluates a computation). -/
elab "cr_hyp" : tactic => do
  let goal ← getMainGoal
  let ok ← goal.withContext do
    let gty ← instantiateMVars (← goal.getType)
    for d in (← getLCtx) do
      unless d.isImplementationDetail do
        let s ← saveState
        let (ms, _, hty) ← withReducible (forallMetaTelescopeReducing (← instantiateMVars d.type))
        if (← withReducible (isDefEq gty hty)) &&
            (← ms.allM (fun m => return !(← instantiateMVars m).hasMVar)) then
          goal.assign (mkAppN d.toExpr ms)
          return true
        restoreState s
    return false
  unless ok do throwError "cr_hyp: no hypothesis"

open Lean Meta Elab Tactic in
/-- Zeta-reduces the top-level local definitions (`let`/`have`) of the computation in a
    `Disc R`/`At R` goal, and nothing else. -/
elab "cr_zeta" : tactic => do
  let goal ← getMainGoal
  goal.withContext do
    let ty ← instantiateMVars (← goal.getType)
    let m := ty.appArg!
    let mut e := m
    let mut n := 0
    for _ in [0:10000] do
      match e with
      | Lean.Expr.letE _ _ v b _ => e := b.instantiate1 v; n := n + 1
      | Lean.Expr.mdata _ e' => e := e'
      | _ => break
    let m' := e
    if n == 0 then throwError "cr_zeta: no local definition"
    replaceMainGoal [← goal.replaceTargetDefEq (ty.updateApp! ty.appFn! m')]

open Lean Meta Elab Tactic in
/-- `intro` on a goal that is syntactically a binder (never unfolding a definition to find one). -/
elab "cr_intro_syntactic" : tactic => do
  let goal ← getMainGoal
  unless (← instantiateMVars (← goal.getType)).isForall do throwError "cr_intro_syntactic: no binder"
  let (_, g) ← goal.intro1
  replaceMainGoal [g]

open Lean Meta Elab Tactic in
/-- Closes an impossible branch: a hypothesis `∀ xs, a = b → False` whose equation holds by `rfl`
    for some instantiation. -/
elab "cr_absurd" : tactic => do
  let goal ← getMainGoal
  let ok ← goal.withContext do
    let gty ← goal.getType
    for d in (← getLCtx) do
      unless d.isImplementationDetail do
        let s ← saveState
        let (ms, _, hty) ← withReducible (forallMetaTelescopeReducing (← instantiateMVars d.type))
        if hty.isConstOf ``False && ms.size ≥ 1 then
          let eqTy ← instantiateMVars (← inferType ms.back!)
          if let some (_, l, r) := eqTy.eq? then
            if ← withReducible (isDefEq l r) then
              let rflPf ← mkEqRefl l
              if ← isDefEq ms.back! rflPf then
                if ← ms.allM (fun m => return !(← instantiateMVars m).hasMVar) then
                  goal.assign (← mkFalseElim gty (mkAppN d.toExpr ms))
                  return true
        restoreState s
    return false
  unless ok do throwError "cr_absurd: no contradiction"

open Lean Meta Elab Tactic in
/-- Beta/projection/constructor-iota normal form (`whnfCore`, no definition unfolding) of the
    computation in a `Disc R` goal. -/
elab "cr_whnf_core" : tactic => do
  let goal ← getMainGoal
  goal.withContext do
    let ty ← instantiateMVars (← goal.getType)
    let_expr KatLang.CalleeRecords.Disc _ _ m := ty | throwError "cr_whnf_core: not a discipline goal"
    let m' ← whnfCore m
    if m' == m then throwError "cr_whnf_core: no progress"
    replaceMainGoal [← goal.replaceTargetDefEq (ty.updateApp! ty.appFn! m')]

/-- The evaluator helpers `rec.f args` are `rec (.f args)`, a derived answer its definition (the
    shared list `evalrec_unfold`, `EvaluatorCore`); the plan route and the binding channels are
    their records. -/
macro "cr_unfold_rec" : tactic => `(tactic| evalrec_unfold (config := { proj := false })
  [EvalRec.planRoute, EvalRec.bindingChannels, NeedChannels.shell])

set_option hygiene false in
/-- The syntax-directed procedure (base: no recursive helper lemmas), given that `hrec` is disciplined.
    A permission goal `W a` is closed from a hypothesis `hW`, when the theorem has one. -/
macro "cr_tac_base" : tactic => `(tactic| without_info_trees ((try cr_unfold_rec) <;> repeat' (first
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
  | (with_reducible apply disc_calleeCell)
  | (with_reducible apply disc_deferredCalleeCell)
  | (with_reducible apply disc_projectionStep)
  | (with_reducible apply disc_receiverCell)
  | (with_reducible apply disc_linkCallable)
  | (with_reducible apply disc_linkValue)
  | (with_reducible apply disc_decodeCallee)
  | (with_reducible apply disc_execute)
  | (with_reducible apply disc_step)
  | (with_reducible apply disc_reify)
  | (with_reducible apply disc_invoke)
  | (with_reducible apply disc_reference)
  | (with_reducible apply disc_viewCells)
  | (with_reducible apply disc_noteCellInput)
  | (with_reducible apply disc_cellInputsStep)
  | (with_reducible apply at_cellInputsStep)
  | (with_reducible apply disc_noteMemberAccess)
  | (with_reducible apply disc_noteOpenAdmission)
  | (with_reducible apply disc_judgeRetainedCellReuse)
  | (with_reducible apply cr_modify; intro s; exact Records.refl _)
  | (with_reducible apply cr_forIn)
  | (with_reducible apply cr_forM)
  | (with_reducible apply cr_foldlM)
  | (with_reducible apply CapsDisc.mk)

  | split
  | cr_intro_syntactic
  | cr_zeta
  | cr_whnf_core
  | cr_unfold_head
  | (with_reducible apply At.of_disc))))

/-! ## The recursive total helpers -/

theorem cr_formLeftToRight (form : Expr → EvalM (List Result)) (h : ∀ e, Disc R (form e))
    (rows : List Expr) : Disc R (OutputRows.formLeftToRight form rows) := by
  induction rows with
  | nil => unfold OutputRows.formLeftToRight; cr_tac_base
  | cons e rest ih => unfold OutputRows.formLeftToRight; cr_tac_base

theorem cr_discover (form : Expr → EvalM (List Result)) (h : ∀ e, Disc R (form e))
    (rows : List Expr) : Disc R (WhileRound.discover form rows) := by
  induction rows with
  | nil => unfold WhileRound.discover; cr_tac_base
  | cons e rest ih => unfold WhileRound.discover; cr_tac_base

/-- The ONE ordered selection loop; the readers `selectWith`, `selectViewWith` and
    `selectPositionsWith` are its specializations. -/
theorem cr_selectMany {α : Type} (demand : α → EvalM Result) (hd : ∀ a, Disc R (demand a))
    (atIndex : Nat → EvalM Result) (ha : ∀ n, Disc R (atIndex n)) (selectors : List α) :
    Disc R (selectMany demand atIndex selectors) := by
  induction selectors with
  | nil => unfold selectMany; cr_tac_base
  | cons c rest ih => unfold selectMany; cr_tac_base

theorem cr_selectWith {α : Type} (demand : α → EvalM Result) (h : ∀ a, Disc R (demand a))
    (receiver : Result) (cells : List α) : Disc R (selectWith demand receiver cells) :=
  cr_selectMany demand h (selectAt receiver) (fun _ => by unfold selectAt; cr_tac_base) cells

theorem cr_selectViewWith {α : Type} (demand : α → EvalM Result) (hd : ∀ a, Disc R (demand a))
    (cellsOf : EvalM (List NeedSupply.Sourced)) (hc : Disc R cellsOf)
    (demandCell : Nat → EvalM Result) (hdc : ∀ a, Disc R (demandCell a)) (selectors : List α) :
    Disc R (selectViewWith demand cellsOf demandCell selectors) :=
  cr_selectMany demand hd _ (fun _ => by cr_tac_base) selectors

/-! ### Lazy collections (issue #204): the recursive positional helpers -/

theorem cr_lazyDiscover (demand : Nat → EvalM CountedResult) (hd : ∀ a, Disc R (demand a))
    (visit : Nat → EvalM Result) (hv : ∀ a, Disc R (visit a))
    (limit : Option Nat) (candidates : List (Nat × Nat)) :
    Disc R (LazyList.discover demand visit limit candidates) := by
  induction candidates generalizing limit with
  | nil => unfold LazyList.discover; cr_tac_base
  | cons c rest ih => unfold LazyList.discover; cr_tac_base

theorem cr_selectPositionsWith {α : Type} (demand : α → EvalM Result) (hd : ∀ a, Disc R (demand a))
    (positionAt : Nat → EvalM (Option Result)) (hp : ∀ n, Disc R (positionAt n))
    (read : Result → EvalM Result) (hr : ∀ item, Disc R (read item)) (selectors : List α) :
    Disc R (selectPositionsWith demand positionAt read selectors) :=
  cr_selectMany demand hd _ (fun _ => by cr_tac_base) selectors

theorem cr_peelSpreadLayers (force : Result → EvalM Result) (hf : ∀ value, Disc R (force value))
    (layers : Nat) (value : Result) : Disc R (peelSpreadLayers force layers value) := by
  induction layers generalizing value with
  | zero => unfold peelSpreadLayers; cr_tac_base
  | succ n ih => unfold peelSpreadLayers; cr_tac_base

omit inst in
/-- The read a structural pattern opens its cell through (issue #204) is one of two disciplined
    capabilities. -/
theorem cr_structuralRead (caps : NeedCapabilities EvalM) (hc : CapsDisc R caps)
    (pattern : NeedPattern) (address : Nat) :
    Disc R (NeedBinder.structuralRead caps pattern address) := by
  cases pattern <;> first | exact hc.value address | exact hc.positions address

/-- THE PRODUCTION CAPABILITIES over disciplined channels are disciplined: the allocator and the
    META capability as before, and the two lazy-collection reads (issue #204), each the VALUE channel
    followed by a positional helper over that same channel. Stated once, so that a binder call
    site proves its two channels only. -/
theorem cr_capabilities (channels : NeedChannels) (hv : ∀ a, Disc R (channels.value a))
    (hc : ∀ a, Disc R (channels.callable a)) : CapsDisc R channels.capabilities := by
  refine ⟨hv, hc, ?_, ?_, ?_, ?_⟩
  · intro s; show Disc R (allocateNeed s); cr_tac_base
  · intro a; show Disc R (NeedPlan.reference a); cr_tac_base
  · intro a
    have hpos : ∀ candidates, Disc R (LazyList.positions channels.value none candidates) :=
      fun candidates => cr_lazyDiscover channels.value hv _ (fun _ => by cr_tac_base) none candidates
    show Disc R (do
      let (value, count) <- channels.value a
      match value with
      | .pendingList candidates =>
          pure (Result.listValue (<- LazyList.positions channels.value none candidates), count)
      | _ => pure (value, count))
    cr_tac_base
  · intro a
    show Disc R (do
      let (value, count) <- channels.value a
      pure (<- materializeVia channels.value value, count))
    cr_tac_base

/-- NEED-04's data-anchor check demands only through the VALUE capability. -/
theorem cr_checkAnchor (caps : NeedCapabilities EvalM) (hc : CapsDisc R caps) (name : Ident)
    (anchor : CountedResult) (family : Bool) (cells : List Nat) :
    Disc R (NeedBinder.checkAnchor caps name anchor family cells) := by
  have hv := hc.whole
  induction cells with
  | nil => unfold NeedBinder.checkAnchor; cr_tac_base
  | cons c rest ih => unfold NeedBinder.checkAnchor; cr_tac_base

theorem cr_binder (caps : NeedCapabilities EvalM) (hc : CapsDisc R caps) (repeated : List Ident)
    (family : Bool) :
    (∀ pattern address bound,
      Disc R (NeedBinder.bindOne caps pattern address repeated bound family)) ∧
    (∀ patterns sources current,
      Disc R (NeedBinder.bindSources caps patterns sources repeated current family)) := by
  have hv := hc.value; have hcl := hc.callable; have hal := hc.allocate; have hre := hc.reference
  have hwh := hc.whole; have hread := cr_structuralRead caps hc
  have hck := cr_checkAnchor caps hc
  refine NeedBinder.bindOne.mutual_induct
    (motive_1 := fun pattern address bound =>
      Disc R (NeedBinder.bindOne caps pattern address repeated bound family))
    (motive_2 := fun patterns sources current =>
      Disc R (NeedBinder.bindSources caps patterns sources repeated current family))
    ?_ ?_ ?_ ?_ ?_ ?_ ?_ ?_
  all_goals intros
  all_goals first
    | (simp only [NeedBinder.bindOne]; cr_tac_base)
    | (simp only [NeedBinder.bindSources]; cr_tac_base)

theorem cr_bindPatterns (caps : NeedCapabilities EvalM) (hc : CapsDisc R caps)
    (patterns : List NeedPattern) (cells : List Nat) (family : Bool) :
    Disc R (NeedBinder.bindPatterns caps patterns cells family) := by
  unfold NeedBinder.bindPatterns NeedBinder.bindLevel NeedBinder.cardinalityGate
  have := (cr_binder caps hc (needRepeatedNames patterns) family).2
  cr_tac_base

theorem cr_chooseBranch {β : Type} (caps : NeedCapabilities EvalM) (hc : CapsDisc R caps)
    (cells : List Nat) (calleeName : String) (activate : CondBranch → NeedEnv → EvalM β)
    (ha : ∀ b e, Disc R (activate b e)) (branches : List CondBranch) :
    Disc R (NeedBinder.chooseBranch caps cells calleeName activate branches) := by
  induction branches with
  | nil => unfold NeedBinder.chooseBranch; cr_tac_base
  | cons b rest ih =>
    unfold NeedBinder.chooseBranch
    have := fun ps fam => cr_bindPatterns caps hc ps cells fam
    cr_tac_base

theorem cr_selectFamily {β : Type} (caps : NeedCapabilities EvalM) (hc : CapsDisc R caps)
    (callee : Algorithm) (cells : List Nat) (calleeName : String)
    (activate : CondBranch → NeedEnv → EvalM β) (ha : ∀ b e, Disc R (activate b e)) :
    Disc R (NeedBinder.selectFamily caps callee cells calleeName activate) := by
  unfold NeedBinder.selectFamily
  have := cr_chooseBranch caps hc cells calleeName activate ha
  cr_tac_base


theorem cr_collectSingleAtomicNumbers (b : Builtin) (index : Nat) (items : List Result) :
    Disc R (collectSingleAtomicNumbers b index items) := by
  induction items generalizing index with
  | nil => unfold collectSingleAtomicNumbers; cr_tac_base
  | cons i rest ih => unfold collectSingleAtomicNumbers; cr_tac_base

theorem cr_minLoop (numbers : List Int) (current : Int) :
    Disc R (evalMinCounted.minLoop numbers current) := by
  induction numbers generalizing current with
  | nil => unfold evalMinCounted.minLoop; cr_tac_base
  | cons n rest ih => unfold evalMinCounted.minLoop; cr_tac_base

theorem cr_maxLoop (numbers : List Int) (current : Int) :
    Disc R (evalMaxCounted.maxLoop numbers current) := by
  induction numbers generalizing current with
  | nil => unfold evalMaxCounted.maxLoop; cr_tac_base
  | cons n rest ih => unfold evalMaxCounted.maxLoop; cr_tac_base

theorem cr_openNavigateWith (structureOf : Algorithm → EvalM (Algorithm × List OpenAdmission))
    (h : ∀ a, Disc R (structureOf a)) (ctx : EvalCtx) (notStatic : Error)
    (value : Algorithm) (receiverName : String) (steps : List Ident) :
    Disc R (openNavigateWith structureOf ctx notStatic value receiverName steps) := by
  induction steps generalizing value receiverName with
  | nil => unfold openNavigateWith; cr_tac_base
  | cons member rest ih => unfold openNavigateWith; cr_tac_base

theorem cr_openStructure (fuel : Nat) (ctx : EvalCtx) (a : Algorithm) :
    Disc R (openStructure fuel ctx a) := by
  induction fuel generalizing a with
  | zero => simp only [openStructure]; cr_tac_base
  | succ n ih =>
    have := cr_openNavigateWith (fun value => openStructure n ctx value) ih
    simp only [openStructure]; cr_tac_base

theorem cr_resolveAlgForOpen (ctx : EvalCtx) (e : Expr) : Disc R (resolveAlgForOpen e ctx) := by
  have := cr_openStructure (R := R)
  induction e using resolveAlgForOpen.induct ctx with
  | case7 o n a ih => unfold resolveAlgForOpen; cr_tac_base
  | _ => unfold resolveAlgForOpen; cr_tac_base

theorem cr_lookupOpenProperties (a : Algorithm) (name : Ident) (ctx : EvalCtx) :
    Disc R (lookupOpenProperties a name ctx) := by
  have := cr_resolveAlgForOpen (R := R)
  have := cr_openStructure (R := R)
  unfold lookupOpenProperties; cr_tac_base

theorem cr_lookupOpenPropertiesInParentChain (name : Ident) (ctx : EvalCtx) (sc : ScopeCtx) :
    Disc R (lookupOpenPropertiesInParentChain sc name ctx) := by
  induction sc using lookupOpenPropertiesInParentChain.induct with
  | _ t ih =>
    have := cr_lookupOpenProperties (R := R)
    unfold lookupOpenPropertiesInParentChain
    cases t with
    | mk parent _ _ _ _ _ _ _ => cases parent <;> cr_tac_base

theorem cr_aliasStepNavigateWith (structureOf : Algorithm → EvalCtx → EvalM (Option Algorithm))
    (h : ∀ a c, Disc R (structureOf a c)) (stepCtx : EvalCtx) (notStatic : Error)
    (value : Algorithm) (last : Option ResolvedProperty) (receiverName : String) (steps : List Ident) :
    Disc R (aliasStepNavigateWith structureOf stepCtx notStatic value last receiverName steps) := by
  induction steps generalizing value last receiverName with
  | nil => unfold aliasStepNavigateWith; cr_tac_base
  | cons member rest ih => unfold aliasStepNavigateWith; cr_tac_base

theorem cr_staticPathSelectWith (structureOf : Algorithm → EvalCtx → EvalM (Option Algorithm))
    (h : ∀ a c, Disc R (structureOf a c)) (owner : Algorithm) (target : Expr) (stepCtx : EvalCtx) :
    Disc R (staticPathSelectWith structureOf owner target stepCtx) := by
  have := cr_aliasStepNavigateWith structureOf h
  have := cr_lookupOpenProperties (R := R)
  have := cr_lookupOpenPropertiesInParentChain (R := R)
  unfold staticPathSelectWith; cr_tac_base

theorem cr_resolveAliasStepWith (structureOf : Algorithm → EvalCtx → EvalM (Option Algorithm))
    (h : ∀ a c, Disc R (structureOf a c)) (step : Algorithm) (target : Expr) (ctx : EvalCtx) :
    Disc R (resolveAliasStepWith structureOf step target ctx) := by
  unfold resolveAliasStepWith; exact cr_staticPathSelectWith structureOf h step target (ctx.push step)

theorem cr_aliasRouteIsIntrinsicWith (structureOf : Algorithm → EvalCtx → EvalM (Option Algorithm))
    (h : ∀ a c, Disc R (structureOf a c)) (receiver : Expr) (member : Ident) (ctx : EvalCtx) :
    Disc R (aliasRouteIsIntrinsicWith structureOf receiver member ctx) := by
  have := cr_aliasStepNavigateWith structureOf h
  have := cr_lookupOpenProperties (R := R)
  have := cr_lookupOpenPropertiesInParentChain (R := R)
  unfold aliasRouteIsIntrinsicWith; cr_tac_base

section LocalLoops
variable (rec : EvalRec) (hrec : ∀ c, Disc R (rec c))
include hrec

theorem cr_outputRowsCollect (rowCtx : EvalCtx) (env : ValEnv) (rows : List Expr)
    (acc : List Result) (emitted : Nat) :
    Disc R (EvalBody.evalOutputRowsPreparedCore.collect rec rowCtx env rows acc emitted) := by
  induction rows generalizing acc emitted with
  | nil => unfold EvalBody.evalOutputRowsPreparedCore.collect; cr_tac_base
  | cons e rest ih => unfold EvalBody.evalOutputRowsPreparedCore.collect; cr_tac_base

theorem cr_explicitRowsCollect (rowCtx : EvalCtx) (env : ValEnv) (rows : List Expr) (acc : List Result) :
    Disc R (EvalBody.evalExplicitSequenceValueRowSlots.collect rec rowCtx env rows acc) := by
  induction rows generalizing acc with
  | nil => unfold EvalBody.evalExplicitSequenceValueRowSlots.collect; cr_tac_base
  | cons e rest ih => unfold EvalBody.evalExplicitSequenceValueRowSlots.collect; cr_tac_base

theorem cr_listLiteralCollect (ctx : EvalCtx) (env : ValEnv) (elements : List Expr) (acc : List Result) :
    Disc R (EvalBody.evalListLiteralCounted.collect rec ctx env elements acc) := by
  induction elements generalizing acc with
  | nil => unfold EvalBody.evalListLiteralCounted.collect; cr_tac_base
  | cons e rest ih => unfold EvalBody.evalListLiteralCounted.collect; cr_tac_base

theorem cr_sequenceConstructLoop (ctx : EvalCtx) (env : ValEnv) (leaves : List Expr) (items : List Result) :
    Disc R (EvalBody.evalSequenceConstructCounted.loop rec ctx env leaves items) := by
  induction leaves generalizing items with
  | nil => unfold EvalBody.evalSequenceConstructCounted.loop; cr_tac_base
  | cons e rest ih => unfold EvalBody.evalSequenceConstructCounted.loop; cr_tac_base

theorem cr_prepareControls (b : Builtin) (ctx : EvalCtx) (env : ValEnv)
    (descriptors : List SequenceBuiltinSuffixArgDescriptor) (items : List CallableCallItem) :
    Disc R (EvalBody.bindSequenceBuiltinArguments.prepareControls rec b ctx env descriptors items) := by
  induction descriptors generalizing items with
  | nil => cases items <;> (unfold EvalBody.bindSequenceBuiltinArguments.prepareControls; cr_tac_base)
  | cons d rest ih => cases items <;> (unfold EvalBody.bindSequenceBuiltinArguments.prepareControls; cr_tac_base)

omit hrec in
theorem cr_reduceChain (stepAlg : Algorithm) (ctx : EvalCtx) (env : ValEnv)
    (items : List CountedResult) (accumulator : Nat) :
    Disc R (EvalBody.evalReduceCounted.chain stepAlg ctx env accumulator items) := by
  induction items generalizing accumulator with
  | nil => unfold EvalBody.evalReduceCounted.chain; cr_tac_base
  | cons i rest ih => unfold EvalBody.evalReduceCounted.chain; cr_tac_base

theorem cr_filterLoop (predicateAlg : Algorithm) (ctx : EvalCtx) (env : ValEnv)
    (index : Nat) (items : List CountedResult) :
    Disc R (EvalBody.evalFilterCounted.filterLoop rec predicateAlg ctx env index items) := by
  induction items generalizing index with
  | nil => unfold EvalBody.evalFilterCounted.filterLoop; cr_tac_base
  | cons i rest ih => unfold EvalBody.evalFilterCounted.filterLoop; cr_tac_base

theorem cr_mapLoop (transformAlg : Algorithm) (ctx : EvalCtx) (env : ValEnv) (items : List CountedResult) :
    Disc R (EvalBody.evalMapCounted.mapLoop rec transformAlg ctx env items) := by
  induction items with
  | nil => unfold EvalBody.evalMapCounted.mapLoop; cr_tac_base
  | cons i rest ih => unfold EvalBody.evalMapCounted.mapLoop; cr_tac_base

theorem cr_repeatLoop (ctx : EvalCtx) (env : ValEnv) (step : ResolvedArgumentAlgorithm)
    (stepName : String) (remaining : Nat) (cells : List NeedSupply.Sourced) :
    Disc R (EvalBody.applyBuiltinCounted.repeatLoop rec ctx env step stepName remaining cells) := by
  induction remaining generalizing cells with
  | zero => unfold EvalBody.applyBuiltinCounted.repeatLoop; cr_tac_base
  | succ k ih => unfold EvalBody.applyBuiltinCounted.repeatLoop; cr_tac_base

end LocalLoops

set_option hygiene false in
/-- The syntax-directed procedure for an evaluator body, given that its recursive answer `hrec` is
    disciplined. A permission goal `W a` is closed from a hypothesis `hW`, when the theorem has one: a body
    proved without `hW` writes no callee record of its own. -/
macro "cr_tac" : tactic => `(tactic| without_info_trees ((try cr_unfold_rec) <;> repeat' (first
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
  | (with_reducible apply disc_calleeCell)
  | (with_reducible apply disc_deferredCalleeCell)
  | (with_reducible apply disc_projectionStep)
  | (with_reducible apply disc_receiverCell)
  | (with_reducible apply disc_linkCallable)
  | (with_reducible apply disc_linkValue)
  | (with_reducible apply disc_decodeCallee)
  | (with_reducible apply disc_execute)
  | (with_reducible apply disc_step)
  | (with_reducible apply disc_reify)
  | (with_reducible apply disc_invoke)
  | (with_reducible apply disc_reference)
  | (with_reducible apply disc_viewCells)
  | (with_reducible apply disc_noteCellInput)
  | (with_reducible apply disc_cellInputsStep)
  | (with_reducible apply at_cellInputsStep)
  | (with_reducible apply disc_noteMemberAccess)
  | (with_reducible apply disc_noteOpenAdmission)
  | (with_reducible apply disc_judgeRetainedCellReuse)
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
  | (with_reducible apply EvalBody.terminalAccess_disc rec hrec)
  | (with_reducible apply EvalBody.unpackedHead_disc rec hrec)
  | (with_reducible apply EvalBody.bindUserHead_disc rec hrec hW)
  | (with_reducible apply EvalBody.staticReferenceTerminal_disc rec hrec)
  | (with_reducible apply EvalBody.transparentCollectorSlice_disc rec hrec)
  | (with_reducible apply EvalBody.transparentRetainedCell_disc rec hrec)
  | (with_reducible apply EvalBody.retainedSliceAt_disc rec hrec)
  | (with_reducible apply EvalBody.writtenCollectorSlice_disc rec hrec)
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
  | (with_reducible apply At.of_disc))))

theorem EvalBody.whileLoop_disc (rec : EvalRec) (hrec : ∀ c, Disc R (rec c)) (step : ResolvedArgumentAlgorithm) (ctx : EvalCtx) (env : ValEnv) (stepName : String) (cells : List NeedSupply.Sourced) :
    Disc R (EvalBody.whileLoop rec step ctx env stepName cells) := by
  unfold EvalBody.whileLoop; cr_tac

theorem EvalBody.aliasStepIsRuntime_disc (rec : EvalRec) (hrec : ∀ c, Disc R (rec c)) (step : Algorithm) (target : Expr) (ctx : EvalCtx) (visited : List AliasChaseKey) :
    Disc R (EvalBody.aliasStepIsRuntime rec step target ctx visited) := by
  unfold EvalBody.aliasStepIsRuntime; cr_tac

theorem EvalBody.aliasValue_disc (rec : EvalRec) (hrec : ∀ c, Disc R (rec c)) (wired : Algorithm) (ctx : EvalCtx) (env : ValEnv) :
    Disc R (EvalBody.aliasValue rec wired ctx env) := by
  unfold EvalBody.aliasValue; cr_tac

theorem EvalBody.resolveAliasChase_disc (rec : EvalRec) (hrec : ∀ c, Disc R (rec c)) (followCarriers projectRuntime : Bool) (a : Algorithm) (ctx : EvalCtx) (visited : List AliasChaseKey) (last : Option (Algorithm × PropDef)) :
    Disc R (EvalBody.resolveAliasChase rec followCarriers projectRuntime a ctx visited last) := by
  unfold EvalBody.resolveAliasChase; cr_tac

theorem EvalBody.resolveAliasStructure_disc (rec : EvalRec) (hrec : ∀ c, Disc R (rec c)) (a : Algorithm) (ctx : EvalCtx) :
    Disc R (EvalBody.resolveAliasStructure rec a ctx) := by
  unfold EvalBody.resolveAliasStructure; cr_tac

theorem EvalBody.aliasOriginBinding?_disc (rec : EvalRec) (hrec : ∀ c, Disc R (rec c)) (hW : ∀ a, W a) (a : Algorithm) (ctx : EvalCtx) :
    Disc R (EvalBody.aliasOriginBinding? rec a ctx) := by
  unfold EvalBody.aliasOriginBinding?; cr_tac

theorem EvalBody.resolveAliasTarget_disc (rec : EvalRec) (hrec : ∀ c, Disc R (rec c)) (a : Algorithm) (ctx : EvalCtx) :
    Disc R (EvalBody.resolveAliasTarget rec a ctx) := by
  unfold EvalBody.resolveAliasTarget; cr_tac

theorem EvalBody.resolveAliasValueTarget_disc (rec : EvalRec) (hrec : ∀ c, Disc R (rec c)) (a : Algorithm) (ctx : EvalCtx) :
    Disc R (EvalBody.resolveAliasValueTarget rec a ctx) := by
  unfold EvalBody.resolveAliasValueTarget; cr_tac

theorem EvalBody.lookupLexicalProperty_disc (rec : EvalRec) (hrec : ∀ c, Disc R (rec c)) (a : Algorithm) (name : Ident) (ctx : EvalCtx) :
    Disc R (EvalBody.lookupLexicalProperty rec a name ctx) := by
  unfold EvalBody.lookupLexicalProperty; cr_tac

theorem EvalBody.lookupLexicalValueProperty_disc (rec : EvalRec) (hrec : ∀ c, Disc R (rec c)) (a : Algorithm) (name : Ident) (ctx : EvalCtx) :
    Disc R (EvalBody.lookupLexicalValueProperty rec a name ctx) := by
  unfold EvalBody.lookupLexicalValueProperty; cr_tac

theorem EvalBody.needPlanNormalizeCallee_disc (rec : EvalRec) (hrec : ∀ c, Disc R (rec c)) (callee : Algorithm) (ctx : EvalCtx) :
    Disc R (EvalBody.needPlanNormalizeCallee rec callee ctx) := by
  unfold EvalBody.needPlanNormalizeCallee; cr_tac

theorem EvalBody.resolveAlg_disc (rec : EvalRec) (hrec : ∀ c, Disc R (rec c)) (e : Expr) (ctx : EvalCtx) :
    Disc R (EvalBody.resolveAlg rec e ctx) := by
  unfold EvalBody.resolveAlg; cr_tac

theorem EvalBody.projectNeedCallable_disc (rec : EvalRec) (hrec : ∀ c, Disc R (rec c)) (address : Nat) :
    Disc R (EvalBody.projectNeedCallable rec address) := by
  unfold EvalBody.projectNeedCallable; cr_tac

theorem EvalBody.projectNeedWrittenAt_disc (rec : EvalRec) (hrec : ∀ c, Disc R (rec c)) (address : Nat) (source : Expr) (caller : EvalCtx) :
    Disc R (EvalBody.projectNeedWrittenAt rec address source caller) := by
  unfold EvalBody.projectNeedWrittenAt; cr_tac

theorem EvalBody.linkCallable_disc (rec : EvalRec) (hrec : ∀ c, Disc R (rec c)) (hW : ∀ a, W a) (address : Nat) :
    Disc R (EvalBody.linkCallable rec address) := by
  unfold EvalBody.linkCallable; cr_tac

theorem EvalBody.projectParameterCallable_disc (rec : EvalRec) (hrec : ∀ c, Disc R (rec c)) (x : Ident) (ctx : EvalCtx) :
    Disc R (EvalBody.projectParameterCallable rec x ctx) := by
  unfold EvalBody.projectParameterCallable; cr_tac

theorem EvalBody.projectNeedWritten_disc (rec : EvalRec) (hrec : ∀ c, Disc R (rec c)) (source : Expr) (caller : EvalCtx) :
    Disc R (EvalBody.projectNeedWritten rec source caller) := by
  unfold EvalBody.projectNeedWritten; cr_tac

theorem EvalBody.projectNeedStructuralMember_disc (rec : EvalRec) (hrec : ∀ c, Disc R (rec c)) (source : Expr) (ctx : EvalCtx) :
    Disc R (EvalBody.projectNeedStructuralMember rec source ctx) := by
  unfold EvalBody.projectNeedStructuralMember; cr_tac

theorem EvalBody.resolveCalleeAlg_disc (rec : EvalRec) (hrec : ∀ c, Disc R (rec c)) (f : Expr) (ctx : EvalCtx) :
    Disc R (EvalBody.resolveCalleeAlg rec f ctx) := by
  unfold EvalBody.resolveCalleeAlg; cr_tac

theorem EvalBody.expectPreparedSequenceBuiltinAlgorithmSuffixArg_disc (rec : EvalRec) (hrec : ∀ c, Disc R (rec c)) (b : Builtin) (descriptors : List SequenceBuiltinSuffixArgDescriptor) (args : List PreparedSequenceBuiltinSuffixArg) (index : Nat) :
    Disc R (EvalBody.expectPreparedSequenceBuiltinAlgorithmSuffixArg rec b descriptors args index) := by
  unfold EvalBody.expectPreparedSequenceBuiltinAlgorithmSuffixArg; cr_tac

theorem EvalBody.resolveDotReceiver?_disc (rec : EvalRec) (hrec : ∀ c, Disc R (rec c)) (e : Expr) (ctx : EvalCtx) :
    Disc R (EvalBody.resolveDotReceiver? rec e ctx) := by
  unfold EvalBody.resolveDotReceiver?; cr_tac

theorem EvalBody.resolveDotReceiver_disc (rec : EvalRec) (hrec : ∀ c, Disc R (rec c)) (e : Expr) (ctx : EvalCtx) :
    Disc R (EvalBody.resolveDotReceiver rec e ctx) := by
  unfold EvalBody.resolveDotReceiver; cr_tac

theorem EvalBody.algorithmIntrinsicRoute_disc (rec : EvalRec) (hrec : ∀ c, Disc R (rec c)) (receiver : Expr) (ctx : EvalCtx) :
    Disc R (EvalBody.algorithmIntrinsicRoute rec receiver ctx) := by
  unfold EvalBody.algorithmIntrinsicRoute; cr_tac

theorem EvalBody.demandNeedRecursive_disc (rec : EvalRec) (hrec : ∀ c, Disc R (rec c)) (hW : ∀ a, W a) (address : Nat) :
    Disc R (EvalBody.demandNeedRecursive rec address) := by
  unfold EvalBody.demandNeedRecursive; cr_tac

theorem EvalBody.evalSuppliedAt_disc (rec : EvalRec) (hrec : ∀ c, Disc R (rec c)) (address : Nat) (e : Expr) (ctx : EvalCtx) (env : ValEnv) :
    Disc R (EvalBody.evalSuppliedAt rec address e ctx env) := by
  unfold EvalBody.evalSuppliedAt; cr_tac

theorem EvalBody.linkValue_disc (rec : EvalRec) (hrec : ∀ c, Disc R (rec c)) (hW : ∀ a, W a) (address : Nat) :
    Disc R (EvalBody.linkValue rec address) := by
  unfold EvalBody.linkValue; cr_tac

theorem EvalBody.algorithmOfValue_disc (rec : EvalRec) (hrec : ∀ c, Disc R (rec c)) (hW : ∀ a, W a) (val : Result) (argsOpt : Option OutputBundle) (ctx : EvalCtx) (env : ValEnv) :
    Disc R (EvalBody.algorithmOfValue rec val argsOpt ctx env) := by
  unfold EvalBody.algorithmOfValue; cr_tac

theorem EvalBody.capturedCallee_disc (rec : EvalRec) (hrec : ∀ c, Disc R (rec c)) (callee : Nat) :
    Disc R (EvalBody.capturedCallee rec callee) := by
  unfold EvalBody.capturedCallee; cr_tac

theorem EvalBody.referenceReceiverValue_disc (rec : EvalRec) (hrec : ∀ c, Disc R (rec c)) (target : Expr) (targetAlg : Algorithm) (ctx : EvalCtx) (env : ValEnv) :
    Disc R (EvalBody.referenceReceiverValue rec target targetAlg ctx env) := by
  unfold EvalBody.referenceReceiverValue; cr_tac

theorem EvalBody.algorithmCalleeOf_disc (rec : EvalRec) (hrec : ∀ c, Disc R (rec c)) (hW : ∀ a, W a) (receiver : Expr) (ctx : EvalCtx) (env : ValEnv) :
    Disc R (EvalBody.algorithmCalleeOf rec receiver ctx env) := by
  unfold EvalBody.algorithmCalleeOf; cr_tac

/-- D-3 (E-18 receiver-read correction): the planned `.Algorithm` invocation's callee read — the
    production route's `project`. It records at the plan the link's receiver VALUE names. -/
theorem EvalBody.plannedLinkCallable_disc (rec : EvalRec) (hrec : ∀ c, Disc R (rec c)) (hW : ∀ a, W a) (link : Nat) :
    Disc R (EvalBody.plannedLinkCallable rec link) := by
  unfold EvalBody.plannedLinkCallable; cr_tac

theorem EvalBody.evalSuppliedCallCounted_disc (rec : EvalRec) (hrec : ∀ c, Disc R (rec c)) (origin : CalleeOrigin) (callee : Algorithm) (cells : List NeedSupply.Sourced) (ctx : EvalCtx) (env : ValEnv) (calleeName : String) :
    Disc R (EvalBody.evalSuppliedCallCounted rec origin callee cells ctx env calleeName) := by
  unfold EvalBody.evalSuppliedCallCounted; cr_tac

theorem EvalBody.evalNeedUserSupply_disc (rec : EvalRec) (hrec : ∀ c, Disc R (rec c)) (hW : ∀ a, W a) (callee : Algorithm) (cells : List Nat) (ctx : EvalCtx) (env : ValEnv) :
    Disc R (EvalBody.evalNeedUserSupply rec callee cells ctx env) := by
  unfold EvalBody.evalNeedUserSupply; cr_tac

theorem EvalBody.evalNeedFamilySupply_disc (rec : EvalRec) (hrec : ∀ c, Disc R (rec c)) (hW : ∀ a, W a) (callee : Algorithm) (cells : List Nat) (ctx : EvalCtx) (env : ValEnv) (calleeName : String) :
    Disc R (EvalBody.evalNeedFamilySupply rec callee cells ctx env calleeName) := by
  unfold EvalBody.evalNeedFamilySupply; cr_tac

theorem EvalBody.invokeNeed_disc (rec : EvalRec) (hrec : ∀ c, Disc R (rec c)) (arg : ResolvedArgumentAlgorithm) :
    Disc R (EvalBody.invokeNeed rec arg) := by
  unfold EvalBody.invokeNeed; cr_tac

theorem EvalBody.argumentNeed_disc (rec : EvalRec) (hrec : ∀ c, Disc R (rec c)) (arg : ResolvedArgumentAlgorithm) (ctx : EvalCtx) (env : ValEnv) :
    Disc R (EvalBody.argumentNeed rec arg ctx env) := by
  unfold EvalBody.argumentNeed; cr_tac

theorem EvalBody.runNeedStepSlots_disc (rec : EvalRec) (hrec : ∀ c, Disc R (rec c)) (hW : ∀ a, W a) (step : Algorithm) (ctx : EvalCtx) (env : ValEnv) (cells : List NeedSupply.Sourced) (stepName : String) :
    Disc R (EvalBody.runNeedStepSlots rec step ctx env cells stepName) := by
  unfold EvalBody.runNeedStepSlots EvalBody.runNeedStepWith; cr_tac

theorem EvalBody.runNeedWhileRound_disc (rec : EvalRec) (hrec : ∀ c, Disc R (rec c)) (hW : ∀ a, W a) (step : Algorithm) (ctx : EvalCtx) (env : ValEnv) (cells : List NeedSupply.Sourced) (stepName : String) :
    Disc R (EvalBody.runNeedWhileRound rec step ctx env cells stepName) := by
  unfold EvalBody.runNeedWhileRound EvalBody.runNeedStepWith; cr_tac

theorem EvalBody.evalAlgOutputSlots_disc (rec : EvalRec) (hrec : ∀ c, Disc R (rec c)) (a : Algorithm) (ctx : EvalCtx) (env : ValEnv) :
    Disc R (EvalBody.evalAlgOutputSlots rec a ctx env) := by
  unfold EvalBody.evalAlgOutputSlots ActivatedBody.readRows; cr_tac

theorem EvalBody.formOutputRow_disc (rec : EvalRec) (hrec : ∀ c, Disc R (rec c)) (ctx : EvalCtx) (env : ValEnv) (e : Expr) :
    Disc R (EvalBody.formOutputRow rec ctx env e) := by
  unfold EvalBody.formOutputRow; cr_tac

theorem EvalBody.whileVerdictSlots_disc (rec : EvalRec) (hrec : ∀ c, Disc R (rec c)) (a : Algorithm) (ctx : EvalCtx) (env : ValEnv) :
    Disc R (EvalBody.whileVerdictSlots rec a ctx env) := by
  unfold EvalBody.whileVerdictSlots ActivatedBody.readRows; cr_tac

theorem EvalBody.evalAlgOutputPreparedCore_disc (rec : EvalRec) (hrec : ∀ c, Disc R (rec c)) (a : Algorithm) (ctx : EvalCtx) (env : ValEnv) :
    Disc R (EvalBody.evalAlgOutputPreparedCore rec a ctx env) := by
  unfold EvalBody.evalAlgOutputPreparedCore; cr_tac

theorem EvalBody.evalOutputRowsPreparedCore_disc (rec : EvalRec) (hrec : ∀ c, Disc R (rec c)) (rows : OutputBundle) (rowCtx : EvalCtx) (env : ValEnv) :
    Disc R (EvalBody.evalOutputRowsPreparedCore rec rows rowCtx env) := by
  unfold EvalBody.evalOutputRowsPreparedCore; cr_tac

theorem EvalBody.evalAlgOutputCountedCore_disc (rec : EvalRec) (hrec : ∀ c, Disc R (rec c)) (a : Algorithm) (ctx : EvalCtx) (env : ValEnv) :
    Disc R (EvalBody.evalAlgOutputCountedCore rec a ctx env) := by
  unfold EvalBody.evalAlgOutputCountedCore; cr_tac

/-- A VALUE terminal's read (`EvalBody.terminalAccess`), proved once and used by every body that
    reads one, so those bodies never unfold it inline (M4★). -/
theorem EvalBody.terminalAccess_disc (rec : EvalRec) (hrec : ∀ c, Disc R (rec c)) (t : AliasTerminal) (ctx : EvalCtx) (env : ValEnv) :
    Disc R (EvalBody.terminalAccess rec t ctx env) := by
  unfold EvalBody.terminalAccess; cr_tac

/-- The unpacking of an argument view (`EvalBody.unpackedHead`, issue #207): the right-hand side's
    VALUE, the view's supply, the cardinality gate and one Ready cell per target. -/
theorem EvalBody.unpackedHead_disc (rec : EvalRec) (hrec : ∀ c, Disc R (rec c)) (patterns : List NeedPattern) (cells : List Nat) :
    Disc R (EvalBody.unpackedHead rec patterns cells) := by
  unfold EvalBody.unpackedHead needCardinalityGate NeedBinder.cardinalityGate; cr_tac

/-- The head of a user algorithm over its supply (`EvalBody.bindUserHead`): the unpacked head, then
    the binder. Proved once and used by the ordinary call and the loop step. -/
theorem EvalBody.bindUserHead_disc (rec : EvalRec) (hrec : ∀ c, Disc R (rec c)) (hW : ∀ a, W a) (patterns : List NeedPattern) (cells : List Nat) :
    Disc R (EvalBody.bindUserHead rec patterns cells) := by
  unfold EvalBody.bindUserHead; cr_tac

theorem EvalBody.evalZeroArgumentDemandOutputCounted_disc (rec : EvalRec) (hrec : ∀ c, Disc R (rec c)) (hW : ∀ a, W a) (a : Algorithm) (ctx : EvalCtx) (env : ValEnv) :
    Disc R (EvalBody.evalZeroArgumentDemandOutputCounted rec a ctx env) := by
  unfold EvalBody.evalZeroArgumentDemandOutputCounted; cr_tac

theorem EvalBody.evalArgumentValueCounted_disc (rec : EvalRec) (hrec : ∀ c, Disc R (rec c)) (arg : ResolvedArgumentAlgorithm) (ctx : EvalCtx) (env : ValEnv) :
    Disc R (EvalBody.evalArgumentValueCounted rec arg ctx env) := by
  unfold EvalBody.evalArgumentValueCounted; cr_tac

/-- CACHE-PUB-1: a property request's calculation (a read's demand, an invocation's fresh call). It binds a
    head through the binder's VALUE channel, the VALUE demand shell. -/
theorem EvalBody.zeroArgPropertyCalculation_disc (rec : EvalRec) (hrec : ∀ c, Disc R (rec c)) (hW : ∀ a, W a) (request : ZeroArgPropertyRequest) (resolvedAlgorithm : Algorithm) (ctx : EvalCtx) (env : ValEnv) :
    Disc R (EvalBody.zeroArgPropertyCalculation rec request resolvedAlgorithm ctx env) := by
  unfold EvalBody.zeroArgPropertyCalculation; cr_tac

theorem EvalBody.zeroArgPropertyPublication_disc (rec : EvalRec) (hrec : ∀ c, Disc R (rec c)) (hW : ∀ a, W a) (accessKind : ZeroArgPropertyAccessKind) (owner : Algorithm) (binding : PropDef) (resolvedAlgorithm : Algorithm) (ctx : EvalCtx) (env : ValEnv) (request : ZeroArgPropertyRequest) :
    Disc R (EvalBody.zeroArgPropertyPublication rec accessKind owner binding resolvedAlgorithm ctx env request) := by
  have hcalc : ∀ q, Disc R (EvalBody.zeroArgPropertyCalculation rec q resolvedAlgorithm ctx env) :=
    fun q => EvalBody.zeroArgPropertyCalculation_disc rec hrec hW q resolvedAlgorithm ctx env
  unfold EvalBody.zeroArgPropertyPublication; cr_tac

/-- EXPORTED-DETACHED: the access is the publication law in the context its binding's exposure
    requires (the detached context for an exported binding), or a refusal that writes nothing. -/
theorem EvalBody.evalZeroArgPropertyAccessCounted_disc (rec : EvalRec) (hrec : ∀ c, Disc R (rec c)) (hW : ∀ a, W a) (accessKind : ZeroArgPropertyAccessKind) (owner : Algorithm) (binding : PropDef) (resolvedAlgorithm : Algorithm) (ctx : EvalCtx) (env : ValEnv) (request : ZeroArgPropertyRequest) :
    Disc R (EvalBody.evalZeroArgPropertyAccessCounted rec accessKind owner binding resolvedAlgorithm ctx env request) := by
  have hpub : ∀ c e, Disc R (EvalBody.zeroArgPropertyPublication rec accessKind owner binding resolvedAlgorithm c e request) :=
    fun c e => EvalBody.zeroArgPropertyPublication_disc rec hrec hW accessKind owner binding resolvedAlgorithm c e request
  unfold EvalBody.evalZeroArgPropertyAccessCounted; cr_tac

theorem EvalBody.evalConditionalCallbackCallCounted_disc (rec : EvalRec) (hrec : ∀ c, Disc R (rec c)) (callee : Algorithm) (args : List CountedResult) (ctx : EvalCtx) (env : ValEnv) (calleeName : String) :
    Disc R (EvalBody.evalConditionalCallbackCallCounted rec callee args ctx env calleeName) := by
  unfold EvalBody.evalConditionalCallbackCallCounted; cr_tac

theorem EvalBody.evalUserCallbackCallCounted_disc (rec : EvalRec) (hrec : ∀ c, Disc R (rec c)) (callee : Algorithm) (args : List CountedResult) (ctx : EvalCtx) (env : ValEnv) :
    Disc R (EvalBody.evalUserCallbackCallCounted rec callee args ctx env) := by
  unfold EvalBody.evalUserCallbackCallCounted; cr_tac

theorem EvalBody.evalResolvedCallbackCallCounted_disc (rec : EvalRec) (hrec : ∀ c, Disc R (rec c)) (callee : Algorithm) (args : List CountedResult) (ctx : EvalCtx) (env : ValEnv) (calleeName : String) :
    Disc R (EvalBody.evalResolvedCallbackCallCounted rec callee args ctx env calleeName) := by
  unfold EvalBody.evalResolvedCallbackCallCounted; cr_tac

theorem EvalBody.demandSequenceBuiltinCallItemValue_disc (rec : EvalRec) (hrec : ∀ c, Disc R (rec c)) (item : CallableCallItem) (ctx : EvalCtx) (env : ValEnv) :
    Disc R (EvalBody.demandSequenceBuiltinCallItemValue rec item ctx env) := by
  unfold EvalBody.demandSequenceBuiltinCallItemValue; cr_tac

theorem EvalBody.staticReferenceTerminal_disc (rec : EvalRec) (hrec : ∀ c, Disc R (rec c)) (owner : Algorithm) (reference : Expr) (ctx : EvalCtx) :
    Disc R (EvalBody.staticReferenceTerminal rec owner reference ctx) := by
  unfold EvalBody.staticReferenceTerminal; cr_tac

theorem EvalBody.transparentRetainedCell_disc (rec : EvalRec) (hrec : ∀ c, Disc R (rec c)) (reference : Expr) (ctx : EvalCtx) :
    Disc R (EvalBody.transparentRetainedCell? rec reference ctx) := by
  unfold EvalBody.transparentRetainedCell? parameterNeedAddress?; cr_tac

theorem EvalBody.retainedCellSlice_disc (rec : EvalRec) (hrec : ∀ c, Disc R (rec c)) (fuel address : Nat) :
    Disc R (EvalBody.retainedCellSlice? rec fuel address) := by
  induction fuel generalizing address with
  | zero => unfold EvalBody.retainedCellSlice?; cr_tac
  | succ n ih => unfold EvalBody.retainedCellSlice?; cr_tac

theorem EvalBody.retainedSliceAt_disc (rec : EvalRec) (hrec : ∀ c, Disc R (rec c)) (address : Nat) :
    Disc R (EvalBody.retainedSliceAt? rec address) := by
  have := EvalBody.retainedCellSlice_disc rec hrec
  unfold EvalBody.retainedSliceAt?; cr_tac

theorem EvalBody.writtenCollectorSlice_disc (rec : EvalRec) (hrec : ∀ c, Disc R (rec c)) (receiver : Expr) (ctx : EvalCtx) :
    Disc R (EvalBody.writtenCollectorSlice? rec receiver ctx) := by
  unfold EvalBody.writtenCollectorSlice? parameterNeedAddress?; cr_tac

theorem retainedCollectorBuiltin_disc (rec : EvalRec) (hrec : ∀ c, Disc R (rec c)) (b : Builtin)
    (metadata : SequenceBuiltinMetadata) (suffixArgs : List PreparedSequenceBuiltinSuffixArg) (slice : List Nat) :
    Disc R (retainedCollectorBuiltin rec.demandNeedRecursive b metadata suffixArgs slice) := by
  unfold retainedCollectorBuiltin argumentViewBuiltin NeedDemand.materialize; cr_tac

set_option maxHeartbeats 2000000 in
theorem EvalBody.bindSequenceBuiltinArguments_disc (rec : EvalRec) (hrec : ∀ c, Disc R (rec c)) (b : Builtin) (metadata : SequenceBuiltinMetadata) (args : List ResolvedArgumentAlgorithm) (ctx : EvalCtx) (env : ValEnv) :
    Disc R (EvalBody.bindSequenceBuiltinArguments rec b metadata args ctx env) := by
  unfold EvalBody.bindSequenceBuiltinArguments; cr_tac

theorem EvalBody.evalReduceCounted_disc (rec : EvalRec) (hrec : ∀ c, Disc R (rec c)) (collection : List CountedResult) (stepAlg : Algorithm) (start : NeedSupply.Sourced) (ctx : EvalCtx) (env : ValEnv) :
    Disc R (EvalBody.evalReduceCounted rec collection stepAlg start ctx env) := by
  unfold EvalBody.evalReduceCounted; cr_tac

theorem EvalBody.evalFilterCounted_disc (rec : EvalRec) (hrec : ∀ c, Disc R (rec c)) (start : Nat) (items : List CountedResult) (predicateAlg : Algorithm) (ctx : EvalCtx) (env : ValEnv) :
    Disc R (EvalBody.evalFilterCounted rec start items predicateAlg ctx env) := by
  unfold EvalBody.evalFilterCounted; cr_tac

theorem EvalBody.evalMapCounted_disc (rec : EvalRec) (hrec : ∀ c, Disc R (rec c)) (collection : List CountedResult) (transformAlg : Algorithm) (ctx : EvalCtx) (env : ValEnv) :
    Disc R (EvalBody.evalMapCounted rec collection transformAlg ctx env) := by
  unfold EvalBody.evalMapCounted; cr_tac

-- Lazy collections (issue #204) enlarged this body (the pending-list stages); the same tactic needs more time.
set_option maxHeartbeats 2000000 in
theorem EvalBody.applyBuiltinCountedSequence_disc (rec : EvalRec) (hrec : ∀ c, Disc R (rec c)) (b : Builtin) (metadata : SequenceBuiltinMetadata) (args : List ResolvedArgumentAlgorithm) (ctx : EvalCtx) (env : ValEnv) :
    Disc R (EvalBody.applyBuiltinCountedSequence rec b metadata args ctx env) := by
  unfold EvalBody.applyBuiltinCountedSequence; cr_tac

-- META-S3-3 enlarged this body (the builtin META binding branch); the same tactic needs more time.
set_option maxHeartbeats 1600000 in
theorem EvalBody.applyBuiltinCounted_disc (rec : EvalRec) (hrec : ∀ c, Disc R (rec c)) (hW : ∀ a, W a) (b : Builtin) (args : List ResolvedArgumentAlgorithm) (ctx : EvalCtx) (env : ValEnv) :
    Disc R (EvalBody.applyBuiltinCounted rec b args ctx env) := by
  unfold EvalBody.applyBuiltinCounted; cr_tac

theorem EvalBody.evalExplicitSequenceValueItems_disc (rec : EvalRec) (hrec : ∀ c, Disc R (rec c)) (a : Algorithm) (ctx : EvalCtx) (env : ValEnv) :
    Disc R (EvalBody.evalExplicitSequenceValueItems rec a ctx env) := by
  unfold EvalBody.evalExplicitSequenceValueItems; cr_tac

theorem EvalBody.evalExplicitSequenceValueRowSlots_disc (rec : EvalRec) (hrec : ∀ c, Disc R (rec c)) (rows : OutputBundle) (rowCtx : EvalCtx) (env : ValEnv) :
    Disc R (EvalBody.evalExplicitSequenceValueRowSlots rec rows rowCtx env) := by
  unfold EvalBody.evalExplicitSequenceValueRowSlots; cr_tac

theorem EvalBody.evalExplicitSequenceValueExprSlots_disc (rec : EvalRec) (hrec : ∀ c, Disc R (rec c)) (expr : Expr) (ctx : EvalCtx) (env : ValEnv) :
    Disc R (EvalBody.evalExplicitSequenceValueExprSlots rec expr ctx env) := by
  unfold EvalBody.evalExplicitSequenceValueExprSlots; cr_tac

theorem EvalBody.evalUserCallCounted_disc (rec : EvalRec) (hrec : ∀ c, Disc R (rec c)) (callee : Algorithm) (args : OutputBundle) (ctx : EvalCtx) (env : ValEnv) :
    Disc R (EvalBody.evalUserCallCounted rec callee args ctx env) := by
  unfold EvalBody.evalUserCallCounted; cr_tac

theorem EvalBody.evalConditionalCallCounted_disc (rec : EvalRec) (hrec : ∀ c, Disc R (rec c)) (callee : Algorithm) (args : OutputBundle) (ctx : EvalCtx) (env : ValEnv) (calleeName : String) :
    Disc R (EvalBody.evalConditionalCallCounted rec callee args ctx env calleeName) := by
  unfold EvalBody.evalConditionalCallCounted; cr_tac

theorem EvalBody.evalResolvedCallCounted_disc (rec : EvalRec) (hrec : ∀ c, Disc R (rec c)) (callee : Algorithm) (args : OutputBundle) (ctx : EvalCtx) (env : ValEnv) (calleeName : String) (origin : CalleeOrigin) :
    Disc R (EvalBody.evalResolvedCallCounted rec callee args ctx env calleeName origin) := by
  unfold EvalBody.evalResolvedCallCounted; cr_tac

theorem EvalBody.evalCallCountedExpr_disc (rec : EvalRec) (hrec : ∀ c, Disc R (rec c)) (f : Expr) (args : OutputBundle) (ctx : EvalCtx) (env : ValEnv) :
    Disc R (EvalBody.evalCallCountedExpr rec f args ctx env) := by
  unfold EvalBody.evalCallCountedExpr; cr_tac

theorem EvalBody.callLexicalWithReceiverCounted_disc (rec : EvalRec) (hrec : ∀ c, Disc R (rec c)) (name : Ident) (receiver : Expr) (fallback : Expr) (extraArgs : Option OutputBundle) (ctx : EvalCtx) (env : ValEnv) :
    Disc R (EvalBody.callLexicalWithReceiverCounted rec name receiver fallback extraArgs ctx env) := by
  unfold EvalBody.callLexicalWithReceiverCounted; cr_tac

theorem EvalBody.rejectDotStringIntrinsicArguments_disc (rec : EvalRec) (hrec : ∀ c, Disc R (rec c)) (argsOpt : Option OutputBundle) (ctx : EvalCtx) (env : ValEnv) :
    Disc R (EvalBody.rejectDotStringIntrinsicArguments rec argsOpt ctx env) := by
  unfold EvalBody.rejectDotStringIntrinsicArguments; cr_tac

theorem EvalBody.evalDotStringReceiverValue_disc (rec : EvalRec) (hrec : ∀ c, Disc R (rec c)) (target : Expr) (targetAlg : Algorithm) (ctx : EvalCtx) (env : ValEnv) :
    Disc R (EvalBody.evalDotStringReceiverValue rec target targetAlg ctx env) := by
  unfold EvalBody.evalDotStringReceiverValue; cr_tac

set_option maxHeartbeats 4000000 in
theorem EvalBody.evalDotCallCounted_disc (rec : EvalRec) (hrec : ∀ c, Disc R (rec c)) (target : Expr) (name : Ident) (fallback : Expr) (argsOpt : Option OutputBundle) (ctx : EvalCtx) (env : ValEnv) :
    Disc R (EvalBody.evalDotCallCounted rec target name fallback argsOpt ctx env) := by
  unfold EvalBody.evalDotCallCounted; cr_tac

theorem EvalBody.rejectInvokeIntrinsicArguments_disc (rec : EvalRec) (hrec : ∀ c, Disc R (rec c)) (argsOpt : Option OutputBundle) (ctx : EvalCtx) (env : ValEnv) :
    Disc R (EvalBody.rejectInvokeIntrinsicArguments rec argsOpt ctx env) := by
  unfold EvalBody.rejectInvokeIntrinsicArguments; cr_tac

theorem EvalBody.invokeCallReferenceValue_disc (rec : EvalRec) (hrec : ∀ c, Disc R (rec c)) (hW : ∀ a, W a) (val : Result) :
    Disc R (EvalBody.invokeCallReferenceValue rec val) := by
  unfold EvalBody.invokeCallReferenceValue; cr_tac

theorem EvalBody.argumentViewCells_disc (rec : EvalRec) (hrec : ∀ c, Disc R (rec c)) (a : Nat) :
    Disc R (EvalBody.argumentViewCells rec a) := by
  unfold EvalBody.argumentViewCells; cr_tac

theorem EvalBody.evalArgumentViewBuiltin_disc (rec : EvalRec) (hrec : ∀ c, Disc R (rec c)) (b : Builtin) (a : Nat) :
    Disc R (EvalBody.evalArgumentViewBuiltin rec b a) := by
  unfold EvalBody.evalArgumentViewBuiltin; cr_tac

theorem EvalBody.evalSequenceSpreadOperandValue_disc (rec : EvalRec) (hrec : ∀ c, Disc R (rec c)) (e : Expr) (ctx : EvalCtx) (env : ValEnv) :
    Disc R (EvalBody.evalSequenceSpreadOperandValue rec e ctx env) := by
  unfold EvalBody.evalSequenceSpreadOperandValue; cr_tac
theorem EvalBody.evalRunValue_disc (rec : EvalRec) (hrec : ∀ c, Disc R (rec c)) (e : Expr) (ctx : EvalCtx) (env : ValEnv) :
    Disc R (EvalBody.evalRunValue rec e ctx env) := by
  unfold EvalBody.evalRunValue; cr_tac

theorem EvalBody.evalSequenceSpreadCounted_disc (rec : EvalRec) (hrec : ∀ c, Disc R (rec c)) (e : Expr) (ctx : EvalCtx) (env : ValEnv) :
    Disc R (EvalBody.evalSequenceSpreadCounted rec e ctx env) := by
  unfold EvalBody.evalSequenceSpreadCounted; cr_tac

theorem EvalBody.transparentCollectorSlice_disc (rec : EvalRec) (hrec : ∀ c, Disc R (rec c)) (e : Expr) (ctx : EvalCtx) :
    Disc R (EvalBody.transparentCollectorSlice? rec e ctx) := by
  unfold EvalBody.transparentCollectorSlice?; cr_tac

theorem EvalBody.evalSupplySpread_disc (rec : EvalRec) (hrec : ∀ c, Disc R (rec c)) (e : Expr) (ctx : EvalCtx) (env : ValEnv) :
    Disc R (EvalBody.evalSupplySpread rec e ctx env) := by
  unfold EvalBody.evalSupplySpread; cr_tac

theorem EvalBody.evalListLiteralCounted_disc (rec : EvalRec) (hrec : ∀ c, Disc R (rec c)) (elements : List Expr) (ctx : EvalCtx) (env : ValEnv) :
    Disc R (EvalBody.evalListLiteralCounted rec elements ctx env) := by
  unfold EvalBody.evalListLiteralCounted; cr_tac

theorem EvalBody.evalSequenceConstructCounted_disc (rec : EvalRec) (hrec : ∀ c, Disc R (rec c)) (e : Expr) (ctx : EvalCtx) (env : ValEnv) :
    Disc R (EvalBody.evalSequenceConstructCounted rec e ctx env) := by
  unfold EvalBody.evalSequenceConstructCounted; cr_tac

theorem EvalBody.evalUnaryCounted_disc (rec : EvalRec) (hrec : ∀ c, Disc R (rec c)) (op : UnaryOp) (operand : Expr) (ctx : EvalCtx) (env : ValEnv) :
    Disc R (EvalBody.evalUnaryCounted rec op operand ctx env) := by
  unfold EvalBody.evalUnaryCounted; cr_tac

theorem EvalBody.evalBinaryCounted_disc (rec : EvalRec) (hrec : ∀ c, Disc R (rec c)) (op : BinaryOp) (a b : Expr) (ctx : EvalCtx) (env : ValEnv) :
    Disc R (EvalBody.evalBinaryCounted rec op a b ctx env) := by
  unfold EvalBody.evalBinaryCounted; cr_tac

theorem EvalBody.evalComparisonCounted_disc (rec : EvalRec) (hrec : ∀ c, Disc R (rec c)) (first : Expr) (links : List ComparisonLink) (ctx : EvalCtx) (env : ValEnv) :
    Disc R (EvalBody.evalComparisonCounted rec first links ctx env) := by
  unfold EvalBody.evalComparisonCounted; cr_tac

theorem EvalBody.evalComparisonLinksCounted_disc (rec : EvalRec) (hrec : ∀ c, Disc R (rec c)) (previousExpr : Expr) (previous : Result) (holds : Bool) (links : List ComparisonLink) (ctx : EvalCtx) (env : ValEnv) :
    Disc R (EvalBody.evalComparisonLinksCounted rec previousExpr previous holds links ctx env) := by
  unfold EvalBody.evalComparisonLinksCounted; cr_tac

theorem EvalBody.evalCounted_disc (rec : EvalRec) (hrec : ∀ c, Disc R (rec c)) (e : Expr) (ctx : EvalCtx) (env : ValEnv) :
    Disc R (EvalBody.evalCounted rec e ctx env) := by
  unfold EvalBody.evalCounted; cr_tac

theorem evalStep_disc (rec : EvalRec) (hrec : ∀ c, Disc R (rec c)) (hW : ∀ a, W a) :
    ∀ c, Disc R (evalStep rec c) := by
  intro c
  cases c with
  | whileLoop step ctx env stepName cells => exact EvalBody.whileLoop_disc rec hrec step ctx env stepName cells
  | aliasStepIsRuntime step target ctx visited => exact EvalBody.aliasStepIsRuntime_disc rec hrec step target ctx visited
  | aliasValue wired ctx env => exact EvalBody.aliasValue_disc rec hrec wired ctx env
  | resolveAliasChase followCarriers projectRuntime a ctx visited last => exact EvalBody.resolveAliasChase_disc rec hrec followCarriers projectRuntime a ctx visited last
  | resolveAliasStructure a ctx => exact EvalBody.resolveAliasStructure_disc rec hrec a ctx
  | aliasOriginBinding? a ctx => exact EvalBody.aliasOriginBinding?_disc rec hrec hW a ctx
  | resolveAliasTarget a ctx => exact EvalBody.resolveAliasTarget_disc rec hrec a ctx
  | resolveAliasValueTarget a ctx => exact EvalBody.resolveAliasValueTarget_disc rec hrec a ctx
  | lookupLexicalProperty a name ctx => exact EvalBody.lookupLexicalProperty_disc rec hrec a name ctx
  | lookupLexicalValueProperty a name ctx => exact EvalBody.lookupLexicalValueProperty_disc rec hrec a name ctx
  | needPlanNormalizeCallee callee ctx => exact EvalBody.needPlanNormalizeCallee_disc rec hrec callee ctx
  | resolveAlg e ctx => exact EvalBody.resolveAlg_disc rec hrec e ctx
  | projectNeedCallable address => exact EvalBody.projectNeedCallable_disc rec hrec address
  | projectNeedWrittenAt address source caller => exact EvalBody.projectNeedWrittenAt_disc rec hrec address source caller
  | linkCallable address => exact EvalBody.linkCallable_disc rec hrec hW address
  | projectParameterCallable x ctx => exact EvalBody.projectParameterCallable_disc rec hrec x ctx
  | projectNeedWritten source caller => exact EvalBody.projectNeedWritten_disc rec hrec source caller
  | projectNeedStructuralMember source ctx => exact EvalBody.projectNeedStructuralMember_disc rec hrec source ctx
  | resolveCalleeAlg f ctx => exact EvalBody.resolveCalleeAlg_disc rec hrec f ctx
  | expectPreparedSequenceBuiltinAlgorithmSuffixArg b descriptors args index => exact EvalBody.expectPreparedSequenceBuiltinAlgorithmSuffixArg_disc rec hrec b descriptors args index
  | resolveDotReceiver? e ctx => exact EvalBody.resolveDotReceiver?_disc rec hrec e ctx
  | resolveDotReceiver e ctx => exact EvalBody.resolveDotReceiver_disc rec hrec e ctx
  | algorithmIntrinsicRoute receiver ctx => exact EvalBody.algorithmIntrinsicRoute_disc rec hrec receiver ctx
  | demandNeedRecursive address => exact EvalBody.demandNeedRecursive_disc rec hrec hW address
  | evalSuppliedAt address e ctx env => exact EvalBody.evalSuppliedAt_disc rec hrec address e ctx env
  | linkValue address => exact EvalBody.linkValue_disc rec hrec hW address
  | algorithmOfValue val argsOpt ctx env => exact EvalBody.algorithmOfValue_disc rec hrec hW val argsOpt ctx env
  | capturedCallee callee => exact EvalBody.capturedCallee_disc rec hrec callee
  | referenceReceiverValue target targetAlg ctx env => exact EvalBody.referenceReceiverValue_disc rec hrec target targetAlg ctx env
  | algorithmCalleeOf receiver ctx env => exact EvalBody.algorithmCalleeOf_disc rec hrec hW receiver ctx env
  | evalSuppliedCallCounted origin callee cells ctx env calleeName => exact EvalBody.evalSuppliedCallCounted_disc rec hrec origin callee cells ctx env calleeName
  | evalNeedUserSupply callee cells ctx env => exact EvalBody.evalNeedUserSupply_disc rec hrec hW callee cells ctx env
  | evalNeedFamilySupply callee cells ctx env calleeName => exact EvalBody.evalNeedFamilySupply_disc rec hrec hW callee cells ctx env calleeName
  | invokeNeed arg => exact EvalBody.invokeNeed_disc rec hrec arg
  | argumentNeed arg ctx env => exact EvalBody.argumentNeed_disc rec hrec arg ctx env
  | runNeedStepSlots step ctx env cells stepName => exact EvalBody.runNeedStepSlots_disc rec hrec hW step ctx env cells stepName
  | runNeedWhileRound step ctx env cells stepName => exact EvalBody.runNeedWhileRound_disc rec hrec hW step ctx env cells stepName
  | evalAlgOutputSlots a ctx env => exact EvalBody.evalAlgOutputSlots_disc rec hrec a ctx env
  | formOutputRow ctx env e => exact EvalBody.formOutputRow_disc rec hrec ctx env e
  | whileVerdictSlots a ctx env => exact EvalBody.whileVerdictSlots_disc rec hrec a ctx env
  | evalAlgOutputPreparedCore a ctx env => exact EvalBody.evalAlgOutputPreparedCore_disc rec hrec a ctx env
  | evalOutputRowsPreparedCore rows rowCtx env => exact EvalBody.evalOutputRowsPreparedCore_disc rec hrec rows rowCtx env
  | evalAlgOutputCountedCore a ctx env => exact EvalBody.evalAlgOutputCountedCore_disc rec hrec a ctx env
  | evalZeroArgumentDemandOutputCounted a ctx env => exact EvalBody.evalZeroArgumentDemandOutputCounted_disc rec hrec hW a ctx env
  | evalArgumentValueCounted arg ctx env => exact EvalBody.evalArgumentValueCounted_disc rec hrec arg ctx env
  | evalZeroArgPropertyAccessCounted accessKind owner binding resolvedAlgorithm ctx env request => exact EvalBody.evalZeroArgPropertyAccessCounted_disc rec hrec hW accessKind owner binding resolvedAlgorithm ctx env request
  | evalConditionalCallbackCallCounted callee args ctx env calleeName => exact EvalBody.evalConditionalCallbackCallCounted_disc rec hrec callee args ctx env calleeName
  | evalUserCallbackCallCounted callee args ctx env => exact EvalBody.evalUserCallbackCallCounted_disc rec hrec callee args ctx env
  | evalResolvedCallbackCallCounted callee args ctx env calleeName => exact EvalBody.evalResolvedCallbackCallCounted_disc rec hrec callee args ctx env calleeName
  | demandSequenceBuiltinCallItemValue item ctx env => exact EvalBody.demandSequenceBuiltinCallItemValue_disc rec hrec item ctx env
  | bindSequenceBuiltinArguments b metadata args ctx env => exact EvalBody.bindSequenceBuiltinArguments_disc rec hrec b metadata args ctx env
  | evalReduceCounted collection stepAlg start ctx env => exact EvalBody.evalReduceCounted_disc rec hrec collection stepAlg start ctx env
  | evalFilterCounted start items predicateAlg ctx env => exact EvalBody.evalFilterCounted_disc rec hrec start items predicateAlg ctx env
  | evalMapCounted collection transformAlg ctx env => exact EvalBody.evalMapCounted_disc rec hrec collection transformAlg ctx env
  | applyBuiltinCountedSequence b metadata args ctx env => exact EvalBody.applyBuiltinCountedSequence_disc rec hrec b metadata args ctx env
  | applyBuiltinCounted b args ctx env => exact EvalBody.applyBuiltinCounted_disc rec hrec hW b args ctx env
  | evalExplicitSequenceValueItems a ctx env => exact EvalBody.evalExplicitSequenceValueItems_disc rec hrec a ctx env
  | evalExplicitSequenceValueRowSlots rows rowCtx env => exact EvalBody.evalExplicitSequenceValueRowSlots_disc rec hrec rows rowCtx env
  | evalExplicitSequenceValueExprSlots expr ctx env => exact EvalBody.evalExplicitSequenceValueExprSlots_disc rec hrec expr ctx env
  | evalUserCallCounted callee args ctx env => exact EvalBody.evalUserCallCounted_disc rec hrec callee args ctx env
  | evalConditionalCallCounted callee args ctx env calleeName => exact EvalBody.evalConditionalCallCounted_disc rec hrec callee args ctx env calleeName
  | evalResolvedCallCounted callee args ctx env calleeName origin => exact EvalBody.evalResolvedCallCounted_disc rec hrec callee args ctx env calleeName origin
  | evalCallCountedExpr f args ctx env => exact EvalBody.evalCallCountedExpr_disc rec hrec f args ctx env
  | callLexicalWithReceiverCounted name receiver fallback extraArgs ctx env => exact EvalBody.callLexicalWithReceiverCounted_disc rec hrec name receiver fallback extraArgs ctx env
  | rejectDotStringIntrinsicArguments argsOpt ctx env => exact EvalBody.rejectDotStringIntrinsicArguments_disc rec hrec argsOpt ctx env
  | evalDotStringReceiverValue target targetAlg ctx env => exact EvalBody.evalDotStringReceiverValue_disc rec hrec target targetAlg ctx env
  | evalDotCallCounted target name fallback argsOpt ctx env => exact EvalBody.evalDotCallCounted_disc rec hrec target name fallback argsOpt ctx env
  | rejectInvokeIntrinsicArguments argsOpt ctx env => exact EvalBody.rejectInvokeIntrinsicArguments_disc rec hrec argsOpt ctx env
  | invokeCallReferenceValue val => exact EvalBody.invokeCallReferenceValue_disc rec hrec hW val
  | argumentViewCells a => exact EvalBody.argumentViewCells_disc rec hrec a
  | evalArgumentViewBuiltin b a => exact EvalBody.evalArgumentViewBuiltin_disc rec hrec b a
  | evalSequenceSpreadOperandValue e ctx env => exact EvalBody.evalSequenceSpreadOperandValue_disc rec hrec e ctx env
  | evalRunValue e ctx env => exact EvalBody.evalRunValue_disc rec hrec e ctx env
  | evalSequenceSpreadCounted e ctx env => exact EvalBody.evalSequenceSpreadCounted_disc rec hrec e ctx env
  | evalSupplySpread e ctx env => exact EvalBody.evalSupplySpread_disc rec hrec e ctx env
  | evalListLiteralCounted elements ctx env => exact EvalBody.evalListLiteralCounted_disc rec hrec elements ctx env
  | evalSequenceConstructCounted e ctx env => exact EvalBody.evalSequenceConstructCounted_disc rec hrec e ctx env
  | evalUnaryCounted op operand ctx env => exact EvalBody.evalUnaryCounted_disc rec hrec op operand ctx env
  | evalBinaryCounted op a b ctx env => exact EvalBody.evalBinaryCounted_disc rec hrec op a b ctx env
  | evalComparisonCounted first links ctx env => exact EvalBody.evalComparisonCounted_disc rec hrec first links ctx env
  | evalComparisonLinksCounted previousExpr previous holds links ctx env => exact EvalBody.evalComparisonLinksCounted_disc rec hrec previousExpr previous holds links ctx env
  | evalCounted e ctx env => exact EvalBody.evalCounted_disc rec hrec e ctx env


/-! ## The requests whose body writes no callee record -/

/-- **The requests whose own body reaches the callee record** (`NeedPlan.calleeCell`), 14 of the 82: the link
    decoder's users (`linkValue`, `linkCallable`, `aliasOriginBinding?`), the `.Algorithm` intrinsic
    (`algorithmOfValue`, `algorithmCalleeOf`), plan execution (`demandNeedRecursive`, `invokeCallReferenceValue`),
    the loop setup (`applyBuiltinCounted`), and the bodies that run the binder's VALUE channel, which is the VALUE
    demand shell itself (`evalNeedUserSupply`, `evalNeedFamilySupply`, `runNeedStepSlots`, `runNeedWhileRound`,
    `evalZeroArgumentDemandOutputCounted`, `evalZeroArgPropertyAccessCounted`). -/
def recordsCallee : EvalCall → Bool
  | .aliasOriginBinding? .. => true
  | .linkCallable .. => true
  | .demandNeedRecursive .. => true
  | .linkValue .. => true
  | .algorithmOfValue .. => true
  | .algorithmCalleeOf .. => true
  | .evalNeedUserSupply .. => true
  | .evalNeedFamilySupply .. => true
  | .runNeedStepSlots .. => true
  | .runNeedWhileRound .. => true
  | .evalZeroArgumentDemandOutputCounted .. => true
  | .evalZeroArgPropertyAccessCounted .. => true
  | .applyBuiltinCounted .. => true
  | .invokeCallReferenceValue .. => true
  | _ => false

/-- The body of `c` performs no callee-record write of its own (68 of the 82 requests). -/
def RecordFree (c : EvalCall) : Prop := recordsCallee c = false

instance (c : EvalCall) : Decidable (RecordFree c) := by unfold RecordFree; infer_instance

/-- **A RECORD-FREE BODY KEEPS EVERY RELATION OF THE INTERFACE** whenever its recursive answers do, with no
    permission: `Records.record` is never used, so the statement holds at every `W`, the empty one included. -/
theorem evalStep_disc_of_recordFree (rec : EvalRec) (hrec : ∀ c, Disc R (rec c)) :
    ∀ c, RecordFree c → Disc R (evalStep rec c) := by
  intro c hc
  cases c with
  | whileLoop step ctx env stepName cells => exact EvalBody.whileLoop_disc rec hrec step ctx env stepName cells
  | aliasStepIsRuntime step target ctx visited => exact EvalBody.aliasStepIsRuntime_disc rec hrec step target ctx visited
  | aliasValue wired ctx env => exact EvalBody.aliasValue_disc rec hrec wired ctx env
  | resolveAliasChase followCarriers projectRuntime a ctx visited last => exact EvalBody.resolveAliasChase_disc rec hrec followCarriers projectRuntime a ctx visited last
  | resolveAliasStructure a ctx => exact EvalBody.resolveAliasStructure_disc rec hrec a ctx
  | aliasOriginBinding? a ctx => exact Bool.noConfusion hc
  | resolveAliasTarget a ctx => exact EvalBody.resolveAliasTarget_disc rec hrec a ctx
  | resolveAliasValueTarget a ctx => exact EvalBody.resolveAliasValueTarget_disc rec hrec a ctx
  | lookupLexicalProperty a name ctx => exact EvalBody.lookupLexicalProperty_disc rec hrec a name ctx
  | lookupLexicalValueProperty a name ctx => exact EvalBody.lookupLexicalValueProperty_disc rec hrec a name ctx
  | needPlanNormalizeCallee callee ctx => exact EvalBody.needPlanNormalizeCallee_disc rec hrec callee ctx
  | resolveAlg e ctx => exact EvalBody.resolveAlg_disc rec hrec e ctx
  | projectNeedCallable address => exact EvalBody.projectNeedCallable_disc rec hrec address
  | projectNeedWrittenAt address source caller => exact EvalBody.projectNeedWrittenAt_disc rec hrec address source caller
  | linkCallable address => exact Bool.noConfusion hc
  | projectParameterCallable x ctx => exact EvalBody.projectParameterCallable_disc rec hrec x ctx
  | projectNeedWritten source caller => exact EvalBody.projectNeedWritten_disc rec hrec source caller
  | projectNeedStructuralMember source ctx => exact EvalBody.projectNeedStructuralMember_disc rec hrec source ctx
  | resolveCalleeAlg f ctx => exact EvalBody.resolveCalleeAlg_disc rec hrec f ctx
  | expectPreparedSequenceBuiltinAlgorithmSuffixArg b descriptors args index => exact EvalBody.expectPreparedSequenceBuiltinAlgorithmSuffixArg_disc rec hrec b descriptors args index
  | resolveDotReceiver? e ctx => exact EvalBody.resolveDotReceiver?_disc rec hrec e ctx
  | resolveDotReceiver e ctx => exact EvalBody.resolveDotReceiver_disc rec hrec e ctx
  | algorithmIntrinsicRoute receiver ctx => exact EvalBody.algorithmIntrinsicRoute_disc rec hrec receiver ctx
  | demandNeedRecursive address => exact Bool.noConfusion hc
  | evalSuppliedAt address e ctx env => exact EvalBody.evalSuppliedAt_disc rec hrec address e ctx env
  | linkValue address => exact Bool.noConfusion hc
  | algorithmOfValue val argsOpt ctx env => exact Bool.noConfusion hc
  | capturedCallee callee => exact EvalBody.capturedCallee_disc rec hrec callee
  | referenceReceiverValue target targetAlg ctx env => exact EvalBody.referenceReceiverValue_disc rec hrec target targetAlg ctx env
  | algorithmCalleeOf receiver ctx env => exact Bool.noConfusion hc
  | evalSuppliedCallCounted origin callee cells ctx env calleeName => exact EvalBody.evalSuppliedCallCounted_disc rec hrec origin callee cells ctx env calleeName
  | evalNeedUserSupply callee cells ctx env => exact Bool.noConfusion hc
  | evalNeedFamilySupply callee cells ctx env calleeName => exact Bool.noConfusion hc
  | invokeNeed arg => exact EvalBody.invokeNeed_disc rec hrec arg
  | argumentNeed arg ctx env => exact EvalBody.argumentNeed_disc rec hrec arg ctx env
  | runNeedStepSlots step ctx env cells stepName => exact Bool.noConfusion hc
  | runNeedWhileRound step ctx env cells stepName => exact Bool.noConfusion hc
  | evalAlgOutputSlots a ctx env => exact EvalBody.evalAlgOutputSlots_disc rec hrec a ctx env
  | formOutputRow ctx env e => exact EvalBody.formOutputRow_disc rec hrec ctx env e
  | whileVerdictSlots a ctx env => exact EvalBody.whileVerdictSlots_disc rec hrec a ctx env
  | evalAlgOutputPreparedCore a ctx env => exact EvalBody.evalAlgOutputPreparedCore_disc rec hrec a ctx env
  | evalOutputRowsPreparedCore rows rowCtx env => exact EvalBody.evalOutputRowsPreparedCore_disc rec hrec rows rowCtx env
  | evalAlgOutputCountedCore a ctx env => exact EvalBody.evalAlgOutputCountedCore_disc rec hrec a ctx env
  | evalZeroArgumentDemandOutputCounted a ctx env => exact Bool.noConfusion hc
  | evalArgumentValueCounted arg ctx env => exact EvalBody.evalArgumentValueCounted_disc rec hrec arg ctx env
  | evalZeroArgPropertyAccessCounted accessKind owner binding resolvedAlgorithm ctx env request => exact Bool.noConfusion hc
  | evalConditionalCallbackCallCounted callee args ctx env calleeName => exact EvalBody.evalConditionalCallbackCallCounted_disc rec hrec callee args ctx env calleeName
  | evalUserCallbackCallCounted callee args ctx env => exact EvalBody.evalUserCallbackCallCounted_disc rec hrec callee args ctx env
  | evalResolvedCallbackCallCounted callee args ctx env calleeName => exact EvalBody.evalResolvedCallbackCallCounted_disc rec hrec callee args ctx env calleeName
  | demandSequenceBuiltinCallItemValue item ctx env => exact EvalBody.demandSequenceBuiltinCallItemValue_disc rec hrec item ctx env
  | bindSequenceBuiltinArguments b metadata args ctx env => exact EvalBody.bindSequenceBuiltinArguments_disc rec hrec b metadata args ctx env
  | evalReduceCounted collection stepAlg start ctx env => exact EvalBody.evalReduceCounted_disc rec hrec collection stepAlg start ctx env
  | evalFilterCounted start items predicateAlg ctx env => exact EvalBody.evalFilterCounted_disc rec hrec start items predicateAlg ctx env
  | evalMapCounted collection transformAlg ctx env => exact EvalBody.evalMapCounted_disc rec hrec collection transformAlg ctx env
  | applyBuiltinCountedSequence b metadata args ctx env => exact EvalBody.applyBuiltinCountedSequence_disc rec hrec b metadata args ctx env
  | applyBuiltinCounted b args ctx env => exact Bool.noConfusion hc
  | evalExplicitSequenceValueItems a ctx env => exact EvalBody.evalExplicitSequenceValueItems_disc rec hrec a ctx env
  | evalExplicitSequenceValueRowSlots rows rowCtx env => exact EvalBody.evalExplicitSequenceValueRowSlots_disc rec hrec rows rowCtx env
  | evalExplicitSequenceValueExprSlots expr ctx env => exact EvalBody.evalExplicitSequenceValueExprSlots_disc rec hrec expr ctx env
  | evalUserCallCounted callee args ctx env => exact EvalBody.evalUserCallCounted_disc rec hrec callee args ctx env
  | evalConditionalCallCounted callee args ctx env calleeName => exact EvalBody.evalConditionalCallCounted_disc rec hrec callee args ctx env calleeName
  | evalResolvedCallCounted callee args ctx env calleeName origin => exact EvalBody.evalResolvedCallCounted_disc rec hrec callee args ctx env calleeName origin
  | evalCallCountedExpr f args ctx env => exact EvalBody.evalCallCountedExpr_disc rec hrec f args ctx env
  | callLexicalWithReceiverCounted name receiver fallback extraArgs ctx env => exact EvalBody.callLexicalWithReceiverCounted_disc rec hrec name receiver fallback extraArgs ctx env
  | rejectDotStringIntrinsicArguments argsOpt ctx env => exact EvalBody.rejectDotStringIntrinsicArguments_disc rec hrec argsOpt ctx env
  | evalDotStringReceiverValue target targetAlg ctx env => exact EvalBody.evalDotStringReceiverValue_disc rec hrec target targetAlg ctx env
  | evalDotCallCounted target name fallback argsOpt ctx env => exact EvalBody.evalDotCallCounted_disc rec hrec target name fallback argsOpt ctx env
  | rejectInvokeIntrinsicArguments argsOpt ctx env => exact EvalBody.rejectInvokeIntrinsicArguments_disc rec hrec argsOpt ctx env
  | invokeCallReferenceValue val => exact Bool.noConfusion hc
  | argumentViewCells a => exact EvalBody.argumentViewCells_disc rec hrec a
  | evalArgumentViewBuiltin b a => exact EvalBody.evalArgumentViewBuiltin_disc rec hrec b a
  | evalSequenceSpreadOperandValue e ctx env => exact EvalBody.evalSequenceSpreadOperandValue_disc rec hrec e ctx env
  | evalRunValue e ctx env => exact EvalBody.evalRunValue_disc rec hrec e ctx env
  | evalSequenceSpreadCounted e ctx env => exact EvalBody.evalSequenceSpreadCounted_disc rec hrec e ctx env
  | evalSupplySpread e ctx env => exact EvalBody.evalSupplySpread_disc rec hrec e ctx env
  | evalListLiteralCounted elements ctx env => exact EvalBody.evalListLiteralCounted_disc rec hrec elements ctx env
  | evalSequenceConstructCounted e ctx env => exact EvalBody.evalSequenceConstructCounted_disc rec hrec e ctx env
  | evalUnaryCounted op operand ctx env => exact EvalBody.evalUnaryCounted_disc rec hrec op operand ctx env
  | evalBinaryCounted op a b ctx env => exact EvalBody.evalBinaryCounted_disc rec hrec op a b ctx env
  | evalComparisonCounted first links ctx env => exact EvalBody.evalComparisonCounted_disc rec hrec first links ctx env
  | evalComparisonLinksCounted previousExpr previous holds links ctx env => exact EvalBody.evalComparisonLinksCounted_disc rec hrec previousExpr previous holds links ctx env
  | evalCounted e ctx env => exact EvalBody.evalCounted_disc rec hrec e ctx env

/-! ## Every completed run and every production operation -/

/-- Every evaluator body keeps the relation whenever its recursive answer does, given the permission. -/
theorem body_step_disc (hW : ∀ a, W a) : ∀ rec : EvalRec,
    (∀ c, Preserves (fun s t => R s.needs t.needs) (rec c)) →
    ∀ c, Preserves (fun s t => R s.needs t.needs) (evalStep rec c) :=
  fun rec hrec c => evalStep_disc rec hrec hW c

/-- **Every completed run of the total core, at every fuel, from every state, relates its entry heap to its exit
    heap**, for a relation that permits the callee record at every address. -/
theorem evalFuel_disc (hW : ∀ a, W a) (n : Nat) (c : EvalCall) (s : EvalState)
    (hc : Completes (evalFuel n c) s) : R s.needs ((evalFuel n c).runState s).2.needs :=
  invariant_transfer (fun s t => R s.needs t.needs) (fun _ => Records.refl _) (body_step_disc hW) n c s hc

/-- **Every production evaluator operation relates its entry heap to its exit heap**, over EVERY entry state and
    whatever its outcome (a run that never completes returns its entry state). -/
theorem evalUnbounded_disc (hW : ∀ a, W a) (c : EvalCall) : Disc R (evalUnbounded c) :=
  production_preserves (fun s t => R s.needs t.needs) (fun _ => Records.refl _) (body_step_disc hW) c

/-! ## Where two of the recording bodies write -/

omit inst in
/-- A computation that begins with a known value continues from the entry state. -/
theorem Disc.pure_bind {α β : Type} (x : α) {f : α → EvalM β} (hf : Disc R (f x)) :
    Disc R ((pure x : EvalM α) >>= f) := by
  intro s
  rw [bind_run]
  exact hf s

/-- A computation that begins with an error ends in its entry state. -/
theorem Disc.error_bind {α β : Type} (e : Error) (f : α → EvalM β) :
    Disc R ((EvalM.error e : EvalM α) >>= f) := by
  intro s
  rw [bind_run]
  exact Records.refl _

/-- **THE `.Algorithm` INTRINSIC RECORDS AT THE PLAN ITS RECEIVER VALUE NAMES.** Its own callee-record write
    targets the plan `val` decodes to and no other cell: the permission is asked at that address alone. A value
    that is no call reference is refused before any write. -/
theorem EvalBody.algorithmOfValue_disc_at (rec : EvalRec) (hrec : ∀ c, Disc R (rec c)) (val : Result)
    (argsOpt : Option OutputBundle) (ctx : EvalCtx) (env : ValEnv) (hW : ∀ a, val = .callRef a → W a) :
    Disc R (EvalBody.algorithmOfValue rec val argsOpt ctx env) := by
  unfold EvalBody.algorithmOfValue
  cases val with
  | callRef a =>
    have hWa : W a := hW a rfl
    refine Disc.pure_bind a ?_
    refine Disc.bind (disc_calleeCell _ (by cr_tac) a hWa) (fun callee => ?_)
    cr_tac
  | _ => exact Disc.error_bind _ _

/-- **THE VALUE DEMAND RECORDS AT ITS OWN CELL**, on the `.Algorithm` route of a written invocation, and nowhere
    else in the shell and the plan execution it runs. What remains is the planned callee read
    (`EvalBody.plannedLinkCallable`, the route's `project`), whose target is the plan a receiver VALUE names. -/
theorem EvalBody.demandNeedRecursive_disc_at (rec : EvalRec) (hrec : ∀ c, Disc R (rec c)) (address : Nat)
    (hW : W address) (hproject : ∀ link, Disc R (EvalBody.plannedLinkCallable rec link)) :
    Disc R (EvalBody.demandNeedRecursive rec address) := by
  unfold EvalBody.demandNeedRecursive
  refine disc_step _ _ _ ?_ ?_ ?_ ?_ ?_ ?_ hproject ?_ address hW
  all_goals cr_tac

end KatLang.CalleeRecords
