import KatLangArityLaws.AlgorithmProjection
import KatLangArityLaws.ArgumentView

open KatLang KatLang.CallPlan

/-!
# META-S3-3: `while(meta step)` and `repeat(meta step, count)` (October 2026)

The loop builtins are ordinary fixed-arity callables whose step is a genuine META parameter. The
authoritative definitions are in `lean/KatLang.lean`:

* `builtinSignature` — THE ONE builtin signature (`while(meta step)`, `repeat(meta step, count)`),
  read by the arity contract (`builtinAcceptsArity`, `builtinMinimumArity`), the builtin META
  binding, formula lifting (`builtinLiftingSignature`) and the lifting roles
  (`builtinLiftingSlotRole` via `builtinMetaAt`);
* the META binding step of `applyBuiltinCounted` (`builtinDeclaresMeta`): the arity gate, then
  THE ONE binder `bindNeedPatterns` over the signature, whose `.metaRef` arm is
  `NeedPlan.reference` (the user META capture);
* `metaLoopCaptureSourced` — the captured step's setup: the adapter's reference decoded into its
  plan, the plan's ONE sticky supply (production `NeedPlan.loopViewCells` over the
  `argumentViewCells` request, which is `NeedPlan.viewCells`, the route first) as the initial
  state — each ORIGINAL cell with its written slot, which the first round hands a builtin
  step — and the plan's canonical callee cell (`NeedPlan.loopCalleeCell`:
  `NeedPlan.calleeCell`) as the step; `metaLoopCapture` is its projection to cell addresses. A
  selection is decided when a supply depends on it, and a member's access is checked when the edge is
  used (owner decision C2-1, 2026-12-10): when the step's supply does not depend on its selection, an
  `.Algorithm` step whatever its receiver (`NeedPlan.loopDefersRoute`), the setup prepares the written
  shape's supply and establishes the callee, the link, without a route
  (`NeedPlan.deferredCalleeCell`); when an unrouted dotted step's supply does
  (`NeedPlan.loopSelectsRoute`), the setup decides the selection without the member admission
  (`NeedPlan.selectedViewCells`), prepares the selected route's bundle and establishes that route's
  callee without recording it; either way the member's access check happens when an iteration first
  projects the step;
* `metaRepeatSetup` — RP-1: the captured setup BEFORE the count.

Proved here, over those total definitions:

* the signature facts: exact arity (`while_arity`, `repeat_arity`), the binding patterns
  (`while_binding_patterns`, `repeat_binding_patterns`), the META builtins are exactly the loops
  (`declares_meta_iff`), lifting reads the one signature (`lifting_is_the_signature`) and the META
  step position transports its cell while `count` is a value (`loop_lifting_roles`);
* INERT CAPTURE — the binder's `meta step` occurrence on a plan cell allocates ONE Ready adapter and
  changes nothing else (`step_capture_inert`, from `production_meta_binding`);
* the capture's state and step (`metaLoopCaptureSourced_run`, and `metaLoopCapture_run` for its
  address projection, `metaLoopCapture_projects`): the initial state is EXACTLY the plan's view
  supply, written slots included (`state_is_view_supply`), so its cells are the view's
  cells (`state_is_view_cells`; for a prepared plan, its recorded supply with nothing run,
  `state_of_prepared_plan` — the cells `Invoke` and `Arguments` share), and the step is the
  plan's canonical callee cell (`step_is_recorded_callee_cell`), established inertly
  (`step_establishment_inert`);
* the route decision (owner decision C2-1, 2026-12-10): a pure read of the entry state
  (`loopDefersRoute_run`) that never defers a recorded route (`loopDefersRouteIn_recorded`) or a
  step that is no `.Algorithm` link edge (`loopDefersRouteIn_not_link`), and defers every unrouted
  link edge whatever its receiver (`loopDefersRouteIn_link`), so with the route recorded
  the setup IS the route-first setup (`loop_setup_of_recorded_route`); otherwise the view is the
  ONE preparation of the written shape, which is the `.Algorithm` route's bundle (`loopViewCells_run`,
  `effective_algorithm`), or the setup's own selection (`NeedPlan.selectedViewCells`), and the step
  the callee cell without a route (`loopCalleeCell_run`);
* RP-1 — `repeat` runs the captured setup before the count (`repeat_setup_order`), and a failing
  setup never demands the count (`repeat_setup_failure_skips_count`);
* OD-1 — an empty captured supply is the ordinary zero-slot state (`zero_state_capture`), whose
  completed loop is `()` with emitted count 0 (`zero_state_result`);
* plain/dot preparation — `X.while` / `X.repeat(n)` prepare the bundles of `while(X)` /
  `repeat(X, n)` (`dot_while_preparation`, `dot_repeat_preparation`). That the dot route then
  reaches the ordinary call funnel and the loop arms is proved in `DotFunnel.lean` (Q-66 dot
  funnel, ledger E-17: `dot_funnel`, `dot_repeat_funnel`, `dot_while_funnel`).

That the evaluator's `applyBuiltinCounted` installs these definitions with
`read := demandNeedRecursive` and
`view := NeedPlan.loopViewCells evalSupplySpread (selectPlanRouteWith resolveDotReceiver?) argumentViewCells`
(the `argumentViewCells` request itself unless the setup selects nothing or decides the selection
itself), and the finite loop beyond them, are
proved in `FiniteLoopCorrespondence.lean` (FG-L1: `repeat_arm`, `while_arm`, `repeat_setup_stages`,
`while_setup_stages`, `repeat_builtin_iff`, `while_builtin_iff`).

NOT claimed (OPEN statements about whole evaluations, not installation facts; executable evidence
in `MetaLoopGuards.lean` and the regenerated corpora): the rest of
Q-66 — binder-result refinement (item (1); the dot-funnel item is `DotFunnel.lean`, E-17, `E** ≡ (E*)*` is
`RepeatedSpreadProduction.lean`, E-41, and callback ≡ direct-call evaluation is `CallbackEvaluation.lean`, E-42) — and anything
about C# async resolution, cancellation, J7 plan retention or diagnostics (C#-only,
`MetaLoopInterfaceTests`).
-/

namespace KatLang.MetaLoopLaws

/-! ## The one builtin signature -/

theorem while_signature :
    builtinSignature .whileBuiltin = [.capture { name := "step", kind := .metaRef }] := rfl

theorem repeat_signature :
    builtinSignature .repeatBuiltin =
      [.capture { name := "step", kind := .metaRef }, .capture { name := "count" }] := rfl

/-- The binder patterns of `while(meta step)`: one META capture. -/
theorem while_binding_patterns :
    (builtinSignature .whileBuiltin).map NeedPattern.ofParameter = [.metaRef "step"] := by
  simp [builtinSignature, sequenceBuiltinMetadata?, NeedPattern.ofParameter]

/-- The binder patterns of `repeat(meta step, count)`: a META capture and an ordinary binding. -/
theorem repeat_binding_patterns :
    (builtinSignature .repeatBuiltin).map NeedPattern.ofParameter = [.metaRef "step", .bind "count"] := by
  simp [builtinSignature, sequenceBuiltinMetadata?, NeedPattern.ofParameter]

/-- `while` accepts exactly one supplied argument (D2: no variadic `*init`). -/
theorem while_arity (n : Nat) : builtinAcceptsArity .whileBuiltin n = (n == 1) := by
  rcases n with _ | _ | n <;> rfl

/-- `repeat` accepts exactly two supplied arguments. -/
theorem repeat_arity (n : Nat) : builtinAcceptsArity .repeatBuiltin n = (n == 2) := by
  rcases n with _ | _ | _ | n <;> rfl

/-- The arity payload is the exact arity. -/
theorem loop_arity_payload :
    builtinMinimumArity .whileBuiltin = 1 ∧ builtinMinimumArity .repeatBuiltin = 2 := ⟨rfl, rfl⟩

/-- The builtins that bind through the META binder are exactly the two loops. -/
theorem declares_meta_iff (b : Builtin) :
    builtinDeclaresMeta b = true ↔ b = .whileBuiltin ∨ b = .repeatBuiltin := by
  cases b <;> decide

/-- Formula lifting and forwarding read THE builtin signature. -/
theorem lifting_is_the_signature (b : Builtin) : builtinLiftingSignature b = builtinSignature b := rfl

/-- Runtime arity and its error payload read the same signature the META binder uses. -/
theorem arity_is_the_signature (b : Builtin) (n : Nat) :
    builtinAcceptsArity b n = (n == (builtinSignature b).length) ∧
    builtinMinimumArity b = (builtinSignature b).length := ⟨rfl, rfl⟩

/-- The META step position transports its cell (the CALLABLE role); `count` is a value. -/
theorem loop_lifting_roles :
    builtinLiftingSlotRole .whileBuiltin 0 = .callable ∧
    builtinLiftingSlotRole .repeatBuiltin 0 = .callable ∧
    builtinLiftingSlotRole .repeatBuiltin 1 = .value := ⟨rfl, rfl, rfl⟩

/-! ## Inert capture: the binder's `meta step` occurrence -/

/-- **Inert META capture.** On a supplied plan cell, the production binder's `meta step` occurrence
    (the loop builtins' first pattern) binds `step` to ONE fresh Ready adapter cell holding the plan's
    reference and changes nothing else: no VALUE demand, no target, no supply preparation. -/
theorem step_capture_inert (channels : NeedChannels) (address : Nat) (s : EvalState)
    (shape : NeedPlan.CallShape) (h : NeedPlan.shapeAt? s.needs address = some shape) :
    (bindNeedOne channels (.metaRef "step") address [] {} false).runState s =
      (.ok (some { bound := [("step", s.needs.size)] }),
        { s with needs := s.needs.push (CallReferenceLaws.adapterCell address) }) := by
  rw [CallReferenceLaws.production_meta_binding channels "step" address [] {} false s shape h rfl]
  rfl

/-! ## The captured step's setup -/

/-- The run of `metaLoopCaptureSourced` once the adapter reads as plan `a`'s reference and the
    plan's view yields `cells`: the state is `cells` WITH their written slots and the step is
    `NeedPlan.loopCalleeCell a` (`loopCalleeCell_run`). -/
theorem metaLoopCaptureSourced_run (classify : NeedPlan.CallShape → EvalM PlanRoute) (read : Nat → EvalM CountedResult)
    (view : Nat → EvalM (List NeedSupply.Sourced)) (adapter a k : Nat)
    (cells : List NeedSupply.Sourced) (s s1 s2 : EvalState)
    (hread : (read adapter).runState s = (.ok (.callRef a, k), s1))
    (hview : (view a).runState s1 = (.ok cells, s2)) :
    (metaLoopCaptureSourced classify read view adapter).runState s =
      (match (NeedPlan.loopCalleeCell classify a).runState s2 with
       | (.ok c, t) => (.ok (c, cells), t)
       | (.error e, t) => (.error e, t)
       | (.incomplete, t) => (.incomplete, t)) := by
  simp only [metaLoopCaptureSourced, bind_run, hread, decodeCallRef, pure_run, hview]
  rcases (NeedPlan.loopCalleeCell classify a).runState s2 with ⟨_ | c, t⟩ <;> rfl

/-- `metaLoopCapture` IS the sourced setup with the written slots projected away: the same step,
    the same cells in the same order, the same state and the same failure. -/
theorem metaLoopCapture_projects (classify : NeedPlan.CallShape → EvalM PlanRoute) (read : Nat → EvalM CountedResult)
    (view : Nat → EvalM (List NeedSupply.Sourced)) (adapter : Nat) (s : EvalState) :
    (metaLoopCapture classify read view adapter).runState s =
      (match (metaLoopCaptureSourced classify read view adapter).runState s with
       | (.ok r, t) => (.ok (r.1, r.2.map Prod.fst), t)
       | (.error e, t) => (.error e, t)
       | (.incomplete, t) => (.incomplete, t)) := by
  simp only [metaLoopCapture, bind_run]
  rcases (metaLoopCaptureSourced classify read view adapter).runState s with ⟨_ | ⟨c, cells⟩, t⟩ <;> rfl

/-- The run of `metaLoopCapture` once the adapter reads as plan `a`'s reference and the plan's
    view yields `cells`: the state is `cells` and the step is `NeedPlan.loopCalleeCell a`. -/
theorem metaLoopCapture_run (classify : NeedPlan.CallShape → EvalM PlanRoute) (read : Nat → EvalM CountedResult)
    (view : Nat → EvalM (List NeedSupply.Sourced)) (adapter a k : Nat)
    (cells : List NeedSupply.Sourced) (s s1 s2 : EvalState)
    (hread : (read adapter).runState s = (.ok (.callRef a, k), s1))
    (hview : (view a).runState s1 = (.ok cells, s2)) :
    (metaLoopCapture classify read view adapter).runState s =
      (match (NeedPlan.loopCalleeCell classify a).runState s2 with
       | (.ok c, t) => (.ok (c, cells.map Prod.fst), t)
       | (.error e, t) => (.error e, t)
       | (.incomplete, t) => (.incomplete, t)) := by
  rw [metaLoopCapture_projects, metaLoopCaptureSourced_run classify read view adapter a k cells s s1 s2 hread hview]
  rcases (NeedPlan.loopCalleeCell classify a).runState s2 with ⟨_ | c, t⟩ <;> rfl

/-- **CR-9, with the written slots: the initial state IS the plan's view supply** — every original
    argument cell paired with the slot written for it in the captured call, never re-formed,
    copied or stripped. This is the supply the loop arms hand the first round. -/
theorem state_is_view_supply (classify : NeedPlan.CallShape → EvalM PlanRoute) (read : Nat → EvalM CountedResult)
    (view : Nat → EvalM (List NeedSupply.Sourced)) (adapter a k : Nat)
    (cells : List NeedSupply.Sourced) (s s1 s2 t : EvalState) (step : Nat) (state : List NeedSupply.Sourced)
    (hread : (read adapter).runState s = (.ok (.callRef a, k), s1))
    (hview : (view a).runState s1 = (.ok cells, s2))
    (h : (metaLoopCaptureSourced classify read view adapter).runState s = (.ok (step, state), t)) :
    state = cells := by
  rw [metaLoopCaptureSourced_run classify read view adapter a k cells s s1 s2 hread hview] at h
  rcases hc : (NeedPlan.loopCalleeCell classify a).runState s2 with ⟨_ | c, u⟩ <;> rw [hc] at h <;> cases h
  rfl

/-- **CR-9: the initial state IS the plan's view cells** — the original argument cells, never
    re-formed or copied. -/
theorem state_is_view_cells (classify : NeedPlan.CallShape → EvalM PlanRoute) (read : Nat → EvalM CountedResult)
    (view : Nat → EvalM (List NeedSupply.Sourced)) (adapter a k : Nat)
    (cells : List NeedSupply.Sourced) (s s1 s2 t : EvalState) (step : Nat) (state : List Nat)
    (hread : (read adapter).runState s = (.ok (.callRef a, k), s1))
    (hview : (view a).runState s1 = (.ok cells, s2))
    (h : (metaLoopCapture classify read view adapter).runState s = (.ok (step, state), t)) :
    state = cells.map Prod.fst := by
  rw [metaLoopCapture_run classify read view adapter a k cells s s1 s2 hread hview] at h
  rcases hc : (NeedPlan.loopCalleeCell classify a).runState s2 with ⟨_ | c, u⟩ <;> rw [hc] at h <;> cases h
  rfl

/-- **The production view of a prepared plan**: the initial state is the plan's RECORDED supply —
    the cells the captured call's own VALUE, `Invoke()` and `Arguments` share — and nothing runs. -/
theorem state_of_prepared_plan (sp : NeedSupply.SpreadEval) (classify : NeedPlan.CallShape → EvalM PlanRoute)
    (a : Nat) (s : EvalState)
    (shape : NeedPlan.CallShape) (cell : NeedCell) (r : PlanRoute) (cells : List NeedSupply.Sourced)
    (hs : NeedPlan.shapeAt? s.needs a = some shape) (hc : s.needs[a]? = some cell)
    (hr : cell.route = some r) (hi : r ≠ .intrinsic)
    (hp : cell.plan = .prepared (.ok cells)) :
    (NeedPlan.viewCells sp classify a).runState s = (.ok cells, s) :=
  ArgumentViewLaws.viewCells_prepared sp classify a s shape cell r (.ok cells) hs hc hr hi hp

/-! ## The setup's route decision (owner decision C2-1, 2026-12-10) -/

/-- The setup's deferral decision is a pure read: its outcome is `NeedPlan.loopDefersRouteIn` of the
    entry state, and it writes nothing. -/
theorem loopDefersRoute_run (a : Nat) (s : EvalState) :
    (NeedPlan.loopDefersRoute a).runState s = (.ok (NeedPlan.loopDefersRouteIn s a), s) := rfl

/-- A RECORDED route is never deferred: the setup reuses it (`viewCells`, `calleeCell`). -/
theorem loopDefersRouteIn_recorded (s : EvalState) (a : Nat) (cell : NeedCell) (r : PlanRoute)
    (hc : s.needs[a]? = some cell) (hr : cell.route = some r) :
    NeedPlan.loopDefersRouteIn s a = false := by
  simp [NeedPlan.loopDefersRouteIn, hc, hr]

/-- Only an `.Algorithm` step is ever deferred: a plan whose written callee is no link edge
    `t.Algorithm` (a name, a parameter, another member path, an extension or intrinsic edge) has its
    route established by the setup, so its checks — an intrinsic refusal (D-1A) included — stay
    there. -/
theorem loopDefersRouteIn_not_link (s : EvalState) (a : Nat) (cell : NeedCell) (shape : NeedPlan.CallShape)
    (hc : s.needs[a]? = some cell) (hshape : NeedPlan.ofSuspension? cell.suspension = some shape)
    (hlink : linkEdge? shape.callee = none) :
    NeedPlan.loopDefersRouteIn s a = false := by
  simp only [NeedPlan.loopDefersRouteIn, hc, hshape, hlink]
  split <;> rfl

/-- **C2-1 (owner decision 2026-12-10).** Every UNROUTED `.Algorithm` step selects nothing at the
    setup, WHATEVER ITS RECEIVER — a static declaration, an alias or a parameter alike: its supply does
    not depend on the selection, and the decision reads only the route record and the written callee, so
    the receiver's read, the member's selection and its access check all wait for the iteration that
    first projects the step. -/
theorem loopDefersRouteIn_link (s : EvalState) (a : Nat) (cell : NeedCell) (shape : NeedPlan.CallShape)
    (receiver fallback : Expr)
    (hc : s.needs[a]? = some cell) (hr : cell.route = none)
    (hshape : NeedPlan.ofSuspension? cell.suspension = some shape)
    (hlink : linkEdge? shape.callee = some (receiver, fallback)) :
    NeedPlan.loopDefersRouteIn s a = true := by
  simp [NeedPlan.loopDefersRouteIn, hc, hr, hshape, hlink]

/-- **The step.** The link without a route (`NeedPlan.deferredCalleeCell` along `.algorithm`) when the
    step's supply does not depend on its selection, and otherwise the canonical callee cell
    (`NeedPlan.calleeCell`: the callee a setup's selection established, or the one after the route),
    each from the entry state. -/
theorem loopCalleeCell_run (classify : NeedPlan.CallShape → EvalM PlanRoute) (a : Nat) (s : EvalState) :
    (NeedPlan.loopCalleeCell classify a).runState s =
      if NeedPlan.loopDefersRouteIn s a then (NeedPlan.deferredCalleeCell a .algorithm).runState s
      else (NeedPlan.calleeCell classify a).runState s := by
  simp only [NeedPlan.loopCalleeCell, bind_run, loopDefersRoute_run]
  cases NeedPlan.loopDefersRouteIn s a <;> rfl

/-- **The initial state.** When the step's supply does not depend on its selection, the plan's ONE
    preparation over its written shape — the bundle of the `.Algorithm` route and of the member route
    alike (`NeedPlan.effective` keeps every non-extension shape, `effective_algorithm`); when the setup
    decides the selection itself, `NeedPlan.selectedViewCells` over `select`; and otherwise the view
    (production: the `argumentViewCells` request, `NeedPlan.viewCells`, the route first). -/
theorem loopViewCells_run (sp : NeedSupply.SpreadEval) (select : NeedPlan.CallShape → EvalM PlanRoute)
    (view : Nat → EvalM (List NeedSupply.Sourced)) (a : Nat) (s : EvalState) :
    (NeedPlan.loopViewCells sp select view a).runState s =
      if NeedPlan.loopDefersRouteIn s a then
        (match NeedPlan.shapeAt? s.needs a with
         | some shape => (NeedPlan.prepare sp a shape).runState s
         | none => (.error NeedPlan.metaRefusal, s))
      else if NeedPlan.loopSelectsRouteIn s a then (NeedPlan.selectedViewCells sp select a).runState s
      else (view a).runState s := by
  have hsel : (NeedPlan.loopSelectsRoute a).runState s = (.ok (NeedPlan.loopSelectsRouteIn s a), s) := rfl
  simp only [NeedPlan.loopViewCells, bind_run, loopDefersRoute_run]
  cases NeedPlan.loopDefersRouteIn s a
  · simp only [Bool.false_eq_true, ite_false, bind_run, hsel]
    cases NeedPlan.loopSelectsRouteIn s a <;> rfl
  · simp only [ite_true, bind_run, get_run]
    cases NeedPlan.shapeAt? s.needs a <;> rfl

/-- The deferred bundle is the `.Algorithm` route's (and every non-extension route's): `effective`
    keeps the written shape. -/
theorem effective_algorithm (shape : NeedPlan.CallShape) : NeedPlan.effective shape .algorithm = shape := rfl

/-- With the route recorded, the setup is exactly the route-first setup: the view and the step are
    `view` (production: the `argumentViewCells` request, `viewCells`) and `calleeCell`; the setup
    selects nothing itself. -/
theorem loop_setup_of_recorded_route (sp : NeedSupply.SpreadEval) (select : NeedPlan.CallShape → EvalM PlanRoute)
    (view : Nat → EvalM (List NeedSupply.Sourced))
    (classify : NeedPlan.CallShape → EvalM PlanRoute)
    (a : Nat) (s : EvalState) (cell : NeedCell) (r : PlanRoute)
    (hc : s.needs[a]? = some cell) (hr : cell.route = some r) :
    (NeedPlan.loopViewCells sp select view a).runState s = (view a).runState s ∧
      (NeedPlan.loopCalleeCell classify a).runState s = (NeedPlan.calleeCell classify a).runState s := by
  have h := loopDefersRouteIn_recorded s a cell r hc hr
  have h2 : NeedPlan.loopSelectsRouteIn s a = false := by simp [NeedPlan.loopSelectsRouteIn, hc, hr]
  exact ⟨by rw [loopViewCells_run, h, h2]; rfl, by rw [loopCalleeCell_run, h]; rfl⟩

/-- **CR-13: the step IS the plan's canonical callee cell.** Once recorded, the capture's step is
    that cell and establishing it changes nothing — whether or not the route waits. -/
theorem step_is_recorded_callee_cell (classify : NeedPlan.CallShape → EvalM PlanRoute) (read : Nat → EvalM CountedResult)
    (view : Nat → EvalM (List NeedSupply.Sourced)) (adapter a k c : Nat)
    (cells : List NeedSupply.Sourced) (s s1 s2 : EvalState) (cell : NeedCell)
    (hread : (read adapter).runState s = (.ok (.callRef a, k), s1))
    (hview : (view a).runState s1 = (.ok cells, s2))
    (hc : s2.needs[a]? = some cell) (hcallee : cell.callee = some c) :
    (metaLoopCapture classify read view adapter).runState s = (.ok (c, cells.map Prod.fst), s2) := by
  rw [metaLoopCapture_run classify read view adapter a k cells s s1 s2 hread hview, loopCalleeCell_run]
  cases NeedPlan.loopDefersRouteIn s2 a
  · rw [ite_eq_right (by decide), AlgorithmProjectionLaws.calleeCell_recorded classify a c s2 cell hc hcallee]
  · rw [ite_eq_left rfl, AlgorithmProjectionLaws.deferredCalleeCell_recorded a c .algorithm s2 cell hc hcallee]

/-- Establishing the step is inert: every cell existing after the view keeps its suspension, VALUE
    state, CALLABLE state and plan supply. When the step's supply does not depend on its selection that
    needs no premise (`deferredCalleeCell_inert`: no route is read); otherwise the view established the
    plan's route (META-S3-4, D-4) or, deciding the selection itself, its callee (C2-1), and
    `calleeCell_inert` applies. -/
theorem step_establishment_inert (classify : NeedPlan.CallShape → EvalM PlanRoute) (a : Nat) (s2 : EvalState)
    (hroute : NeedPlan.loopDefersRouteIn s2 a = false →
      ∀ cell, s2.needs[a]? = some cell → cell.callee = none → ∃ r, cell.route = some r) :
    AlgorithmProjectionLaws.HeapCore s2.needs ((NeedPlan.loopCalleeCell classify a).runState s2).2.needs := by
  rw [loopCalleeCell_run]
  cases h : NeedPlan.loopDefersRouteIn s2 a
  · rw [ite_eq_right (by decide)]
    exact AlgorithmProjectionLaws.calleeCell_inert classify a s2 (hroute h)
  · rw [ite_eq_left rfl]
    exact AlgorithmProjectionLaws.deferredCalleeCell_inert a .algorithm s2

/-! ## RP-1: the captured supply before the count -/

/-- **RP-1.** `repeat` runs the captured setup (which prepares the captured supply) first and
    demands and validates the count only from the state the setup left. -/
theorem repeat_setup_order {α : Type} (setup : EvalM α) (count : EvalM Int) (s : EvalState) :
    (metaRepeatSetup setup count).runState s =
      (match setup.runState s with
       | (.ok c, s1) =>
         match count.runState s1 with
         | (.ok n, s2) => (.ok (c, n), s2)
         | (.error e, s2) => (.error e, s2)
         | (.incomplete, s2) => (.incomplete, s2)
       | (.error e, s1) => (.error e, s1)
       | (.incomplete, s1) => (.incomplete, s1)) := by
  simp only [metaRepeatSetup, bind_run]
  rcases setup.runState s with ⟨_ | c, s1⟩
  · rfl
  · simp only [pure_run]
    rcases count.runState s1 with ⟨_ | n, s2⟩ <;> rfl
  · rfl

/-- A failing setup (a captured spread's failure) is the loop's failure: the count is never
    demanded. -/
theorem repeat_setup_failure_skips_count {α : Type} (setup : EvalM α) (count : EvalM Int)
    (s s1 : EvalState) (e : Error) (h : setup.runState s = (.error e, s1)) :
    (metaRepeatSetup setup count).runState s = (.error e, s1) := by
  rw [repeat_setup_order, h]

/-! ## OD-1: zero effective initial state -/

/-- An empty captured supply is the ordinary zero-slot state. -/
theorem zero_state_capture (classify : NeedPlan.CallShape → EvalM PlanRoute) (read : Nat → EvalM CountedResult)
    (view : Nat → EvalM (List NeedSupply.Sourced)) (adapter a k : Nat) (s s1 s2 t : EvalState)
    (step : Nat) (state : List Nat)
    (hread : (read adapter).runState s = (.ok (.callRef a, k), s1))
    (hview : (view a).runState s1 = (.ok [], s2))
    (h : (metaLoopCapture classify read view adapter).runState s = (.ok (step, state), t)) :
    state = [] :=
  state_is_view_cells classify read view adapter a k [] s s1 s2 t step state hread hview h

/-- A completed zero-slot loop is `()`, emitted count 0 (LOOP-07). -/
theorem zero_state_result : loopResultCounted [] = (.sequenceValue [], 0) := by
  simp [loopResultCounted, loopStateResult, Result.normalize, reCountValueBoundary, Result.valueCount]

/-! ## Plain and dot preparation -/

/-- `X.while` prepares the argument bundle of `while(X)`. The run itself is
    `DotFunnel.dot_while_funnel` (the `while` arm via `dot_funnel`, E-17). -/
theorem dot_while_preparation (receiver : Expr) :
    prepareLexicalDotCallArgs receiver none = [receiver] := rfl

/-- `X.repeat(n)` prepares the argument bundle of `repeat(X, n)`. The run itself is
    `DotFunnel.dot_repeat_funnel` (the `repeat` arm via `dot_funnel`, E-17). -/
theorem dot_repeat_preparation (receiver count : Expr) :
    prepareLexicalDotCallArgs receiver (some [count]) = [receiver, count] := rfl

end KatLang.MetaLoopLaws
