import Proofs.Formation

/-! A demanded nested call runs the ordinary invocation plan over its own prepared empty supply. -/

namespace RustM2

open KatLang katlang_kernel

namespace Execution.Invocation

variable (w : Invocation)

def leaf := Expr.call w.fn []
def delayed := NeedSuspension.expression w.leaf w.caller []
def shape : NeedPlan.CallShape := { callee := w.fn, args := [], caller := w.caller, values := [] }

def recordRoute (a : Nat) (s : EvalState) :=
  revise s a (fun c => { c with route := some .call })

def preparing (a : Nat) (s : EvalState) :=
  revise s a (fun c => { c with plan := .preparing })

def prepared (a : Nat) (s : EvalState) :=
  revise s a (fun c => { c with plan := .prepared (.ok []) })

def planned (a : Nat) (s : EvalState) :=
  prepared a (preparing a (recordRoute a (beginRead s a)))

def inFlight : NeedCell := { suspension := w.delayed, state := .evaluating }
def routed : NeedCell := { w.inFlight with route := some .call }
def inPlan : NeedCell := { w.routed with plan := .preparing }
def inCall : NeedCell := { w.inPlan with plan := .prepared (.ok []) }

theorem plan_normal (s : EvalState) :
    (productionPlanRoute.normalize w.callee w.caller).runState s = (.ok w.callee,s) := by
  apply production_ok (.needPlanNormalizeCallee w.callee w.caller)
  rfl

variable {w} {s t : EvalState} {a : Nat} {p : Option evaluation.Item}

theorem route_recorded (cell : s.needs[a]? = some w.inFlight) :
    (NeedPlan.routeOf productionPlanRoute.classify a w.shape).runState s =
      (.ok .call,recordRoute a s) := by
  have getState : (get : EvalM EvalState).runState s = (.ok s,s) := rfl
  have classify : (productionPlanRoute.classify w.shape).runState s = (.ok .call,s) := rfl
  rw [NeedPlan.routeOf,bind_value getState]
  simp only [cell,inFlight]
  rw [bind_value classify,bind_value getState]
  simp only [cell,inFlight]
  rfl

theorem prepared_supply (cell : s.needs[a]? = some w.routed) :
    (NeedPlan.prepare productionPlanRoute.spread a w.shape).runState s =
      (.ok [],prepared a (preparing a s)) := by
  have getState : (get : EvalM EvalState).runState s = (.ok s,s) := rfl
  rw [NeedPlan.prepare,bind_value getState]
  simp only [cell,routed,inFlight]
  rfl

theorem plan_marks (cell : s.needs[a]? = some { suspension := w.delayed }) :
    Tracks s (planned a s) a [] ∧ (planned a s).needs[a]? = some w.inCall := by
  have b : (beginRead s a).needs[a]? = some w.inFlight := started cell
  have r : (recordRoute a (beginRead s a)).needs[a]? = some w.routed := revised _ b
  have p : (preparing a (recordRoute a (beginRead s a))).needs[a]? = some w.inPlan := revised _ r
  have one : Tracks (beginRead s a) (recordRoute a (beginRead s a)) a [] :=
    revision_trace _ b rfl (.inl rfl)
  have two : Tracks (recordRoute a (beginRead s a))
      (preparing a (recordRoute a (beginRead s a))) a [] := revision_trace _ r rfl (.inl rfl)
  have three : Tracks (preparing a (recordRoute a (beginRead s a)))
      (planned a s) a [] := revision_trace _ p rfl (.inl rfl)
  exact ⟨(((starting cell).trans one).trans two).trans three,revised _ p⟩

theorem coherent_plan (h : Coherent w p s) (a : Nat) : Coherent w p (planned a s) :=
  ⟨h.aliases,h.tick,h.active,h.cache⟩

def perform (w : Invocation) (a : Nat) : EvalM CountedResult := do
  let normal ← productionPlanRoute.normalize w.callee w.caller
  let supplied ← NeedPlan.prepare productionPlanRoute.spread a w.shape
  productionPlanRoute.dispatch w.written normal supplied w.caller [] w.id

theorem perform_eq (cell : s.needs[a]? = some w.routed) :
    (w.perform a).runState s =
      (w.dispatch w.written []).runState (prepared a (preparing a s)) := by
  rw [perform,bind_value (w.plan_normal s),bind_value (prepared_supply cell)]
  rfl

theorem along (w : Invocation) (a : Nat) (s : EvalState) :
    (NeedPlan.executeAlong productionPlanRoute a w.shape .call).runState s =
      (withCtx w.frame (w.perform a) >>= fun x => pure (reCountValueBoundary x)).runState s := by
  rw [NeedPlan.executeAlong]
  have target : (NeedPlan.calleeAlong productionPlanRoute a
      (NeedPlan.effective w.shape .call) .call).runState s = (.ok w.callee,s) := w.resolve_callee s
  have title : (NeedPlan.dispatchName a (NeedPlan.effective w.shape .call) .call).runState s =
      (.ok w.id,s) := by
    change ((.ok (openExprName w.fn) : EvalOutcome String),s) = _
    rw [show openExprName w.fn = w.id from openExprName.eq_1 _]
  have origin : (NeedPlan.dispatchOrigin a (NeedPlan.effective w.shape .call) .call).runState s =
      (.ok w.written,s) := rfl
  rw [bind_value (context_ok _ target),bind_value title,bind_value origin]
  rfl

theorem inspect_eq (cell : s.needs[a]? = some { suspension := w.delayed }) :
    (inspect a w.delayed).runState (beginRead s a) =
      (withCtx w.frame (w.perform a) >>= fun x => pure (reCountValueBoundary x)).runState
        (recordRoute a (beginRead s a)) := by
  have route := route_recorded (w := w) (started cell)
  change (withCtx w.frame (NeedPlan.routeOf productionPlanRoute.classify a w.shape) >>= _).runState _ = _
  rw [bind_value (context_ok _ route)]
  exact along w a _

theorem planned_ok (cell : s.needs[a]? = some { suspension := w.delayed })
    (h : (w.dispatch w.written []).runState (planned a s) =
      (.ok (counted (item w.zeroItem)),t)) :
    (inspect a w.delayed).runState (beginRead s a) = (.ok (counted (item w.zeroItem)),t) := by
  have r : (recordRoute a (beginRead s a)).needs[a]? = some w.routed := revised _ (started cell)
  rw [inspect_eq cell,bind_value (context_ok _ ((perform_eq r).trans h))]
  rfl

theorem planned_error (cell : s.needs[a]? = some { suspension := w.delayed })
    (h : (w.dispatch w.written []).runState (planned a s) = (.error (w.outerFailure 0),t)) :
    (inspect a w.delayed).runState (beginRead s a) = (.error w.innerFailure,t) := by
  have r : (recordRoute a (beginRead s a)).needs[a]? = some w.routed := revised _ (started cell)
  rw [inspect_eq cell]
  exact bind_failure (context_error _ ((perform_eq r).trans h)) _

end Execution.Invocation
end RustM2
