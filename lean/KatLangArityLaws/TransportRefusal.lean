import KatLangArityLaws.AlgorithmProjection

open KatLang KatLang.CallPlan

/-!
# Only a successful transport is recorded (owner decision of 2026-12-06, Option A)

A plan's callee record (`NeedCell.callee`, CR-13) and a link's receiver record (`NeedCell.receiver`,
CR-15) only ever hold a SUCCESSFULLY supplied cell. `NeedPlan.calleeCell` and `NeedLink.receiverCell`
write the record after their supplier (`NeedPlan.supplyCallee`, `NeedLink.supplyReceiver`) has
returned, and a supplier fails only as the ONE supply's refusal of an UNAVAILABLE parameter, in the
state it started from (`supplyCallee_heap_core`, `supplyReceiver_heap_core`). So an establishment
either fails in the state it started from — nothing recorded — or records the supplied cell
(`calleeCell_records_only_success`, `receiverCell_records_only_success`). In particular a refused
PARAMETER callee or receiver (EXPORTED-DETACHED: `capturedParameterActivation?` refuses the name)
goes back to the establishing operation's caller and leaves the plan or link unrecorded
(`calleeCell_parameter_refused`, `receiverCell_parameter_refused`); a later establishment, from a
state where the parameter is available, transports the parameter's ORIGINAL cell and records it
(`calleeCell_parameter_transport`, `receiverCell_parameter_transport`), and every observation after
that returns the record (`calleeCell_recorded`, `receiverCell_recorded`).

C#: `Evaluator.InvocationPlan.CalleeCell` / `PublishCalleeCell` and `Evaluator.LinkSuspension.Receiver` /
`PublishReceiver` publish only a successful transport, first writer wins, and return a refused one to
its own caller unpublished. Lean's state monad is sequential: the identity of the first published
cell under contention and a racing refusal are C# obligations of the compare-and-set publication,
pinned by `SuccessfulTransportPublicationTests`; this module states the sequential rule.
-/

namespace KatLang.AlgorithmProjectionLaws

/-- With plan `a`'s route recorded and callable, establishing its callee either FAILS in the state it
    started from — no callee record, so a later establishment supplies again — or succeeds and records
    the supplied cell. -/
theorem calleeCell_records_only_success (classify : NeedPlan.CallShape → EvalM PlanRoute)
    (a : Nat) (s : EvalState) (cell : NeedCell) (shape : NeedPlan.CallShape) (r : PlanRoute)
    (hc : s.needs[a]? = some cell) (h : cell.callee = none)
    (hshape : NeedPlan.ofSuspension? cell.suspension = some shape) (hr : cell.route = some r)
    (hi : r ≠ .intrinsic) :
    (∃ e, (NeedPlan.supplyCallee (NeedPlan.effective shape r) r).runState s = (.error e, s) ∧
      (NeedPlan.calleeCell classify a).runState s = (.error e, s)) ∨
    ∃ c t u d, (NeedPlan.supplyCallee (NeedPlan.effective shape r) r).runState s = (.ok c, t) ∧
      (NeedPlan.calleeCell classify a).runState s = (.ok c, u) ∧
      u.needs[a]? = some d ∧ d.callee = some c := by
  rw [calleeCell_establishes classify a s cell shape r hc h hshape hr hi]
  rcases supplyCallee_heap_core (NeedPlan.effective shape r) r s with ⟨e, he⟩ | ⟨c, t, hok, hcore⟩
  · exact .inl ⟨e, he, by rw [he]⟩
  · obtain ⟨old, hold, _⟩ := hcore a cell hc
    exact .inr ⟨c, t, _, { old with callee := some c }, hok, by rw [hok],
      by simp [Array.getElem?_modify, hold], rfl⟩

/-- A PARAMETER callee that is unavailable where the plan was captured refuses the establishment with
    the lookup's own error, in the state it started from: the plan stays unrecorded. -/
theorem calleeCell_parameter_refused (classify : NeedPlan.CallShape → EvalM PlanRoute)
    (a : Nat) (name : Ident) (s : EvalState) (cell : NeedCell)
    (shape : NeedPlan.CallShape) (r : PlanRoute) (e : Error)
    (hc : s.needs[a]? = some cell) (h : cell.callee = none)
    (hshape : NeedPlan.ofSuspension? cell.suspension = some shape) (hr : cell.route = some r)
    (hi : r ≠ .intrinsic)
    (hcallee : (NeedPlan.effective shape r).callee = .param name)
    (hrefused : (capturedParameterActivation? name shape.caller).runState s = (.error e, s)) :
    (NeedPlan.calleeCell classify a).runState s = (.error e, s) := by
  rw [calleeCell_establishes classify a s cell shape r hc h hshape hr hi,
    supplyCallee_not_link (NeedPlan.effective shape r) r (by rw [hcallee]; rfl),
    effective_caller, effective_values, hcallee,
    KatLang.NeedControl.Allocation.supply_param_refused name shape.caller shape.values s e hrefused]

/-- Establishing link `a`'s receiver either FAILS in the state it started from — no receiver record,
    so a later establishment supplies again — or succeeds and records the supplied cell. -/
theorem receiverCell_records_only_success (a : Nat) (s : EvalState) (cell : NeedCell)
    (source receiver fallback : Expr) (caller : EvalCtx) (values : ValEnv)
    (hc : s.needs[a]? = some cell) (h : cell.receiver = none)
    (hsusp : cell.suspension = .expression source caller values)
    (hlink : linkEdge? source = some (receiver, fallback)) :
    (∃ e, (NeedLink.supplyReceiver cell.invocation source receiver caller values).runState s = (.error e, s) ∧
      (NeedLink.receiverCell a).runState s = (.error e, s)) ∨
    ∃ r t u d, (NeedLink.supplyReceiver cell.invocation source receiver caller values).runState s = (.ok r, t) ∧
      (NeedLink.receiverCell a).runState s = (.ok r, u) ∧
      u.needs[a]? = some d ∧ d.receiver = some r := by
  rw [receiverCell_establishes a s cell source receiver fallback caller values hc h hsusp hlink]
  rcases supplyReceiver_heap_core cell.invocation source receiver caller values s with
    ⟨e, he⟩ | ⟨r, t, hok, _, hkeep⟩
  · exact .inl ⟨e, he, by rw [he]⟩
  · exact .inr ⟨r, t, _, { cell with receiver := some r }, hok, by rw [hok],
      by simp [Array.getElem?_modify, hkeep a cell hc], rfl⟩

/-- A PARAMETER receiver that is unavailable in the link's caller context refuses the establishment
    with the lookup's own error, in the state it started from: the link stays unrecorded. -/
theorem receiverCell_parameter_refused (a : Nat) (name : Ident) (s : EvalState) (cell : NeedCell)
    (source fallback : Expr) (caller : EvalCtx) (values : ValEnv) (e : Error)
    (hc : s.needs[a]? = some cell) (h : cell.receiver = none)
    (hsusp : cell.suspension = .expression source caller values)
    (hlink : linkEdge? source = some (.param name, fallback))
    (hrefused : (capturedParameterActivation? name caller).runState s = (.error e, s)) :
    (NeedLink.receiverCell a).runState s = (.error e, s) := by
  rw [receiverCell_establishes_ordinary a s cell source (.param name) fallback caller values hc h hsusp hlink
      (keepsInvocationReceiver_param cell.invocation name),
    KatLang.NeedControl.Allocation.supply_param_refused name caller values s e hrefused]

/-- **Parameter receiver transport** (the receiver counterpart of `calleeCell_parameter_transport`): a
    link over a PARAMETER bound to the supplied cell `p` records `p` itself as its receiver — the
    parameter's existing cell, never a replacement; nothing is allocated. -/
theorem receiverCell_parameter_transport (a p : Nat) (name : Ident) (s t : EvalState) (cell : NeedCell)
    (source fallback : Expr) (caller : EvalCtx) (values : ValEnv) (activation : Option ParameterActivation)
    (hc : s.needs[a]? = some cell) (h : cell.receiver = none)
    (hsusp : cell.suspension = .expression source caller values)
    (hlink : linkEdge? source = some (.param name, fallback))
    (hact : (capturedParameterActivation? name caller).runState s = (.ok activation, t))
    (hfind : lookupAssoc name (activation.map ParameterActivation.needs |>.getD caller.needEnv) = some p) :
    (NeedLink.receiverCell a).runState s =
      (.ok p, { t with needs := t.needs.modify a (fun cell => { cell with receiver := some p }) }) := by
  rw [receiverCell_establishes_ordinary a s cell source (.param name) fallback caller values hc h hsusp hlink
      (keepsInvocationReceiver_param cell.invocation name),
    KatLang.NeedControl.Allocation.supply_param_transports name caller values s t activation p hact hfind]

end KatLang.AlgorithmProjectionLaws
