import KatLangArityLaws.HeapInsertionAlgorithmExecution

open KatLang KatLang.HeapInsertion

/-!
# Guards: the `.Algorithm` execution under the heap insertion (ledger E-18.11)

`HeapInsertionAlgorithmExecution.lean` proves the `.Algorithm` route's execution premise
(`HeapInsertionConsumerBodies.AlgorithmExecutionAt`) at every cell other than the plan cell. It needs no premise at
the plan cell once that cell has been demanded. These kernel guards run the VALUE demand body (`evalStep` over the
oracle `orcA`) from a production state and run the SHIFTED demand from that state's embedding. The insertion has one
cell at base 1 and plan cell 0 (`HeapInsertionPendingCandidates.Witness.insertionAt`). The plan cell 0 is the
demanded `R.Algorithm(7)` (`evaluating`), cell 1 is the written `G(1)` and cell 2 is the written `x.Algorithm(8)`,
whose parameter receiver `x` holds a reference to a plan. The oracle reads that parameter from the environment, so
its answer is shifted on the plan side. Its dispatch returns the origin it receives (`originTag`) and the positions
of its cells.

* AT A CELL OTHER THAN THE PLAN CELL (`sim_executeAlgorithm`). With `x` naming the plan cell 1, cell 2's demand
  supplies the callee link (3), the receiver cell (4), cell 1's callee (5) and the argument (6). The outcomes are
  related and the final state is `embed` of production's (`fresh_*`). With the link, its receiver and a completed
  receiver VALUE naming plan 1 already recorded, the origin is cell 1's callee, shifted on the plan side
  (`recorded_*`, `recorded_origin_away`).
* THE PLAN CELL (`algorithmExecutionReached_of`). Its demand is a cycle on both sides (`plan_cycle_*`).
* RECEIVER SAFETY IS NECESSARY. If `x` names the plan cell 0, production supplies the plan's callee link while the plan
  side reads the one `embed` recorded. The outcomes and the states are unrelated (`valsafe_*`).
  An arbitrary production heap can return a protected reference from a memo (`unrestricted_safety_refuted`).
* `OriginAway` IS NECESSARY. The reached receiver VALUE read through `x` names plan 1 (`origin_receiver_away`). The completed
  receiver memo names the plan cell 0, so the dispatch's origin reads the plan cell's callee record. Production has
  none and the plan side has `embed`'s. The outcomes are unrelated (`origin_*`). This is the gap that remains as
  `OriginAt`.
* THE RESTRICTED FRAME CLAUSE (`WriteClosed.frame`). A frame write that keeps a cell's suspension and callee can
  still resuspend the demanded plan cell. `Unsuspended` does not survive it (`resuspend_*`).
-/

namespace KatLang.HeapInsertionAlgorithmExecutionGuards

open KatLang.HeapInsertionAlgorithmExecution (CalleeReceiverAwayAt OriginAway)
open KatLang.UnrecordedSites (Unsuspended ValSafe)
open KatLang.EvaluatorCore (production_completes_iff)

def alg : Algorithm := .builtin .countBuiltin

/-- The origin a dispatch receives, as a list prefix. -/
def originTag : CalleeOrigin → List Result
  | .cell c => [.deferred c]
  | _ => []

/-- The oracle: constant values and route reads (every link edge takes the `.Algorithm` route), a parameter read from
    the environment, a CALLABLE for every cell, and a dispatch that returns its origin and the positions of its
    cells. -/
def orcA : EvalRec := fun c =>
  match c with
  | .evalSuppliedAt .. => (pure (.atom 5, 1) : EvalM CountedResult)
  | .demandNeedRecursive _ => (pure (.atom 1, 1) : EvalM CountedResult)
  | .resolveDotReceiver? .. => (pure none : EvalM (Option Algorithm))
  | .algorithmIntrinsicRoute .. => (pure true : EvalM Bool)
  | .resolveCalleeAlg .. => (pure alg : EvalM Algorithm)
  | .needPlanNormalizeCallee callee _ => (pure callee : EvalM Algorithm)
  | .evalSupplySpread .. => (pure (.items []) : EvalM SpreadSupply)
  | .evalCounted _ _ env => (pure ((lookupAssoc "x" env).getD (.atom 0), 1) : EvalM CountedResult)
  | .projectNeedCallable _ => (pure (some alg) : EvalM (Option Algorithm))
  | .evalSuppliedCallCounted origin _ cells _ _ _ =>
      (pure (.listValue (originTag origin ++ cells.map fun c => .deferred c.1), 1) : EvalM CountedResult)
  | _ => EvalM.error .badArity

def ι : Insertion := KatLang.HeapInsertionPendingCandidates.Witness.insertionAt 1

def linkEdge : Expr := .dotMember (.resolve "R") "Algorithm" (.resolve "Algorithm") none
def linkEdgeX : Expr := .dotMember (.param "x") "Algorithm" (.resolve "Algorithm") none

/-- The plan cell, demanded. -/
def planDemanded : NeedCell :=
  { suspension := .expression (.call linkEdge [.num 7]) EvalCtx.empty [], state := .evaluating }
def gPlan : NeedCell := { suspension := .expression (.call (.resolve "G") [.num 1]) EvalCtx.empty [] }
def env (p : Nat) : ValEnv := [("x", .callRef p)]
/-- The written `x.Algorithm(8)` with `x` naming the plan `p`. -/
def algCell (p : Nat) : NeedCell := { suspension := .expression (.call linkEdgeX [.num 8]) EvalCtx.empty (env p) }

def sFresh (p : Nat) : EvalState := { needs := #[planDemanded, gPlan, algCell p] }

def recordedLink : NeedCell :=
  { suspension := .expression linkEdgeX EvalCtx.empty (env 1), invocation := .link, receiver := some 4 }

/-- Cell 2's callee link 3 with its receiver 4 recorded; the receiver's VALUE references the plan `q`. -/
def sRecorded (q : Nat) : EvalState :=
  { needs := #[planDemanded, gPlan, { algCell 1 with callee := some 3 }, recordedLink,
      { suspension := .expression (.param "x") EvalCtx.empty (env 1), state := .completed (.ok (.callRef q, 1)) }] }

/-- The first position a dispatch result lists. -/
def firstPos : EvalOutcome CountedResult → Nat
  | .ok (.listValue (.deferred c :: _), _) => c
  | _ => 0

def prod (a : Nat) (s : EvalState) : EvalOutcome CountedResult × EvalState :=
  (evalStep orcA (.demandNeedRecursive a)).runState s
def plan (a : Nat) (s : EvalState) : EvalOutcome CountedResult × EvalState :=
  (evalStep orcA (shiftCall ι.site (.demandNeedRecursive a))).runState (embed ι s)

/-! ## At a cell other than the plan cell -/

theorem fresh_outcome : (prod 2 (sFresh 1)).1 = .ok (.listValue [.deferred 6], 1) ∧
    (plan 2 (sFresh 1)).1 = .ok (.listValue [.deferred 7], 1) := ⟨rfl, rfl⟩
theorem fresh_related : (plan 2 (sFresh 1)).1 = EvalOutcome.map (shiftCounted ι.site) (prod 2 (sFresh 1)).1 := by rfl
theorem fresh_state : (plan 2 (sFresh 1)).2 = embed ι (prod 2 (sFresh 1)).2 := by rfl
theorem fresh_appends : (prod 2 (sFresh 1)).2.needs.size = 3 + 4 := by rfl

/-- The origin is cell 1's callee 5 (shifted: 6), recorded during the callee phase. -/
theorem recorded_outcome : (prod 2 (sRecorded 1)).1 = .ok (.listValue [.deferred 5, .deferred 6], 1) ∧
    (plan 2 (sRecorded 1)).1 = .ok (.listValue [.deferred 6, .deferred 7], 1) := ⟨rfl, rfl⟩
theorem recorded_state : (plan 2 (sRecorded 1)).2 = embed ι (prod 2 (sRecorded 1)).2 := by rfl
/-- At the run's final state (the callee phase's records are not rewritten after it) the link resolves to plan 1. -/
theorem recorded_origin_away : OriginAway ι.plan 2 (prod 2 (sRecorded 1)).2 := fun h =>
  absurd (congrArg (fun o : Option Nat => o.getD 0) h) (by decide)

/-! ## The plan cell -/

theorem plan_cycle_outcome :
    (prod 0 (sFresh 1)).1 = .error .demandCycle ∧ (plan 0 (sFresh 1)).1 = .error .demandCycle := ⟨rfl, rfl⟩
theorem plan_cycle_state : (plan 0 (sFresh 1)).2 = embed ι (prod 0 (sFresh 1)).2 := by rfl

/-! ## Receiver safety at the reached read -/

theorem valsafe_outcome : (prod 2 (sFresh 0)).1 = .ok (.listValue [.deferred 6], 1) ∧
    (plan 2 (sFresh 0)).1 = .ok (.listValue [.deferred 6], 1) := ⟨rfl, rfl⟩
theorem valsafe_unrelated : (plan 2 (sFresh 0)).1 ≠ EvalOutcome.map (shiftCounted ι.site) (prod 2 (sFresh 0)).1 ∧
    (plan 2 (sFresh 0)).2.needs.size = 7 ∧ (embed ι (prod 2 (sFresh 0)).2).needs.size = 8 :=
  ⟨fun h => absurd (congrArg firstPos h) (by decide), rfl, rfl⟩

/-- The production operation can return an arbitrary heap's memo. A safety premise for all of its entries is
    impossible, even though a particular receiver read can be safe. -/
theorem unrestricted_safety_refuted :
    ¬ ValSafe (· ≠ (0 : Nat)) Prod.fst (evalUnbounded (.demandNeedRecursive 0)) := by
  intro hsafe
  let s : EvalState := { needs := #[{ planDemanded with state := .completed (.ok (.callRef 0, 1)) }] }
  have hr : (evalUnbounded (.demandNeedRecursive 0)).runState s = (.ok (.callRef 0, 1), s) :=
    ((production_completes_iff (.demandNeedRecursive 0) s _).2 ⟨1, rfl, fun h => nomatch h⟩).1
  exact hsafe s _ s hr 0 rfl rfl

/-! ## `OriginAway` is necessary -/

/-- The callee phase reads the environment's reference to plan 1, even when dispatch later reads the memo for 0. -/
theorem origin_receiver_away : CalleeReceiverAwayAt ι.plan orcA 2 (sRecorded 0) := by
  intro l t hcallee
  have hc : (NeedPlan.calleeCell orcA.planRoute.classify 2).runState (sRecorded 0) = (.ok 3, sRecorded 0) := rfl
  rw [hc] at hcallee
  cases hcallee
  intro r t link v u hreceiver hlink hvalue
  have hr : (NeedLink.receiverCell 3).runState (sRecorded 0) = (.ok 4, sRecorded 0) := rfl
  rw [hr] at hreceiver
  cases hreceiver
  have hl : (sRecorded 0).needs[3]? = some recordedLink := rfl
  rw [hl] at hlink
  cases hlink
  have hv : (EvalBody.plannedReceiverValue orcA recordedLink 4).runState (sRecorded 0) =
      (.ok (.callRef 1), sRecorded 0) := rfl
  rw [hv] at hvalue
  cases hvalue
  intro p hp
  cases hp
  decide

/-- The plan side's dispatch receives the origin `.cell 1`, the callee `embed` recorded at the plan cell. -/
theorem origin_outcome : (prod 2 (sRecorded 0)).1 = .ok (.listValue [.deferred 6], 1) ∧
    (plan 2 (sRecorded 0)).1 = .ok (.listValue [.deferred 1, .deferred 7], 1) := ⟨rfl, rfl⟩
theorem origin_unrelated : (plan 2 (sRecorded 0)).1 ≠ EvalOutcome.map (shiftCounted ι.site) (prod 2 (sRecorded 0)).1 :=
  fun h => absurd (congrArg firstPos h) (by decide)
theorem origin_toward : ¬ OriginAway ι.plan 2 (prod 2 (sRecorded 0)).2 := fun h => h rfl

/-! ## The restricted frame clause -/

def resuspend (c : NeedCell) : NeedCell := { c with state := .suspended }

theorem resuspend_keeps : ∀ c, (resuspend c).suspension = c.suspension ∧ (resuspend c).callee = c.callee :=
  fun _ => ⟨rfl, rfl⟩
theorem resuspend_demanded : Unsuspended 0 (sFresh 1).needs := ⟨planDemanded, rfl, fun h => by cases h⟩
theorem resuspend_undemanded : ¬ Unsuspended 0 ((sFresh 1).needs.modify 0 resuspend) := by
  rintro ⟨c, hc, hst⟩
  have h : ((sFresh 1).needs.modify 0 resuspend)[0]? = some (resuspend planDemanded) := rfl
  rw [h] at hc
  cases hc
  exact hst rfl

/-! ## Axiom footprints -/

/-- info: 'KatLang.HeapInsertionAlgorithmExecution.sim_plannedLinkCallable' depends on axioms: [propext, Classical.choice, Quot.sound] -/
#guard_msgs (whitespace := lax) in #print axioms KatLang.HeapInsertionAlgorithmExecution.sim_plannedLinkCallable

/-- info: 'KatLang.HeapInsertionAlgorithmExecution.algorithmExecutionAt_of' depends on axioms: [propext, Classical.choice, Quot.sound] -/
#guard_msgs (whitespace := lax) in #print axioms KatLang.HeapInsertionAlgorithmExecution.algorithmExecutionAt_of

/-- info: 'KatLang.HeapInsertionAlgorithmExecution.algorithmExecutionReached_of' depends on axioms: [propext, Classical.choice, Quot.sound] -/
#guard_msgs (whitespace := lax) in #print axioms KatLang.HeapInsertionAlgorithmExecution.algorithmExecutionReached_of

/-- info: 'KatLang.HeapInsertionAlgorithmExecution.consumer_after_bodies_demanded' depends on axioms: [propext, Classical.choice, Quot.sound] -/
#guard_msgs (whitespace := lax) in #print axioms KatLang.HeapInsertionAlgorithmExecution.consumer_after_bodies_demanded

/-- info: 'KatLang.HeapInsertionAlgorithmExecution.consumer_after_bodies_born_demanded' depends on axioms: [propext, Classical.choice, Quot.sound] -/
#guard_msgs (whitespace := lax) in #print axioms KatLang.HeapInsertionAlgorithmExecution.consumer_after_bodies_born_demanded

/-- info: 'KatLang.HeapInsertionAlgorithmExecutionGuards.fresh_state' depends on axioms: [propext, Classical.choice, Quot.sound] -/
#guard_msgs (whitespace := lax) in #print axioms KatLang.HeapInsertionAlgorithmExecutionGuards.fresh_state

/-- info: 'KatLang.HeapInsertionAlgorithmExecutionGuards.origin_unrelated' depends on axioms: [propext, Classical.choice, Quot.sound] -/
#guard_msgs (whitespace := lax) in #print axioms KatLang.HeapInsertionAlgorithmExecutionGuards.origin_unrelated

end KatLang.HeapInsertionAlgorithmExecutionGuards
