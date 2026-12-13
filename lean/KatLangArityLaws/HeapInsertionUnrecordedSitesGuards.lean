import KatLangArityLaws.HeapInsertionUnrecordedSites
import KatLangArityLaws.PlanRouteBridgeGuards

open KatLang KatLang.CallPlan KatLang.EvaluatorCore

/-!
# Guards for the value-level `Unrecorded` obligation (ledger E-18.11)

`HeapInsertionUnrecordedSites.lean` proves that a production run keeps the plan cell unrecorded from a state
in which that cell has been demanded, as long as the run meets no HAZARD: a request that decodes the plan's
reference from its argument, or whose answer a decode site reads as that reference. This module shows on
concrete states that each exclusion is needed and that the hazards are reachable.

* **§ 1, hostile answers (kernel-proved).** `hostile` changes no state, answers every VALUE read
  (`demandNeedRecursive`, `evalCounted`, `referenceReceiverValue`) with the reference of cell 0, and fails
  every other request with an ordinary error in its entry state. Each decode site then records the callee
  of cell 0, which is `evaluating`: the link channels (`NeedLink.decodeCallee`), the planned callee read
  (`EvalBody.plannedLinkCallable`), the `.Algorithm` callee (`algorithmCalleeOf`), and the loop setup
  (`metaLoopCaptureSourced` at the arguments `applyBuiltinCounted` passes). So no statement over arbitrary
  recursive answers holds, and the evaluating mark does not protect a cell from a decoded reference.
* **§ 1, arguments.** `algorithmOfValue` and `Invoke` (`invokeCallReferenceValue`) record at the cell their
  argument names, even an `evaluating` one; `Invoke` executes the plan without consulting its VALUE state.
* **§ 1, the evaluating mark.** The VALUE demand of an `.algorithm`-route cell records its own callee when the
  cell is `suspended` and writes nothing when it is `evaluating` (`demandCycle`): this is the exclusion
  `Unsuspended` supplies, and the reason the theorem needs it.
* **§ 2, reachability (compiled evaluator).** The public run reaches the plan still suspended through
  `first(R.Arguments)` (a direct VALUE demand) and `Capture(R.Arguments*).Invoke()` (an invocation).
  At the demand flight of the self-observation witness
  (`PlanRouteBridgeGuards.SelfObservation`), from the flight state where the plan cell is `evaluating` and
  unrecorded, the production evaluation of the written call records the plan cell's callee, and the replay at
  the plan's hazards stops: `Capture(R.Arguments*)` returns the plan cell's own reference. A named property with
  that body also returns the reference through `referenceReceiverValue`. On the controls
  the same replay completes and the plan cell stays unrecorded, as
  `production_unrecorded` states.
* **§ 3**, the axiom footprints of the principal theorems.
-/

namespace KatLang.UnrecordedSitesGuards

open KatLang.UnrecordedSites
open KatLang.BreakpointReplay (openBreakAt openRunStops)

/-! ## 1. Hostile answers, arguments and the evaluating mark (kernel) -/

/-- An answer that changes no state: every VALUE read a decode site makes returns the reference of cell 0;
    the receiver probe finds no algorithm; an argument view is empty; every other request fails with an
    ordinary error in its entry state. -/
def hostile : EvalRec := fun c =>
  match c with
  | .demandNeedRecursive _ => (pure (Result.callRef 0, 1) : EvalM CountedResult)
  | .evalCounted _ _ _ => (pure (Result.callRef 0, 1) : EvalM CountedResult)
  | .referenceReceiverValue _ _ _ _ => (pure (Result.callRef 0) : EvalM Result)
  | .resolveDotReceiver? _ _ => (pure none : EvalM (Option Algorithm))
  | .argumentViewCells _ => (pure [] : EvalM (List NeedSupply.Sourced))
  | _ => EvalM.error .demandCycle

def ctx0 : EvalCtx := { callStack := [] }

/-- Cell 0: the written invocation `F(1)` on the call route, unrecorded, in VALUE state `st`. -/
def callPlan (st : NeedState) : NeedCell :=
  { suspension := .expression (.call (.resolve "F") [.num 1]) ctx0 [], route := some .call, state := st }

/-- Cell 1: a link whose recorded receiver cell is cell 0. -/
def link : NeedCell := { suspension := .ready (.atom 0, 1), receiver := some 0 }

def linkHeap (st : NeedState) : EvalState := { needs := #[callPlan st, link] }

/-- Cell 0: the written invocation `3.Algorithm(0)` on the `.algorithm` route, unrecorded, in state `st`. -/
def algPlan (st : NeedState) : NeedCell :=
  { suspension := .expression (.dotMember (.num 3) "Algorithm" (.resolve "Algorithm") (some [.num 0])) ctx0 [],
    route := some .algorithm, state := st }

def algHeap (st : NeedState) : EvalState := { needs := #[algPlan st] }

def calleeAt (a : Nat) (s : EvalState) : Option Nat := (s.needs[a]?).bind NeedCell.callee

/-- The entry states: the plan cell 0 is demanded (`evaluating`) and unrecorded. -/
theorem linkHeap_unsuspended : Unsuspended 0 (linkHeap .evaluating).needs := ⟨_, rfl, by intro h; cases h⟩
theorem algHeap_unsuspended : Unsuspended 0 (algHeap .evaluating).needs := ⟨_, rfl, by intro h; cases h⟩
theorem linkHeap_unrecorded : calleeAt 0 (linkHeap .evaluating) = none := rfl
theorem algHeap_unrecorded : calleeAt 0 (algHeap .evaluating) = none := rfl

/-- **THE LINK CHANNELS** (`NeedLink.decodeCallee`): the receiver cell's VALUE names cell 0, which gets a
    callee record although it is `evaluating`. -/
theorem linkCallable_records :
    calleeAt 0 ((evalStep hostile (.linkCallable 1)).runState (linkHeap .evaluating)).2 = some 2 := rfl

theorem linkValue_records :
    calleeAt 0 ((evalStep hostile (.linkValue 1)).runState (linkHeap .evaluating)).2 = some 2 := rfl

/-- **THE PLANNED CALLEE READ** (`EvalBody.plannedLinkCallable`, the production route's `project`): the
    retained receiver cell's VALUE names cell 0. -/
theorem plannedLinkCallable_records :
    calleeAt 0 ((EvalBody.plannedLinkCallable hostile 1).runState (linkHeap .evaluating)).2 = some 2 := rfl

/-- **THE `.Algorithm` CALLEE** (`algorithmCalleeOf`): the invocation receiver read names cell 0. -/
theorem algorithmCalleeOf_records :
    calleeAt 0 ((evalStep hostile (.algorithmCalleeOf (.num 3) ctx0 [])).runState (linkHeap .evaluating)).2 =
      some 2 := rfl

/-- **THE LOOP SETUP** at the arguments `applyBuiltinCounted` passes: the adapter's VALUE names cell 0. -/
theorem loopSetup_records :
    calleeAt 0 ((metaLoopCaptureSourced hostile.planRoute.classify hostile.demandNeedRecursive
      hostile.argumentViewCells 1).runState (linkHeap .evaluating)).2 = some 2 := rfl

/-- **THE `.Algorithm` INTRINSIC'S ARGUMENT** names cell 0. -/
theorem algorithmOfValue_records :
    calleeAt 0 ((evalStep hostile (.algorithmOfValue (.callRef 0) none ctx0 [])).runState
      (linkHeap .evaluating)).2 = some 2 := rfl

/-- **`Invoke`'s ARGUMENT** names cell 0, an `evaluating` `.algorithm`-route plan: `NeedPlan.invoke` executes it
    and records its callee. The VALUE state is not consulted, so `Unsuspended` cannot replace the argument
    exclusion. -/
theorem invoke_records_evaluating :
    calleeAt 0 ((evalStep hostile (.invokeCallReferenceValue (.callRef 0))).runState (algHeap .evaluating)).2 =
      some 1 := rfl

/-- **THE EVALUATING MARK.** The VALUE demand of a `suspended` `.algorithm`-route cell executes its plan and
    records its callee; the same demand of the `evaluating` cell is `demandCycle` and writes nothing. -/
theorem demand_suspended_records :
    calleeAt 0 ((evalStep hostile (.demandNeedRecursive 0)).runState (algHeap .suspended)).2 = some 1 := rfl

theorem demand_evaluating_inert :
    (evalStep hostile (.demandNeedRecursive 0)).runState (algHeap .evaluating) =
      (.error .demandCycle, algHeap .evaluating) := rfl

/-- A safe answer: the same reads name cell 2 instead, a second plan cell. -/
def elsewhere : EvalRec := fun c =>
  match c with
  | .demandNeedRecursive _ => (pure (Result.callRef 2, 1) : EvalM CountedResult)
  | _ => EvalM.error .demandCycle

def twoPlans : EvalState := { needs := #[callPlan .evaluating, link, callPlan .suspended] }

/-- **THE PERMISSION IS PER ADDRESS.** Under a safe answer the link records at cell 2, the cell the answer names,
    and cell 0 stays unrecorded and `evaluating`. -/
theorem linkCallable_elsewhere :
    calleeAt 2 ((evalStep elsewhere (.linkCallable 1)).runState twoPlans).2 = some 3 ∧
      calleeAt 0 ((evalStep elsewhere (.linkCallable 1)).runState twoPlans).2 = none ∧
      ((((evalStep elsewhere (.linkCallable 1)).runState twoPlans).2.needs[0]?).map NeedCell.state) =
        some .evaluating := ⟨rfl, rfl, rfl⟩

/-! ## 2. Reachability: the self-observation flight and its controls (compiled evaluator) -/

open KatLang.PlanConservativityGuards (reached cellOf flight program argsOf firstOf invokeE addE)
open KatLang.PlanRouteBridgeGuards.SelfObservation (declsFor witnessDot witnessGrouped controlPlain
  controlPlainGrouped controlPure R selfRef effectfulReceiver tickE)
open KatLang.InvocationRouteGuards (algoCall)

/-- A named receiver takes the `referenceReceiverValue` branch of the dot intrinsic. -/
def witnessNamed : Expr :=
  algoCall effectfulReceiver [addE (algoCall (.resolve "Self") [.num 7]) tickE]

def namedDecls : List (Ident × Algorithm) :=
  declsFor witnessNamed ++ [("Self", alg [] [] [] [selfRef])]

/-- The flight of the reached cell holding `plan` (the state `PlanRouteBridgeGuards.SelfObservation.sides`
    compares from): the plan cell's address, the flight state, in which the cell is `evaluating`, and the
    production request of the written call. -/
def flightOf (plan : Expr) (decls : List (Ident × Algorithm) := declsFor plan) :
    Option (Nat × EvalState × EvalCall) :=
  match reached decls with
  | none => none
  | some s =>
    match cellOf s plan with
    | none => none
    | some a =>
      match s.needs[a]?, flight s a with
      | some { suspension := .expression e caller values, state := .suspended, plan := .unprepared,
               route := none, callee := none, .. }, some (_, .algorithm, x) =>
        some (a, x, .evalCounted e caller values)
      | _, _ => none

/-- The plan cell is `evaluating` and unrecorded at the flight. -/
def demandedUnrecorded (a : Nat) (x : EvalState) : Bool :=
  (match x.needs[a]? with
   | some { state := .evaluating, .. } => true
   | _ => false) && (calleeAt a x).isNone

/-- **THE HAZARD IS REACHED.** Production completes, records the plan cell's callee, and its replay at the plan's
    hazards stops. -/
def hazardReached (plan : Expr) (decls : List (Ident × Algorithm) := declsFor plan) : Bool :=
  match flightOf plan decls with
  | some (a, x, c) =>
    demandedUnrecorded a x &&
      !((evalFuel initialFuel c).runState x).1.isIncomplete &&
      (calleeAt a ((evalUnbounded c).runState x).2).isSome &&
      !hazardFreeAtB a initialFuel c x
  | none => false

/-- **THE THEOREM'S CASE.** The replay at the plan's hazards completes (`hazardFree_of_hazardFreeAtB`), and
    production leaves the plan cell unrecorded (`production_unrecorded`). -/
def hazardFreeKept (plan : Expr) : Bool :=
  match flightOf plan with
  | some (a, x, c) =>
    demandedUnrecorded a x &&
      hazardFreeAtB a initialFuel c x &&
      (calleeAt a ((evalUnbounded c).runState x).2).isNone
  | none => false

#guard hazardReached witnessDot
#guard hazardReached witnessGrouped
#guard hazardReached controlPure
#guard hazardReached witnessNamed namedDecls
#guard hazardFreeKept controlPlain
#guard hazardFreeKept controlPlainGrouped
-- The two deciders disagree on every flight: neither is vacuous.
#guard !hazardFreeKept witnessDot && !hazardReached controlPlain

/-- The replay stops at a selected kind of hazard while the ordinary run completes at the same fuel. -/
def stopsAtKind (plan : Expr) (stop : Nat → EvalCall → EvalState → Bool)
    (decls : List (Ident × Algorithm) := declsFor plan) : Bool :=
  match flightOf plan decls with
  | some (a, x, c) =>
    !((evalFuel initialFuel c).runState x).1.isIncomplete &&
      ((openBreakAt (stop a) initialFuel c).runState x).1.isIncomplete
  | none => false

-- The spread transports the original supplied cell. Capture's META binder makes its adapter,
-- and the parameter VALUE demand reads that adapter. The computed receiver returns its reference
-- through evalCounted. The named receiver additionally returns it through referenceReceiverValue.
#guard stopsAtKind witnessDot (fun a c _ => decodesArgB a c)
#guard stopsAtKind witnessGrouped (fun a c _ => decodesArgB a c)
#guard stopsAtKind witnessDot (fun a c s => match c with
  | .demandNeedRecursive _ => answerNamesB a c s
  | _ => false)
#guard stopsAtKind witnessDot (fun a c s => match c with
  | .evalCounted .. => answerNamesB a c s
  | _ => false)
#guard stopsAtKind witnessNamed (fun a c s => match c with
  | .referenceReceiverValue .. => answerNamesB a c s
  | _ => false) namedDecls

/-- Recognize the written plan at a public request where it is still suspended and unrecorded. -/
def suspendedPlanAt (plan : Expr) (a : Nat) (s : EvalState) : Bool :=
  match s.needs[a]? with
  | some { suspension := .expression e _ _, state := .suspended, callee := none, .. } =>
    reprStr e == reprStr plan
  | _ => false

def firstDemandsPlan (plan : Expr) : Option Bool :=
  openRunStops (program (declsFor plan) [firstOf (argsOf R)]) fun c s =>
    match c with
    | .demandNeedRecursive a => suspendedPlanAt plan a s
    | _ => false

def invokeEntersSuspended (plan : Expr) : Option Bool :=
  openRunStops (program (declsFor plan) [invokeE selfRef]) fun c s =>
    match c with
    | .invokeCallReferenceValue (.callRef a) => suspendedPlanAt plan a s
    | _ => false

#guard firstDemandsPlan witnessDot == some true
#guard invokeEntersSuspended witnessDot == some true

/-! ## 3. Axiom footprints -/

/-- info: 'KatLang.UnrecordedSites.evalStep_safe' depends on axioms: [propext, Classical.choice, Quot.sound] -/
#guard_msgs (whitespace := lax) in
#print axioms evalStep_safe

/-- info: 'KatLang.UnrecordedSites.avoiding_protects' depends on axioms: [propext, Classical.choice, Quot.sound] -/
#guard_msgs (whitespace := lax) in
#print axioms avoiding_protects

/-- info: 'KatLang.UnrecordedSites.production_protects' depends on axioms: [propext, Classical.choice, Quot.sound] -/
#guard_msgs (whitespace := lax) in
#print axioms production_protects

/-- info: 'KatLang.UnrecordedSites.production_unrecorded' depends on axioms: [propext, Classical.choice, Quot.sound] -/
#guard_msgs (whitespace := lax) in
#print axioms production_unrecorded

/-- info: 'KatLang.UnrecordedSites.not_hazardFree_of_recorded' depends on axioms: [propext, Classical.choice, Quot.sound] -/
#guard_msgs (whitespace := lax) in
#print axioms not_hazardFree_of_recorded

/-- info: 'KatLang.UnrecordedSites.production_framed' depends on axioms: [propext, Classical.choice, Quot.sound] -/
#guard_msgs (whitespace := lax) in
#print axioms production_framed

/-- info: 'KatLang.UnrecordedSites.keepsOn_unrecorded_tail' depends on axioms: [propext, Classical.choice, Quot.sound] -/
#guard_msgs (whitespace := lax) in
#print axioms keepsOn_unrecorded_tail

/-- info: 'KatLang.UnrecordedSites.receiverRead_unrecorded' depends on axioms: [propext, Classical.choice, Quot.sound] -/
#guard_msgs (whitespace := lax) in
#print axioms receiverRead_unrecorded

/-- info: 'KatLang.UnrecordedSites.unsuspended_of_active' does not depend on any axioms -/
#guard_msgs (whitespace := lax) in
#print axioms unsuspended_of_active

/-- info: 'KatLang.UnrecordedSitesGuards.invoke_records_evaluating' depends on axioms: [propext, Classical.choice, Quot.sound] -/
#guard_msgs (whitespace := lax) in
#print axioms invoke_records_evaluating

end KatLang.UnrecordedSitesGuards
