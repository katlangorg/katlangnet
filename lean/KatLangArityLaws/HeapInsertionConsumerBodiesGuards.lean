import KatLangArityLaws.HeapInsertionConsumerBodies

open KatLang KatLang.HeapInsertion

/-!
# Guards: the bodies behind `consumer_after_bind` (ledger E-18.11)

`HeapInsertionConsumerBodies.lean` proves that the argument view's cells, a cell's VALUE demand and `reduce`'s fold
simulate themselves under the heap insertion over recursive answers that do. These kernel guards run evaluator
bodies (`evalStep` over the oracle `orc`) on a call from a production state and on the SHIFTED call from that state's
embedding, with one inserted cell at base 1 and plan cell 0 (`HeapInsertionControls.Witness.insertionAt`).
The oracle answers every request without touching the state. Its dispatch returns the positions of the cells it
receives, so a dispatch result shows where the supply was allocated. The positive guards give both outcomes and the
full `embed` state equation by kernel reduction.

* ALLOCATION. The argument view of the written call `F(7, 8*)` prepares its supply once: the written argument's cell
  and a Ready cell for the spread's item, at the shifted addresses on the plan side (`view_*`). A second view reads the
  recorded supply and appends nothing (`view_again_*`).
* DEMAND. The VALUE demand of the same call runs its `.call` route: the callee, the one supply and the one dispatch,
  which receives the shifted cells (`demand_*`). The completed cell's memo answers a second demand, with nothing
  appended (demand_again_*). A collector demands its elements. The stage guards check order and the full shifted outcome.
* THE STEP CALLBACK. The suffix accessor reads the callback's cell through its CALLABLE projection
  (`callback_outcome`, `callback_state`).
* `reduce` over two items carries the shifted initial view into a nested result containing both items.
  The oracle leaves the heap unchanged (`reduce_outcome`, `reduce_state`, `sim_evalReduceCounted`).
* THE `.Algorithm` ROUTE AT THE PLAN CELL (`AlgorithmExecution`). Production supplies the plan's callee link and its
  receiver cell. The plan side reads the link `embed` recorded and supplies only the receiver. Both report the same
  refusal, but the final states are not related: the plan side has 4 cells and `embed` of production's has 5
  (`algorithm_*`). Here the plan cell is still `suspended`. A demand of the plan cell while it is `evaluating` is a
  cycle on both sides (`HeapInsertionAlgorithmExecutionGuards.plan_cycle_*`), and a completed cell returns its memo.
-/

namespace KatLang.HeapInsertionConsumerBodiesGuards

open KatLang.HeapInsertionControls.Witness (planCell insertionAt)

def alg : Algorithm := .builtin .countBuiltin

/-- The oracle: constant values, route reads, a spread of one item `9`, a CALLABLE projection that recognizes the
    Ready `4` cell, and a dispatch that returns the positions of its cells. -/
def orcWith (algRoute : Bool) : EvalRec := fun c =>
  match c with
  | .evalSuppliedAt .. => (pure (.atom 5, 1) : EvalM CountedResult)
  | .demandNeedRecursive _ => (pure (.atom 1, 1) : EvalM CountedResult)
  | .resolveDotReceiver? .. => (pure none : EvalM (Option Algorithm))
  | .algorithmIntrinsicRoute .. => (pure algRoute : EvalM Bool)
  | .resolveCalleeAlg .. => (pure alg : EvalM Algorithm)
  | .needPlanNormalizeCallee callee _ => (pure callee : EvalM Algorithm)
  | .evalSupplySpread .. => (pure (.items [.atom 9]) : EvalM SpreadSupply)
  | .projectNeedCallable address => (do
      match (← get).needs[address]?.map NeedCell.suspension with
      | some (.ready (.atom 4, _)) => pure (some alg)
      | _ => pure none : EvalM (Option Algorithm))
  | .evalSuppliedCallCounted _ _ cells _ _ _ =>
      (pure (.listValue (cells.map fun c => .callRef c.1), 1) : EvalM CountedResult)
  | .evalResolvedCallbackCallCounted _ args _ _ _ =>
      (pure (.listValue (args.map Prod.fst), 1) : EvalM CountedResult)
  | _ => EvalM.error .badArity

def orc : EvalRec := orcWith false

def ι : Insertion := insertionAt 1

def ready (v : Result) : NeedCell := { suspension := .ready (v, 1) }

/-! ## Allocation: the argument view's supply -/

def callExpr : Expr := .call (.resolve "F") [.num 7, .sequenceSpread (.num 8)]

/-- The plan cell 0 and the written call `F(7, 8*)` at 1. -/
def s1 : EvalState := { needs := #[planCell, { suspension := .expression callExpr EvalCtx.empty [] }] }

def viewProd (s : EvalState) : EvalOutcome (List NeedSupply.Sourced) × EvalState :=
  (evalStep orc (.argumentViewCells 1)).runState s
def viewPlan (s : EvalState) : EvalOutcome (List NeedSupply.Sourced) × EvalState :=
  (evalStep orc (shiftCall ι.site (.argumentViewCells 1))).runState (embed ι s)

theorem view_outcome : (viewProd s1).1 = .ok [(2, some (.num 7)), (3, none)] := by rfl
theorem view_plan_outcome : (viewPlan s1).1 = .ok [(3, some (.num 7)), (4, none)] := by rfl
theorem view_state : (viewPlan s1).2 = embed ι (viewProd s1).2 := by rfl
theorem view_appends : (viewProd s1).2.needs.size = 4 ∧ (viewPlan s1).2.needs.size = 5 := ⟨rfl, rfl⟩

/-- The recorded supply answers a second view; nothing is appended. -/
theorem view_again_outcome : (viewProd (viewProd s1).2).1 = (viewProd s1).1 := by rfl
theorem view_again_plan_outcome : (viewPlan (viewProd s1).2).1 = (viewPlan s1).1 := by rfl
theorem view_again_state : (viewPlan (viewProd s1).2).2 = embed ι (viewProd s1).2 := by rfl

def viewBuiltinProd (b : Builtin) : EvalOutcome CountedResult × EvalState :=
  (evalStep (evalStep orc) (.evalArgumentViewBuiltin b 1)).runState s1
def viewBuiltinPlan (b : Builtin) : EvalOutcome CountedResult × EvalState :=
  (evalStep (evalStep orc) (shiftCall ι.site (.evalArgumentViewBuiltin b 1))).runState (embed ι s1)

theorem view_builtin_outcomes :
    (viewBuiltinProd .countBuiltin).1 = .ok (.atom 2, 1) ∧ (viewBuiltinPlan .countBuiltin).1 = .ok (.atom 2, 1) ∧
    (viewBuiltinProd .firstBuiltin).1 = .ok (.atom 5, 1) ∧ (viewBuiltinPlan .firstBuiltin).1 = .ok (.atom 5, 1) ∧
    (viewBuiltinProd .lastBuiltin).1 = .ok (.atom 9, 1) ∧ (viewBuiltinPlan .lastBuiltin).1 = .ok (.atom 9, 1) :=
  ⟨rfl, rfl, rfl, rfl, rfl, rfl⟩

theorem view_builtin_states :
    (viewBuiltinPlan .countBuiltin).2 = embed ι (viewBuiltinProd .countBuiltin).2 ∧
    (viewBuiltinPlan .firstBuiltin).2 = embed ι (viewBuiltinProd .firstBuiltin).2 ∧
    (viewBuiltinPlan .lastBuiltin).2 = embed ι (viewBuiltinProd .lastBuiltin).2 := ⟨rfl, rfl, rfl⟩

/-! ## Demand -/

def demandProd (a : Nat) (s : EvalState) : EvalOutcome CountedResult × EvalState :=
  (evalStep orc (.demandNeedRecursive a)).runState s
def demandPlan (a : Nat) (s : EvalState) : EvalOutcome CountedResult × EvalState :=
  (evalStep orc (shiftCall ι.site (.demandNeedRecursive a))).runState (embed ι s)

/-- The `.call` route: the dispatch receives cells 2 and 3, on the plan side 3 and 4. -/
theorem demand_outcome : (demandProd 1 s1).1 = .ok (.listValue [.callRef 2, .callRef 3], 1) := by rfl
theorem demand_plan_outcome : (demandPlan 1 s1).1 = .ok (.listValue [.callRef 3, .callRef 4], 1) := by rfl
theorem demand_state : (demandPlan 1 s1).2 = embed ι (demandProd 1 s1).2 := by rfl
theorem demand_appends : (demandProd 1 s1).2.needs.size = 4 := by rfl

/-- The completed cell's memo answers a second demand; nothing is appended. -/
theorem demand_again_outcome : (demandProd 1 (demandProd 1 s1).2) = ((demandProd 1 s1).1, (demandProd 1 s1).2) := by
  rfl
theorem demand_again_state : (demandPlan 1 (demandProd 1 s1).2).2 = embed ι (demandProd 1 s1).2 := by rfl
theorem demand_again_plan_outcome :
    (demandPlan 1 (demandProd 1 s1).2).1 = .ok (.listValue [.callRef 3, .callRef 4], 1) := by rfl

/-- A collector over cells 1 and 2 at 3. -/
def sCol : EvalState := { needs := #[planCell, ready (.atom 3), ready (.atom 4), { suspension := .collector [1, 2] }] }

theorem collector_outcome : (demandProd 3 sCol).1 = .ok (.listValue [.atom 1, .atom 1], 1) := by rfl
theorem collector_plan_outcome : (demandPlan 3 sCol).1 = (demandProd 3 sCol).1 := by rfl
theorem collector_state : (demandPlan 3 sCol).2 = embed ι (demandProd 3 sCol).2 := by rfl
theorem collector_appends : (demandProd 3 sCol).2.needs.size = 4 := by rfl

/-! ## Complete stages transport opaque values and preserve their order -/

def items : List CountedResult := [(.callRef 1, 1), (.atom 9, 1)]
def stageOracle : EvalRec := fun c =>
  match c with
  | .evalResolvedCallbackCallCounted .. => (pure (.bool true, 1) : EvalM CountedResult)
  | _ => EvalM.error .badArity

def mapped : EvalCall := .evalMapCounted items alg EvalCtx.empty []
def filtered : EvalCall := .evalFilterCounted 0 items alg EvalCtx.empty []

theorem map_outcomes :
    (evalStep stageOracle mapped).runState sCol = (.ok (.listValue [.bool true, .bool true], 1), sCol) ∧
    (evalStep stageOracle (shiftCall ι.site mapped)).runState (embed ι sCol) =
      (.ok (.listValue [.bool true, .bool true], 1), embed ι sCol) := ⟨rfl, rfl⟩

theorem filter_outcomes :
    (evalStep stageOracle filtered).runState sCol = (.ok (.listValue [.callRef 1, .atom 9], 1), sCol) ∧
    (evalStep stageOracle (shiftCall ι.site filtered)).runState (embed ι sCol) =
      (.ok (.listValue [.callRef 2, .atom 9], 1), embed ι sCol) := ⟨rfl, rfl⟩

/-! ## The `reduce` step's callback -/

def callbackCall (address : Nat) : EvalCall :=
  .expectPreparedSequenceBuiltinAlgorithmSuffixArg .reduceBuiltin
    ((sequenceBuiltinMetadata? .reduceBuiltin).getD {}).suffixArgs
    [.needAlgorithm address, .value (.atom 0)] 0
def callbackProd (address : Nat) : EvalOutcome Algorithm × EvalState :=
  (evalStep orc (callbackCall address)).runState sCol
def callbackPlan (address : Nat) : EvalOutcome Algorithm × EvalState :=
  (evalStep orc (shiftCall ι.site (callbackCall address))).runState (embed ι sCol)

theorem callback_outcome : (callbackProd 2).1 = .ok alg ∧ (callbackPlan 2).1 = .ok alg := ⟨rfl, rfl⟩
theorem callback_state : (callbackProd 2).2 = sCol ∧ (callbackPlan 2).2 = embed ι sCol := ⟨rfl, rfl⟩

/-! ## `reduce` -/

def reduceCall : EvalCall := .evalReduceCounted [(.atom 1, 1), (.callRef 1, 1)] alg (.argView 2) EvalCtx.empty []

def reduceProd : EvalOutcome CountedResult × EvalState := (evalStep orc reduceCall).runState sCol
def reducePlan : EvalOutcome CountedResult × EvalState :=
  (evalStep orc (shiftCall ι.site reduceCall)).runState (embed ι sCol)

theorem reduce_outcome :
    reduceProd.1 = .ok (.listValue [.callRef 1, .listValue [.atom 1, .argView 2]], 1) ∧
    reducePlan.1 = .ok (shiftCounted ι.site (.listValue [.callRef 1, .listValue [.atom 1, .argView 2]], 1)) :=
  ⟨rfl, rfl⟩
theorem reduce_state : reduceProd.2 = sCol ∧ reducePlan.2 = embed ι reduceProd.2 := ⟨rfl, rfl⟩

/-! ## The `.Algorithm` route at the plan cell -/

def linkEdge : Expr := .dotMember (.resolve "R") "Algorithm" (.resolve "Algorithm") none

/-- The plan cell 0 holds the written `R.Algorithm(7)`; cell 1 holds `3`. -/
def sAlg : EvalState :=
  { needs := #[{ suspension := .expression (.call linkEdge [.num 7]) EvalCtx.empty [] }, ready (.atom 3)] }

/-- The plan side's inserted cell is the plan's callee link, as `embed` records it. -/
def ιAlg : Insertion :=
  { base := 1, cells := [{ suspension := .expression linkEdge EvalCtx.empty [], invocation := .link }], plan := 0 }

def algProd : EvalOutcome CountedResult × EvalState := (evalStep (orcWith true) (.demandNeedRecursive 0)).runState sAlg
def algPlan : EvalOutcome CountedResult × EvalState :=
  (evalStep (orcWith true) (shiftCall ιAlg.site (.demandNeedRecursive 0))).runState (embed ιAlg sAlg)

theorem algorithm_outcome : algPlan.1 = algProd.1 := by rfl
theorem algorithm_refused :
    (match algProd.1 with | .error _ => true | .ok _ | .incomplete => false) = true ∧ algProd.1.isIncomplete = false := ⟨rfl, rfl⟩
theorem algorithm_sizes : algProd.2.needs.size = 4 ∧ algPlan.2.needs.size = 4 ∧
    (embed ιAlg algProd.2).needs.size = 5 := ⟨rfl, rfl, rfl⟩
theorem algorithm_unrelated : algPlan.2 ≠ embed ιAlg algProd.2 := fun h => by
  have := congrArg (fun s : EvalState => s.needs.size) h
  exact absurd this (by decide)

/-! ## Axiom footprints -/

/-- info: 'KatLang.HeapInsertionConsumerBodies.answers_bodies' depends on axioms: [propext, Classical.choice, Quot.sound] -/
#guard_msgs (whitespace := lax) in #print axioms KatLang.HeapInsertionConsumerBodies.answers_bodies

/-- info: 'KatLang.HeapInsertionConsumerBodies.consumer_after_bodies_framed' depends on axioms: [propext, Classical.choice, Quot.sound] -/
#guard_msgs (whitespace := lax) in #print axioms KatLang.HeapInsertionConsumerBodies.consumer_after_bodies_framed

/-- info: 'KatLang.HeapInsertionConsumerBodies.sim_evalReduceCounted' depends on axioms: [propext, Classical.choice, Quot.sound] -/
#guard_msgs (whitespace := lax) in #print axioms KatLang.HeapInsertionConsumerBodies.sim_evalReduceCounted

/-- info: 'KatLang.HeapInsertionConsumerBodiesGuards.demand_state' depends on axioms: [propext, Classical.choice, Quot.sound] -/
#guard_msgs (whitespace := lax) in #print axioms KatLang.HeapInsertionConsumerBodiesGuards.demand_state

/-- info: 'KatLang.HeapInsertionConsumerBodiesGuards.algorithm_unrelated' depends on axioms: [propext, Classical.choice, Quot.sound] -/
#guard_msgs (whitespace := lax) in #print axioms KatLang.HeapInsertionConsumerBodiesGuards.algorithm_unrelated

end KatLang.HeapInsertionConsumerBodiesGuards
