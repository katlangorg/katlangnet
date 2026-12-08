import KatLangArityLaws.HeapInsertionConsumerBodies

open KatLang KatLang.HeapInsertion

/-!
# Guards: the bodies behind `consumer_after_bind` (ledger E-18.11)

`HeapInsertionConsumerBodies.lean` proves that the argument view's cells, a cell's VALUE demand and `reduce`'s fold
simulate themselves under the heap insertion over recursive answers that do. These kernel guards run evaluator
bodies (`evalStep` over the oracle `orc`) on a call from a production state and on the SHIFTED call from that state's
embedding, with one inserted cell at base 1 and plan cell 0 (`HeapInsertionPendingCandidates.Witness.insertionAt`).
The oracle answers every request without touching the state. Its dispatch returns the positions of the cells it
receives, so a dispatch result shows where the supply was allocated. The positive guards give both outcomes and the
full `embed` state equation by kernel reduction.

* ALLOCATION. The argument view of the written call `F(7, 8*)` prepares its supply once: the written argument's cell
  and a Ready cell for the spread's item, at the shifted addresses on the plan side (`view_*`). A second view reads the
  recorded supply and appends nothing (`view_again_*`).
* DEMAND. The VALUE demand of the same call runs its `.call` route: the callee, the one supply and the one dispatch,
  which receives the shifted cells (`demand_*`). The completed cell's memo answers a second demand, with nothing
  appended (`demand_again_*`). A collector demands its elements and allocates nothing (`collector_*`). The
  ordinary `map` and `filter` allocate and demand applications for a deferred position and a concrete item
  (`map_*`, `filter_*`). The materializer allocates a source, an empty path and its application; the demand shell
  passes the shifted source and path cell addresses to the oracle's dispatch (`materialized_*`).
* CALLBACK IDENTITY. The suffix accessor reads a stage callback directly and an ordinary cell through CALLABLE
  projection (`callback_outcome`, `callback_state`).
* `reduce` over two items appends `2 + 2 * 2` cells on both sides: the empty start, the start application and, per
  item, its Ready element and step application (`reduce_*`; `HeapInsertionConsumerBodies.reduce_appends`).
* THE `.Algorithm` ROUTE AT THE PLAN CELL (`AlgorithmExecution`). Production supplies the plan's callee link and its
  receiver cell. The plan side reads the link `embed` recorded and supplies only the receiver. Both report the same
  refusal, but the final states are not related: the plan side has 4 cells and `embed` of production's has 5
  (`algorithm_*`). Here the plan cell is still `suspended`. A demand of the plan cell while it is `evaluating` is a
  cycle on both sides (`HeapInsertionAlgorithmExecutionGuards.plan_cycle_*`), and a completed cell returns its memo.
-/

namespace KatLang.HeapInsertionConsumerBodiesGuards

open KatLang.HeapInsertionPendingCandidates.Witness (planCell insertionAt)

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
      (pure (.listValue (cells.map fun c => .deferred c.1), 1) : EvalM CountedResult)
  | _ => EvalM.error .badArity

def orc : EvalRec := orcWith false

def ι : Insertion := insertionAt 1

def ready (v : Result) : NeedCell := { suspension := .ready (v, 1) }

/-! ## Allocation: the argument view's supply -/

def callExpr : Expr := .call (.resolve "F") [.num 7, .sequenceSpread (.num 8)]

/-- The plan cell 0 and the written call `F(7, 8*)` at 1. -/
def s1 : EvalState := { needs := #[planCell, { suspension := .expression callExpr EvalCtx.empty [] }] }

def viewProd (s : EvalState) : Except Error (List NeedSupply.Sourced) × EvalState :=
  (evalStep orc (.argumentViewCells 1)).runState s
def viewPlan (s : EvalState) : Except Error (List NeedSupply.Sourced) × EvalState :=
  (evalStep orc (shiftCall ι.site (.argumentViewCells 1))).runState (embed ι s)

theorem view_outcome : (viewProd s1).1 = .ok [(2, some (.num 7)), (3, none)] := by rfl
theorem view_plan_outcome : (viewPlan s1).1 = .ok [(3, some (.num 7)), (4, none)] := by rfl
theorem view_state : (viewPlan s1).2 = embed ι (viewProd s1).2 := by rfl
theorem view_appends : (viewProd s1).2.needs.size = 4 ∧ (viewPlan s1).2.needs.size = 5 := ⟨rfl, rfl⟩

/-- The recorded supply answers a second view; nothing is appended. -/
theorem view_again_outcome : (viewProd (viewProd s1).2).1 = (viewProd s1).1 := by rfl
theorem view_again_plan_outcome : (viewPlan (viewProd s1).2).1 = (viewPlan s1).1 := by rfl
theorem view_again_state : (viewPlan (viewProd s1).2).2 = embed ι (viewProd s1).2 := by rfl

def viewBuiltinProd (b : Builtin) : Except Error CountedResult × EvalState :=
  (evalStep (evalStep orc) (.evalArgumentViewBuiltin b 1)).runState s1
def viewBuiltinPlan (b : Builtin) : Except Error CountedResult × EvalState :=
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

def demandProd (a : Nat) (s : EvalState) : Except Error CountedResult × EvalState :=
  (evalStep orc (.demandNeedRecursive a)).runState s
def demandPlan (a : Nat) (s : EvalState) : Except Error CountedResult × EvalState :=
  (evalStep orc (shiftCall ι.site (.demandNeedRecursive a))).runState (embed ι s)

/-- The `.call` route: the dispatch receives cells 2 and 3, on the plan side 3 and 4. -/
theorem demand_outcome : (demandProd 1 s1).1 = .ok (.listValue [.deferred 2, .deferred 3], 1) := by rfl
theorem demand_plan_outcome : (demandPlan 1 s1).1 = .ok (.listValue [.deferred 3, .deferred 4], 1) := by rfl
theorem demand_state : (demandPlan 1 s1).2 = embed ι (demandProd 1 s1).2 := by rfl
theorem demand_appends : (demandProd 1 s1).2.needs.size = 4 := by rfl

/-- The completed cell's memo answers a second demand; nothing is appended. -/
theorem demand_again_outcome : (demandProd 1 (demandProd 1 s1).2) = ((demandProd 1 s1).1, (demandProd 1 s1).2) := by
  rfl
theorem demand_again_state : (demandPlan 1 (demandProd 1 s1).2).2 = embed ι (demandProd 1 s1).2 := by rfl
theorem demand_again_plan_outcome :
    (demandPlan 1 (demandProd 1 s1).2).1 = .ok (.listValue [.deferred 3, .deferred 4], 1) := by rfl

/-- A collector over cells 1 and 2 at 3. -/
def sCol : EvalState := { needs := #[planCell, ready (.atom 3), ready (.atom 4), { suspension := .collector [1, 2] }] }

theorem collector_outcome : (demandProd 3 sCol).1 = .ok (.listValue [.atom 1, .atom 1], 1) := by rfl
theorem collector_plan_outcome : (demandPlan 3 sCol).1 = (demandProd 3 sCol).1 := by rfl
theorem collector_state : (demandPlan 3 sCol).2 = embed ι (demandProd 3 sCol).2 := by rfl
theorem collector_appends : (demandProd 3 sCol).2.needs.size = 4 := by rfl

/-! ## Demand of the applications allocated by ordinary collection operations -/

def items : List Result := [.deferred 1, .atom 9]
def mapProd := (LazyList.mapItems (2, none) EvalCtx.empty [] items).runState sCol
def mapPlan := (LazyList.mapItems (3, none) EvalCtx.empty [] (items.map (shiftResult ι.site))).runState (embed ι sCol)

/-- Two step applications and one Ready item; demanding the second application appends nothing. -/
theorem map_appends : mapProd.2.needs.size = 4 + 3 ∧ mapPlan.2.needs.size = 5 + 3 := ⟨rfl, rfl⟩
theorem map_outcomes : mapProd.1 = .ok (.listValue [.deferred 4, .deferred 6]) ∧
    mapPlan.1 = .ok (.listValue [.deferred 5, .deferred 7]) := ⟨rfl, rfl⟩
theorem map_demand_outcomes : (demandProd 6 mapProd.2).1 = .ok (.listValue [.deferred 5, .deferred 2], 1) ∧
    (demandPlan 6 mapProd.2).1 = .ok (.listValue [.deferred 6, .deferred 3], 1) := ⟨rfl, rfl⟩
theorem map_states : mapPlan.2 = embed ι mapProd.2 ∧
    (demandPlan 6 mapProd.2).2 = embed ι (demandProd 6 mapProd.2).2 ∧
    (demandProd 6 mapProd.2).2.needs.size = mapProd.2.needs.size := ⟨rfl, rfl, rfl⟩

def filterProd := (LazyList.filterItems (2, none) EvalCtx.empty [] items).runState sCol
def filterPlan :=
  (LazyList.filterItems (3, none) EvalCtx.empty [] (items.map (shiftResult ι.site))).runState (embed ι sCol)

/-- An empty source, a marker and verdict per item, and one Ready item; demanding the first verdict appends nothing. -/
theorem filter_appends : filterProd.2.needs.size = 4 + 6 ∧ filterPlan.2.needs.size = 5 + 6 := ⟨rfl, rfl⟩
theorem filter_outcomes : filterProd.1 = .ok (.pendingList [(1, 6), (7, 9)]) ∧
    filterPlan.1 = .ok (.pendingList [(2, 7), (8, 10)]) := ⟨rfl, rfl⟩
theorem filter_demand_outcomes :
    (demandProd 6 filterProd.2).1 = .ok (.listValue [.deferred 2, .deferred 1, .deferred 5, .deferred 4, .deferred 5], 1) ∧
    (demandPlan 6 filterProd.2).1 = .ok (.listValue [.deferred 3, .deferred 2, .deferred 6, .deferred 5, .deferred 6], 1) :=
  ⟨rfl, rfl⟩
theorem filter_states : filterPlan.2 = embed ι filterProd.2 ∧
    (demandPlan 6 filterProd.2).2 = embed ι (demandProd 6 filterProd.2).2 ∧
    (demandProd 6 filterProd.2).2.needs.size = filterProd.2.needs.size := ⟨rfl, rfl, rfl⟩

def materializedProd :=
  (materializeVia (evalStep orc).demandNeedRecursive (.listValue [.deferred 1])).runState sCol
def materializedPlan :=
  (materializeVia (evalStep orc).demandNeedRecursive (.listValue [.deferred 2])).runState (embed ι sCol)

theorem materialized_outcomes : materializedProd.1 = .ok (.listValue [.deferred 4, .deferred 5]) ∧
    materializedPlan.1 = .ok (.listValue [.deferred 5, .deferred 6]) := ⟨rfl, rfl⟩
theorem materialized_state : materializedPlan.2 = embed ι materializedProd.2 := by rfl
theorem materialized_appends : materializedProd.2.needs.size = 4 + 3 ∧ materializedPlan.2.needs.size = 5 + 3 :=
  ⟨rfl, rfl⟩

/-! ## The `reduce` step's callback identity -/

def directAlg : Algorithm := .builtin .lastBuiltin
def callbackHeap : EvalState :=
  let callback : NeedCell :=
    { suspension := .expression (.algorithmExpr directAlg) EvalCtx.empty [], invocation := .stageCallback }
  { needs := sCol.needs.push callback }

def callbackCall (address : Nat) : EvalCall :=
  .expectPreparedSequenceBuiltinAlgorithmSuffixArg .reduceBuiltin
    ((sequenceBuiltinMetadata? .reduceBuiltin).getD {}).suffixArgs
    [.needAlgorithm address, .deferred { value? := some (.atom 0) }] 0
def callbackProd (address : Nat) : Except Error Algorithm × EvalState :=
  (evalStep orc (callbackCall address)).runState callbackHeap
def callbackPlan (address : Nat) : Except Error Algorithm × EvalState :=
  (evalStep orc (shiftCall ι.site (callbackCall address))).runState (embed ι callbackHeap)

theorem callback_outcome : (callbackProd 4).1 = .ok directAlg ∧ (callbackPlan 4).1 = .ok directAlg ∧
    (callbackProd 2).1 = .ok alg ∧ (callbackPlan 2).1 = .ok alg := ⟨rfl, rfl, rfl, rfl⟩
theorem callback_state : (callbackProd 4).2 = callbackHeap ∧ (callbackPlan 4).2 = embed ι callbackHeap ∧
    (callbackProd 2).2 = callbackHeap ∧ (callbackPlan 2).2 = embed ι callbackHeap := ⟨rfl, rfl, rfl, rfl⟩

/-! ## `reduce` -/

def reduceCall : EvalCall := .evalReduceCounted [(.atom 1, 1), (.deferred 1, 1)] alg (2, none) EvalCtx.empty []

def reduceProd : Except Error CountedResult × EvalState := (evalStep orc reduceCall).runState sCol
def reducePlan : Except Error CountedResult × EvalState :=
  (evalStep orc (shiftCall ι.site reduceCall)).runState (embed ι sCol)

theorem reduce_outcome : reduceProd.1 = .ok (.atom 1, 1) ∧ reducePlan.1 = .ok (.atom 1, 1) := ⟨rfl, rfl⟩
theorem reduce_state : reducePlan.2 = embed ι reduceProd.2 := by rfl
theorem reduce_appends : reduceProd.2.needs.size = 4 + (2 + 2 * 2) ∧ reducePlan.2.needs.size = 5 + (2 + 2 * 2) :=
  ⟨rfl, rfl⟩

/-! ## The `.Algorithm` route at the plan cell -/

def linkEdge : Expr := .dotMember (.resolve "R") "Algorithm" (.resolve "Algorithm") none

/-- The plan cell 0 holds the written `R.Algorithm(7)`; cell 1 holds `3`. -/
def sAlg : EvalState :=
  { needs := #[{ suspension := .expression (.call linkEdge [.num 7]) EvalCtx.empty [] }, ready (.atom 3)] }

/-- The plan side's inserted cell is the plan's callee link, as `embed` records it. -/
def ιAlg : Insertion :=
  { base := 1, cells := [{ suspension := .expression linkEdge EvalCtx.empty [], invocation := .link }], plan := 0 }

def algProd : Except Error CountedResult × EvalState := (evalStep (orcWith true) (.demandNeedRecursive 0)).runState sAlg
def algPlan : Except Error CountedResult × EvalState :=
  (evalStep (orcWith true) (shiftCall ιAlg.site (.demandNeedRecursive 0))).runState (embed ιAlg sAlg)

theorem algorithm_outcome : algPlan.1 = algProd.1 := by rfl
theorem algorithm_refused :
    (match algProd.1 with | .error _ => true | .ok _ => false) = true ∧ algProd.1.isIncomplete = false := ⟨rfl, rfl⟩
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

/-- info: 'KatLang.HeapInsertionConsumerBodies.reduce_appends' depends on axioms: [propext, Quot.sound] -/
#guard_msgs (whitespace := lax) in #print axioms KatLang.HeapInsertionConsumerBodies.reduce_appends

/-- info: 'KatLang.HeapInsertionConsumerBodiesGuards.demand_state' depends on axioms: [propext, Classical.choice, Quot.sound] -/
#guard_msgs (whitespace := lax) in #print axioms KatLang.HeapInsertionConsumerBodiesGuards.demand_state

/-- info: 'KatLang.HeapInsertionConsumerBodiesGuards.algorithm_unrelated' depends on axioms: [propext, Classical.choice, Quot.sound] -/
#guard_msgs (whitespace := lax) in #print axioms KatLang.HeapInsertionConsumerBodiesGuards.algorithm_unrelated

end KatLang.HeapInsertionConsumerBodiesGuards
