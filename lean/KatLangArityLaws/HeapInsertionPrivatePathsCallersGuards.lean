import KatLangArityLaws.HeapInsertionPrivatePathsCallers
import KatLangArityLaws.HeapInsertionPrivatePathsGuards
import KatLangArityLaws.AdmittedSet

open KatLang KatLang.CallPlan KatLang.PlanRouteBridge KatLang.HeapInsertion KatLang.PlanAlgorithmBridge
open KatLang.HeapInsertionPrivatePaths
open KatLang.HeapInsertionPrivatePathsGuards (lst tick eqE nestedEq ctxM forgedProgram refusedMaterializer
  forgedCycleOn observedPaths)
open KatLang.InvocationRouteGuards (algoCall)
open KatLang.PlanConservativityGuards (flight)

/-!
# Executable checks: the materializing callers and the refused `.Algorithm` tail (E-18.11)

`HeapInsertionPrivatePathsCallers` relates equality, `atoms`, `contains`, `distinct` and the run result. It also
discharges the `.Algorithm` bridge's tail premises on receiver values that are no call reference. These guards
check, on concrete runs, the facts those theorems use and where their domain ends:

* § 1 THE REFUSED TAIL. On every kind of value other than a call reference, `.Algorithm` makes the kind
  rejection. The message is the same before and after the shift, and no state changes
  (`algorithmOfValue_refused_run`, `ctail_refused`). Checked from the empty state, from the flight heap of
  `([[tick()]] == [[1]]).Algorithm(0)` and from its plan-side embedding. A call reference is not refused.
* § 2 THE COMPARISON RECEIVER at that flight. Its static resolution answers no algorithm and leaves the state
  (`resolveDotReceiver_comparison`), and its value is `true`. The receiver
  read agrees with the plan side's under the records it leaves: `cread` with no record on entry. From the
  read's exit, the tail is refused on both sides under those records.
* § 3 THE FORGED WITNESS STAYS OUTSIDE. At the flight of `(M([tick()], [k]) == [1]).Algorithm(0)` from `ctxM`,
  the receiver read itself disagrees for `k = 3` (production's cycle against the plan side's Boolean) and
  `k = 5` (the reverse). The outcomes agree for the five tested controls. The two mismatches refute `cread`
  and hence the `needs` of `comparisonReceiver` at those flights. At `k = 5` production's read succeeds, and
  the refused-tail theorem applies to that value. The identified forged program lies outside the public
  admitted set for every integer `k` (`forged_not_admitted`).
* § 4 Axiom audit.
-/

namespace KatLang.HeapInsertionPrivatePathsCallersGuards

/-- The flight of `target.Algorithm(0)` supplied from `c`, and the receiver read there on both sides: production's
    from the flight, the plan side's from its embedding at the receiver-read insertion (no record on entry). -/
structure ReadAt where
  a : Nat
  shape : NeedPlan.CallShape
  x : EvalState
  produced : EvalOutcome Result × EvalState
  planned : EvalOutcome Result × EvalState

def readAt (c : EvalCtx) (target : Expr) : Option ReadAt :=
  let src := algoCall target [.num 0]
  match (supplyNeed src c []).runState EvalState.empty with
  | (.ok a, s) =>
    match flight s a with
    | some (shape, .algorithm, x) =>
      let read := invocationReceiverValue target shape.caller shape.values
      some ⟨a, shape, x, read.runState x,
        read.runState (embed (planInsertion x.needs.size a shape.callee shape.caller shape.values .evaluating) x)⟩
    | _ => none
  | _ => none

def ReadAt.σ (r : ReadAt) : Site := ⟨r.x.needs.size, 2⟩

/-- The receiver-read insertion. -/
def ReadAt.ι (r : ReadAt) : Insertion :=
  planInsertion r.x.needs.size r.a r.shape.callee r.shape.caller r.shape.values .evaluating

/-- The outcome equation of `cread` at the flight with no record on entry. -/
def ReadAt.agrees (r : ReadAt) : Bool :=
  reprStr r.planned.1 == reprStr (shiftOutcome (shiftResult r.σ) r.produced.1)

/-- The refused tail from production's state `so` under records `S`, at the tail insertion `ι`: production's run is
    the kind rejection at `so`, and the plan side's run, on the shifted value from `embedPaths ι S so`, is the same
    rejection at that state. -/
def tailRefused (σ : Site) (ι : Insertion) (S : List PathCell) (so : EvalState) (v : Result)
    (args : OutputBundle) (c : EvalCtx) (env : ValEnv) : Bool :=
  let prod := (algorithmOfValue v (some args) c env).runState so
  let plan := (algorithmOfValue (shiftResult σ v) (some args) c env).runState (embedPaths ι S so)
  reprStr prod.1 ==
      reprStr (EvalOutcome.error (.typeMismatch (algorithmRequiresCallReferenceMessage v)) : EvalOutcome CountedResult) &&
    reprStr plan.1 == reprStr (shiftOutcome (shiftCounted σ) prod.1) &&
    reprStr prod.2 == reprStr so && reprStr plan.2 == reprStr (embedPaths ι S so)

/-! ## 1. The refused tail -/

/-- Every kind of value but a call reference, lazy positions and argument views included. -/
def refusedKinds : List Result :=
  [.atom 2, .str "s", .bool true, .listValue [.atom 1, .bool false], .sequenceValue [], .sequenceValue [.atom 1],
    .argView 0, .deferred 0, .pendingList [(0, 0)]]

-- From the empty state, with no insertion of note.
#guard refusedKinds.all fun v =>
  tailRefused ⟨0, 2⟩ { base := 0, cells := [], plan := 0 } [] EvalState.empty v [] ctxM []

-- The message names the kind, and the shift does not change it.
#guard reprStr ((algorithmOfValue (.bool true) (some []) ctxM []).runState EvalState.empty).1 ==
  reprStr (EvalOutcome.error (.typeMismatch "`Algorithm` requires a call reference, got a Boolean value: true")
    : EvalOutcome CountedResult)
#guard refusedKinds.all fun v =>
  algorithmRequiresCallReferenceMessage (shiftResult ⟨1, 2⟩ v) == algorithmRequiresCallReferenceMessage v

/-- The source flight of `([[tick()]] == [[1]]).Algorithm(0)`. -/
def sourceRead : Option ReadAt := readAt KatLang.PlanRouteBridgeGuards.ctx nestedEq

-- From the flight heap and its plan-side embedding at the tail insertion, with no record and with the records the
-- receiver read leaves.
#guard match sourceRead with
  | some r =>
    let tailSite := fun v => planInsertion r.x.needs.size r.a r.shape.callee r.shape.caller r.shape.values
      (.completed (receiverMemo r.σ (.ok v)))
    refusedKinds.all fun v =>
      tailRefused r.σ (tailSite v) [] r.x v r.shape.args r.shape.caller r.shape.values &&
        tailRefused r.σ (tailSite v) (observedPaths r.produced.2) r.produced.2 v r.shape.args r.shape.caller
          r.shape.values
  | none => false

-- A call reference is not refused: `.Algorithm` decodes it and goes on (here to the plan cell's callee).
#guard match sourceRead with
  | some r =>
    reprStr ((algorithmOfValue (.callRef r.a) (some r.shape.args) r.shape.caller r.shape.values).runState r.x).1 !=
      reprStr (EvalOutcome.error (.typeMismatch (algorithmRequiresCallReferenceMessage (.callRef r.a)))
        : EvalOutcome CountedResult)
  | none => false

/-! ## 2. The comparison receiver at the source flight -/

#guard match sourceRead with
  | some r =>
    -- the static resolution answers no algorithm and leaves the state
    (let head := (evalUnbounded (.resolveDotReceiver? nestedEq r.shape.caller)).runState r.x
     reprStr head.1 == reprStr (EvalOutcome.ok none : EvalOutcome (Option Algorithm)) && reprStr head.2 == reprStr r.x) &&
    -- production's value is a Boolean; the plan side answers it, under the records the read leaves
    reprStr r.produced.1 == reprStr (EvalOutcome.ok (Result.bool true) : EvalOutcome Result) &&
    r.agrees &&
    insertedPathsB r.ι (observedPaths r.produced.2) r.planned.2 r.produced.2 &&
    -- The read grew the empty entry record list. Each observed record names a cell born after entry.
    !(observedPaths r.produced.2).isEmpty &&
    (observedPaths r.produced.2).all (fun path => r.x.needs.size ≤ path.cell)
  | none => false

/-! ## 3. The forged witness stays outside -/

def forged (k : Int) : Expr := eqE (.call (.resolve "M") [lst [tick], lst [.num k]]) (lst [.num 1])

/-- Production's and the plan side's receiver-read outcomes at the forged flight. -/
def forgedRead (k : Int) : Option (EvalOutcome Result × EvalOutcome Result × Bool) :=
  (readAt ctxM (forged k)).map fun r => (r.produced.1, r.planned.1, r.agrees)

def cycleInM : EvalOutcome Result := .error (.withContext "while evaluating call to M" .demandCycle)

-- `k = 3`: production's read reports the cycle, the plan side's completes with the Boolean.
#guard match forgedRead 3 with
  | some (o, p, agrees) => !agrees && reprStr o == reprStr cycleInM &&
      reprStr p == reprStr (EvalOutcome.ok (Result.bool true) : EvalOutcome Result)
  | none => false
-- `k = 5`: the reverse.
#guard match forgedRead 5 with
  | some (o, p, agrees) => !agrees && reprStr p == reprStr cycleInM &&
      reprStr o == reprStr (EvalOutcome.ok (Result.bool true) : EvalOutcome Result)
  | none => false
-- The five controls have equal receiver-read outcomes.
#guard [0, 1, 2, 4, 6].all fun k => match forgedRead k with
  | some (_, _, agrees) => agrees
  | none => false
-- The same two numbers separate the whole runs (`HeapInsertionPrivatePathsGuards.forgedCycleOn`).
#guard forgedCycleOn 3 true && forgedCycleOn 5 false

-- Where production's read completes (`k = 5`), its value is a Boolean and the tail is refused on both sides: the
-- forged flight's disagreement is the receiver read's, not the tail's.
#guard match readAt ctxM (forged 5) with
  | some r =>
    match r.produced.1 with
    | .ok v =>
      tailRefused r.σ (planInsertion r.x.needs.size r.a r.shape.callee r.shape.caller r.shape.values
          (.completed (receiverMemo r.σ (.ok v)))) (observedPaths r.produced.2) r.produced.2 v r.shape.args
        r.shape.caller r.shape.values
    | _ => false
  | none => false

set_option maxRecDepth 8192 in
/-- The identified program contains the internal materializer at its declaration of `M`, for every path
    number. Membership in the public admitted set requires the absence of every internal pipeline step
    (`internalOperationViolation?`), the materializer first. -/
theorem forged_not_admitted (k : Int) : ¬ AdmittedSet.Admitted (AdmittedSet.identified (forgedProgram k)) := by
  intro h
  have held : (AdmittedSet.identified (forgedProgram k)).holdsInternalMaterializer = true := by cbv
  have refused : internalOperationViolation? (AdmittedSet.identified (forgedProgram k)) =
      some (.internalOperation .materializer) :=
    AdmittedSet.internalOperationViolation?_of_materializer held
  have absent := refused.symm.trans h.2.2.1
  cases absent

-- At the public boundary both distinguishing numbers give the exact admission diagnostic.
#guard [3, 5].all fun k => reprStr (runResult (forgedProgram k)) == reprStr refusedMaterializer

/-! ## 4. Axiom audit -/

/-- info: 'KatLang.HeapInsertionPrivatePathsCallers.languageAtoms_shift' depends on axioms: [propext, Quot.sound] -/
#guard_msgs (whitespace := lax) in #print axioms KatLang.HeapInsertionPrivatePathsCallers.languageAtoms_shift

/-- info: 'KatLang.HeapInsertionPrivatePathsCallers.applyComparison_shift' depends on axioms: [propext, Classical.choice, Quot.sound] -/
#guard_msgs (whitespace := lax) in #print axioms KatLang.HeapInsertionPrivatePathsCallers.applyComparison_shift

/-- info: 'KatLang.HeapInsertionPrivatePathsCallers.pathSim_links_cons' depends on axioms: [propext, Classical.choice, Quot.sound] -/
#guard_msgs (whitespace := lax) in #print axioms KatLang.HeapInsertionPrivatePathsCallers.pathSim_links_cons

/-- info: 'KatLang.HeapInsertionPrivatePathsCallers.pathSim_links_nil' depends on axioms: [propext, Classical.choice, Quot.sound] -/
#guard_msgs (whitespace := lax) in #print axioms KatLang.HeapInsertionPrivatePathsCallers.pathSim_links_nil

/-- info: 'KatLang.HeapInsertionPrivatePathsCallers.pathSim_atoms' depends on axioms: [propext, Classical.choice, Quot.sound] -/
#guard_msgs (whitespace := lax) in #print axioms KatLang.HeapInsertionPrivatePathsCallers.pathSim_atoms

/-- info: 'KatLang.HeapInsertionPrivatePathsCallers.pathSim_consumer_materializing' depends on axioms: [propext, Classical.choice, Quot.sound] -/
#guard_msgs (whitespace := lax) in #print axioms KatLang.HeapInsertionPrivatePathsCallers.pathSim_consumer_materializing

/-- info: 'KatLang.HeapInsertionPrivatePathsCallers.pathSim_runValue' depends on axioms: [propext, Classical.choice, Quot.sound] -/
#guard_msgs (whitespace := lax) in #print axioms KatLang.HeapInsertionPrivatePathsCallers.pathSim_runValue

/-- info: 'KatLang.HeapInsertionPrivatePathsCallers.links_production_at' depends on axioms: [propext, Classical.choice, Quot.sound] -/
#guard_msgs (whitespace := lax) in #print axioms KatLang.HeapInsertionPrivatePathsCallers.links_production_at

/-- info: 'KatLang.HeapInsertionPrivatePathsCallers.atoms_production_at' depends on axioms: [propext, Classical.choice, Quot.sound] -/
#guard_msgs (whitespace := lax) in #print axioms KatLang.HeapInsertionPrivatePathsCallers.atoms_production_at

/-- info: 'KatLang.HeapInsertionPrivatePathsCallers.contains_production_at' depends on axioms: [propext, Classical.choice, Quot.sound] -/
#guard_msgs (whitespace := lax) in #print axioms KatLang.HeapInsertionPrivatePathsCallers.contains_production_at

/-- info: 'KatLang.HeapInsertionPrivatePathsCallers.distinct_production_at' depends on axioms: [propext, Classical.choice, Quot.sound] -/
#guard_msgs (whitespace := lax) in #print axioms KatLang.HeapInsertionPrivatePathsCallers.distinct_production_at

/-- info: 'KatLang.HeapInsertionPrivatePathsCallers.runValue_production_at' depends on axioms: [propext, Classical.choice, Quot.sound] -/
#guard_msgs (whitespace := lax) in #print axioms KatLang.HeapInsertionPrivatePathsCallers.runValue_production_at

/-- info: 'KatLang.HeapInsertionPrivatePathsCallers.algorithmOfValue_refused_run' depends on axioms: [propext, Classical.choice, Quot.sound] -/
#guard_msgs (whitespace := lax) in #print axioms KatLang.HeapInsertionPrivatePathsCallers.algorithmOfValue_refused_run

/-- info: 'KatLang.HeapInsertionPrivatePathsCallers.algorithm_core_bridge_paths_refused' depends on axioms: [propext, Classical.choice, Quot.sound] -/
#guard_msgs (whitespace := lax) in #print axioms KatLang.HeapInsertionPrivatePathsCallers.algorithm_core_bridge_paths_refused

/-- info: 'KatLang.HeapInsertionPrivatePathsCallers.comparison_receiver_refused' depends on axioms: [propext, Classical.choice, Quot.sound] -/
#guard_msgs (whitespace := lax) in #print axioms KatLang.HeapInsertionPrivatePathsCallers.comparison_receiver_refused

/-- info: 'KatLang.HeapInsertionPrivatePathsCallers.algorithm_core_bridge_paths_comparison_at' depends on axioms: [propext, Classical.choice, Quot.sound] -/
#guard_msgs (whitespace := lax) in #print axioms KatLang.HeapInsertionPrivatePathsCallers.algorithm_core_bridge_paths_comparison_at

end KatLang.HeapInsertionPrivatePathsCallersGuards
