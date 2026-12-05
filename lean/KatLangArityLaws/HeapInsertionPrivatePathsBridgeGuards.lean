import KatLangArityLaws.HeapInsertionPrivatePathsBridge
import KatLangArityLaws.HeapInsertionPrivatePathsAt
import KatLangArityLaws.HeapInsertionPrivatePathsGuards

open KatLang KatLang.CallPlan KatLang.PlanRouteBridge KatLang.HeapInsertion KatLang.PlanAlgorithmBridge
open KatLang.HeapInsertionPrivatePaths KatLang.HeapInsertionPrivatePathsGuards
open KatLang.RecursiveMapWholeRead (pathValue matAlloc)

/-!
# Executable checks for the bridge and the materializer body over private paths (E-18.11)

`HeapInsertionPrivatePathsBridge` composes the receiver-read and tail contracts over `embedPaths`, with
records that grow along the run. `HeapInsertionPrivatePathsBody` proves the materializer's body over
private paths for every pair of recursive answers that meets its premises. As in
`HeapInsertionPrivatePathsGuards`, the guards compare compiled runs by their printed states.

* § 1 THE FOUR-FORM WITNESS `([[tick()]] == [[1]]).Algorithm(0)`: the dot and grouped forms, and both
  again over a parameter receiver (`HeapInsertionPrivatePathsGuards.formRun`). For each form,
  `formComposedWith` checks the bridge on its singleton flight domain with the explicit records
  (`nestedRecords`), and its conclusion:
  - the records are born after the flight and hold their paths;
  - `cread`: the plan's receiver read, started from the flight with NO record, ends in `embedPaths` of
    production's state. The former contract over `embed` fails at that same state;
  - `hentry` and the preservation obligation: the plan-side callees, and a plan cell with no callee;
  - `ctail`: the tail contract, started from those records;
  - the conclusion: `BridgedPaths` at the final insertion with the same records, where `Inserted` fails.
  The receiver state equation separately fails with no records in every form.
* § 2 THE MATERIALIZER'S BODY on concrete heaps. The source is a list whose position holds a LAZY value,
  so the body makes one NESTED allocation; the plan side records its path, translated. The same source
  also appears as a pending list (a verdict cell is read before the position) and as a sequence. Both
  sides answer production's outcome shifted. Both end in `embedPaths` with the records grown by the cell
  born at the nested allocation, where ordinary insertion fails. With a concrete position, nothing is
  allocated and the two relations agree.
* § 3 THE PRIVACY PREMISE IS NEEDED. A source value that names a recorded path cell (`hprivate`) makes
  the plan side read the translated numbers as data, so the outcomes differ. The path premise (`hpath`)
  is pinned by `HeapInsertionPrivatePathsGuards.stepAgrees` (an unrecorded path with moved numbers makes
  the cycle checks differ).
* § 4 Axiom audit of the principal theorems of both modules.
-/

namespace KatLang.HeapInsertionPrivatePathsBridgeGuards

/-! ## 1. The four-form witness -/

/-- The state equation of the receiver alone, independent of the tail and final comparisons. -/
def receiverEndsIn (r : FormRun) (S : List PathCell) : Bool :=
  let m := invocationReceiverValue r.receiver r.shape.caller r.shape.values
  reprStr (m.runState (embedPaths r.read [] r.x)).2 == reprStr (embedPaths r.read S (m.runState r.x).2)

/-- The existing deciders check the route, shape, frame, address invariant, receiver, tail and final
runs. For a parameter they also check the completed receiver memo. On this witness the read and tail
have the same records, so the tail adds an empty suffix. -/
def formComposedWith (form : Form) (records : FormRun → List PathCell) : Bool :=
  match formRun form with
  | none => false
  | some r =>
    let S := records r
    let bridge := match form with
      | .dot => dotBridgePathsAt nestedEq [.num 0] S
      | .grouped => groupedBridgePathsAt nestedEq [.num 0] S
      | .paramDot => r.shape.caller.inputRecord.isNone && paramBridgePathsAt nestedEq false S
      | .paramGrouped => r.shape.caller.inputRecord.isNone && paramBridgePathsAt nestedEq true S
    S.all (fun c => decide (r.x.needs.size ≤ c.cell)) && bridge &&
      receiverEndsIn r S && !insertedB r.final r.planned.2 r.produced.2

def forms : List Form := [.dot, .grouped, .paramDot, .paramGrouped]

#guard forms.all fun f => formComposedWith f (·.records)
#guard forms.all fun f => (formRun f).any fun r => !receiverEndsIn r []

/-! ## 2. The materializer's body on concrete heaps -/

/-- 0 the frame's plan cell, 1 a position A (value 9), 2 a position B whose value is the LAZY list holding A, 3 a
    verdict cell (true); then the body's source (the value `v`), its path (empty) and its application at 4, 5, 6. -/
def bodyState (v : Result) : EvalState :=
  matAlloc { needs := #[readyCell (.atom 0), readyCell (.atom 9), readyCell (.listValue [.deferred 1]),
    readyCell (.bool true)] } v []

/-- Entry frame, source/path separation and completed run equations: production over source cell 4 and path
    cell 5, and the plan side's body over the shifted cells from `embedPaths` with the records `S`. The entry is
    related, the path argument is recorded, the source is an unrecorded cell whose value names no record; the
    outcome is production's shifted, and the final states are related by the records `S'`, which grow `S` by
    records born at or above the entry heap's size, where ordinary insertion fails. -/
def bodyAgrees (v : Result) (S S' : List PathCell) : Bool :=
  let s := bodyState v
  let p := stepRun s 4 5
  let q := stepRun (embedPaths ins S s) (ins.site.addr 4) (ins.site.addr 5)
  decide (Frame ins.base ins.plan s) && S.all (pathCellB s) && S.any (·.cell == 5) && S.all (·.cell != 4) &&
  S.all (fun r => resultMentions r.cell v == 0) &&
  S'.take S.length == S && (S'.drop S.length).all (fun r => decide (s.needs.size ≤ r.cell)) &&
  reprStr q.1 == reprStr (Except.map (shiftCounted ins.site) p.1) &&
  insertedPathsB ins S' q.2 p.2 && !insertedB ins q.2 p.2

/-- The entry records and the records after one nested allocation: the body's own path cell, and the nested
    path cell 8 on the path `[2]` (position B), which `ins` moves. -/
def entryRecords : List PathCell := [⟨5, []⟩]
def grownRecords : List PathCell := [⟨5, []⟩, ⟨8, [2]⟩]

-- A list, a pending list (verdict cell 3 read first) and a sequence over position B.
#guard reprStr (stepRun (bodyState (.listValue [.deferred 2])) 4 5).1 ==
  reprStr (Except.ok (Result.listValue [.listValue [.atom 9]], 1) : Except Error CountedResult)
#guard bodyAgrees (.listValue [.deferred 2]) entryRecords grownRecords
#guard bodyAgrees (.pendingList [(2, 3)]) entryRecords grownRecords
#guard bodyAgrees (.sequenceValue [.deferred 2, .atom 5]) entryRecords grownRecords
-- The records must grow: without the nested path cell the conclusion fails.
#guard !bodyAgrees (.listValue [.deferred 2]) entryRecords entryRecords
-- The records are what production's final heap holds as applications' paths.
#guard reprStr (observedPaths (stepRun (bodyState (.pendingList [(2, 3)])) 4 5).2) == reprStr grownRecords

/-- With a concrete position nothing is allocated, and the two relations agree on the final states. -/
def bodyControl : Bool :=
  let s := bodyState (.listValue [.deferred 1])
  let p := stepRun s 4 5
  let q := stepRun (embedPaths ins entryRecords s) (ins.site.addr 4) (ins.site.addr 5)
  reprStr q.1 == reprStr (Except.map (shiftCounted ins.site) p.1) &&
  insertedPathsB ins entryRecords q.2 p.2 && insertedB ins q.2 p.2

#guard bodyControl

/-- A false verdict skips the lazy position entirely. Forcing it would allocate a nested path. -/
def rejectedPending : Bool :=
  let before := bodyState (.pendingList [(2, 3)])
  let s := { before with needs := before.needs.modify 3 (fun _ => readyCell (.bool false)) }
  let p := stepRun s 4 5
  let q := stepRun (embedPaths ins entryRecords s) (ins.site.addr 4) (ins.site.addr 5)
  reprStr p.1 == reprStr (Except.ok (Result.listValue [], 1) : Except Error CountedResult) &&
    reprStr q.1 == reprStr p.1 && p.2.needs.size == s.needs.size &&
    reprStr p.2.needs[2]? == reprStr s.needs[2]? && insertedPathsB ins entryRecords q.2 p.2

#guard rejectedPending

/-! ## 3. The privacy premise is needed -/

/-- A heap where the body's source value names a RECORDED path cell: 2 holds the path `[1]` (moved by `ins`). -/
def leakState : EvalState :=
  matAlloc { needs := #[readyCell (.atom 0), readyCell (.atom 9), readyCell (pathValue [1])] }
    (.listValue [.deferred 2]) []

def leakRecords : List PathCell := [⟨2, [1]⟩, ⟨4, []⟩]

/-- Production reads the path cell's value `[1]` as data; the plan side, from `embedPaths` with that cell recorded,
    reads `[3]`: the outcome equation fails. Recorded as data (not recorded), the plan side agrees. -/
def leakDiffers : Bool :=
  let p := stepRun leakState 3 4
  let q := stepRun (embedPaths ins leakRecords leakState) (ins.site.addr 3) (ins.site.addr 4)
  let d := stepRun (embedPaths ins [⟨4, []⟩] leakState) (ins.site.addr 3) (ins.site.addr 4)
  leakRecords.all (pathCellB leakState) &&
  reprStr p.1 == reprStr (Except.ok (Result.listValue [pathValue [1]], 1) : Except Error CountedResult) &&
  reprStr q.1 == reprStr (Except.ok (Result.listValue [pathValue [3]], 1) : Except Error CountedResult) &&
  reprStr q.1 != reprStr (Except.map (shiftCounted ins.site) p.1) &&
  reprStr d.1 == reprStr (Except.map (shiftCounted ins.site) p.1)

#guard leakDiffers
-- The path premise: an unrecorded path with a moved number makes the cycle checks differ.
#guard stepAgrees 1 true && !stepAgrees 1 false

/-! The scoped production theorem on the existing cycle witness. The current position is on
the visiting list. Only the source and path are read, so this application requires no recursive
position demand. The source and its plan-side counterpart are evaluated by the bounded core. -/

namespace Cycle

open HeapInsertionPrivatePathsAt HeapInsertionPrivatePathsBody
open KatLang.RecursiveMapWholeRead (markCompleted suppliedArg)

private abbrev saved : PathCell := ⟨5, [1]⟩
private abbrev records : List PathCell := [saved]
private abbrev entry := stepState 1
private abbrev pathExit := markCompleted entry 5 (.ok (pathValue [1], 1))
private abbrev value : Result := .listValue [.deferred 1]
private abbrev sourceExit := markCompleted pathExit 4 (.ok (value, 1))

private theorem frameAt (s : EvalState) (hf : Frame ins.base ins.plan s)
    (hc : PathCellAt s saved) : PathsFrame ins records s :=
  ⟨hf, fun _ hr => List.mem_singleton.1 hr ▸ hc⟩

private theorem entryFrame : PathsFrame ins records entry := by
  apply frameAt _ (by decide)
  exact ⟨_, rfl, rfl, Or.inl rfl⟩

private theorem pathFrame : PathsFrame ins records pathExit := by
  apply frameAt _ (by decide)
  exact ⟨_, rfl, rfl, Or.inr rfl⟩

private theorem sourceFrame : PathsFrame ins records sourceExit := by
  apply frameAt _ (by decide)
  exact ⟨_, rfl, rfl, Or.inr rfl⟩

theorem production_cycle : PathSim (fun R t => R = records ∧ t = entry) (PathsFrame ins) ins
    (shiftCounted ins.site)
    (evalUnbounded (shiftCall ins.site (.applyBuiltinCounted .materializedBuiltin
      [suppliedArg 4 none, suppliedArg 5 none] EvalCtx.empty [])))
    (evalUnbounded (.applyBuiltinCounted .materializedBuiltin [suppliedArg 4 none, suppliedArg 5 none]
      EvalCtx.empty [])) := by
  apply materialized_production_at ins 4 saved records entry entryFrame List.mem_cons_self
  refine ⟨⟨pathFrame, by decide, fun r hr => List.mem_singleton.1 hr ▸ (by decide : saved.cell ≠ 4)⟩, ?_⟩
  let src (a : Nat) : EvalCall := .evalArgumentValueCounted (suppliedArg a none) EvalCtx.empty []
  have ho : (evalUnbounded (src 4)).runState pathExit = (.ok (value, 1), sourceExit) :=
    production_of_fuel' 5 (by rfl) nofun
  have hp : (evalUnbounded (src (ins.site.addr 4))).runState (embedPaths ins records pathExit) =
      (.ok (shiftResult ins.site value, 1), embedPaths ins records sourceExit) :=
    production_of_fuel' 5 (by rfl) nofun
  unfold ReplyAt
  rw [show (evalUnbounded (.evalArgumentValueCounted (suppliedArg 4 none) EvalCtx.empty [])).runState pathExit = _
        from ho,
      show (evalUnbounded (.evalArgumentValueCounted (suppliedArg (ins.site.addr 4) none) EvalCtx.empty [])).runState
        (embedPaths ins records pathExit) = _ from hp]
  exact ⟨⟨nofun, nofun⟩, fun _ => ⟨records, Grows.refl _ _, by decide, sourceFrame, rfl,
    fun _ e => by cases e; exact ⟨sourceFrame, sourceFrame⟩⟩⟩

end Cycle

/-! ## 4. Axiom audit -/

/-- info: 'KatLang.HeapInsertionPrivatePathsAt.materialized_production_at' depends on axioms: [propext, Classical.choice, Quot.sound] -/
#guard_msgs (whitespace := lax) in #print axioms KatLang.HeapInsertionPrivatePathsAt.materialized_production_at

/-- info: 'KatLang.HeapInsertionPrivatePathsBridgeGuards.Cycle.production_cycle' depends on axioms: [propext, Classical.choice, Quot.sound] -/
#guard_msgs (whitespace := lax) in #print axioms Cycle.production_cycle

/-- info: 'KatLang.HeapInsertionPrivatePathsBody.materialized_pathSim' depends on axioms: [propext, Classical.choice, Quot.sound] -/
#guard_msgs (whitespace := lax) in #print axioms KatLang.HeapInsertionPrivatePathsBody.materialized_pathSim

/-- info: 'KatLang.HeapInsertionPrivatePathsBody.pathRead_pathSim' depends on axioms: [propext, Classical.choice, Quot.sound] -/
#guard_msgs (whitespace := lax) in #print axioms KatLang.HeapInsertionPrivatePathsBody.pathRead_pathSim

/-- info: 'KatLang.HeapInsertionPrivatePathsBody.pathSim_discover' depends on axioms: [propext, Classical.choice, Quot.sound] -/
#guard_msgs (whitespace := lax) in #print axioms KatLang.HeapInsertionPrivatePathsBody.pathSim_discover

/-- info: 'KatLang.HeapInsertionPrivatePathsBridge.algorithm_core_bridge_paths' depends on axioms: [propext, Classical.choice, Quot.sound] -/
#guard_msgs (whitespace := lax) in #print axioms KatLang.HeapInsertionPrivatePathsBridge.algorithm_core_bridge_paths

/-- info: 'KatLang.HeapInsertionPrivatePathsBridge.algorithm_core_bridge_param_paths' depends on axioms: [propext, Classical.choice, Quot.sound] -/
#guard_msgs (whitespace := lax) in #print axioms KatLang.HeapInsertionPrivatePathsBridge.algorithm_core_bridge_param_paths

/-- info: 'KatLang.HeapInsertionPrivatePathsBridge.algorithm_bridge_dot_paths' depends on axioms: [propext, Classical.choice, Quot.sound] -/
#guard_msgs (whitespace := lax) in #print axioms KatLang.HeapInsertionPrivatePathsBridge.algorithm_bridge_dot_paths

/-- info: 'KatLang.HeapInsertionPrivatePathsBridge.algorithm_bridge_grouped_paths' depends on axioms: [propext, Classical.choice, Quot.sound] -/
#guard_msgs (whitespace := lax) in #print axioms KatLang.HeapInsertionPrivatePathsBridge.algorithm_bridge_grouped_paths

/-- info: 'KatLang.HeapInsertionPrivatePathsBridge.algorithm_bridge_dot_param_paths' depends on axioms: [propext, Classical.choice, Quot.sound] -/
#guard_msgs (whitespace := lax) in #print axioms KatLang.HeapInsertionPrivatePathsBridge.algorithm_bridge_dot_param_paths

/-- info: 'KatLang.HeapInsertionPrivatePathsBridge.algorithm_bridge_grouped_param_paths' depends on axioms: [propext, Classical.choice, Quot.sound] -/
#guard_msgs (whitespace := lax) in #print axioms KatLang.HeapInsertionPrivatePathsBridge.algorithm_bridge_grouped_param_paths

/-- info: 'KatLang.HeapInsertionPrivatePathsBridge.algorithm_core_bridge_of_paths' depends on axioms: [propext, Classical.choice, Quot.sound] -/
#guard_msgs (whitespace := lax) in #print axioms KatLang.HeapInsertionPrivatePathsBridge.algorithm_core_bridge_of_paths

/-- info: 'KatLang.HeapInsertionPrivatePathsBridge.algorithm_core_bridge_param_of_paths' depends on axioms: [propext, Classical.choice, Quot.sound] -/
#guard_msgs (whitespace := lax) in #print axioms KatLang.HeapInsertionPrivatePathsBridge.algorithm_core_bridge_param_of_paths

end KatLang.HeapInsertionPrivatePathsBridgeGuards
