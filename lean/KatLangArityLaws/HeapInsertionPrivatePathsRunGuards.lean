import KatLangArityLaws.HeapInsertionPrivatePathsRun
import KatLangArityLaws.HeapInsertionPrivatePathsBridgeGuards
import KatLangArityLaws.LazyStepVerdictsGuards

open KatLang KatLang.CallPlan KatLang.PlanRouteBridge KatLang.HeapInsertion KatLang.PlanAlgorithmBridge
open KatLang.HeapInsertionPrivatePaths KatLang.HeapInsertionPrivatePathsBody KatLang.HeapInsertionPrivatePathsAt
open KatLang.HeapInsertionPrivatePathsGuards (lst tick eqE nestedEq runsAt observedPaths privateOk applications
  stepRun ins readyCell ctxM dotBridgePathsAt groupedBridgePathsAt paramBridgePathsAt program refusedMaterializer)
open KatLang.PlanAlgorithmBridgeGuards (dotBridgeAt groupedBridgeAt paramBridgeAt)
open KatLang.InvocationRouteGuards (algoCall)
open KatLang.PlanRouteBridgeGuards (ctx)
open KatLang.PlanConservativityGuards (flight)
open KatLang.RecursiveMapWholeRead (pathValue matAlloc)

/-!
# Executable checks: private paths along whole production runs (E-18.11)

`HeapInsertionPrivatePathsRun` proves the uses of a born path along production — the application's entry, its
path read, and the Ready source read for a non-deferred source — and discharges nested applications to any finite
depth, leaving the foreign replies of its tails. Whether those replies keep the records private on actual runs is
the open whole-run obligation. These guards observe it on concrete runs with the call-aware E-26 replay
(`BreakpointReplay.openBreakAt`). `replayEdges` also passes the immediate caller at each entry. Ignoring the
caller recovers the E-26 replay at every fuel (`replayEdges_entry`).

* § 1 THE RUNS. The nested receiver `([[tick()]] == [[1]])` and two NESTED DISCOVERIES:
  `[[tick(), tick()].filter({n => n > 0})] == [[1, 2]]` (a pending list at a position: the record `[1]`) and
  `[[[tick()], [tick()]].filter({n => 1 > 0})] == [[[1], [2]]]` (lists at the accepted candidates: records
  `[8, 1]` and `[9, 1]`, two levels deep). At every call entry of production's `.Algorithm(0)` run from the
  flight, the heap holds the expected records born so far. Only the owning application names each record in
  the heap (`privateOk`). `allowed` checks the immediate caller for each direct use, through the dispatch,
  arm, path argument and VALUE demand. For each expected record, separate breakpoints reach its birth under
  the named allocator and its own path demand. The comparison allocates the outer records. For nested records
  the table identifies the enclosing materializer by its path cell, including the two children of cell 16.
* § 2 THE FOUR FORMS OVER NESTED DISCOVERIES. The existing bridge deciders fail on both discovery programs in the
  dot, grouped and both parameter-receiver forms, and their private-path versions hold with the observed records.
* § 3 THE DOMAIN. On these source runs every dispatch of the internal materializer reads a RECORDED path. A
  host-built call of the internal builtin (`M`, a Lean-only surface) dispatches over an unrecorded path: the same
  replay stops. Over a NESTED DISCOVERY the forged path still separates the routes:
  `(M([tick(), tick()].filter({n => n > 0}), [k]) == [1, 2]).Algorithm(0)` disagrees for `k` from 5 to 8 and
  agrees for the other `k` from 0 to 12 (the original forged witness in `HeapInsertionPrivatePathsGuards` is
  unchanged). These are low-level runs from `ctxM`: under option 2 the public
  run refuses every program that holds the internal materializer at admission
  (`AdmissionViolation.internalMaterializer`), the nested-discovery program included (checked below).
* § 4 A VERDICT CELL THAT IS A RECORD. On a framed heap whose pending source names a recorded path cell as a
  candidate's verdict cell, discovery reads the record: production `[1]`, the plan side `[3]`, in the verdict
  error. Kept as data, the sides agree. The chain's `NoRecord` requests are needed for verdict reads too.
* § 5 A KERNEL INSTANCE of `born_demand_of_rest`: a born application whose source list holds a position already on
  its path, from its birth state to the cycle on both sides.
* § 6 Axiom audit.
-/

namespace KatLang.HeapInsertionPrivatePathsRunGuards

/-! ## Helpers -/

def filt (src pred : Expr) : Expr := KatLang.LazyStepVerdictsGuards.dot src "filter" (some [pred])
/-- `{n => n > 0}` -/
def posPred : Expr :=
  KatLang.LazyStepVerdictsGuards.block (KatLang.LazyStepVerdictsGuards.gt KatLang.LazyStepVerdictsGuards.n (.num 0))
/-- `{n => 1 > 0}` -/
def truePred : Expr := KatLang.LazyStepVerdictsGuards.block (KatLang.LazyStepVerdictsGuards.gt (.num 1) (.num 0))

/-- `[[tick(), tick()].filter({n => n > 0})] == [[1, 2]]`: a pending list at a position, discovered. -/
def discEq : Expr := eqE (lst [filt (lst [tick, tick]) posPred]) (lst [lst [.num 1, .num 2]])
/-- `[[[tick()], [tick()]].filter({n => 1 > 0})] == [[[1], [2]]]`: lazy lists at the discovered candidates. -/
def deepDiscEq : Expr :=
  eqE (lst [filt (lst [lst [tick], lst [tick]]) truePred]) (lst [lst [lst [.num 1], lst [.num 2]]])

def isRecord (s : EvalState) (a : Nat) : Bool := (observedPaths s).any (·.cell == a)
def stateAt (s : EvalState) (a : Nat) : Option NeedState := (s.needs[a]?).map (·.state)
def isEvaluating (s : EvalState) (a : Nat) : Bool := reprStr (stateAt s a) == reprStr (some NeedState.evaluating)
def isSuspended (s : EvalState) (a : Nat) : Bool := reprStr (stateAt s a) == reprStr (some NeedState.suspended)

/-- Direct cell operands, including supplied cells, callee origins and prepared callback slots.
    References inside values, contexts and environments are outside this call-argument check. -/
def callCells : EvalCall → List Nat
  | .projectNeedCallable a | .projectNeedWrittenAt a _ _ | .linkCallable a | .demandNeedRecursive a
  | .evalSuppliedAt a _ _ _ | .linkValue a | .capturedCallee a | .argumentViewCells a | .evalArgumentViewBuiltin _ a => [a]
  | .evalNeedUserSupply _ cells _ _ | .evalNeedFamilySupply _ cells _ _ _ => cells
  | .evalSuppliedCallCounted origin _ cells _ _ _ =>
    (match origin with | .cell a => [a] | _ => []) ++ cells.map Prod.fst
  | .evalResolvedCallCounted _ _ _ _ _ (.cell a) => [a]
  | .whileLoop step _ _ _ cells => step.need?.toList ++ cells.map Prod.fst
  | .runNeedStepSlots _ _ _ cells _ | .runNeedWhileRound _ _ _ cells _ => cells.map Prod.fst
  | .evalReduceCounted _ _ start _ _ => [start.1]
  | .demandSequenceBuiltinCallItemValue item _ _ => item.need?.toList
  | .expectPreparedSequenceBuiltinAlgorithmSuffixArg _ _ args _ => args.filterMap fun
    | .needAlgorithm a => some a
    | .deferred item => item.need?
    | _ => none
  | .invokeNeed arg | .argumentNeed arg _ _ | .evalArgumentValueCounted arg _ _ => arg.need?.toList
  | .bindSequenceBuiltinArguments _ _ args _ _ | .applyBuiltinCountedSequence _ _ args _ _
  | .applyBuiltinCounted _ args _ _ => args.filterMap (·.need?)
  | _ => []

/-- E-26's breakpoint replay with the immediate caller passed to the predicate. -/
def replayEdges (stop : Option EvalCall → EvalCall → EvalState → Bool) : Nat → Option EvalCall → EvalRec
  | 0, _ => fun _ => EvalM.incomplete
  | Nat.succ n, parent => fun c => (show EvalM c.Ret from do
      if stop parent c (← get) then EvalM.incomplete else evalStep (replayEdges stop n (some c)) c).normalizeIncomplete

theorem replayEdges_entry (stop : EvalCall → EvalState → Bool) (n : Nat) (parent : Option EvalCall) :
    replayEdges (fun _ => stop) n parent = BreakpointReplay.openBreakAt stop n := by
  induction n generalizing parent with
  | zero => rfl
  | succ n ih =>
    funext c
    simp only [replayEdges, BreakpointReplay.openBreakAt, ih]

def armPath? : EvalCall → Option Nat
  | .applyBuiltinCounted .materializedBuiltin [source, path] _ _ => do
    let p ← path.need?
    let src ← source.need?
    if src + 1 == p then some p else none
  | _ => none

def dispatchPath? : EvalCall → Option Nat
  | .evalSuppliedCallCounted .none (.builtin .materializedBuiltin) [(src, none), (p, none)] _ [] "materialized value" =>
    if src + 1 == p then some p else none
  | _ => none

def argumentPath? : EvalCall → Option Nat
  | .evalArgumentValueCounted arg _ _ => arg.need?
  | _ => none

def demandCell? : EvalCall → Option Nat
  | .demandNeedRecursive a => some a
  | _ => none

/-- The immediate edges of the owner's demand. The argument read and the VALUE demand it issues
    both start with the owner's path cell still suspended. -/
def allowed (parent : Option EvalCall) (c : EvalCall) (s : EvalState) (p : Nat) : Bool :=
  isEvaluating s (p + 1) && isSuspended s p && (
    (dispatchPath? c == some p && parent.bind demandCell? == some (p + 1)) ||
    (armPath? c == some p && parent.bind dispatchPath? == some p) ||
    (argumentPath? c == some p && parent.bind armPath? == some p) ||
    (demandCell? c == some p && parent.bind argumentPath? == some p))

/-- The record and its allocator in one of the three equality runs. At the top, the comparison
    allocates it. For a nested birth the number identifies the enclosing arm by its own path cell. -/
abbrev Birth := PathCell × Option Nat

def birthEdge (b : Birth) (parent : Option EvalCall) (c : EvalCall) (s : EvalState) : Bool :=
  let p := b.1.cell
  demandCell? c == some (p + 1) && s.needs.size == p + 2 && isSuspended s (p + 1) && isSuspended s p &&
  pathCellB s b.1 && (match b.2, parent with
    | none, some (.evalComparisonLinksCounted ..) => b.1.visiting.isEmpty
    | some enclosing, some caller => armPath? caller == some enclosing &&
        isEvaluating s (enclosing + 1) && (observedPaths s).any fun r =>
          r.cell == enclosing && pathCellB s r && !isSuspended s enclosing && (b.1.visiting == r.visiting ||
            match b.1.visiting with
            | a :: tail => tail == r.visiting && !tail.contains a
            | [] => false)
    | _, _ => false)

/-- Compare the expected records with the heap at each call entry, including calls after a record's
    birth. Check the actual parent of each fresh application demand and of each direct use. -/
def violates (births : List Birth) (parent : Option EvalCall) (c : EvalCall) (s : EvalState) : Bool := Id.run do
  let live := (births.map Prod.fst).filter fun r => r.cell < s.needs.size
  if reprStr (observedPaths s) != reprStr live || !live.all (pathCellB s) || !privateOk s live then return true
  if (callCells c).any (fun p => live.any (·.cell == p) && !allowed parent c s p) then return true
  if let some a := demandCell? c then
    if a + 1 == s.needs.size && isSuspended s a && (applications s).contains a then
      return !births.any (fun b => birthEdge b parent c s)
  return false

/-- A dispatch of the internal materializer whose path argument is no record. -/
def unrecordedDispatch (c : EvalCall) (s : EvalState) : Bool :=
  match c with
  | .applyBuiltinCounted .materializedBuiltin [_, path] _ _ =>
    match path.need? with
    | some p => !isRecord s p
    | none => true
  | _ => false

/-- Require both a completed production run and the same re-counted outcome and full exit state. -/
def matchesProduction (target : Expr) (stop : Option EvalCall → EvalCall → EvalState → Bool) : Bool :=
  match runsAt target with
  | some (_, _, x, produced, _) =>
    let call := EvalCall.evalCounted (algoCall target [.num 0]) ctx []
    !produced.1.isIncomplete &&
      reprStr ((reCountValueBoundary <$> replayEdges stop 100 none call).runState x) == reprStr produced
  | none => false

def programs : List Expr := [nestedEq, discEq, deepDiscEq]

/-! ## 1. The runs -/

#guard reprStr (KatLang.PlanRouteBridgeGuards.run [discEq]) == reprStr (Except.ok (Result.bool true) : Except Error Result)
#guard reprStr (KatLang.PlanRouteBridgeGuards.run [deepDiscEq]) == reprStr (Except.ok (Result.bool true) : Except Error Result)

/-- Expected path cells, their numbers, and their allocators, relative to the flight's one-cell heap. -/
def nestedBirths : List Birth := [(⟨4, []⟩, none), (⟨8, [1]⟩, some 4), (⟨11, []⟩, none)]
def discBirths : List Birth := [(⟨4, []⟩, none), (⟨16, [1]⟩, some 4), (⟨21, []⟩, none)]
def deepDiscBirths : List Birth := [(⟨4, []⟩, none), (⟨16, [1]⟩, some 4), (⟨21, [8, 1]⟩, some 16),
  (⟨26, [9, 1]⟩, some 16), (⟨29, []⟩, none), (⟨34, [2]⟩, some 29)]

def discRecords := discBirths.map Prod.fst
def deepDiscRecords := deepDiscBirths.map Prod.fst

/-- For each expected record, breaking at its own birth or its own path demand must stop the run.
    The unrestricted edge check must complete and reproduce production, including the final heap. -/
def checkRun (target : Expr) (births : List Birth) : Bool :=
  match runsAt target with
  | some (_, _, x, produced, _) =>
    let call := EvalCall.evalCounted (algoCall target [.num 0]) ctx []
    let stopped := fun stop => ((replayEdges stop 100 none call).runState x).1.isIncomplete
    let records := births.map Prod.fst
    x.needs.size == 1 && reprStr (observedPaths produced.2) == reprStr records &&
      records.all (pathCellB produced.2) && privateOk produced.2 records &&
      matchesProduction target (violates births) && births.all fun b =>
        stopped (birthEdge b) && stopped fun parent c s =>
          demandCell? c == some b.1.cell && allowed parent c s b.1.cell
  | none => false

#guard checkRun nestedEq nestedBirths
#guard checkRun discEq discBirths
#guard checkRun deepDiscEq deepDiscBirths

-- Cell 4 is also in flight when cell 21 is born. Only the immediate allocator (cell 16) fits.
#guard !checkRun deepDiscEq (deepDiscBirths.map fun b => if b.1.cell == 21 then (b.1, some 4) else b)

-- A foreign argument demanding the very same suspended path fails the owner check.
open HeapInsertionPrivatePathsRun in
#guard
  let s := KatLang.RecursiveMapWholeRead.markEvaluating (matAlloc EvalState.empty (.pendingList []) []) 2
  let c := EvalCall.demandNeedRecursive 1
  allowed (some (argumentCall 1)) c s 1 && !allowed (some (argumentCall 0)) c s 1

/-! ## 2. The four forms over nested discoveries -/

def shiftRecords (k : Nat) (S : List PathCell) : List PathCell := S.map fun r => ⟨r.cell + k, r.visiting.map (· + k)⟩

#guard !dotBridgeAt discEq [.num 0] && dotBridgePathsAt discEq [.num 0] discRecords
#guard !groupedBridgeAt discEq [.num 0] && groupedBridgePathsAt discEq [.num 0] discRecords
#guard !paramBridgeAt discEq && paramBridgePathsAt discEq false (shiftRecords 1 discRecords)
#guard !paramBridgeAt discEq true && paramBridgePathsAt discEq true (shiftRecords 1 discRecords)
#guard !dotBridgeAt deepDiscEq [.num 0] && dotBridgePathsAt deepDiscEq [.num 0] deepDiscRecords
#guard !groupedBridgeAt deepDiscEq [.num 0] && groupedBridgePathsAt deepDiscEq [.num 0] deepDiscRecords
#guard !paramBridgeAt deepDiscEq && paramBridgePathsAt deepDiscEq false (shiftRecords 1 deepDiscRecords)
#guard !paramBridgeAt deepDiscEq true && paramBridgePathsAt deepDiscEq true (shiftRecords 1 deepDiscRecords)
-- The records matter: without the two discovered ones the private-path decider fails as well.
#guard !dotBridgePathsAt deepDiscEq [.num 0] (deepDiscRecords.filter fun r => r.visiting.length < 2)

/-! ## 3. The domain: recorded dispatches, and the forged host path over a nested discovery -/

-- Every materializer dispatch of the source runs reads a recorded path.
#guard programs.all fun t => matchesProduction t (fun _ => unrecordedDispatch)

/-- At the flight of `target.Algorithm(0)` over the context that also declares the internal materializer `M`:
    production's run, the plan's run and the flight state. -/
def runsAtM (target : Expr) : Option (EvalState × (Except Error CountedResult × EvalState) × (Except Error CountedResult × EvalState)) :=
  let src := algoCall target [.num 0]
  match (supplyNeed src ctxM []).runState EvalState.empty with
  | (.ok a, s) =>
    match flight s a with
    | some (shape, .algorithm, x) =>
      some (x, (reCountValueBoundary <$> evalCounted src ctxM []).runState x,
        (ordinaryCall productionPlanRoute a shape .algorithm).runState x)
    | _ => none
  | _ => none

def callM (a b : Expr) : Expr := .call (.resolve "M") [a, b]
/-- `(M([tick(), tick()].filter({n => n > 0}), [k]) == [1, 2])`: a forged path over a pending list. -/
def forgedDisc (k : Int) : Expr := eqE (callM (filt (lst [tick, tick]) posPred) (lst [.num k])) (lst [.num 1, .num 2])
def forgedFlat (k : Int) : Expr := eqE (callM (lst [tick]) (lst [.num k])) (lst [.num 1])

def agreesM (target : Expr) : Bool :=
  match runsAtM target with
  | some (x, produced, planned) => reprStr planned.1 == reprStr (shiftExcept (shiftCounted ⟨x.needs.size, 2⟩) produced.1)
  | none => false

def forgedDispatchStops (target : Expr) : Bool :=
  match runsAtM target with
  | some (x, produced, _) =>
    let call := EvalCall.evalCounted (algoCall target [.num 0]) ctxM []
    let replay := fun stop => (reCountValueBoundary <$> BreakpointReplay.openBreakAt stop 100 call).runState x
    !produced.1.isIncomplete && reprStr (replay (fun _ _ => false)) == reprStr produced &&
      (replay unrecordedDispatch).1.isIncomplete
  | none => false

private def cause : Error → Error
  | .withContext _ inner => cause inner
  | e => e

def cycleOn (target : Expr) (production : Bool) : Bool :=
  match runsAtM target with
  | some (_, (.error o, _), (.error p, _)) =>
    match (if production then cause o else cause p), (if production then cause p else cause o) with
    | .demandCycle, .typeMismatch _ => true
    | _, _ => false
  | _ => false

-- The host dispatch reads an unrecorded path: the domain replay stops on both forged programs.
#guard forgedDispatchStops (forgedDisc 3) && forgedDispatchStops (forgedFlat 3)
-- Over the nested discovery, a forged number that names a moved candidate cell separates the two routes.
#guard [5, 6, 7, 8].all fun k => !agreesM (forgedDisc k)
#guard [0, 1, 2, 3, 4, 9, 10, 11, 12].all fun k => agreesM (forgedDisc k)
#guard cycleOn (forgedDisc 5) true && cycleOn (forgedDisc 7) false
-- As whole host programs, the forged nested discovery and the flat witness are refused at the public boundary.
#guard [3, 5, 7].all fun k => [forgedDisc k, forgedFlat k].all fun target =>
  reprStr (runResult (program (KatLang.PlanRouteBridgeGuards.decls ++ [("M", .builtin .materializedBuiltin)])
      [algoCall target [.num 0]])) == reprStr refusedMaterializer

/-! ## 4. A verdict cell that is a record -/

/-- A framed heap: 0 the frame's plan cell, 1 a position (value 9), 2 a RECORDED path cell holding `[1]`; the
    materializer's source (3) is the pending list with candidate `(1, 2)`: 2 is the candidate's verdict cell. Its
    path (4, empty) and application (5) follow. -/
def verdictLeakState : EvalState :=
  matAlloc { needs := #[readyCell (.atom 0), readyCell (.atom 9), readyCell (pathValue [1])] } (.pendingList [(1, 2)]) []

def verdictLeakRecords : List PathCell := [⟨2, [1]⟩, ⟨4, []⟩]

def verdictError (shown : String) : Except Error CountedResult :=
  .error (.typeMismatch s!"filter predicate result must be a Boolean value (true or false), but was a list value with 1 element: {shown}")

def verdictLeakDiffers : Bool :=
  let p := stepRun verdictLeakState 3 4
  let q := stepRun (embedPaths ins verdictLeakRecords verdictLeakState) (ins.site.addr 3) (ins.site.addr 4)
  let d := stepRun (embedPaths ins [⟨4, []⟩] verdictLeakState) (ins.site.addr 3) (ins.site.addr 4)
  verdictLeakRecords.all (pathCellB verdictLeakState) &&
  reprStr p.1 == reprStr (verdictError "[1]") && reprStr q.1 == reprStr (verdictError "[3]") &&
  reprStr q.1 != reprStr (Except.map (shiftCounted ins.site) p.1) &&
  reprStr d.1 == reprStr (Except.map (shiftCounted ins.site) p.1)

#guard verdictLeakDiffers

/-! ## 5. A kernel instance: a born application's demand, from its birth state to the cycle -/

namespace CycleBorn

open KatLang.HeapInsertionPrivatePathsRun

/-- Before the birth: 0 the frame's plan cell, 1 a position (value 9), 2 an unrelated cell, 3 a position whose value
    is the list holding position 1. -/
abbrev before : EvalState :=
  { needs := #[readyCell (.atom 0), readyCell (.atom 9), readyCell (.atom 99), readyCell (.listValue [.deferred 1])] }

abbrev value : Result := .listValue [.deferred 1]

/-- **The born application, along production.** `materializeVia` over `value` on the path `[1]` allocates the
    source 4, the path 5 and the application 6. Production's VALUE demand of 6 from that birth state, and the plan
    side's demand of its shifted address from the plan-side state with the record `⟨5, [1]⟩`, are related: the entry,
    the path read and the source read by `born_demand_of_rest` and `rest_of_tail`, and the tail is the cycle of
    position 1 on both sides (`[3]` on the plan side), with no further request. -/
theorem born_cycle : ReplyAt ins (shiftCounted ins.site) (EvalRec.demandNeedRecursive evalUnbounded (ins.site.addr 6))
    (EvalRec.demandNeedRecursive evalUnbounded 6) (fun _ _ _ => True) [⟨5, [1]⟩] (matAlloc before value [1]) := by
  have hf : PathsFrame ins [] before := ⟨by decide, fun _ h => nomatch h⟩
  apply born_demand_of_rest ins [] before value [1] _ hf
  apply rest_of_tail ins [] before value [1] _ hf (fun _ h => nomatch h)
  have hframe : PathsFrame ins [⟨5, [1]⟩] (afterSource (matAlloc before value [1]) 4 value [1]) :=
    ⟨by decide, fun _ hr => List.mem_singleton.1 hr ▸ ⟨_, rfl, rfl, Or.inr rfl⟩⟩
  show ReplyAt ins (shiftCounted ins.site)
    (materializedTail (EvalRec.demandNeedRecursive evalUnbounded) ([1].map ins.site.addr) (shiftResult ins.site value))
    (materializedTail (EvalRec.demandNeedRecursive evalUnbounded) [1] value) (completeK 6 (fun _ _ _ => True))
    [⟨5, [1]⟩] (afterSource (matAlloc before value [1]) 4 value [1])
  unfold ReplyAt
  have ho : (materializedTail (EvalRec.demandNeedRecursive evalUnbounded) [1] value).runState
      (afterSource (matAlloc before value [1]) 4 value [1]) =
      (.error .demandCycle, afterSource (matAlloc before value [1]) 4 value [1]) := rfl
  have hp : (materializedTail (EvalRec.demandNeedRecursive evalUnbounded) ([1].map ins.site.addr)
      (shiftResult ins.site value)).runState (embedPaths ins [⟨5, [1]⟩] (afterSource (matAlloc before value [1]) 4 value [1])) =
      (.error .demandCycle, embedPaths ins [⟨5, [1]⟩] (afterSource (matAlloc before value [1]) 4 value [1])) := rfl
  rw [ho, hp]
  exact ⟨⟨nofun, nofun⟩, fun _ => ⟨_, Grows.refl _ _, Nat.le_refl _, hframe, rfl, fun _ e => nomatch e⟩⟩

end CycleBorn

/-! ## 6. Axiom audit -/

/-- info: 'KatLang.HeapInsertionPrivatePathsRun.production_born_run' depends on axioms: [propext, Classical.choice, Quot.sound] -/
#guard_msgs (whitespace := lax) in #print axioms KatLang.HeapInsertionPrivatePathsRun.production_born_run

/-- info: 'KatLang.HeapInsertionPrivatePathsRun.private_at_uses' depends on axioms: [propext, Classical.choice, Quot.sound] -/
#guard_msgs (whitespace := lax) in #print axioms KatLang.HeapInsertionPrivatePathsRun.private_at_uses

/-- info: 'KatLang.HeapInsertionPrivatePathsRun.application_of_rest' depends on axioms: [propext, Classical.choice, Quot.sound] -/
#guard_msgs (whitespace := lax) in #print axioms KatLang.HeapInsertionPrivatePathsRun.application_of_rest

/-- info: 'KatLang.HeapInsertionPrivatePathsRun.born_demand_of_rest' depends on axioms: [propext, Classical.choice, Quot.sound] -/
#guard_msgs (whitespace := lax) in #print axioms KatLang.HeapInsertionPrivatePathsRun.born_demand_of_rest

/-- info: 'KatLang.HeapInsertionPrivatePathsRun.rest_of_tail' depends on axioms: [propext, Classical.choice, Quot.sound] -/
#guard_msgs (whitespace := lax) in #print axioms KatLang.HeapInsertionPrivatePathsRun.rest_of_tail

/-- info: 'KatLang.HeapInsertionPrivatePathsRun.materializeVia_production_at' depends on axioms: [propext, Classical.choice, Quot.sound] -/
#guard_msgs (whitespace := lax) in #print axioms KatLang.HeapInsertionPrivatePathsRun.materializeVia_production_at

/-- info: 'KatLang.HeapInsertionPrivatePathsRun.born_production_at' depends on axioms: [propext, Classical.choice, Quot.sound] -/
#guard_msgs (whitespace := lax) in #print axioms KatLang.HeapInsertionPrivatePathsRun.born_production_at

/-- info: 'KatLang.HeapInsertionPrivatePathsRun.materialized_production_chain' depends on axioms: [propext, Classical.choice, Quot.sound] -/
#guard_msgs (whitespace := lax) in #print axioms KatLang.HeapInsertionPrivatePathsRun.materialized_production_chain

/-- info: 'KatLang.HeapInsertionPrivatePathsRun.insertedPathsAt_of_replyAt' depends on axioms: [propext] -/
#guard_msgs (whitespace := lax) in #print axioms KatLang.HeapInsertionPrivatePathsRun.insertedPathsAt_of_replyAt

/-- info: 'KatLang.HeapInsertionPrivatePathsRun.algorithm_core_bridge_of_replies' depends on axioms: [propext, Classical.choice, Quot.sound] -/
#guard_msgs (whitespace := lax) in #print axioms KatLang.HeapInsertionPrivatePathsRun.algorithm_core_bridge_of_replies

/-- info: 'KatLang.HeapInsertionPrivatePathsRunGuards.CycleBorn.born_cycle' depends on axioms: [propext, Classical.choice, Quot.sound] -/
#guard_msgs (whitespace := lax) in #print axioms CycleBorn.born_cycle

end KatLang.HeapInsertionPrivatePathsRunGuards
