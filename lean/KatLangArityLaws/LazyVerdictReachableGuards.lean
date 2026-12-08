import KatLangArityLaws.LazyVerdictReachable
import KatLangArityLaws.LazyStepVerdictsGuards

open KatLang

/-!
# Guards: reachable verdict cells and their producing steps (ledger E-24 (viii))

`LazyVerdictReachable.lean` proves, for every state reachable from `EvalState.empty`, that every pending-list verdict
address is a well-formed verdict cell (`WFVerdict`) and that every successful VALUE demand of a verdict cell is a
Boolean at count one. These guards run the compiled evaluator:

* THE CENSUS, LIFTED. An executable `WFVerdict` (`wfCheck`, fuelled by the heap size) checks EVERY verdict address that
  a Ready payload or a completed VALUE of the final heap names, on public runs: the four pipelines of the producer
  census, a pending list passed to a user function and returned from one, a property holding a pending list read by
  two pipelines, and a list literal of pending lists read whole. Every completed verdict memo is a Boolean at count
  one, and the number of checked verdict addresses is pinned (the check is not vacuous).
* A filter followed by a positive take supplies two verdicts per stage, one true and one false. Each guard compares
  the captured builtin at its marked entry with the fresh demand and the subsequent memo reread, count included.
* NOT A CENSUS OF EVERY KEPT APPLICATION. A host-built `reduce` whose step is the internal `keptBuiltin`, run by the
  evaluator, allocates a `keptBuiltin` application over two cells: a verdict suspension that is no well-formed verdict
  cell. No pending list names it; its demand stored the arity refusal, not a value. So the memo clause covers it and
  the provenance clause is stated for the cells pending lists name. The public run no longer reaches that heap: both
  admission checks refuse a tree that holds an internal pipeline step (`internalStepViolation?`, owner decision of
  2026-12-08, option 4), and the guards run the identified tree as the former public run did after admission.
* THE INVARIANT IS A REAL PREMISE. On a host-built heap (`LazyStepVerdictsGuards.hostHeap`) with a forged Ready pending
  list whose verdict cell holds the number `5`, the check fails and the VALUE demand of that verdict address succeeds
  with `(5, 1)`: the demand conclusion is false outside the invariant. The empty state and the public run's final
  states satisfy the check.
* The axiom footprints of the main theorems.
-/

namespace KatLang.LazyVerdictReachableGuards

open KatLang.LazyStepVerdictsGuards (lst dot block n gt lt times10 oneTwoThree atoms suspensionAt readyIndex?
  readyCandidates verdictMemos isVerdict hostHeap)

/-! ## An executable well-formedness check -/

mutual
/-- The verdict addresses a value names, at any depth of sequence and list values. -/
def verdictAddrs : Result → List Nat
  | .sequenceValue xs => verdictAddrsList xs
  | .listValue xs => verdictAddrsList xs
  | .pendingList cs => cs.map Prod.snd
  | _ => []
def verdictAddrsList : List Result → List Nat
  | [] => []
  | x :: xs => verdictAddrs x ++ verdictAddrsList xs
end

/-- A Ready positive count. -/
def readyPositive (s : EvalState) (i : Nat) : Bool :=
  match suspensionAt s i with
  | some (.ready (.atom count, 1)) => decide (0 < count)
  | _ => false

/-- The executable form of `WFVerdict`, fuelled: the three census forms, recursively through markers and own cells. -/
def wfCheck (s : EvalState) : Nat → Nat → Bool
  | 0, _ => false
  | Nat.succ fuel, a =>
    match suspensionAt s a with
    | some (.applied (.builtin .keptBuiltin) [_, (item, none), (marker, none), (source, none), (offset, none)] _ _ _) =>
      (offset == marker && (readyIndex? s marker).isSome && readyCandidates s source == some []) ||
      (match readyCandidates s source, readyIndex? s offset with
       | some cs, some i => cs[i]? == some (item, marker) && wfCheck s fuel marker
       | _, _ => false)
    | some (.applied (.builtin .takenBuiltin) [(limit, none), (own, none), (source, none), (offset, none)]
        ⟨[], [], 0, none, 0, [], [], false, none⟩ [] "take") =>
      readyPositive s limit &&
      (match readyCandidates s source, readyIndex? s offset with
       | some cs, some i => (cs[i]?.map Prod.snd) == some own && wfCheck s fuel own
       | _, _ => false)
    | _ => false

/-- The values the heap stores in its cells: every Ready payload and every completed VALUE. -/
def heapValues (s : EvalState) : List Result :=
  s.needs.toList.flatMap fun c =>
    (match c.suspension with
     | .ready v => [v.1]
     | _ => []) ++
    (match c.state with
     | .completed (.ok v) => [v.1]
     | _ => [])

/-- Every verdict address the stored values name. -/
def heapVerdicts (s : EvalState) : List Nat := (heapValues s).flatMap verdictAddrs

/-- Every verdict address the stored values name is a well-formed verdict cell. -/
def heapWF (s : EvalState) : Bool := (heapVerdicts s).all (wfCheck s (s.needs.size + 1))

/-- A public run read whole: its value, the well-formedness of every stored verdict address, the number of distinct
    verdict addresses checked, and every completed verdict memo a Boolean at count one. -/
def censusWF (props : List (String × Algorithm)) (rows : List Expr) (value : Result) (checked : Nat) : Bool :=
  match runResultWithState (.algorithmExpr (algPrivate [] [] props rows)) with
  | .ok (v, s) =>
    v == value && heapWF s && (heapVerdicts s).eraseDups.length == checked && (verdictMemos s).all isVerdict
  | .error _ => false

def call (name : String) (args : List Expr) : Expr := .call (.resolve name) args

/-! ## The census, lifted to more public runs -/

-- The empty state satisfies the check trivially.
#guard heapWF EvalState.empty

-- The four pipelines of the producer census.
#guard censusWF [] [dot (dot oneTwoThree "filter" (some [block (gt n (.num 1))])) "filter" (some [block (lt n (.num 3))])]
  (atoms [2]) 6
#guard censusWF [] [dot (dot (dot oneTwoThree "filter" (some [block (gt n (.num 1))])) "map" (some [times10])) "filter"
    (some [block (lt n (.num 30))])]
  (atoms [20]) 6
#guard censusWF [] [dot (dot (dot oneTwoThree "filter" (some [block (gt n (.num 1))])) "take" (some [.num 1])) "filter"
    (some [block (gt n (.num 0))])]
  (atoms [2]) 9
#guard censusWF [] [dot (dot oneTwoThree "map" (some [times10])) "filter" (some [block (gt n (.num 10))])]
  (atoms [20, 30]) 3

-- `F(xs) = xs.filter{n > 1}`, `F([1, 2, 3].filter{n < 3})`: a pending list through a parameter.
#guard censusWF [("F", alg ["xs"] [] [] [dot (.param "xs") "filter" (some [block (gt n (.num 1))])])]
  [call "F" [dot oneTwoThree "filter" (some [block (lt n (.num 3))])]]
  (atoms [2]) 6

-- `G(xs) = xs.take(1)`, `G([5, 6, 7].filter{n > 5}).filter{n > 0}`: a pending list returned from a call.
#guard censusWF [("G", alg ["xs"] [] [] [dot (.param "xs") "take" (some [.num 1])])]
  [dot (call "G" [dot (lst [.num 5, .num 6, .num 7]) "filter" (some [block (gt n (.num 5))])]) "filter"
    (some [block (gt n (.num 0))])]
  (atoms [6]) 9

-- `K = [1, 2, 3, 4].filter{n > 1}`, rows `K.take(2).filter{n > 2}` and `K.map{n * 10}.filter{n > 30}`: one stored
-- pending list read by two pipelines.
#guard censusWF [("K", alg [] [] [] [dot (lst [.num 1, .num 2, .num 3, .num 4]) "filter" (some [block (gt n (.num 1))])])]
  [dot (dot (.resolve "K") "take" (some [.num 2])) "filter" (some [block (gt n (.num 2))]),
   dot (dot (.resolve "K") "map" (some [times10])) "filter" (some [block (gt n (.num 30))])]
  (.sequenceValue [atoms [3], atoms [40]]) 16

-- `[[1, 2].filter{n > 1}, [3, 4].map{n * 10}.filter{n > 30}]` read whole: pending lists inside a list.
#guard censusWF []
  [lst [dot (lst [.num 1, .num 2]) "filter" (some [block (gt n (.num 1))]),
        dot (dot (lst [.num 3, .num 4]) "map" (some [times10])) "filter" (some [block (gt n (.num 30))])]]
  (.listValue [atoms [2], atoms [40]]) 4

/-! ## The producing step, first demand and memo reread -/

private def checkDemand (s : EvalState) (a : Nat) (expected : Bool) : Bool := Id.run do
  let some cell := s.needs[a]? | return false
  let .suspended := cell.state | return false
  let .applied (.builtin b) cells ctx env _ := cell.suspension | return false
  let .ok step := ((applyBuiltinCounted b (cells.map DotFunnel.sourcedArgument) ctx env).runState
    (RecursiveMapWholeRead.markEvaluating s a)).1 | return false
  let (.ok fresh, t) := (demandNeedRecursive a).runState s | return false
  let .ok cached := ((demandNeedRecursive a).runState t).1 | return false
  return step == (Result.bool expected, 1) && fresh == step && cached == step

-- The two inner filter verdicts and the two outer take verdicts include both Boolean results.
-- Observe them before the public run would materialize the list.
#guard Id.run do
  let e := dot (dot (lst [.num 1, .num 2]) "filter" (some [block (gt n (.num 1))])) "take" (some [.num 1])
  let (.ok (.pendingList cs, _), s) := (evalCounted e { callStack := [preludeAlg] } []).runState EvalState.empty
    | return false
  let [(_, first), (_, second)] := cs | return false
  for (a, bit) in [(first, false), (second, true)] do
    let some (.applied (.builtin .takenBuiltin) [_, (own, _), _, _] _ _ _) := suspensionAt s a | return false
    let some (.applied (.builtin .keptBuiltin) _ _ _ _) := suspensionAt s own | return false
    unless checkDemand s own bit && checkDemand s a bit do return false
  return true

/-! ## Not a census of every kept application -/

/-- `reduce([1], <the internal keptBuiltin>, 0)`, host-built. Both public admission checks refuse it
    (`internalStepViolation?`, owner decision of 2026-12-08, option 4); the evaluator still runs it. -/
def reduceJunk : Expr :=
  .algorithmExpr (algPrivate [] [] [] [call "reduce" [lst [.num 1], .algorithmExpr (.builtin .keptBuiltin), .num 0]])

/-- The production run of the identified `reduceJunk` from the empty state: the run the public run started after
    admission before the internal step rule. -/
def junkRun : EvalM Result :=
  PublicRunBridge.rootRun evalUnbounded ((identifyPropertyExpr reduceJunk).run' 0)

def junkState : EvalState := (junkRun.runState EvalState.empty).2

/-- Cell 6 of the final heap: a `keptBuiltin` application over two cells, its stored outcome the arity refusal. -/
def junkCell : Bool :=
  match (junkState.needs[6]?).map (fun c => (c.suspension, c.state)) with
  | some (NeedSuspension.applied (.builtin .keptBuiltin) [(5, none), (4, none)] _ _ _, NeedState.completed (.error err)) =>
    reprStr err == reprStr (builtinArityError .keptBuiltin 2)
  | _ => false

-- The public run refuses the program at admission with the filter verdict step's diagnostic and the entry state.
#guard reprStr ((runResultM reduceJunk).runState EvalState.empty) ==
  reprStr ((Except.error (.illegalInEval internalFilterVerdictMessage) : Except Error Result), EvalState.empty)
-- The production run fails at the step's arity gate; the heap keeps the malformed verdict application, which no
-- stored value names and which the census forms reject.
#guard (match (junkRun.runState EvalState.empty).1 with | .error _ => true | .ok _ => false)
#guard junkCell
#guard !wfCheck junkState (junkState.needs.size + 1) 6
#guard !(heapVerdicts junkState).contains 6
#guard heapWF junkState

/-! ## The invariant is a real premise -/

/-- The host-built heap with a forged Ready pending list `[(0, 1)]` appended: its verdict cell 1 holds the number 5. -/
def forged : EvalState := ((readyNeed (.pendingList [(0, 1)], 1)).runState hostHeap).2

-- The check rejects the forged state, and the VALUE demand of the forged verdict address succeeds with a number.
#guard !heapWF forged
#guard heapVerdicts forged == [1]
#guard reprStr ((demandNeedRecursive 1).runState forged).1 ==
  reprStr (Except.ok (Result.atom 5, 1) : Except Error CountedResult)

/-! ## Axiom audit -/

/-- info: 'KatLang.LazyVerdictReachable.reachable_demand_producer' depends on axioms: [propext, Classical.choice, Quot.sound] -/
#guard_msgs (whitespace := lax) in #print axioms KatLang.LazyVerdictReachable.reachable_demand_producer

/-- info: 'KatLang.LazyVerdictReachable.Reachable.inv' depends on axioms: [propext, Classical.choice, Quot.sound] -/
#guard_msgs (whitespace := lax) in #print axioms KatLang.LazyVerdictReachable.Reachable.inv

/-- info: 'KatLang.LazyVerdictReachable.demand_verdict' depends on axioms: [propext, Classical.choice, Quot.sound] -/
#guard_msgs (whitespace := lax) in #print axioms KatLang.LazyVerdictReachable.demand_verdict

/-- info: 'KatLang.LazyVerdictReachable.demand_suspended_step' depends on axioms: [propext, Classical.choice, Quot.sound] -/
#guard_msgs (whitespace := lax) in #print axioms KatLang.LazyVerdictReachable.demand_suspended_step

/-- info: 'KatLang.LazyVerdictReachable.Reachable.public' depends on axioms: [propext, Classical.choice, Quot.sound] -/
#guard_msgs (whitespace := lax) in #print axioms KatLang.LazyVerdictReachable.Reachable.public

/-- info: 'KatLang.LazyVerdictReachable.runResultWithState_verdicts' depends on axioms: [propext, Classical.choice, Quot.sound] -/
#guard_msgs (whitespace := lax) in #print axioms KatLang.LazyVerdictReachable.runResultWithState_verdicts

/-- info: 'KatLang.VerdictProvenance.production_sound_all' depends on axioms: [propext, Classical.choice, Quot.sound] -/
#guard_msgs (whitespace := lax) in #print axioms KatLang.VerdictProvenance.production_sound_all

/-- info: 'KatLang.LazyVerdictReachable.filterCandidates_verdicts' depends on axioms: [propext, Classical.choice, Quot.sound] -/
#guard_msgs (whitespace := lax) in #print axioms KatLang.LazyVerdictReachable.filterCandidates_verdicts

end KatLang.LazyVerdictReachableGuards
