import KatLangArityLaws.HeapInsertionInvariant
import KatLangArityLaws.PlanAlgorithmBridgeSourceInstances

open KatLang KatLang.CallPlan KatLang.EvaluatorCore

/-!
# Guards for the heap insertion's state invariant (ledger E-18.11)

`HeapInsertionInvariant.lean` proves which part of the invariant `Framed base plan` every production
operation keeps, and reduces the rest to the preservation of `Unrecorded plan`. This module pins what that
leaves open and exercises the whole-run statements on real runs.

* **THE STATE-ONLY KEEPING OBLIGATION IS FALSE AT A RECORDING BODY** (`bodyKeeps_framed_refuted`,
  kernel-proved). `selfRec` changes no state, so it keeps every state predicate, and answers every VALUE demand
  with the plan cell's own reference. From the two-cell heap `witness` (the plan cell 0, a written invocation on
  the call route with no callee record; cell 1 a link whose recorded receiver cell is cell 0) the body of
  `linkValue 1` decodes that reference and records the callee of cell 0. So
  `PlanConservativity.BodyKeeps Q (Framed 2 0)` fails for every call domain holding `linkValue 1`: the missing
  premise is a contract on the VALUE the recursive answer returns, as in
  `PlanConservativityKeepsGuards.bodyKeepsGiven_refuted`.
* A suspended written `.Algorithm` invocation can record its own callee while answering a VALUE demand.
  `bodyKeeps_demand_refuted` applies to every `BinderCalls` and `ConsumerCalls` domain, which both
  contain that demand. Its heap is a witness for `Framed`; the counterexample assumes no public flight.
* **The record-free bodies need no such contract** (`recordFree_keeps_under_selfRec`): under the same answer,
  the bodies of `CalleeRecords.RecordFree` keep the invariant.
* **WHOLE RUNS.** On genuine source programs whose runs record callees (`R.Algorithm(0)`, the captured-call
  and alias receivers, the address-bearing result), an E-26 breakpoint finds no request entered outside
  `PlanCallees` (`unplanned`), while a second one confirms that requests ARE entered with a callee record on
  the heap (`recorded`): the checks are not vacuous.
* The axiom footprints of the principal theorems.
-/

namespace KatLang.HeapInsertionInvariantGuards

open KatLang.HeapInsertion (Frame)
open KatLang.PlanAlgorithmBridge (PlanCallees Unrecorded)
open KatLang.PlanConservativity (Keeps BodyKeeps)
open KatLang.CalleeRecords (RecordFree)
open KatLang.HeapInsertionInvariant

/-! ## The state-only obligation at a recording body -/

/-- An answer that changes no state and answers every VALUE demand with the reference of cell 0; every other
    question is incomplete. -/
def selfRec : EvalRec := fun c =>
  match c with
  | .demandNeedRecursive _ => (pure (Result.callRef 0, 1) : EvalM CountedResult)
  | _ => EvalM.incomplete

/-- `selfRec` keeps EVERY state predicate: it never changes the state. -/
theorem selfRec_keeps (P : EvalState → Prop) : ∀ c, Keeps P (selfRec c) := by
  intro c s hP hne
  cases c <;> first | exact hP | exact absurd rfl hne

/-- The plan cell: the written invocation `F(1)` on the call route, with no callee record. -/
def planCell : NeedCell :=
  { suspension := .expression (.call (.resolve "F") [.num 1]) { callStack := [] } [], route := some .call }

/-- A link whose recorded receiver cell is the plan cell. -/
def linkCell : NeedCell := { suspension := .ready (.atom 0, 1), receiver := some 0 }

def witness : EvalState := { needs := #[planCell, linkCell] }

/-- The witness satisfies the invariant at base 2 and plan cell 0. -/
theorem witness_framed : Framed 2 0 witness := by
  refine ⟨⟨by decide, Nat.le_refl 2, rfl⟩, fun b cell hb hsome => ?_⟩
  have hnone : cell.callee = none := by
    rcases b with _ | _ | b
    · cases hb; rfl
    · cases hb; rfl
    · cases hb
  rw [hnone] at hsome
  cases hsome

/-- **The link VALUE under `selfRec` records the plan cell's callee.** -/
theorem linkValue_records :
    ((evalStep selfRec (.linkValue 1)).runState witness).1 = .ok (.callRef 0, 1) ∧
      (((evalStep selfRec (.linkValue 1)).runState witness).2.needs[0]?).bind NeedCell.callee = some 2 :=
  ⟨rfl, rfl⟩

/-- **THE STATE-ONLY KEEPING OBLIGATION OF THE INVARIANT IS FALSE** on every call domain that holds the link
    VALUE at address 1: the recursive answer keeps every state predicate, and the body records the callee of
    the plan cell its answer names. -/
theorem bodyKeeps_framed_refuted (Q : EvalCall → Prop) (hQ : Q (.linkValue 1)) : ¬ BodyKeeps Q (Framed 2 0) := by
  intro keep
  have claim := keep selfRec (fun c _ => selfRec_keeps _ c) (.linkValue 1) hQ witness witness_framed
    (by rw [linkValue_records.1]; nofun)
  have hu : Unrecorded 0 ((evalStep selfRec (.linkValue 1)).runState witness).2 := claim.unrecorded
  unfold Unrecorded at hu
  rw [linkValue_records.2] at hu
  cases hu

/-- **A record-free body keeps the invariant under the same answer**: the consumer and the binder of a
    collection builtin, whatever their arguments, from every state of the invariant. -/
theorem recordFree_keeps_under_selfRec (base plan : Nat) (c : EvalCall) (hc : RecordFree c) :
    Keeps (Framed base plan) (evalStep selfRec c) :=
  framed_bodyKeepsAt base plan selfRec (fun c' => selfRec_keeps _ c') c hc

/-- The binder's arity refusal has no recursive request. The singleton domain therefore satisfies the
    original `BodyKeeps` obligation for any state predicate. -/
theorem bodyKeeps_refusedBinder (P : EvalState → Prop) (b : Builtin) (m : SequenceBuiltinMetadata)
    (args : List ResolvedArgumentAlgorithm) (ctx : EvalCtx) (env : ValEnv)
    (h : (collectSequenceCallableCallItems args).length ≠ 1 + m.suffixArgs.length) :
    BodyKeeps (fun c => c = .bindSequenceBuiltinArguments b m args ctx env) P := by
  rintro rec _ _ rfl s hs _
  change P ((EvalBody.bindSequenceBuiltinArguments rec b m args ctx env).runState s).2
  rw [KatLang.HeapInsertionBinderExits.body_arity rec b m args ctx env h]
  exact hs

/-- A suspended written invocation with an established algorithm route and an unrecorded callee. -/
private def demandState : EvalState :=
  let source := Expr.dotMember (.num 3) "Algorithm" (.resolve "Algorithm") (some [.num 0])
  { needs := #[{ suspension := .expression source { callStack := [] } [], route := some .algorithm }] }

private theorem demandState_framed : Framed 1 0 demandState := by
  apply framed_at_flight (a := 0) (x := demandState) (ha := rfl) (hnone := rfl)
  intro b cell hb hsome
  cases b with
  | zero => cases hb; cases hsome
  | succ b => cases hb

/-- Even if every recursive answer fails with an ordinary error in its entry state, the demand can record
    the callee before that error. The binder and consumer call domains both require the demand at address 0. -/
theorem bodyKeeps_demand_refuted (Q : EvalCall → Prop) (hQ : Q (.demandNeedRecursive 0)) :
    ¬ BodyKeeps Q (Framed 1 0) := by
  let recErr : EvalRec := fun _ => .error .demandCycle
  let run := (evalStep recErr (.demandNeedRecursive 0)).runState demandState
  have ordinary : run.1.isIncomplete = false := rfl
  have recorded : (run.2.needs[0]?).bind NeedCell.callee = some 1 := rfl
  intro keep
  have hk := keep recErr (fun _ _ _ hs _ => hs) _ hQ demandState demandState_framed
  have complete : run.1 ≠ .error .fuelExhausted := by
    intro he
    rw [he] at ordinary
    cases ordinary
  have hu : Unrecorded 0 run.2 := (hk complete).unrecorded
  unfold Unrecorded at hu
  rw [recorded] at hu
  cases hu

/-! ## Whole runs -/

open KatLang.PlanAlgorithmBridgeInstances (planCalleesB)
open KatLang.PlanAlgorithmBridgeInstances.Source (program R fb callN)

/-- The public run of `e` finishes without meeting `stop` at a request entry (E-26). -/
def finishesAvoiding (e : Expr) (stop : EvaluatorDialogue.Stop) : Bool :=
  !((PublicRunBridge.runResultWith (BreakpointReplay.openBreakAt stop initialFuel) e []).runState
    EvalState.empty).1.isIncomplete

/-- The public run of `e` finishes, and meets `stop` at a request entry. -/
def stops (e : Expr) (stop : EvaluatorDialogue.Stop) : Bool :=
  finishesAvoiding e (fun _ _ => false) && !finishesAvoiding e stop

/-- A request entered outside `PlanCallees`. -/
def unplanned : EvaluatorDialogue.Stop := fun _ s => !planCalleesB s

/-- A request entered with a callee record on the heap. -/
def recorded : EvaluatorDialogue.Stop := fun _ s => s.needs.any (fun cell => cell.callee.isSome)

/-- A request entered with a callee record on a cell that is no written invocation. -/
def strayRecord : EvaluatorDialogue.Stop := fun _ s =>
  s.needs.any (fun cell => cell.callee.isSome && (NeedPlan.ofSuspension? cell.suspension).isNone)

/-- `R.Algorithm(0)`, the non-self-observing control of the bridge instances. -/
def control : Expr := program [.dotMember R "Algorithm" fb (some [.num 0])]

/-- `(R.Algorithm)(0)`, the grouped form. -/
def controlGrouped : Expr := program [.call (.dotMember R "Algorithm" fb none) [.num 0]]

/-- `Capture(F(0)).Algorithm(0)`: the receiver read itself captures. -/
def capturedCall : Expr := program [.dotMember (KatLang.PlanAlgorithmBridgeInstances.Source.capture (callN "F" [.num 0])) "Algorithm" fb (some [.num 0])]

/-- `RA.Algorithm(0)` with `RA = R`: an alias receiver. -/
def aliasReceiver : Expr := program [.dotMember (.resolve "RA") "Algorithm" fb (some [.num 0])]

/-- `Capture(Mk(1)).Algorithm(2)`: an address-bearing result. -/
def addressBearing : Expr := program [.dotMember (KatLang.PlanAlgorithmBridgeInstances.Source.capture (callN "Mk" [.num 1])) "Algorithm" fb (some [.num 2])]

-- Each run completes, and some request is entered with a callee record on the heap.
#guard stops control recorded
#guard stops controlGrouped recorded
#guard stops capturedCall recorded
#guard stops aliasReceiver recorded
#guard stops addressBearing recorded

-- A genuine public entry has an unrecorded written invocation to which `public_entries_framed` applies.
#guard stops control (fun _ s => planCalleesB s && s.needs.any (fun cell =>
  cell.callee.isNone && (NeedPlan.ofSuspension? cell.suspension).isSome))

-- No request of these runs is entered outside `PlanCallees` (`public_entries_planCallees`).
#guard finishesAvoiding control unplanned
#guard finishesAvoiding controlGrouped unplanned
#guard finishesAvoiding capturedCall unplanned
#guard finishesAvoiding aliasReceiver unplanned
#guard finishesAvoiding addressBearing unplanned
#guard finishesAvoiding control strayRecord
#guard finishesAvoiding addressBearing strayRecord

-- The decider has teeth: the stray cell fails it, and the witness heaps pass.
#guard !planCalleesB { needs := #[strayCell] }
#guard planCalleesB witness
#guard !planCalleesB { needs := #[{ planCell with callee := some 1 }, strayCell] }
#guard planCalleesB { needs := #[{ planCell with callee := some 1 }, linkCell] }

/-! ## Axiom audit -/

/-- info: 'KatLang.CalleeRecords.evalStep_disc' depends on axioms: [propext, Classical.choice, Quot.sound] -/
#guard_msgs (whitespace := lax) in #print axioms KatLang.CalleeRecords.evalStep_disc

/-- info: 'KatLang.CalleeRecords.evalStep_disc_of_recordFree' depends on axioms: [propext, Classical.choice, Quot.sound] -/
#guard_msgs (whitespace := lax) in #print axioms KatLang.CalleeRecords.evalStep_disc_of_recordFree

/-- info: 'KatLang.CalleeRecords.EvalBody.algorithmOfValue_disc_at' depends on axioms: [propext, Classical.choice, Quot.sound] -/
#guard_msgs (whitespace := lax) in #print axioms KatLang.CalleeRecords.EvalBody.algorithmOfValue_disc_at

/-- info: 'KatLang.HeapInsertionInvariant.evalUnbounded_recorded' depends on axioms: [propext, Classical.choice, Quot.sound] -/
#guard_msgs (whitespace := lax) in #print axioms KatLang.HeapInsertionInvariant.evalUnbounded_recorded

/-- info: 'KatLang.HeapInsertionInvariant.public_entries_planCallees' depends on axioms: [propext, Classical.choice, Quot.sound] -/
#guard_msgs (whitespace := lax) in #print axioms KatLang.HeapInsertionInvariant.public_entries_planCallees

/-- info: 'KatLang.HeapInsertionInvariant.keeps_framed_production' depends on axioms: [propext, Classical.choice, Quot.sound] -/
#guard_msgs (whitespace := lax) in #print axioms KatLang.HeapInsertionInvariant.keeps_framed_production

/-- info: 'KatLang.HeapInsertionInvariant.framed_bodyKeepsAt' depends on axioms: [propext, Classical.choice, Quot.sound] -/
#guard_msgs (whitespace := lax) in #print axioms KatLang.HeapInsertionInvariant.framed_bodyKeepsAt

/-- info: 'KatLang.HeapInsertionInvariant.consumerAdmissible_framed' depends on axioms: [propext, Classical.choice, Quot.sound] -/
#guard_msgs (whitespace := lax) in #print axioms KatLang.HeapInsertionInvariant.consumerAdmissible_framed

/-- info: 'KatLang.HeapInsertionInvariant.collection_bodyInsertedAt_framed' depends on axioms: [propext, Classical.choice, Quot.sound] -/
#guard_msgs (whitespace := lax) in #print axioms KatLang.HeapInsertionInvariant.collection_bodyInsertedAt_framed

/-- info: 'KatLang.HeapInsertionInvariant.tail_entries_planCallees' depends on axioms: [propext, Classical.choice, Quot.sound] -/
#guard_msgs (whitespace := lax) in #print axioms KatLang.HeapInsertionInvariant.tail_entries_planCallees

/-- info: 'KatLang.HeapInsertionInvariant.inserted_production_framed' depends on axioms: [propext, Classical.choice, Quot.sound] -/
#guard_msgs (whitespace := lax) in #print axioms KatLang.HeapInsertionInvariant.inserted_production_framed

/-- info: 'KatLang.HeapInsertionInvariant.public_entries_framed' depends on axioms: [propext, Classical.choice, Quot.sound] -/
#guard_msgs (whitespace := lax) in #print axioms KatLang.HeapInsertionInvariant.public_entries_framed

/-- info: 'KatLang.HeapInsertionInvariant.algorithm_bridge_dot_framed' depends on axioms: [propext, Classical.choice, Quot.sound] -/
#guard_msgs (whitespace := lax) in #print axioms KatLang.HeapInsertionInvariant.algorithm_bridge_dot_framed

/-- info: 'KatLang.HeapInsertionInvariant.algorithm_bridge_grouped_param_framed' depends on axioms: [propext, Classical.choice, Quot.sound] -/
#guard_msgs (whitespace := lax) in #print axioms KatLang.HeapInsertionInvariant.algorithm_bridge_grouped_param_framed

/-- info: 'KatLang.HeapInsertionInvariantGuards.bodyKeeps_framed_refuted' depends on axioms: [propext, Classical.choice, Quot.sound] -/
#guard_msgs (whitespace := lax) in #print axioms KatLang.HeapInsertionInvariantGuards.bodyKeeps_framed_refuted

/-- info: 'KatLang.HeapInsertionInvariant.bodyKeeps_framed_iff' depends on axioms: [propext, Classical.choice, Quot.sound] -/
#guard_msgs (whitespace := lax) in #print axioms KatLang.HeapInsertionInvariant.bodyKeeps_framed_iff

end KatLang.HeapInsertionInvariantGuards
