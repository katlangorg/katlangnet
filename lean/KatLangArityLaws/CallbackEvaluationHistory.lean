import KatLangArityLaws.CallbackEvaluationConsumers
import KatLangArityLaws.PlanActiveCells

open KatLang KatLang.EvaluatorCore KatLang.EvaluatorInstallation
open KatLang.RepeatedSpread (settled settled_run production_is_settled)

/-!
# A lazy `map` position or `filter` verdict from its allocation to a later demand (E-42, December 2026)

`demand_map_position` and `demand_filter_verdict` (`CallbackEvaluationConsumers.lean`) hold in a state in which the
demanded cell is present, holds the stage's application and is suspended. This module obtains the first two premises
from the stage's own allocation and follows the cell through the rest of the same execution: intervening allocations,
other demands and nested evaluation. A first demand requires the SUSPENDED state. During the demand the cell is
EVALUATING, and publication makes it COMPLETED. The suspension field survives all three states.

* § 1, THE DEMAND BY STATE. `demand_applied_cases`, `demand_map_cases` and `demand_filter_cases`: in EVERY state, a
  demand of a cell holding an application is the first demand (`demanded`) when the cell is suspended, the cycle
  error writing nothing when it is evaluating (`demand_evaluating`), and the stored outcome changing nothing when it
  is completed (`byState`; `byState_suspended` reads off the first case).
* § 2, WHAT SURVIVES. `later_demand`, `later_map_demand` and `later_filter_demand`: a cell that holds an application
  in one state holds the same application in every state whose heap keeps that state's (`CallPlan.HeapKept`, E-2):
  the same callee, supplied cells with their source metadata, context, environment and name. Every production
  operation keeps the heap it starts from (`EvaluatorDiscipline.evalUnbounded_disciplined`), and so does every
  sequence of them, so E-2 already suffices for presence and the suspension field.
* § 3, A DEMAND IN FLIGHT. `in_flight`: the first demand's computation runs from `marked a s`, where the cell is
  neither suspended nor completed. A two-state law ("suspended or completed in every reachable state") is
  therefore FALSE inside a demand. `reentry`: after any computation that keeps `evaluating` marks (every production
  operation and every sequence of them, E-18.3) run from that state, the cell is still evaluating, and a demand of
  it is the cycle error and writes nothing. `nested_production` also carries the entire heap relation from before
  the mark through a nested production operation. `first_demand_publishes`, `incomplete_entry` and `stored_outcome`: a
  completed first demand (a value or an error) publishes the outcome it returns, kept in every later state whose
  heap keeps that one, where a demand returns it and changes nothing. An incomplete first demand returns its entry
  state, where the cell is suspended again. This is production's handling of incompleteness. The raw
  `NeedDemand.step` propagates the inner state (`NeedControl.Memo.suspended_incomplete`).
* § 4, TWO STATES WHERE NO DEMAND IS IN FLIGHT. `idle_cases` is the two-state corollary, restricted to states in
  which the cell is NOT evaluating. `idle_at_allocation`, `first_demand_publishes`, `incomplete_entry` and
  `idle_after_completion` give that premise at allocation, on return from a first demand (complete or incomplete)
  and in every heap keeping a completed cell. `ActiveCells.production_noNewMarks` traces every mark at the exit
  of a completed production operation back to its entry. Thus `idle_of_history` obtains both cases for a cell
  idle at entry, and `idle_applied_after_production` supplies the history for every deferred application. The
  entry matters: the nested demand in `nested_cycle` completes with an error and keeps its caller's mark.
  Incomplete results are distinct: the raw shell leaves its new mark behind (`ActiveCells.step_incomplete_leaves_mark`,
  `ActiveCells.body_step_incomplete_breaks_noNewMarks`), whereas production returns its entry state (`incomplete_entry`).
* § 5, THE STAGE ALLOCATIONS, EXACTLY. `mapItems_run`, `mapCandidates_run`, `filterItems_run` and
  `filterCandidates_run`: the cells each `LazyList` stage appends and the addresses it returns, from every state,
  with nothing evaluated, projected or demanded and nothing else changed (`mapM_loop_appends` over `Appends`
  steps; `appended_kept`: every earlier cell, an element's included, is left as it was).
  `mapItems_position`, `mapCandidates_position`, `filterItems_verdict` and `filterCandidates_verdict`: each address
  the result names holds the stage's application over the cells the stage supplied. `map_stage_exit`,
  `filter_stage_exit`, `map_pending_exit` and `filter_pending_exit`: the `map` and `filter` bodies over a nonempty
  known collection or a pending list END in that allocation, over the callback cell `stageCallback` reads, with no
  source metadata, for every recursive answer; `production_exit` lifts a completed body run to production.
* § 6, FROM THE ALLOCATION TO ANY LATER DEMAND. `map_position_history`, `map_candidate_history`,
  `filter_verdict_history` and `filter_candidate_history`: the address a stage returns, in every state whose heap
  keeps the stage's exit heap, holds its application, and a demand there is the three-state demand of the
  position or verdict computation (`mappedPosition`, `filteredVerdict`) over the stage's own cells. For all four,
  `first_of_history` obtains both the lookup and application from history given only the suspended state at that
  address. `HeapKept` alone neither guarantees that state nor certifies that a proposed later heap was reached.
  `map_production_history` and `filter_pending_production_history` run the whole chain for production's `map` over
  known positions and `filter` over a pending list: the builtin's production run, then ANY disciplined
  computation, then the demand.
* § 7, THE THREE CASES. `map_item_failure_read_twice`: a position whose element failed fails with that error,
  nested, at its first demand without reading the mapper, and returns the same failure at every later read.
  `rejected_marker_skips` and `rejected_verdict_skips`: a verdict whose source verdict rejected its candidate is
  false without projecting its predicate or demanding the element. When the source verdict was already
  rejected, every cell except the verdict is left as it was. `nested_filter_history` is that case from the outer
  stage's allocation. `nested_filter_rejection` follows both stages, given a rejecting demand of the inner verdict.
  `skipped_position` recovers the premises of `demand_map_position` at every later state in which the position is
  still suspended, whatever other positions were demanded meanwhile. Nothing assumes an eventual demand.

The `example`s of § 8 instantiate these theorems on heaps built by the stages themselves and are checked by the
kernel. They are not executable guards; the guards of `CallbackEvaluationGuards.lean` are earlier evidence and are
not repeated here.

Not claimed: which positions a consumer demands, and whether a consumer skips a position (E-24); the binding of a
builtin's collection and controls and the `stageCallback` read (E-19, E-32, E-33), which the exit theorems take as
premises; which earlier state a completed cell's outcome was computed from, when only a later state is known; C#.
-/

namespace KatLang.CallbackEvaluation.History

open KatLang.CallbackEvaluation
open KatLang.CallPlan (HeapKept Disciplined)

/-! ## 1. The demand, by the state it finds the cell in -/

/-- **RE-ENTRY.** A demand that finds its cell `evaluating` is the cycle error and writes nothing. -/
theorem demand_evaluating {a : Nat} {s : EvalState} {cell : NeedCell} (hc : s.needs[a]? = some cell)
    (hs : cell.state = .evaluating) : (demandNeedRecursive a).runState s = (.error .demandCycle, s) :=
  WhileRoundProduction.production_of_answer_free (.demandNeedRecursive a) s (.error .demandCycle, s)
    (fun _ => KatLang.NeedControl.Production.evaluating_cycle _ _ _ a s cell hc hs) (by intro h; cases h)

/-- What a demand of cell `a`, whose computation is `m`, does from `s` when it finds the cell in a state: the first
    demand, the cycle error, or the stored outcome. The last two write nothing. -/
def byState (a : Nat) (m : EvalM CountedResult) (s : EvalState) :
    NeedState → EvalOutcome CountedResult × EvalState
  | .suspended => demanded a m s
  | .evaluating => (.error .demandCycle, s)
  | .completed outcome => (.ofExcept outcome, s)

/-- Where the cell is suspended, `byState` is the first demand. -/
theorem byState_suspended (a : Nat) (m : EvalM CountedResult) (s : EvalState) {state : NeedState}
    (h : state = .suspended) : byState a m s state = demanded a m s := by
  rw [h]; rfl

theorem demand_by_state {a : Nat} {s : EvalState} {cell : NeedCell} (hc : s.needs[a]? = some cell)
    {m : EvalM CountedResult}
    (hfirst : cell.state = .suspended → (demandNeedRecursive a).runState s = demanded a m s) :
    (demandNeedRecursive a).runState s = byState a m s cell.state := by
  cases hs : cell.state with
  | suspended => exact hfirst hs
  | evaluating => exact demand_evaluating hc hs
  | completed o => exact WhileRoundProduction.completed_cell_reused a s cell o hc hs

/-- **THE DEMAND OF A DEFERRED APPLICATION, IN EVERY STATE** (`demand_applied` is the suspended case). -/
theorem demand_applied_cases {a : Nat} {s : EvalState} {cell : NeedCell} (hc : s.needs[a]? = some cell)
    {callee : Algorithm} {cells : List NeedSupply.Sourced} {ctx : EvalCtx} {env : ValEnv} {name : String}
    (happ : cell.suspension = .applied callee cells ctx env name) :
    (demandNeedRecursive a).runState s =
      byState a (evalSuppliedCallCounted .none callee cells ctx env name) s cell.state :=
  demand_by_state hc fun hs => demand_applied hc hs happ

/-- **A `map` POSITION, IN EVERY STATE** (`demand_map_position` is the suspended case). -/
theorem demand_map_cases {a : Nat} {s : EvalState} {cell : NeedCell} (hc : s.needs[a]? = some cell)
    {item : Nat} {mapper : NeedSupply.Sourced} {ctx : EvalCtx} {env : ValEnv} {name : String}
    (happ : cell.suspension = .applied (.builtin .mappedBuiltin) [(item, none), mapper] ctx env name) :
    (demandNeedRecursive a).runState s = byState a (mappedPosition item mapper.1 ctx env) s cell.state :=
  demand_by_state hc fun hs => demand_map_position hc hs happ

/-- **A `filter` VERDICT, IN EVERY STATE** (`demand_filter_verdict` is the suspended case). -/
theorem demand_filter_cases {a : Nat} {s : EvalState} {cell : NeedCell} (hc : s.needs[a]? = some cell)
    {predicate : NeedSupply.Sourced} {item marker source offset : Nat} {ctx : EvalCtx} {env : ValEnv}
    {name : String}
    (happ : cell.suspension = .applied (.builtin .keptBuiltin)
      [predicate, (item, none), (marker, none), (source, none), (offset, none)] ctx env name) :
    (demandNeedRecursive a).runState s =
      byState a (filteredVerdict predicate.1 item marker source offset ctx env) s cell.state :=
  demand_by_state hc fun hs => demand_filter_verdict hc hs happ

/-! ## 2. What survives between two states -/

/-- In a heap that keeps another (E-2), a cell is still present with its whole suspension, and a completed outcome
    is still there. -/
theorem kept_cell {h h' : Array NeedCell} (hk : HeapKept h h') {a : Nat} {cell : NeedCell}
    (hc : h[a]? = some cell) : ∃ cell', h'[a]? = some cell' ∧ cell'.suspension = cell.suspension ∧
      ∀ o, cell.state = .completed o → cell'.state = .completed o := by
  obtain ⟨cell', hc', k⟩ := hk a cell hc
  exact ⟨cell', hc', k.suspension, k.completed⟩

/-- **A LATER DEMAND.** A cell holding an application at `s₀` holds the same application in every state `t` whose
    heap keeps `s₀`'s, and a demand from `t` is the three-state demand of that application. -/
theorem later_demand {s₀ t : EvalState} (hk : HeapKept s₀.needs t.needs) {a : Nat} {cell₀ : NeedCell}
    (h₀ : s₀.needs[a]? = some cell₀) {callee : Algorithm} {cells : List NeedSupply.Sourced} {ctx : EvalCtx}
    {env : ValEnv} {name : String} (happ : cell₀.suspension = .applied callee cells ctx env name) :
    ∃ cell, t.needs[a]? = some cell ∧ cell.suspension = .applied callee cells ctx env name ∧
      (demandNeedRecursive a).runState t =
        byState a (evalSuppliedCallCounted .none callee cells ctx env name) t cell.state := by
  obtain ⟨cell, hc, hsusp, _⟩ := kept_cell hk h₀
  exact ⟨cell, hc, hsusp.trans happ, demand_applied_cases hc (hsusp.trans happ)⟩

/-- `later_demand` for a `map` position. -/
theorem later_map_demand {s₀ t : EvalState} (hk : HeapKept s₀.needs t.needs) {a : Nat} {cell₀ : NeedCell}
    (h₀ : s₀.needs[a]? = some cell₀) {item : Nat} {mapper : NeedSupply.Sourced} {ctx : EvalCtx} {env : ValEnv}
    {name : String}
    (happ : cell₀.suspension = .applied (.builtin .mappedBuiltin) [(item, none), mapper] ctx env name) :
    ∃ cell, t.needs[a]? = some cell ∧
      cell.suspension = .applied (.builtin .mappedBuiltin) [(item, none), mapper] ctx env name ∧
      (demandNeedRecursive a).runState t = byState a (mappedPosition item mapper.1 ctx env) t cell.state := by
  obtain ⟨cell, hc, hsusp, _⟩ := kept_cell hk h₀
  exact ⟨cell, hc, hsusp.trans happ, demand_map_cases hc (hsusp.trans happ)⟩

/-- `later_demand` for a `filter` verdict. -/
theorem later_filter_demand {s₀ t : EvalState} (hk : HeapKept s₀.needs t.needs) {a : Nat} {cell₀ : NeedCell}
    (h₀ : s₀.needs[a]? = some cell₀) {predicate : NeedSupply.Sourced} {item marker source offset : Nat}
    {ctx : EvalCtx} {env : ValEnv} {name : String}
    (happ : cell₀.suspension = .applied (.builtin .keptBuiltin)
      [predicate, (item, none), (marker, none), (source, none), (offset, none)] ctx env name) :
    ∃ cell, t.needs[a]? = some cell ∧
      cell.suspension = .applied (.builtin .keptBuiltin)
        [predicate, (item, none), (marker, none), (source, none), (offset, none)] ctx env name ∧
      (demandNeedRecursive a).runState t =
        byState a (filteredVerdict predicate.1 item marker source offset ctx env) t cell.state := by
  obtain ⟨cell, hc, hsusp, _⟩ := kept_cell hk h₀
  exact ⟨cell, hc, hsusp.trans happ, demand_filter_cases hc (hsusp.trans happ)⟩

/-! ## 3. A demand in flight -/

theorem marked_at {a : Nat} {s : EvalState} {cell : NeedCell} (hc : s.needs[a]? = some cell) :
    (marked a s).needs[a]? = some { cell with state := .evaluating } := by
  simp [marked, Array.getElem?_modify, hc]

theorem marked_other {a b : Nat} (hab : a ≠ b) (s : EvalState) : (marked a s).needs[b]? = s.needs[b]? := by
  simp [marked, Array.getElem?_modify, hab]

theorem publish_other {a b : Nat} (hab : a ≠ b) (o : Except Error CountedResult) (s : EvalState) :
    (publish a o s).needs[b]? = s.needs[b]? := by
  simp [publish, Array.getElem?_modify, hab]

/-- **THE OBSTRUCTION.** The first demand's computation runs from `marked a s` (`demand_applied`), where the cell is
    neither suspended nor completed: no two-state law holds there. -/
theorem in_flight {a : Nat} {s : EvalState} {cell : NeedCell} (hc : s.needs[a]? = some cell) :
    ∃ cell', (marked a s).needs[a]? = some cell' ∧ cell'.state = .evaluating ∧
      cell'.suspension = cell.suspension ∧
      (demandNeedRecursive a).runState (marked a s) = (.error .demandCycle, marked a s) :=
  ⟨_, marked_at hc, rfl, rfl, demand_evaluating (marked_at hc) rfl⟩

/-- **RE-ENTRY AT EVERY DEPTH.** After any computation that keeps every `evaluating` mark (every production operation,
    `ActiveCells.evalUnbounded_actDisc`, and every sequence of them) run from the state the demand's computation
    starts from, the cell is still evaluating, and a demand of it is the cycle error and writes nothing. -/
theorem reentry {a : Nat} {s : EvalState} {cell : NeedCell} (hc : s.needs[a]? = some cell) {α : Type}
    (n : EvalM α) (hn : KatLang.ActiveCells.ActDisc n) :
    ∃ cell', (n.runState (marked a s)).2.needs[a]? = some cell' ∧ cell'.state = .evaluating ∧
      (demandNeedRecursive a).runState (n.runState (marked a s)).2 =
        (.error .demandCycle, (n.runState (marked a s)).2) := by
  obtain ⟨cell', hc', k⟩ := hn (marked a s) a _ (marked_at hc)
  exact ⟨cell', hc', k.active rfl, demand_evaluating hc' (k.active rfl)⟩

/-- From just before a first demand through the mark and any nested production operation. The heap relation
    carries every other lazy position too, so its history applies inside this demand. -/
theorem nested_production {a : Nat} {s : EvalState} {cell : NeedCell} (hc : s.needs[a]? = some cell)
    (hs : cell.state = .suspended) (c : EvalCall) :
    let t := ((evalUnbounded c).runState (marked a s)).2
    HeapKept s.needs t.needs ∧
      (∃ cell', t.needs[a]? = some cell' ∧ cell'.state = .evaluating ∧ cell'.suspension = cell.suspension) ∧
      (demandNeedRecursive a).runState t = (.error .demandCycle, t) := by
  intro t
  have hk : HeapKept s.needs t.needs := (CallPlan.keep_withState_evaluating s a cell hc hs).trans
    (EvaluatorDiscipline.evalUnbounded_disciplined c (marked a s))
  obtain ⟨cell', hc', active, cycle⟩ := reentry hc _ (ActiveCells.evalUnbounded_actDisc c)
  obtain ⟨other, ho, kept⟩ := hk a cell hc
  have eq : other = cell' := Option.some.inj (ho.symm.trans hc')
  exact ⟨hk, ⟨cell', hc', active, eq ▸ kept.suspension⟩, cycle⟩

/-- Every production demand keeps the heap it starts from (E-2). -/
theorem demand_keeps (a : Nat) (s : EvalState) :
    HeapKept s.needs ((demandNeedRecursive a).runState s).2.needs :=
  EvaluatorDiscipline.evalUnbounded_disciplined (.demandNeedRecursive a) s

/-- **A COMPLETED FIRST DEMAND PUBLISHES WHAT IT RETURNS.** The state it returns holds its outcome, a value or an
    error, in the cell, with the cell's suspension. -/
theorem first_demand_publishes {a : Nat} {s t : EvalState} {cell : NeedCell} (hc : s.needs[a]? = some cell)
    (hs : cell.state = .suspended) {callee : Algorithm} {cells : List NeedSupply.Sourced} {ctx : EvalCtx}
    {env : ValEnv} {name : String} (happ : cell.suspension = .applied callee cells ctx env name)
    {outcome : Except Error CountedResult} (hrun : (demandNeedRecursive a).runState s = (.ofExcept outcome, t)) :
    ∃ cell', t.needs[a]? = some cell' ∧ cell'.state = .completed outcome ∧ cell'.suspension = cell.suspension := by
  have hk : HeapKept s.needs t.needs := by
    have h := demand_keeps a s
    rw [hrun] at h
    exact h
  have hp := published hc _
    (EvaluatorDiscipline.evalUnbounded_disciplined (.evalSuppliedCallCounted .none callee cells ctx env name))
  have hfinal : ∃ cell', t.needs[a]? = some cell' ∧ cell'.state = .completed outcome := by
    rw [demand_applied hc hs happ, demanded] at hrun
    change ∀ o, ∃ cell', (publish a o ((evalSuppliedCallCounted .none callee cells ctx env name).runState
      (marked a s)).2).needs[a]? = some cell' ∧ cell'.state = .completed o at hp
    rcases hr : (evalSuppliedCallCounted .none callee cells ctx env name).runState (marked a s) with
      ⟨e | r | _, u⟩ <;> rw [hr] at hrun hp <;> cases outcome <;> cases hrun
    · exact hp _
    · exact hp _
  obtain ⟨cell', hc', hst⟩ := hfinal
  obtain ⟨c1, hc1, k1⟩ := hk a cell hc
  rw [hc'] at hc1
  cases hc1
  exact ⟨cell', hc', hst, k1.suspension⟩

/-- **AN INCOMPLETE DEMAND RETURNS ITS ENTRY STATE**, where the cell is as the demand found it: suspended, so the
    next demand is again a first demand. -/
theorem incomplete_entry {a : Nat} {s t : EvalState} {cell : NeedCell} (hc : s.needs[a]? = some cell)
    (hs : cell.state = .suspended) {callee : Algorithm} {cells : List NeedSupply.Sourced} {ctx : EvalCtx}
    {env : ValEnv} {name : String} (happ : cell.suspension = .applied callee cells ctx env name)
    (hrun : (demandNeedRecursive a).runState s = (.incomplete, t)) : t = s := by
  rw [demand_applied hc hs happ, demanded] at hrun
  rcases hr : (evalSuppliedCallCounted .none callee cells ctx env name).runState (marked a s) with
    ⟨e | r | _, u⟩ <;> rw [hr] at hrun <;> cases hrun
  rfl

/-- **LATER USE OF THE STORED OUTCOME.** After a completed first demand, every state whose heap keeps the one it
    returned has the cell completed with that outcome and the same suspension, and a demand there returns the
    outcome and changes nothing. A failure is read the same way at every later demand. -/
theorem stored_outcome {a : Nat} {s t : EvalState} {cell : NeedCell} (hc : s.needs[a]? = some cell)
    (hs : cell.state = .suspended) {callee : Algorithm} {cells : List NeedSupply.Sourced} {ctx : EvalCtx}
    {env : ValEnv} {name : String} (happ : cell.suspension = .applied callee cells ctx env name)
    {outcome : Except Error CountedResult} (hrun : (demandNeedRecursive a).runState s = (.ofExcept outcome, t))
    {u : EvalState} (hk : HeapKept t.needs u.needs) :
    (∃ cell', u.needs[a]? = some cell' ∧ cell'.state = .completed outcome ∧ cell'.suspension = cell.suspension) ∧
      (demandNeedRecursive a).runState u = (.ofExcept outcome, u) := by
  obtain ⟨c1, hc1, hst1, hsusp1⟩ := first_demand_publishes hc hs happ hrun
  obtain ⟨c2, hc2, hsusp2, hcomp2⟩ := kept_cell hk hc1
  exact ⟨⟨c2, hc2, hcomp2 _ hst1, hsusp2.trans hsusp1⟩,
    WhileRoundProduction.completed_cell_reused a u c2 outcome hc2 (hcomp2 _ hst1)⟩

/-! ## 4. Two states where no demand is in flight -/

/-- **THE TWO-STATE COROLLARY.** Where the cell is not `evaluating`, it is suspended and the demand is the first
    demand from there, or completed and the demand returns the stored outcome and changes nothing. -/
theorem idle_cases {a : Nat} {t : EvalState} {cell : NeedCell} (hc : t.needs[a]? = some cell)
    (hidle : cell.state ≠ .evaluating) {m : EvalM CountedResult}
    (hfirst : cell.state = .suspended → (demandNeedRecursive a).runState t = demanded a m t) :
    (cell.state = .suspended ∧ (demandNeedRecursive a).runState t = demanded a m t) ∨
      ∃ o, cell.state = .completed o ∧ (demandNeedRecursive a).runState t = (.ofExcept o, t) := by
  cases hs : cell.state with
  | suspended => exact .inl ⟨rfl, hfirst hs⟩
  | evaluating => exact absurd hs hidle
  | completed o => exact .inr ⟨o, rfl, WhileRoundProduction.completed_cell_reused a t cell o hc hs⟩

/-- A boundary: a cell as a stage allocates it is suspended. -/
theorem idle_at_allocation (suspension : NeedSuspension) :
    ({ suspension } : NeedCell).state = .suspended := rfl

/-- A boundary: once completed, a cell is completed with the same outcome in every state whose heap keeps that
    one, so no demand of it is in flight there. -/
theorem idle_after_completion {h h' : Array NeedCell} (hk : HeapKept h h') {a : Nat} {cell : NeedCell}
    (hc : h[a]? = some cell) {o : Except Error CountedResult} (hst : cell.state = .completed o) :
    ∃ cell', h'[a]? = some cell' ∧ cell'.state = .completed o ∧ cell'.state ≠ .evaluating := by
  obtain ⟨cell', hc', _, hcomp⟩ := kept_cell hk hc
  exact ⟨cell', hc', hcomp o hst, by rw [hcomp o hst]; intro h; cases h⟩

/-- **Completed boundaries.** The four stage histories below give the lookup, suspension and demand equation.
    To eliminate re-entry we need only idleness at the earlier address and the backward implication on marks.
    The latter composes across completed calls (`ActiveCells.NoNewMarks.trans`). -/
theorem idle_of_history {h : Array NeedCell} {t : EvalState} {a : Nat} {entry : NeedCell}
    (he : h[a]? = some entry) (hi : entry.state ≠ .evaluating) (hm : ActiveCells.NoNewMarks h t.needs)
    {susp : NeedSuspension} {m : EvalM CountedResult}
    (history : ∃ cell, t.needs[a]? = some cell ∧ cell.suspension = susp ∧
      (demandNeedRecursive a).runState t = byState a m t cell.state) :
    ∃ cell, t.needs[a]? = some cell ∧ cell.suspension = susp ∧
      ((cell.state = .suspended ∧ (demandNeedRecursive a).runState t = demanded a m t) ∨
        ∃ o, cell.state = .completed o ∧ (demandNeedRecursive a).runState t = (.ofExcept o, t)) := by
  obtain ⟨cell, hc, happ, hd⟩ := history
  exact ⟨cell, hc, happ, idle_cases hc (hm.idle he hi hc) (fun hs => hd.trans (byState_suspended a m t hs))⟩

/-- An idle application, including a newly allocated position or verdict, after any completed production call.
    E-2 supplies the history and E-42 excludes a new mark. Nothing is assumed about the exit cell. -/
theorem idle_applied_after_production {s : EvalState} {a : Nat} {entry : NeedCell}
    (he : s.needs[a]? = some entry) (hi : entry.state ≠ .evaluating)
    {callee : Algorithm} {cells : List NeedSupply.Sourced} {ctx : EvalCtx} {env : ValEnv} {name : String}
    (happ : entry.suspension = .applied callee cells ctx env name)
    (c : EvalCall) (hc : ProductionCompletes (evalUnbounded c) s) :
    let t := ((evalUnbounded c).runState s).2
    ∃ cell, t.needs[a]? = some cell ∧ cell.suspension = .applied callee cells ctx env name ∧
      ((cell.state = .suspended ∧ (demandNeedRecursive a).runState t =
        demanded a (evalSuppliedCallCounted .none callee cells ctx env name) t) ∨
        ∃ o, cell.state = .completed o ∧ (demandNeedRecursive a).runState t = (.ofExcept o, t)) :=
  idle_of_history he hi (ActiveCells.production_noNewMarks c s hc)
    (later_demand (EvaluatorDiscipline.evalUnbounded_disciplined c s) he happ)

/-- **Negative control.** The nested demand completes with a cycle error. Its entry is `marked a s`.
    Comparing its exit to the caller's *unmarked* state `s` would give a false conclusion even with E-2. -/
theorem nested_cycle {s : EvalState} {a : Nat} {cell : NeedCell} (he : s.needs[a]? = some cell)
    (hs : cell.state = .suspended) :
    let t := ((demandNeedRecursive a).runState (marked a s)).2
    (demandNeedRecursive a).runState (marked a s) = (.error .demandCycle, marked a s) ∧
      HeapKept s.needs t.needs ∧ ¬ ActiveCells.NoNewMarks s.needs t.needs := by
  obtain ⟨_, _, _, _, cycle⟩ := in_flight he
  obtain ⟨hk, ⟨active, ha, hstate, _⟩, _⟩ := nested_production he hs (.demandNeedRecursive a)
  refine ⟨cycle, hk, fun hm => ?_⟩
  obtain ⟨prior, hp, hpstate⟩ := hm a active ha hstate
  rw [he] at hp
  cases hp
  rw [hs] at hpstate
  cases hpstate

/-! ## 5. The stage allocations, exactly -/

/-- A step that appends cells and returns a value, both fixed by the heap size it starts from and its argument,
    changing nothing else. -/
def Appends {α β : Type} (f : α → EvalM β) (cells : Nat → α → List NeedCell) (out : Nat → α → β) : Prop :=
  ∀ x s, (f x).runState s =
    (.ok (out s.needs.size x), { s with needs := s.needs ++ (cells s.needs.size x).toArray })

/-- The cells such steps append over a list, from heap size `n`. -/
def spineCells {α : Type} (cells : Nat → α → List NeedCell) : Nat → List α → List NeedCell
  | _, [] => []
  | n, x :: xs => cells n x ++ spineCells cells (n + (cells n x).length) xs

/-- Their results. -/
def spineOut {α β : Type} (cells : Nat → α → List NeedCell) (out : Nat → α → β) : Nat → List α → List β
  | _, [] => []
  | n, x :: xs => out n x :: spineOut cells out (n + (cells n x).length) xs

/-- The heap size at which the step for item `i` starts. -/
def spineAt {α : Type} (cells : Nat → α → List NeedCell) : Nat → List α → Nat → Nat
  | n, x :: xs, .succ i => spineAt cells (n + (cells n x).length) xs i
  | n, _, _ => n

theorem mapM_loop_appends {α β : Type} {f : α → EvalM β} {cells : Nat → α → List NeedCell} {out : Nat → α → β}
    (h : Appends f cells out) : ∀ (xs : List α) (acc : List β) (s : EvalState),
    (List.mapM.loop f xs acc).runState s =
      (.ok (acc.reverse ++ spineOut cells out s.needs.size xs),
        { s with needs := s.needs ++ (spineCells cells s.needs.size xs).toArray })
  | [], acc, s => by simp [List.mapM.loop, spineOut, spineCells]
  | x :: xs, acc, s => by
    simp only [List.mapM.loop, EvalM.bind_runState]
    rw [h x s]
    simp only
    rw [mapM_loop_appends h xs]
    simp [spineOut, spineCells, Array.append_assoc]

theorem spineOut_at {α β : Type} (cells : Nat → α → List NeedCell) (out : Nat → α → β) :
    ∀ (xs : List α) (n i : Nat) (x : α), xs[i]? = some x →
      (spineOut cells out n xs)[i]? = some (out (spineAt cells n xs i) x)
  | [], _, _, _, h => by simp at h
  | y :: ys, n, 0, x, h => by simp at h; subst h; rfl
  | y :: ys, n, .succ i, x, h => by
    simp only [spineOut, List.getElem?_cons_succ, spineAt]
    exact spineOut_at cells out ys _ i x (by simpa using h)

theorem spineCells_at {α : Type} (cells : Nat → α → List NeedCell) :
    ∀ (xs : List α) (heap : Array NeedCell) (n : Nat), heap.size = n → ∀ (i : Nat) (x : α), xs[i]? = some x →
      ∀ (j : Nat) (c : NeedCell), (cells (spineAt cells n xs i) x)[j]? = some c →
        (heap ++ (spineCells cells n xs).toArray)[spineAt cells n xs i + j]? = some c
  | [], _, _, _, _, _, h, _, _, _ => by simp at h
  | y :: ys, heap, n, hn, 0, x, h, j, c, hj => by
    have hy : y = x := by simpa using h
    rw [← hy] at hj
    simp only [spineAt] at hj ⊢
    have hlt : j < (cells n y).length := by
      rcases Nat.lt_or_ge j (cells n y).length with hl | hl
      · exact hl
      · rw [List.getElem?_eq_none hl] at hj; cases hj
    rw [Array.getElem?_append_right (by omega), show n + j - heap.size = j by omega]
    simp only [spineCells, List.getElem?_toArray, List.getElem?_append_left hlt]
    exact hj
  | y :: ys, heap, n, hn, .succ i, x, h, j, c, hj => by
    simp only [spineAt] at hj ⊢
    have ih := spineCells_at cells ys (heap ++ (cells n y).toArray) (n + (cells n y).length) (by simp [hn]) i x
      (by simpa using h) j c hj
    simpa [spineCells, Array.append_assoc] using ih

/-- The heap a stage ends in keeps the one it started from (E-2); by the run equations below, every earlier cell is
    left exactly as it was. -/
theorem appended_kept (heap : Array NeedCell) (cells : List NeedCell) : HeapKept heap (heap ++ cells.toArray) :=
  KatLang.CallPlan.HeapKeeps.append KatLang.CallPlan.CellKept.refl heap _

theorem push_push (h : Array NeedCell) (a b : NeedCell) : (h.push a).push b = h ++ #[a, b] := by
  rw [← Array.toList_inj]; simp

theorem readyNeed_run (v : CountedResult) (s : EvalState) :
    (readyNeed v).runState s = (.ok s.needs.size, { s with needs := s.needs.push (readyCell v) }) := rfl

theorem allocateNeed_run (suspension : NeedSuspension) (s : EvalState) :
    (allocateNeed suspension).runState s = (.ok s.needs.size, { s with needs := s.needs.push { suspension } }) := rfl

/-- The cells `LazyList.itemCell` allocates for one source item: none for a deferred item, read through its own
    cell, and one Ready cell for a value. -/
def itemCells : Result → List NeedCell
  | .deferred _ => []
  | value => [readyCell (value, Result.valueCount value)]

/-- The cell `LazyList.itemCell` returns from heap size `n`. -/
def itemAt (n : Nat) : Result → Nat
  | .deferred cell => cell
  | _ => n

theorem itemCell_run (item : Result) (s : EvalState) :
    (LazyList.itemCell item).runState s =
      (.ok (itemAt s.needs.size item), { s with needs := s.needs ++ (itemCells item).toArray }) := by
  cases item <;> simp [LazyList.itemCell, itemAt, itemCells, readyNeed_run]

/-! ### `map` -/

/-- A position cell: the map step over an item cell and the mapper as supplied. -/
def positionCell (mapper : NeedSupply.Sourced) (ctx : EvalCtx) (env : ValEnv) (item : Nat) : NeedCell :=
  { suspension := .applied (.builtin .mappedBuiltin) [(item, none), mapper] ctx env "map transform" }

def mapCells (mapper : NeedSupply.Sourced) (ctx : EvalCtx) (env : ValEnv) (n : Nat) (item : Result) :
    List NeedCell :=
  itemCells item ++ [positionCell mapper ctx env (itemAt n item)]

def mapOut (n : Nat) (item : Result) : Result := .deferred (n + (itemCells item).length)

/-- **`map` over known positions, exactly**: per item, its Ready cell if it is a value, then its position cell. -/
theorem mapItems_run (mapper : NeedSupply.Sourced) (ctx : EvalCtx) (env : ValEnv) (items : List Result)
    (s : EvalState) : (LazyList.mapItems mapper ctx env items).runState s =
      (.ok (.listValue (spineOut (mapCells mapper ctx env) mapOut s.needs.size items)),
        { s with needs := s.needs ++ (spineCells (mapCells mapper ctx env) s.needs.size items).toArray }) := by
  unfold LazyList.mapItems List.mapM
  rw [EvalM.bind_runState, mapM_loop_appends (cells := mapCells mapper ctx env) (out := mapOut) ?step]
  · rfl
  · unfold Appends
    intro item t
    dsimp only
    rw [EvalM.bind_runState, itemCell_run]
    dsimp only
    rw [EvalM.bind_runState, mapped_cell_allocated]
    simp [mapCells, mapOut, positionCell]

/-- Item `i`'s position: the result's element `i`, a suspended cell holding the map step over the item's cell. -/
theorem mapItems_position (mapper : NeedSupply.Sourced) (ctx : EvalCtx) (env : ValEnv) {items : List Result}
    {i : Nat} {item : Result} (hi : items[i]? = some item) (heap : Array NeedCell) :
    let n := spineAt (mapCells mapper ctx env) heap.size items i
    (spineOut (mapCells mapper ctx env) mapOut heap.size items)[i]? =
        some (.deferred (n + (itemCells item).length)) ∧
      (heap ++ (spineCells (mapCells mapper ctx env) heap.size items).toArray)[n + (itemCells item).length]? =
        some (positionCell mapper ctx env (itemAt n item)) := by
  dsimp only
  refine ⟨spineOut_at _ _ items heap.size i item hi, ?_⟩
  refine spineCells_at _ items heap heap.size rfl i item hi _ _ ?_
  simp [mapCells]

/-- A mapped candidate: its position cell, and the candidate's own verdict cell. -/
def mapCandidateCells (mapper : NeedSupply.Sourced) (ctx : EvalCtx) (env : ValEnv) (_ : Nat)
    (candidate : Nat × Nat) : List NeedCell :=
  [positionCell mapper ctx env candidate.1]

def mapCandidateOut (n : Nat) (candidate : Nat × Nat) : Nat × Nat := (n, candidate.2)

/-- **`map` over a pending list, exactly**: one position cell per candidate, which keeps its verdict cell. -/
theorem mapCandidates_run (mapper : NeedSupply.Sourced) (ctx : EvalCtx) (env : ValEnv)
    (candidates : List (Nat × Nat)) (s : EvalState) :
    (LazyList.mapCandidates mapper ctx env candidates).runState s =
      (.ok (.pendingList (spineOut (mapCandidateCells mapper ctx env) mapCandidateOut s.needs.size candidates)),
        { s with needs := s.needs ++
          (spineCells (mapCandidateCells mapper ctx env) s.needs.size candidates).toArray }) := by
  unfold LazyList.mapCandidates List.mapM
  rw [EvalM.bind_runState,
    mapM_loop_appends (cells := mapCandidateCells mapper ctx env) (out := mapCandidateOut) ?step]
  · rfl
  · unfold Appends
    intro candidate t
    dsimp only
    rw [EvalM.bind_runState, mapped_cell_allocated]
    simp [mapCandidateCells, mapCandidateOut, positionCell]

theorem mapCandidates_position (mapper : NeedSupply.Sourced) (ctx : EvalCtx) (env : ValEnv)
    {candidates : List (Nat × Nat)} {i : Nat} {candidate : Nat × Nat} (hi : candidates[i]? = some candidate)
    (heap : Array NeedCell) :
    let n := spineAt (mapCandidateCells mapper ctx env) heap.size candidates i
    (spineOut (mapCandidateCells mapper ctx env) mapCandidateOut heap.size candidates)[i]? =
        some (n, candidate.2) ∧
      (heap ++ (spineCells (mapCandidateCells mapper ctx env) heap.size candidates).toArray)[n]? =
        some (positionCell mapper ctx env candidate.1) := by
  dsimp only
  refine ⟨spineOut_at _ _ candidates heap.size i candidate hi, ?_⟩
  exact spineCells_at (mapCandidateCells mapper ctx env) candidates heap heap.size rfl i candidate hi 0
    (positionCell mapper ctx env candidate.1) rfl

/-! ### `filter` -/

/-- A verdict cell: the filter step over the predicate as supplied and four cells. -/
def verdictCell (predicate : NeedSupply.Sourced) (ctx : EvalCtx) (env : ValEnv) (item marker source offset : Nat) :
    NeedCell :=
  { suspension := .applied (.builtin .keptBuiltin)
      [predicate, (item, none), (marker, none), (source, none), (offset, none)] ctx env "filter predicate" }

/-- One entry of `filter` over known positions, after the stage's source cell `source`: the item's Ready cell if it
    is a value, its index marker, its verdict, whose marker and offset are both the index marker. -/
def filterCells (predicate : NeedSupply.Sourced) (ctx : EvalCtx) (env : ValEnv) (source n : Nat)
    (entry : Result × Nat) : List NeedCell :=
  itemCells entry.1 ++ [readyCell (Result.atom (Int.ofNat entry.2), 1),
    verdictCell predicate ctx env (itemAt n entry.1) (n + (itemCells entry.1).length) source
      (n + (itemCells entry.1).length)]

def filterOut (n : Nat) (entry : Result × Nat) : Nat × Nat :=
  (itemAt n entry.1, n + (itemCells entry.1).length + 1)

/-- **`filter` over known positions, exactly**: the empty source cell, then per item its Ready cell if it is a
    value, its index marker and its verdict. -/
theorem filterItems_run (predicate : NeedSupply.Sourced) (ctx : EvalCtx) (env : ValEnv) (items : List Result)
    (s : EvalState) : (LazyList.filterItems predicate ctx env items).runState s =
      (.ok (.pendingList (spineOut (filterCells predicate ctx env s.needs.size) filterOut (s.needs.size + 1)
          items.zipIdx)),
        { s with needs := s.needs.push (readyCell (.pendingList [], 1)) ++
          (spineCells (filterCells predicate ctx env s.needs.size) (s.needs.size + 1) items.zipIdx).toArray }) := by
  unfold LazyList.filterItems List.mapM
  rw [EvalM.bind_runState, readyNeed_run]
  simp only
  rw [EvalM.bind_runState,
    mapM_loop_appends (cells := filterCells predicate ctx env s.needs.size) (out := filterOut) ?step]
  · simp
  · unfold Appends
    intro entry t
    dsimp only
    rw [EvalM.bind_runState, itemCell_run]
    dsimp only
    rw [EvalM.bind_runState, readyNeed_run]
    dsimp only
    rw [EvalM.bind_runState, allocateNeed_run]
    simp [filterCells, filterOut, verdictCell, Nat.add_assoc]

/-- Item `i`'s verdict: the result's candidate `i`, a suspended cell holding the filter step over the item's cell,
    with the index marker as marker and offset. -/
theorem filterItems_verdict (predicate : NeedSupply.Sourced) (ctx : EvalCtx) (env : ValEnv) {items : List Result}
    {i : Nat} {item : Result} (hi : items[i]? = some item) (heap : Array NeedCell) :
    let source := heap.size
    let cells := filterCells predicate ctx env source
    let n := spineAt cells (source + 1) items.zipIdx i
    let marker : Nat := n + (itemCells item).length
    (spineOut cells filterOut (source + 1) items.zipIdx)[i]? = some (itemAt n item, marker + 1) ∧
      (heap.push (readyCell (.pendingList [], 1)) ++
          (spineCells cells (source + 1) items.zipIdx).toArray)[marker + 1]? =
        some (verdictCell predicate ctx env (itemAt n item) marker source marker) := by
  dsimp only
  have hz : items.zipIdx[i]? = some (item, i) := by simp [List.getElem?_zipIdx, hi]
  refine ⟨spineOut_at _ _ _ (heap.size + 1) i _ hz, ?_⟩
  have h := spineCells_at (filterCells predicate ctx env heap.size) items.zipIdx
    (heap.push (readyCell (.pendingList [], 1))) (heap.size + 1) (by simp) i (item, i) hz
    ((itemCells item).length + 1)
  rw [← Nat.add_assoc] at h
  exact h _ (by simp [filterCells])

/-- One entry of `filter` over a pending list, after the stage's source cell `source`: its index cell, then its
    verdict over the candidate's position, the candidate's own verdict as marker, the source and the index. -/
def candidateCells (predicate : NeedSupply.Sourced) (ctx : EvalCtx) (env : ValEnv) (source n : Nat)
    (entry : (Nat × Nat) × Nat) : List NeedCell :=
  [readyCell (Result.atom (Int.ofNat entry.2), 1), verdictCell predicate ctx env entry.1.1 entry.1.2 source n]

def candidateOut (n : Nat) (entry : (Nat × Nat) × Nat) : Nat × Nat := (entry.1.1, n + 1)

/-- **`filter` over a pending list, exactly**: the source cell holding the candidates, then per candidate its index
    cell and its verdict. -/
theorem filterCandidates_run (predicate : NeedSupply.Sourced) (ctx : EvalCtx) (env : ValEnv)
    (candidates : List (Nat × Nat)) (s : EvalState) :
    (LazyList.filterCandidates predicate ctx env candidates).runState s =
      (.ok (.pendingList (spineOut (candidateCells predicate ctx env s.needs.size) candidateOut (s.needs.size + 1)
          candidates.zipIdx)),
        { s with needs := s.needs.push (readyCell (.pendingList candidates, 1)) ++
          (spineCells (candidateCells predicate ctx env s.needs.size) (s.needs.size + 1)
            candidates.zipIdx).toArray }) := by
  unfold LazyList.filterCandidates List.mapM
  rw [EvalM.bind_runState, readyNeed_run]
  simp only
  rw [EvalM.bind_runState,
    mapM_loop_appends (cells := candidateCells predicate ctx env s.needs.size) (out := candidateOut) ?step]
  · simp
  · unfold Appends
    intro entry t
    dsimp only
    rw [EvalM.bind_runState, readyNeed_run]
    dsimp only
    rw [EvalM.bind_runState, allocateNeed_run]
    simp [candidateCells, candidateOut, verdictCell, push_push]

/-- Candidate `i`'s verdict: the result's candidate `i`, keeping the source position, a suspended cell holding the
    filter step over that position, with the candidate's own verdict cell as marker. -/
theorem filterCandidates_verdict (predicate : NeedSupply.Sourced) (ctx : EvalCtx) (env : ValEnv)
    {candidates : List (Nat × Nat)} {i : Nat} {candidate : Nat × Nat} (hi : candidates[i]? = some candidate)
    (heap : Array NeedCell) :
    let source := heap.size
    let cells := candidateCells predicate ctx env source
    let n := spineAt cells (source + 1) candidates.zipIdx i
    (spineOut cells candidateOut (source + 1) candidates.zipIdx)[i]? = some (candidate.1, n + 1) ∧
      (heap.push (readyCell (.pendingList candidates, 1)) ++
          (spineCells cells (source + 1) candidates.zipIdx).toArray)[n + 1]? =
        some (verdictCell predicate ctx env candidate.1 candidate.2 source n) := by
  dsimp only
  have hz : candidates.zipIdx[i]? = some (candidate, i) := by simp [List.getElem?_zipIdx, hi]
  refine ⟨spineOut_at _ _ _ (heap.size + 1) i _ hz, ?_⟩
  exact spineCells_at (candidateCells predicate ctx env heap.size) candidates.zipIdx
    (heap.push (readyCell (.pendingList candidates, 1))) (heap.size + 1) (by simp) i (candidate, i) hz 1 _ rfl

/-! ### Production's exits into those allocations -/

/-- **`map` over a nonempty known collection** ends in `mapItems_run`, over the callback cell `stageCallback` reads,
    supplied with no source metadata. -/
theorem map_stage_exit (rec : EvalRec) (metadata : SequenceBuiltinMetadata) (args : List ResolvedArgumentAlgorithm)
    (ctx : EvalCtx) (env : ValEnv) {s₀ s₁ s₂ : EvalState} {input : PreparedSequenceBuiltinInput}
    {controls : List PreparedSequenceBuiltinSuffixArg} {mapper : Nat}
    (hbind : (rec.bindSequenceBuiltinArguments .mapBuiltin metadata args ctx).runState s₀ =
      (.ok (.ordinary input controls), s₁))
    (hne : input.items.isEmpty = false)
    (hcb : (LazyList.stageCallback .mapBuiltin metadata controls).runState s₁ = (.ok mapper, s₂)) :
    (evalStep rec (.applyBuiltinCountedSequence .mapBuiltin metadata args ctx env)).runState s₀ =
      (.ok (.listValue (spineOut (mapCells (mapper, none) ctx env) mapOut s₂.needs.size input.items), 1),
        { s₂ with needs := s₂.needs ++
          (spineCells (mapCells (mapper, none) ctx env) s₂.needs.size input.items).toArray }) := by
  show (rec.bindSequenceBuiltinArguments .mapBuiltin metadata args ctx >>= _).runState s₀ = _
  rw [EvalM.bind_runState, hbind]
  simp only [hne, Bool.false_eq_true, ite_false]
  rw [EvalM.bind_runState, hcb]
  simp only
  rw [EvalM.bind_runState, mapItems_run]
  rfl

/-- **`filter` over a nonempty known collection** ends in `filterItems_run`, likewise. -/
theorem filter_stage_exit (rec : EvalRec) (metadata : SequenceBuiltinMetadata)
    (args : List ResolvedArgumentAlgorithm) (ctx : EvalCtx) (env : ValEnv) {s₀ s₁ s₂ : EvalState}
    {input : PreparedSequenceBuiltinInput} {controls : List PreparedSequenceBuiltinSuffixArg} {predicate : Nat}
    (hbind : (rec.bindSequenceBuiltinArguments .filterBuiltin metadata args ctx).runState s₀ =
      (.ok (.ordinary input controls), s₁))
    (hne : input.items.isEmpty = false)
    (hcb : (LazyList.stageCallback .filterBuiltin metadata controls).runState s₁ = (.ok predicate, s₂)) :
    (evalStep rec (.applyBuiltinCountedSequence .filterBuiltin metadata args ctx env)).runState s₀ =
      (.ok (.pendingList (spineOut (filterCells (predicate, none) ctx env s₂.needs.size) filterOut
          (s₂.needs.size + 1) input.items.zipIdx), 1),
        { s₂ with needs := s₂.needs.push (readyCell (.pendingList [], 1)) ++
          (spineCells (filterCells (predicate, none) ctx env s₂.needs.size) (s₂.needs.size + 1)
            input.items.zipIdx).toArray }) := by
  show (rec.bindSequenceBuiltinArguments .filterBuiltin metadata args ctx >>= _).runState s₀ = _
  rw [EvalM.bind_runState, hbind]
  simp only [hne, Bool.false_eq_true, ite_false]
  rw [EvalM.bind_runState, hcb]
  simp only
  rw [EvalM.bind_runState, filterItems_run]
  rfl

/-- **`map` over a pending list** ends in `mapCandidates_run`, likewise. -/
theorem map_pending_exit (rec : EvalRec) (metadata : SequenceBuiltinMetadata)
    (args : List ResolvedArgumentAlgorithm) (ctx : EvalCtx) (env : ValEnv) {s₀ s₁ s₂ : EvalState}
    {cs : List (Nat × Nat)} {controls : List PreparedSequenceBuiltinSuffixArg} {mapper : Nat}
    (hbind : (rec.bindSequenceBuiltinArguments .mapBuiltin metadata args ctx).runState s₀ =
      (.ok (.pendingCandidates cs controls), s₁))
    (hcb : (LazyList.stageCallback .mapBuiltin metadata controls).runState s₁ = (.ok mapper, s₂)) :
    (evalStep rec (.applyBuiltinCountedSequence .mapBuiltin metadata args ctx env)).runState s₀ =
      (.ok (.pendingList (spineOut (mapCandidateCells (mapper, none) ctx env) mapCandidateOut s₂.needs.size cs), 1),
        { s₂ with needs := s₂.needs ++
          (spineCells (mapCandidateCells (mapper, none) ctx env) s₂.needs.size cs).toArray }) := by
  show (rec.bindSequenceBuiltinArguments .mapBuiltin metadata args ctx >>= _).runState s₀ = _
  rw [EvalM.bind_runState, hbind]
  simp only
  rw [EvalM.bind_runState, hcb]
  simp only
  rw [EvalM.bind_runState, mapCandidates_run]
  rfl

/-- **`filter` over a pending list** ends in `filterCandidates_run`, likewise. -/
theorem filter_pending_exit (rec : EvalRec) (metadata : SequenceBuiltinMetadata)
    (args : List ResolvedArgumentAlgorithm) (ctx : EvalCtx) (env : ValEnv) {s₀ s₁ s₂ : EvalState}
    {cs : List (Nat × Nat)} {controls : List PreparedSequenceBuiltinSuffixArg} {predicate : Nat}
    (hbind : (rec.bindSequenceBuiltinArguments .filterBuiltin metadata args ctx).runState s₀ =
      (.ok (.pendingCandidates cs controls), s₁))
    (hcb : (LazyList.stageCallback .filterBuiltin metadata controls).runState s₁ = (.ok predicate, s₂)) :
    (evalStep rec (.applyBuiltinCountedSequence .filterBuiltin metadata args ctx env)).runState s₀ =
      (.ok (.pendingList (spineOut (candidateCells (predicate, none) ctx env s₂.needs.size) candidateOut
          (s₂.needs.size + 1) cs.zipIdx), 1),
        { s₂ with needs := s₂.needs.push (readyCell (.pendingList cs, 1)) ++
          (spineCells (candidateCells (predicate, none) ctx env s₂.needs.size) (s₂.needs.size + 1)
            cs.zipIdx).toArray }) := by
  show (rec.bindSequenceBuiltinArguments .filterBuiltin metadata args ctx >>= _).runState s₀ = _
  rw [EvalM.bind_runState, hbind]
  simp only
  rw [EvalM.bind_runState, hcb]
  simp only
  rw [EvalM.bind_runState, filterCandidates_run]
  rfl

/-- In production: an operation whose body completes is that body's run (`settled`). -/
theorem production_exit {c : EvalCall} {s : EvalState} {r : c.Ret} {t : EvalState}
    (h : (evalStep evalUnbounded c).runState s = (.ok r, t)) : (evalUnbounded c).runState s = (.ok r, t) := by
  rw [production_is_settled, settled_run, h]

/-! ## 6. From the allocation to any later demand -/

/-- The first-demand corollary common to all four histories. The state premise alone would hold even at an
    absent address. The history supplies the cell and its exact application. -/
theorem first_of_history {a : Nat} {t : EvalState} {susp : NeedSuspension} {m : EvalM CountedResult}
    (history : ∃ cell, t.needs[a]? = some cell ∧ cell.suspension = susp ∧
      (demandNeedRecursive a).runState t = byState a m t cell.state)
    (hs : ∀ cell, t.needs[a]? = some cell → cell.state = .suspended) :
    (∃ cell, t.needs[a]? = some cell ∧ cell.state = .suspended ∧ cell.suspension = susp) ∧
      (demandNeedRecursive a).runState t = demanded a m t := by
  obtain ⟨cell, hc, happ, hd⟩ := history
  exact ⟨⟨cell, hc, hs cell hc, happ⟩, hd.trans (byState_suspended a m t (hs cell hc))⟩

/-- **A `map` POSITION'S HISTORY.** In every state whose heap keeps the heap `map` over known positions ended in,
    item `i`'s position holds the map step over the item's cell and the mapper as supplied, and a demand there is
    the three-state demand of `mappedPosition` over those cells. -/
theorem map_position_history (mapper : NeedSupply.Sourced) (ctx : EvalCtx) (env : ValEnv) {items : List Result}
    {i : Nat} {item : Result} (hi : items[i]? = some item) (heap : Array NeedCell) {t : EvalState}
    (hk : HeapKept (heap ++ (spineCells (mapCells mapper ctx env) heap.size items).toArray) t.needs) :
    let n := spineAt (mapCells mapper ctx env) heap.size items i
    let p := n + (itemCells item).length
    ∃ cell, t.needs[p]? = some cell ∧
      cell.suspension = .applied (.builtin .mappedBuiltin) [(itemAt n item, none), mapper] ctx env "map transform" ∧
      (demandNeedRecursive p).runState t = byState p (mappedPosition (itemAt n item) mapper.1 ctx env) t cell.state :=
  later_map_demand (s₀ := { needs := _ }) hk (mapItems_position mapper ctx env hi heap).2 rfl

/-- **A mapped candidate's history**, likewise. -/
theorem map_candidate_history (mapper : NeedSupply.Sourced) (ctx : EvalCtx) (env : ValEnv)
    {candidates : List (Nat × Nat)} {i : Nat} {candidate : Nat × Nat} (hi : candidates[i]? = some candidate)
    (heap : Array NeedCell) {t : EvalState}
    (hk : HeapKept (heap ++ (spineCells (mapCandidateCells mapper ctx env) heap.size candidates).toArray) t.needs) :
    let p := spineAt (mapCandidateCells mapper ctx env) heap.size candidates i
    ∃ cell, t.needs[p]? = some cell ∧
      cell.suspension = .applied (.builtin .mappedBuiltin) [(candidate.1, none), mapper] ctx env "map transform" ∧
      (demandNeedRecursive p).runState t = byState p (mappedPosition candidate.1 mapper.1 ctx env) t cell.state :=
  later_map_demand (s₀ := { needs := _ }) hk (mapCandidates_position mapper ctx env hi heap).2 rfl

/-- **A `filter` verdict's history**, over known positions. -/
theorem filter_verdict_history (predicate : NeedSupply.Sourced) (ctx : EvalCtx) (env : ValEnv)
    {items : List Result} {i : Nat} {item : Result} (hi : items[i]? = some item) (heap : Array NeedCell)
    {t : EvalState}
    (hk : HeapKept (heap.push (readyCell (.pendingList [], 1)) ++
      (spineCells (filterCells predicate ctx env heap.size) (heap.size + 1) items.zipIdx).toArray) t.needs) :
    let n := spineAt (filterCells predicate ctx env heap.size) (heap.size + 1) items.zipIdx i
    let marker : Nat := n + (itemCells item).length
    ∃ cell, t.needs[marker + 1]? = some cell ∧
      cell.suspension = .applied (.builtin .keptBuiltin)
        [predicate, (itemAt n item, none), (marker, none), (heap.size, none), (marker, none)] ctx env
        "filter predicate" ∧
      (demandNeedRecursive (marker + 1)).runState t =
        byState (marker + 1) (filteredVerdict predicate.1 (itemAt n item) marker heap.size marker ctx env) t
          cell.state :=
  later_filter_demand (s₀ := { needs := _ }) hk (filterItems_verdict predicate ctx env hi heap).2 rfl

/-- **A `filter` verdict's history**, over a pending list: the candidate's own source verdict is its marker. -/
theorem filter_candidate_history (predicate : NeedSupply.Sourced) (ctx : EvalCtx) (env : ValEnv)
    {candidates : List (Nat × Nat)} {i : Nat} {candidate : Nat × Nat} (hi : candidates[i]? = some candidate)
    (heap : Array NeedCell) {t : EvalState}
    (hk : HeapKept (heap.push (readyCell (.pendingList candidates, 1)) ++
      (spineCells (candidateCells predicate ctx env heap.size) (heap.size + 1) candidates.zipIdx).toArray) t.needs) :
    let n := spineAt (candidateCells predicate ctx env heap.size) (heap.size + 1) candidates.zipIdx i
    ∃ cell, t.needs[n + 1]? = some cell ∧
      cell.suspension = .applied (.builtin .keptBuiltin)
        [predicate, (candidate.1, none), (candidate.2, none), (heap.size, none), (n, none)] ctx env
        "filter predicate" ∧
      (demandNeedRecursive (n + 1)).runState t =
        byState (n + 1) (filteredVerdict predicate.1 candidate.1 candidate.2 heap.size n ctx env) t cell.state :=
  later_filter_demand (s₀ := { needs := _ }) hk (filterCandidates_verdict predicate ctx env hi heap).2 rfl

/-- **END TO END, `map`.** Production's `map` over a nonempty known collection, then ANY disciplined computation (every
    production operation, and every sequence of them): item `i`'s position in the returned list holds the map step
    over the item's cell and the callback cell `stageCallback` read, with no source metadata, and is demanded by
    state. -/
theorem map_production_history (metadata : SequenceBuiltinMetadata) (args : List ResolvedArgumentAlgorithm)
    (ctx : EvalCtx) (env : ValEnv) {s₀ s₁ s₂ : EvalState} {input : PreparedSequenceBuiltinInput}
    {controls : List PreparedSequenceBuiltinSuffixArg} {mapper : Nat}
    (hbind : (bindSequenceBuiltinArguments .mapBuiltin metadata args ctx).runState s₀ =
      (.ok (.ordinary input controls), s₁))
    (hne : input.items.isEmpty = false)
    (hcb : (LazyList.stageCallback .mapBuiltin metadata controls).runState s₁ = (.ok mapper, s₂))
    {i : Nat} {item : Result} (hi : input.items[i]? = some item) {α : Type} (later : EvalM α)
    (hlater : Disciplined later) :
    ∃ positions exit, (applyBuiltinCountedSequence .mapBuiltin metadata args ctx env).runState s₀ =
        (.ok (.listValue positions, 1), exit) ∧
      let n := spineAt (mapCells (mapper, none) ctx env) s₂.needs.size input.items i
      let p := n + (itemCells item).length
      let t := (later.runState exit).2
      positions[i]? = some (.deferred p) ∧
      ∃ cell, t.needs[p]? = some cell ∧
        cell.suspension =
          .applied (.builtin .mappedBuiltin) [(itemAt n item, none), (mapper, none)] ctx env "map transform" ∧
        (demandNeedRecursive p).runState t =
          byState p (mappedPosition (itemAt n item) mapper ctx env) t cell.state := by
  refine ⟨_, _, production_exit (map_stage_exit evalUnbounded metadata args ctx env hbind hne hcb), ?_⟩
  dsimp only
  obtain ⟨hpos, hcell⟩ := mapItems_position (mapper, none) ctx env hi s₂.needs
  exact ⟨hpos, later_map_demand (hlater _) hcell rfl⟩

/-- **END TO END, `filter` over a pending list.** Production's `filter` over a pending list, then ANY disciplined
    computation: candidate `i`'s verdict holds the filter step over the candidate's position with the candidate's
    own source verdict as marker, and is demanded by state. -/
theorem filter_pending_production_history (metadata : SequenceBuiltinMetadata)
    (args : List ResolvedArgumentAlgorithm) (ctx : EvalCtx) (env : ValEnv) {s₀ s₁ s₂ : EvalState}
    {cs : List (Nat × Nat)} {controls : List PreparedSequenceBuiltinSuffixArg} {predicate : Nat}
    (hbind : (bindSequenceBuiltinArguments .filterBuiltin metadata args ctx).runState s₀ =
      (.ok (.pendingCandidates cs controls), s₁))
    (hcb : (LazyList.stageCallback .filterBuiltin metadata controls).runState s₁ = (.ok predicate, s₂))
    {i : Nat} {candidate : Nat × Nat} (hi : cs[i]? = some candidate) {α : Type} (later : EvalM α)
    (hlater : Disciplined later) :
    ∃ verdicts exit, (applyBuiltinCountedSequence .filterBuiltin metadata args ctx env).runState s₀ =
        (.ok (.pendingList verdicts, 1), exit) ∧
      let n := spineAt (candidateCells (predicate, none) ctx env s₂.needs.size) (s₂.needs.size + 1) cs.zipIdx i
      let t := (later.runState exit).2
      verdicts[i]? = some (candidate.1, n + 1) ∧
      ∃ cell, t.needs[n + 1]? = some cell ∧
        cell.suspension = .applied (.builtin .keptBuiltin)
          [(predicate, none), (candidate.1, none), (candidate.2, none), (s₂.needs.size, none), (n, none)] ctx env
          "filter predicate" ∧
        (demandNeedRecursive (n + 1)).runState t =
          byState (n + 1) (filteredVerdict predicate candidate.1 candidate.2 s₂.needs.size n ctx env) t cell.state := by
  refine ⟨_, _, production_exit (filter_pending_exit evalUnbounded metadata args ctx env hbind hcb), ?_⟩
  dsimp only
  obtain ⟨hpos, hcell⟩ := filterCandidates_verdict (predicate, none) ctx env hi s₂.needs
  exact ⟨hpos, later_filter_demand (hlater _) hcell rfl⟩

/-! ## 7. The three cases -/

/-- **A FAILED ELEMENT, READ TWICE.** A position whose element's cell holds a failure fails, at its first demand,
    with that failure nested, without projecting the mapper or invoking the transform: the state is the entry
    state with the position published. Every later state whose heap keeps that one reads the same failure and
    changes nothing; so does the state after any disciplined computation (`demand_applied_reused`). -/
theorem map_item_failure_read_twice {p : Nat} {s : EvalState} {cell : NeedCell} (hc : s.needs[p]? = some cell)
    (hs : cell.state = .suspended) {item : Nat} {mapper : NeedSupply.Sourced} {ctx : EvalCtx} {env : ValEnv}
    {name : String}
    (happ : cell.suspension = .applied (.builtin .mappedBuiltin) [(item, none), mapper] ctx env name)
    (hne : p ≠ item) {icell : NeedCell} (hi : s.needs[item]? = some icell) {e : Error}
    (hfail : icell.state = .completed (.error e)) :
    (demandNeedRecursive p).runState s =
        (.error e.nestMissingOutput, publish p (.error e.nestMissingOutput) (marked p s)) ∧
      (∀ u : EvalState, HeapKept (publish p (.error e.nestMissingOutput) (marked p s)).needs u.needs →
        (demandNeedRecursive p).runState u = (.error e.nestMissingOutput, u)) ∧
      ∀ {α : Type} (between : EvalM α), Disciplined between →
        let u := (between.runState (publish p (.error e.nestMissingOutput) (marked p s))).2
        (demandNeedRecursive p).runState u = (.error e.nestMissingOutput, u) := by
  have hfirst : (demandNeedRecursive p).runState s =
      (.error e.nestMissingOutput, publish p (.error e.nestMissingOutput) (marked p s)) := by
    rw [demand_map_position hc hs happ]
    unfold demanded mappedPosition
    rw [EvalM.bind_runState, WhileRoundProduction.completed_cell_reused item (marked p s) icell (.error e)
      (by rw [marked_other hne]; exact hi) hfail]
    rfl
  exact ⟨hfirst, fun u hk => (stored_outcome hc hs happ (outcome := .error e.nestMissingOutput) hfirst hk).2,
    fun between hbetween => demand_applied_reused hc hs happ (outcome := .error e.nestMissingOutput) hfirst
      between hbetween⟩

/-- **AN EARLIER REJECTION SKIPS THE NEXT PREDICATE.** A verdict whose marker, demanded first, gives `false` (its
    candidate's source verdict rejected it) is `false`: the predicate is not projected and the element is not
    demanded. The state is the marker demand's, with the verdict published. -/
theorem rejected_marker_skips {a : Nat} {s : EvalState} {cell : NeedCell} (hc : s.needs[a]? = some cell)
    (hs : cell.state = .suspended) {predicate : NeedSupply.Sourced} {item marker source offset : Nat}
    {ctx : EvalCtx} {env : ValEnv} {name : String}
    (happ : cell.suspension = .applied (.builtin .keptBuiltin)
      [predicate, (item, none), (marker, none), (source, none), (offset, none)] ctx env name)
    {k : Nat} {t : EvalState}
    (hm : (demandNeedRecursive marker).runState (marked a s) = (.ok (Result.bool false, k), t)) :
    (demandNeedRecursive a).runState s = (.ok (Result.bool false, 1), publish a (.ok (Result.bool false, 1)) t) := by
  rw [demand_filter_verdict hc hs happ]
  unfold demanded filteredVerdict verdictIndex
  rw [EvalM.bind_runState, EvalM.bind_runState, hm]
  rfl

/-- When the source verdict already records a rejection, the demand leaves every other address unchanged. -/
theorem rejected_verdict_skips {a : Nat} {s : EvalState} {cell : NeedCell} (hc : s.needs[a]? = some cell)
    (hs : cell.state = .suspended) {predicate : NeedSupply.Sourced} {item marker source offset : Nat}
    {ctx : EvalCtx} {env : ValEnv} {name : String}
    (happ : cell.suspension = .applied (.builtin .keptBuiltin)
      [predicate, (item, none), (marker, none), (source, none), (offset, none)] ctx env name)
    (hne : a ≠ marker) {mcell : NeedCell} (hmc : s.needs[marker]? = some mcell) {k : Nat}
    (hrej : mcell.state = .completed (.ok (Result.bool false, k))) :
    (demandNeedRecursive a).runState s =
        (.ok (Result.bool false, 1), publish a (.ok (Result.bool false, 1)) (marked a s)) ∧
      ∀ b, b ≠ a → (publish a (.ok (Result.bool false, 1)) (marked a s)).needs[b]? = s.needs[b]? := by
  refine ⟨rejected_marker_skips hc hs happ (k := k) ?_, fun b hb => ?_⟩
  · exact WhileRoundProduction.completed_cell_reused marker (marked a s) mcell _
      (by rw [marked_other hne]; exact hmc) hrej
  · rw [publish_other (Ne.symm hb), marked_other (Ne.symm hb)]

/-- **A NESTED `filter`, FROM THE OUTER STAGE'S ALLOCATION.** Suppose the source verdict for candidate `i`
    holds `false` in a later state `t` and the outer verdict is still suspended. Its demand returns `false`
    without projecting the outer predicate or demanding the element. Every other address is unchanged. -/
theorem nested_filter_history (predicate : NeedSupply.Sourced) (ctx : EvalCtx) (env : ValEnv)
    {candidates : List (Nat × Nat)} {i : Nat} {candidate : Nat × Nat} (hi : candidates[i]? = some candidate)
    (heap : Array NeedCell) {t : EvalState}
    (hk : HeapKept (heap.push (readyCell (.pendingList candidates, 1)) ++
      (spineCells (candidateCells predicate ctx env heap.size) (heap.size + 1) candidates.zipIdx).toArray) t.needs)
    {mcell : NeedCell} (hmc : t.needs[candidate.2]? = some mcell) {k : Nat}
    (hrej : mcell.state = .completed (.ok (Result.bool false, k))) :
    let v := spineAt (candidateCells predicate ctx env heap.size) (heap.size + 1) candidates.zipIdx i + 1
    (∀ cell, t.needs[v]? = some cell → cell.state = .suspended) →
      (demandNeedRecursive v).runState t =
          (.ok (Result.bool false, 1), publish v (.ok (Result.bool false, 1)) (marked v t)) ∧
        ∀ b, b ≠ v → (publish v (.ok (Result.bool false, 1)) (marked v t)).needs[b]? = t.needs[b]? := by
  intro v hfirst
  obtain ⟨⟨cell, hc, hs, hsusp⟩, _⟩ :=
    first_of_history (filter_candidate_history predicate ctx env hi heap hk) hfirst
  have hne : v ≠ candidate.2 := by
    intro h
    rw [← h, hc] at hmc
    cases hmc
    rw [hs] at hrej
    cases hrej
  exact rejected_verdict_skips hc hs hsusp hne hmc hrej

/-- Both stages, with a production demand in between. If the inner verdict returns false, the outer stage
    uses that very verdict as its marker. Its own first demand leaves every other cell alone. -/
theorem nested_filter_rejection (inner outer : NeedSupply.Sourced) (ctx : EvalCtx) (env : ValEnv)
    {items : List Result} {i : Nat} {item : Result} (hi : items[i]? = some item) (s : EvalState) :
    ∃ cs exit pos v, (LazyList.filterItems inner ctx env items).runState s = (.ok (.pendingList cs), exit) ∧
      cs[i]? = some (pos, v) ∧
      ∀ t, (demandNeedRecursive v).runState exit = (.ok (.bool false, 1), t) →
        ∃ cs' u a, (LazyList.filterCandidates outer ctx env cs).runState t = (.ok (.pendingList cs'), u) ∧
          cs'[i]? = some (pos, a) ∧
          (demandNeedRecursive a).runState u =
            (.ok (.bool false, 1), publish a (.ok (.bool false, 1)) (marked a u)) ∧
          ∀ b, b ≠ a → (publish a (.ok (.bool false, 1)) (marked a u)).needs[b]? = u.needs[b]? := by
  let cs := spineOut (filterCells inner ctx env s.needs.size) filterOut (s.needs.size + 1) items.zipIdx
  obtain ⟨hp, hv⟩ := filterItems_verdict inner ctx env hi s.needs
  refine ⟨cs, _, _, _, filterItems_run inner ctx env items s, hp, ?_⟩
  intro t hr
  obtain ⟨m, hm, hrej, _⟩ := first_demand_publishes (outcome := .ok (.bool false, 1)) hv rfl rfl hr
  obtain ⟨hp', ha⟩ := filterCandidates_verdict outer ctx env hp t.needs
  refine ⟨_, _, _, filterCandidates_run outer ctx env cs t, hp', ?_⟩
  have kept := (HeapKept.push t.needs (readyCell (.pendingList cs, 1))).trans
    (appended_kept _ (spineCells (candidateCells outer ctx env t.needs.size) (t.needs.size + 1) cs.zipIdx))
  obtain ⟨m', hm', _, completed⟩ := kept_cell kept hm
  apply nested_filter_history outer ctx env hp t.needs (HeapKept.refl _) hm' (completed _ hrej)
  intro cell hc
  rw [ha] at hc
  cases hc
  rfl

/-- **A SKIPPED POSITION.** At every state whose heap keeps the stage's exit heap and in which item `i`'s position is
    still suspended, whatever other positions were demanded meanwhile, the premises of `demand_map_position` hold
    from the allocation, and the demand is the first demand of the position's own computation from there. -/
theorem skipped_position (mapper : NeedSupply.Sourced) (ctx : EvalCtx) (env : ValEnv) {items : List Result}
    {i : Nat} {item : Result} (hi : items[i]? = some item) (heap : Array NeedCell) {t : EvalState}
    (hk : HeapKept (heap ++ (spineCells (mapCells mapper ctx env) heap.size items).toArray) t.needs) :
    let n := spineAt (mapCells mapper ctx env) heap.size items i
    let p := n + (itemCells item).length
    (∀ cell, t.needs[p]? = some cell → cell.state = .suspended) →
      (demandNeedRecursive p).runState t = demanded p (mappedPosition (itemAt n item) mapper.1 ctx env) t := by
  intro n p hs
  exact (first_of_history (map_position_history mapper ctx env hi heap hk) hs).2

/-! ## 8. Instances on heaps the stages build (kernel-checked examples, not guards) -/

namespace Instances

/-- An element never evaluated, an element whose evaluation failed with `e`, a mapper or inner predicate cell and an
    outer predicate cell. -/
def start (ctx : EvalCtx) (e : Error) : EvalState :=
  { EvalState.empty with needs := #[{ suspension := .expression (.num 0) ctx [] },
    { suspension := .expression (.num 1) ctx [], state := .completed (.error e) },
    { suspension := .expression (.resolve "f") ctx [] }, { suspension := .expression (.resolve "g") ctx [] }] }

/-- `map` over the two elements, as the stage allocates it: positions 4 and 5. -/
def mapExit (ctx : EvalCtx) (e : Error) : EvalState :=
  ((LazyList.mapItems (2, none) ctx [] [.deferred 0, .deferred 1]).runState (start ctx e)).2

example (ctx : EvalCtx) (e : Error) :
    ((LazyList.mapItems (2, none) ctx [] [.deferred 0, .deferred 1]).runState (start ctx e)).1 =
      .ok (.listValue [.deferred 4, .deferred 5]) := rfl

/-- Position 4 after an arbitrary completed operation. Its next demand is either the first or a read
    of an outcome (including a failure) that every later heap keeping this one also returns. -/
theorem map_boundary (ctx : EvalCtx) (e : Error) (c : EvalCall)
    (hc : ProductionCompletes (evalUnbounded c) (mapExit ctx e)) :
    let t := ((evalUnbounded c).runState (mapExit ctx e)).2
    (demandNeedRecursive 4).runState t = demanded 4 (mappedPosition 0 2 ctx []) t ∨
      ∃ o, (demandNeedRecursive 4).runState t = (.ofExcept o, t) ∧
        ∀ u : EvalState, HeapKept t.needs u.needs → (demandNeedRecursive 4).runState u = (.ofExcept o, u) := by
  intro t
  have he : (mapExit ctx e).needs[4]? = some (positionCell (2, none) ctx [] 0) := rfl
  have hi : (positionCell (2, none) ctx [] 0).state ≠ .evaluating := by
    unfold positionCell
    rw [idle_at_allocation]
    intro h
    cases h
  have history := map_position_history (2, none) ctx [] (items := [.deferred 0, .deferred 1])
    (i := 0) rfl (start ctx e).needs (t := t) (EvaluatorDiscipline.evalUnbounded_disciplined c (mapExit ctx e))
  obtain ⟨cell, hcell, _, first | ⟨o, hstate, hd⟩⟩ :=
    idle_of_history he hi (ActiveCells.production_noNewMarks c _ hc) (t := t) history
  · exact .inl first.2
  · refine .inr ⟨o, hd, fun u hu => ?_⟩
    obtain ⟨later, hl, hs, _⟩ := idle_after_completion hu hcell hstate
    exact WhileRoundProduction.completed_cell_reused 4 u later o hl hs

/-- The failed element's position, read twice. -/
example (ctx : EvalCtx) (e : Error) :
    let t := publish 5 (.error e.nestMissingOutput) (marked 5 (mapExit ctx e))
    (demandNeedRecursive 5).runState (mapExit ctx e) = (.error e.nestMissingOutput, t) ∧
      (demandNeedRecursive 5).runState t = (.error e.nestMissingOutput, t) := by
  intro t
  have h := map_item_failure_read_twice (p := 5) (s := mapExit ctx e) (item := 1) (mapper := (2, none))
    rfl rfl rfl (by decide) rfl rfl
  exact ⟨h.1, h.2.1 t (KatLang.CallPlan.HeapKept.refl _)⟩

/-- The skipped position: after that read, position 4 and its never-evaluated element are as allocated, and the
    first demand of the position is its own computation over them. -/
example (ctx : EvalCtx) (e : Error) :
    let t := ((demandNeedRecursive 5).runState (mapExit ctx e)).2
    t.needs[0]? = (start ctx e).needs[0]? ∧ t.needs[4]? = (mapExit ctx e).needs[4]? ∧
      (demandNeedRecursive 4).runState t = demanded 4 (mappedPosition 0 2 ctx []) t := by
  have h := map_item_failure_read_twice (p := 5) (s := mapExit ctx e) (item := 1) (mapper := (2, none))
    rfl rfl rfl (by decide) rfl rfl
  have hk := demand_keeps 5 (mapExit ctx e)
  rw [h.1] at hk ⊢
  intro t
  refine ⟨rfl, rfl, skipped_position (2, none) ctx [] (items := [.deferred 0, .deferred 1])
    (i := 0) rfl (start ctx e).needs (t := t) hk ?_⟩
  intro cell hc
  have eq : cell = positionCell (2, none) ctx [] 0 := Option.some.inj hc.symm
  rw [eq]
  rfl

/-- The obstruction on the same heap: from the state the first demand of position 5 computes in, a demand of it is
    the cycle error. -/
example (ctx : EvalCtx) (e : Error) :
    (demandNeedRecursive 5).runState (marked 5 (mapExit ctx e)) = (.error .demandCycle, marked 5 (mapExit ctx e)) :=
  demand_evaluating rfl rfl

/-- `filter` over the two elements with predicate cell 2: source 4, then per element its index marker and verdict
    (5 and 6, 7 and 8). -/
def innerExit (ctx : EvalCtx) (e : Error) : EvalState :=
  ((LazyList.filterItems (2, none) ctx [] [.deferred 0, .deferred 1]).runState (start ctx e)).2

example (ctx : EvalCtx) (e : Error) :
    ((LazyList.filterItems (2, none) ctx [] [.deferred 0, .deferred 1]).runState (start ctx e)).1 =
      .ok (.pendingList [(0, 6), (1, 8)]) := rfl

/-- The inner verdict of element 0 published `false`, as its demand does when the inner predicate rejects the
    element (that predicate's run is not modelled here). -/
def rejected (ctx : EvalCtx) (e : Error) : EvalState := publish 6 (.ok (.bool false, 1)) (innerExit ctx e)

/-- The outer `filter` over the inner candidates, with predicate cell 3: source 9, then index 10 and verdict 11,
    index 12 and verdict 13. -/
def outerExit (ctx : EvalCtx) (e : Error) : EvalState :=
  ((LazyList.filterCandidates (3, none) ctx [] [(0, 6), (1, 8)]).runState (rejected ctx e)).2

/-- The nested `filter`: the outer verdict of element 0 is `false`, and the outer predicate's cell 3 and the element's
    cell 0 are afterwards exactly as before the demand, so neither was projected or demanded. -/
example (ctx : EvalCtx) (e : Error) :
    let t := publish 11 (.ok (.bool false, 1)) (marked 11 (outerExit ctx e))
    (demandNeedRecursive 11).runState (outerExit ctx e) = (.ok (.bool false, 1), t) ∧
      t.needs[3]? = (outerExit ctx e).needs[3]? ∧ t.needs[0]? = (outerExit ctx e).needs[0]? := by
  intro t
  have h := rejected_verdict_skips (a := 11) (s := outerExit ctx e) (predicate := (3, none)) (marker := 6)
    rfl rfl rfl (by decide) rfl rfl
  exact ⟨h.1, h.2 3 (by decide), h.2 0 (by decide)⟩

end Instances

end KatLang.CallbackEvaluation.History
