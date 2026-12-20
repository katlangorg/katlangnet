import KatLangArityLaws.CallbackEvaluationConsumers
import KatLangArityLaws.PlanActiveCells

open KatLang KatLang.EvaluatorCore KatLang.EvaluatorInstallation
open KatLang.RepeatedSpread (settled settled_run production_is_settled)

/-! State transitions, re-entry and first-completion provenance for genuine
suspended calls, including the accumulator in a fold. -/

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

end KatLang.CallbackEvaluation.History
