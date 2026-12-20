import KatLangArityLaws.CallbackEvaluation
import KatLangArityLaws.SupplyCorrespondenceProduction
import KatLangArityLaws.CollectionOrder
import KatLangArityLaws.HeapInsertionControls

open KatLang KatLang.EvaluatorCore KatLang.EvaluatorInstallation
open KatLang.RepeatedSpread (settled settled_run settled_settled production_is_settled)

/-! Map, filter and reduce invoke ordinary callbacks in order on completed values.
The cell laws below apply to every surviving suspension, including Ready arguments. -/

namespace KatLang.CallbackEvaluation

/-! ## 1. The demand of any supplied cell -/

/-- The state in which a suspended cell is being computed. -/
def marked (a : Nat) (s : EvalState) : EvalState :=
  { s with needs := s.needs.modify a fun cell => { cell with state := .evaluating } }

/-- The state in which a cell's outcome is published. -/
def publish (a : Nat) (outcome : Except Error CountedResult) (s : EvalState) : EvalState :=
  { s with needs := s.needs.modify a fun cell => { cell with state := .completed outcome } }

/-- The state transitions around a cell's own computation. An incomplete production
    demand keeps its entry state. -/
def demanded (a : Nat) (m : EvalM CountedResult) (s : EvalState) : EvalOutcome CountedResult × EvalState :=
  match m.runState (marked a s) with
  | (.ok r, t) => (.ok r, publish a (.ok r) t)
  | (.error e, t) => (.error e, publish a (.error e) t)
  | (.incomplete, _) => (.incomplete, s)

theorem demanded_same {m m' : EvalM CountedResult} (h : Same m m') (a : Nat) (s : EvalState) :
    demanded a m s = demanded a m' s := by
  unfold demanded
  rcases h.cases (marked a s) with ⟨_, he⟩ | ⟨h1, h2⟩
  · rw [he]
  · rcases hm : m.runState (marked a s) with ⟨o, t⟩
    rcases hm' : m'.runState (marked a s) with ⟨o', t'⟩
    rw [hm] at h1; rw [hm'] at h2
    simp only at h1 h2
    subst h1; subst h2; rfl

/-- The production operation selected by a stored suspension. -/
def computation (a : Nat) (susp : NeedSuspension) : EvalM CountedResult :=
  NeedDemand.suspendedValue (EvalRec.evalSuppliedAt evalUnbounded a) (EvalRec.planRoute evalUnbounded)
    (EvalRec.demandNeedRecursive evalUnbounded) a susp

theorem computation_disciplined (a : Nat) (susp : NeedSuspension) :
    KatLang.CallPlan.Disciplined (computation a susp) := by
  obtain ⟨ev, target, normal, dispatch, demand, spread, classify, project⟩ :=
    EvaluatorDiscipline.productionDiscipline_holds
  exact KatLang.CallPlan.disciplined_suspendedValue _ _ _ (ev a) spread target normal dispatch
    classify project demand a susp

theorem demand_suspended {a : Nat} {s : EvalState} {cell : NeedCell} (hc : s.needs[a]? = some cell)
    (hs : cell.state = .suspended) :
    (demandNeedRecursive a).runState s = demanded a (computation a cell.suspension) s := by
  unfold demanded
  have hbody : evalUnbounded (.demandNeedRecursive a) = settled (evalStep evalUnbounded (.demandNeedRecursive a)) :=
    production_is_settled _
  show (evalUnbounded (.demandNeedRecursive a)).runState s = _
  rw [hbody, settled_run]
  rw [show evalStep evalUnbounded (.demandNeedRecursive a) = NeedDemand.step (EvalRec.evalSuppliedAt evalUnbounded a)
    (EvalRec.planRoute evalUnbounded) (EvalRec.demandNeedRecursive evalUnbounded) a from rfl]
  unfold computation
  rcases hr : (NeedDemand.suspendedValue (EvalRec.evalSuppliedAt evalUnbounded a) (EvalRec.planRoute evalUnbounded)
      (EvalRec.demandNeedRecursive evalUnbounded) a cell.suspension).runState (marked a s) with ⟨e | r | _, t⟩
  · rw [KatLang.NeedControl.Memo.suspended_retains_state _ _ _ a s t cell (.error e) hc hs hr]
    rfl
  · rw [KatLang.NeedControl.Memo.suspended_retains_state _ _ _ a s t cell (.ok r) hc hs hr]
    rfl
  · rw [KatLang.NeedControl.Memo.suspended_incomplete _ _ _ a s t cell hc hs hr]

/-- Demand and computation complete together. -/
theorem demand_suspended_completes_iff {a : Nat} {s : EvalState} {cell : NeedCell} (hc : s.needs[a]? = some cell)
    (hs : cell.state = .suspended) :
    ProductionCompletes (demandNeedRecursive a) s ↔
      ProductionCompletes (computation a cell.suspension) (marked a s) := by
  unfold ProductionCompletes
  rw [demand_suspended hc hs, demanded]
  rcases (computation a cell.suspension).runState (marked a s) with ⟨_ | _ | _, t⟩ <;> simp

/-- A cell a disciplined computation started from is still there when it ends, so publication reaches it. -/
theorem published {a : Nat} {s : EvalState} {cell : NeedCell} (hc : s.needs[a]? = some cell) {α : Type}
    (m : EvalM α) (hm : KatLang.CallPlan.Disciplined m) (outcome : Except Error CountedResult) :
    ∃ cell', (publish a outcome (m.runState (marked a s)).2).needs[a]? = some cell' ∧
      cell'.state = .completed outcome := by
  have hmarked : (marked a s).needs[a]? = some { cell with state := .evaluating } := by
    simp [marked, Array.getElem?_modify, hc]
  obtain ⟨current, hcurrent, _⟩ := hm _ _ _ hmarked
  exact ⟨_, KatLang.NeedControl.Schedule.completion_publication _ a current outcome hcurrent, rfl⟩

/-- After a first completion any intervening disciplined computation preserves reuse. -/
theorem demand_suspended_reused {a : Nat} {s t : EvalState} {cell : NeedCell} (hc : s.needs[a]? = some cell)
    (hs : cell.state = .suspended)
    {outcome : Except Error CountedResult} (hrun : (demandNeedRecursive a).runState s = (.ofExcept outcome, t))
    {α : Type} (between : EvalM α) (hbetween : KatLang.CallPlan.Disciplined between) :
    (demandNeedRecursive a).runState (between.runState t).2 = (.ofExcept outcome, (between.runState t).2) := by
  have hp := published hc _ (computation_disciplined a cell.suspension)
  rw [demand_suspended hc hs, demanded] at hrun
  have hfinal : ∃ cell', t.needs[a]? = some cell' ∧ cell'.state = .completed outcome := by
    change ∀ o, ∃ cell', (publish a o ((computation a cell.suspension).runState
      (marked a s)).2).needs[a]? = some cell' ∧ cell'.state = .completed o at hp
    rcases hr : (computation a cell.suspension).runState (marked a s) with ⟨e | r | _, u⟩ <;>
      rw [hr] at hrun hp <;> cases outcome <;> cases hrun
    · exact hp _
    · exact hp _
  obtain ⟨cell', hcell, hstate⟩ := hfinal
  exact WhileRoundProduction.completed_cell_reused_after between hbetween a t cell' outcome hcell hstate

/-- Ready arguments have no callable identity. -/
theorem value_only_cell {a : Nat} {s : EvalState} {cell : NeedCell} (hc : s.needs[a]? = some cell)
    (hkind : ∃ v, cell.suspension = .ready v)
    (hfresh : cell.callable = .unprojected) :
    (projectNeedCallable a).runState s =
      (.ok none, KatLang.NeedControl.Projection.setCallable a (.projected (.ok none)) s) := by
  rw [KatLang.SupplyCorrespondence.Production.production_projection_run a s cell hc ?_]
  · unfold KatLang.SupplyCorrespondence.Production.projectionRun; rw [hfresh]
  · intro source caller values h
    obtain ⟨v, hv⟩ := hkind; rw [hv] at h; cases h

/-! ## 2. `map` -/

/-- The frame around one transform invocation. -/
def mapFrame : String :=
  "while evaluating map transform (map passes each iterated collection item as collected; a collecting parameter collects supplied values as one exact list and nested sequence and list values stay intact)"

/-- ONE transform invocation, as the ORDINARY call of the transform on the one item. -/
def mappedInvocation (transform : Algorithm) (item : CountedResult) (ctx : EvalCtx) (env : ValEnv) :
    EvalM CountedResult :=
  withCtx mapFrame (ordinaryInvocation transform [countedSequenceCallbackItem item] ctx env "map transform")

/-- The call `map` and `filter` make on one item IS the WRITTEN call of the same callee, wherever the written
    supply forms that one item Ready (`ConstantSpreads.formsReady` discharges it for a spread of constants). -/
theorem item_call_is_written_call (callee : Algorithm) (item : CountedResult) {written : OutputBundle}
    {ctx : EvalCtx} {env : ValEnv} (h : FormsReady ctx env written [countedSequenceCallbackItem item])
    (name : String) (origin : CalleeOrigin) : evalSequenceCallbackCallCounted callee item ctx env name =
      evalResolvedCallCounted callee written ctx env name origin :=
  (written_call_is_callback callee h (List.cons_ne_nil _ _) name origin).symm

/-- The same with no premise: the item is a literal constant `c`, and the written call is `F([c]*)`. -/
theorem constant_item_call_is_written_call (callee : Algorithm) {e : Expr} {v : Result} (h : Constant e v)
    (ctx : EvalCtx) (env : ValEnv) (name : String) (origin : CalleeOrigin) :
    evalSequenceCallbackCallCounted callee (counted v) ctx env name =
      evalResolvedCallCounted callee [.sequenceSpread (.listLiteral [e])] ctx env name origin :=
  item_call_is_written_call callee (counted v) ((ConstantSpreads.cons (.cons h .nil) .nil).formsReady ctx env)
    name origin

theorem mapped_invocation_same (transform : Algorithm) (item : CountedResult) (ctx : EvalCtx) (env : ValEnv) :
    Same (withCtx mapFrame (evalSequenceCallbackCallCounted transform item ctx env "map transform"))
      (mappedInvocation transform item ctx env) :=
  (callback_is_same transform [countedSequenceCallbackItem item] (List.cons_ne_nil _ _) ctx env "map transform"
    .none).withCtx mapFrame

/-- **`map` ON ONE ITEM IS THE ORDINARY CALL**: the whole result of the ordinary invocation, under the transform
    frame, is the ONE element of the list. The result is never opened: several rows are one sequence value. -/
theorem map_item_is_ordinary (transform : Algorithm) (item : CountedResult) (ctx : EvalCtx) (env : ValEnv) :
    evalMapCounted [item] transform ctx env =
      settled (mappedInvocation transform item ctx env >>= fun out => pure (makeCollectionListResult [out.fst])) := by
  refine production_is (c := .evalMapCounted [item] transform ctx env) ?_
  have hbody : evalStep evalUnbounded (.evalMapCounted [item] transform ctx env) =
      (withCtx mapFrame (evalSequenceCallbackCallCounted transform item ctx env "map transform") >>= fun out =>
        pure (makeCollectionListResult [out.fst])) := by
    show ((withCtx mapFrame (evalSequenceCallbackCallCounted transform item ctx env "map transform") >>= fun out =>
      (pure [] >>= fun rest => pure (out.fst :: rest) : EvalM (List Result))) >>= fun mapped =>
        pure (makeCollectionListResult mapped)) = _
    simp only [EvalM.bind_assoc, EvalM.pure_bind]
  rw [hbody]
  exact (mapped_invocation_same transform item ctx env).bind_left _

theorem supplied_builtin_same (b : Builtin) (cells : List NeedSupply.Sourced) (ctx : EvalCtx) (env : ValEnv)
    (name : String) : evalSuppliedCallCounted .none (.builtin b) cells ctx env name =
      applyBuiltinCounted b (cells.map fun cell => { need := cell.1, source? := cell.2 }) ctx env := by
  rw [DotFunnel.supplied_builtin_production]; rfl

def filterFrame (index : Nat) (item : Result) : String :=
  s!"while evaluating filter predicate for item {index}: {resultDiagnosticString item} (filter passes each iterated collection item as collected; a collecting parameter collects supplied values as one exact list and nested sequence and list values stay intact)"

/-- ONE predicate invocation, as the ORDINARY call of the predicate on the one item, then the Boolean check of its
    whole result. The frame covers the call alone: a result that is no Boolean is reported outside it. -/
def filteredInvocation (index : Nat) (predicate : Algorithm) (item : CountedResult) (ctx : EvalCtx) (env : ValEnv) :
    EvalM Bool := do
  let out ← withCtx (filterFrame index item.fst)
    (ordinaryInvocation predicate [countedSequenceCallbackItem item] ctx env "filter predicate")
  match out.fst.asBool? with
  | some b => pure b
  | none => .error (Error.typeMismatch (booleanRequiredMessage "filter predicate result" out.fst))

/-- **`filter` ON ONE CANDIDATE IS THE ORDINARY CALL** and the Boolean check: the item is kept, itself, exactly when
    the ordinary invocation's value is `true`. -/
theorem filter_item_is_ordinary (index : Nat) (item : CountedResult) (predicate : Algorithm) (ctx : EvalCtx)
    (env : ValEnv) : evalFilterCounted index [item] predicate ctx env =
      settled (filteredInvocation index predicate item ctx env >>= fun kept =>
        pure (makeCollectionListResult (if kept then [item.fst] else []))) := by
  refine production_is (c := .evalFilterCounted index [item] predicate ctx env) ?_
  have hcall : Same (evalSequenceCallbackCall predicate item ctx env "filter predicate")
      (ordinaryInvocation predicate [countedSequenceCallbackItem item] ctx env "filter predicate" >>= fun out =>
        pure out.fst) :=
    (callback_is_same predicate [countedSequenceCallbackItem item] (List.cons_ne_nil _ _) ctx env
      "filter predicate" .none).bind_left _
  refine .trans (Same.bind_left (f := fun kept => pure (makeCollectionListResult kept))
    (m' := evalAttempt (withCtx (filterFrame index item.fst)
      (ordinaryInvocation predicate [countedSequenceCallbackItem item] ctx env "filter predicate" >>= fun out =>
        pure out.fst)) >>= fun attempt => match attempt with
      | .error err => .error err
      | .ok pr => match Result.asBool? pr with
        | some true => pure [] >>= fun kept => pure (item.fst :: kept)
        | some false => pure []
        | none => .error (Error.typeMismatch (booleanRequiredMessage "filter predicate result" pr)))
    ((hcall.withCtx _).attempt.bind_left _)) (.of_eq ?_)
  apply EvalM.ext; intro s
  unfold filteredInvocation KatLang.withCtx
  simp only [EvalM.bind_runState, evalAttempt]
  rcases (ordinaryInvocation predicate [countedSequenceCallbackItem item] ctx env "filter predicate").runState s with
    ⟨e | r | _, t⟩
  · rfl
  · dsimp only
    show _ = _
    cases hb : Result.asBool? r.fst with
    | none => simp [hb]; rfl
    | some b => cases b <;> simp [hb] <;> rfl
  · rfl

/-! ## 4. `reduce` -/

/-- The ordinary invocations of a left fold. Each invocation receives two Ready values
    and a successful result is carried whole to the next invocation. -/
def ordinaryFold (f : Algorithm) (ctx : EvalCtx) (env : ValEnv) :
    Result → List CountedResult → EvalM CountedResult
  | acc, [] => pure (acc, acc.valueCount)
  | acc, item :: tail => do
    let out ← withCtx reduceStepContext <| ordinaryInvocation f
      [countedSequenceCallbackItem item, (acc, acc.valueCount)] ctx env "reduce step"
    ordinaryFold f ctx env out.1 tail

/-- All input lengths and all entry states. Same preserves the full result and state
    on either completed exit and agrees on incompletion. -/
theorem reduce_loop_same (f : Algorithm) (ctx : EvalCtx) (env : ValEnv) (start : Result)
    (items : List CountedResult) :
    Same (EvalBody.evalReduceCounted.reduceLoop evalUnbounded f ctx env start items)
      (ordinaryFold f ctx env start items) := by
  induction items generalizing start with
  | nil => rw [reduce_end, ordinaryFold]; exact .refl _
  | cons x xs ih =>
    rw [reduce_step, ordinaryFold]
    exact ((callback_is_same f [countedSequenceCallbackItem x, (start, start.valueCount)]
      (List.cons_ne_nil _ _) ctx env "reduce step" .none).withCtx reduceStepContext).bind
      (fun _ r _ _ => ih r.1)

/-- The production evaluator performs the ordinary left fold, including failure order. -/
theorem reduce_production (items : List CountedResult) (reducer : Algorithm) (start : Result)
    (ctx : EvalCtx) (env : ValEnv) :
    evalReduceCounted items reducer start ctx env = settled (ordinaryFold reducer ctx env start items) :=
  production_is (c := .evalReduceCounted items reducer start ctx env) (reduce_loop_same reducer ctx env start items)

theorem reduce_empty_calls_no_reducer (reducer : Algorithm) (start : Result) (ctx : EvalCtx) (env : ValEnv)
    (s : EvalState) :
    (evalReduceCounted [] reducer start ctx env).runState s = (.ok (start, start.valueCount), s) := by
  rw [reduce_production, ordinaryFold, settled_run]
  rfl

/-! ### The same two cells, supplied by a WRITTEN call -/

/-- A written call forwarding the same two cells dispatches with those cells.
    Only a builtin could inspect the supplied source expressions. -/
theorem forwarded_call_is_step_call {reducer : Algorithm}
    (hreducer : (∃ p pp op pr o d, reducer = .mk p pp op pr o d) ∨ ∃ p op branches d, reducer = .conditional p op branches d)
    {ctx : EvalCtx} {env : ValEnv} {x y : Ident} {element accumulator : Nat} {s : EvalState}
    (hx : (supplyNeed (.param x) ctx env).runState s = (.ok element, s))
    (hy : (supplyNeed (.param y) ctx env).runState s = (.ok accumulator, s)) (name : String) (origin : CalleeOrigin) :
    (evalResolvedCallCounted reducer [.param x, .param y] ctx env name origin).runState s =
      (evalSuppliedCallCounted .none reducer [(element, none), (accumulator, none)] ctx env name).runState s := by
  have hform : (NeedSupply.form evalSupplySpread ctx env [.param x, .param y]).runState s =
      (.ok [(element, some (.param x)), (accumulator, some (.param y))], s) := by
    show ((supplyNeed (.param x) ctx env >>= fun a => pure [(a, some (Expr.param x))]) >>= fun head =>
      ((supplyNeed (.param y) ctx env >>= fun b => pure [(b, some (Expr.param y))]) >>= fun head' =>
        pure [] >>= fun tail => pure (head' ++ tail)) >>= fun tail => pure (head ++ tail)).runState s = _
    simp only [EvalM.bind_assoc, EvalM.pure_bind, EvalM.bind_runState, hx, hy]
    rfl
  have hdispatch : evalSuppliedCallCounted origin reducer
      [(element, some (.param x)), (accumulator, some (.param y))] ctx env name =
      evalSuppliedCallCounted .none reducer [(element, none), (accumulator, none)] ctx env name := by
    rcases hreducer with ⟨p, pp, op, pr, o, d, rfl⟩ | ⟨p, op, branches, d, rfl⟩
    · rw [supplied_user _ _ _ _ _ _ _ (List.cons_ne_nil _ _), supplied_user _ _ _ _ _ _ _ (List.cons_ne_nil _ _)]
      rfl
    · rw [supplied_family _ _ _ _ _ (List.cons_ne_nil _ _), supplied_family _ _ _ _ _ (List.cons_ne_nil _ _)]
      rfl
  have halias : PlanConservativity.isAliasAlg reducer = false := by
    rcases hreducer with ⟨p, pp, op, pr, o, d, rfl⟩ | ⟨p, op, branches, d, rfl⟩ <;> rfl
  rw [← hdispatch, written_call_production, PlanConservativity.normalize_not_alias reducer ctx halias,
    EvalM.pure_bind, settled_run, EvalM.bind_runState, hform]
  dsimp only
  have hkeeps : Keeps (evalSuppliedCallCounted origin reducer
      [(element, some (.param x)), (accumulator, some (.param y))] ctx env name) :=
    production_keeps (.evalSuppliedCallCounted origin reducer _ ctx env name)
  rw [← settled_run]
  exact congrArg (fun m : EvalM CountedResult => m.runState s) hkeeps

end KatLang.CallbackEvaluation
