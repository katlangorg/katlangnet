import KatLangArityLaws.CallbackEvaluation
import KatLangArityLaws.SupplyCorrespondenceProduction
import KatLangArityLaws.CollectionOrder
import KatLangArityLaws.HeapInsertionControls

open KatLang KatLang.EvaluatorCore KatLang.EvaluatorInstallation
open KatLang.RepeatedSpread (settled settled_run settled_settled production_is_settled)

/-! Callbacks use ordinary invocations. Map and filter visit the items of completed
inputs (CollectionOrder). Only the fold creates deferred applications. -/

namespace KatLang.CallbackEvaluation

/-! ## 1. The demand of a deferred application -/

/-- The state in which a suspended cell is being computed. -/
def marked (a : Nat) (s : EvalState) : EvalState :=
  { s with needs := s.needs.modify a fun cell => { cell with state := .evaluating } }

/-- The state in which a cell's outcome is published. -/
def publish (a : Nat) (outcome : Except Error CountedResult) (s : EvalState) : EvalState :=
  { s with needs := s.needs.modify a fun cell => { cell with state := .completed outcome } }

/-- The demand of cell `a` when its computation is `m`, as a function of the state the demand runs from: `m` runs
    with the cell marked; its value is recounted at the call's boundary, or its error has its own missing output
    nested; that outcome is published in the cell and returned. An incomplete demand keeps its entry state. -/
def demanded (a : Nat) (m : EvalM CountedResult) (s : EvalState) : EvalOutcome CountedResult × EvalState :=
  match m.runState (marked a s) with
  | (.ok r, t) => (.ok (reCountValueBoundary r), publish a (.ok (reCountValueBoundary r)) t)
  | (.error e, t) => (.error e.nestMissingOutput, publish a (.error e.nestMissingOutput) t)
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

theorem nest_nest : ∀ e : Error, e.nestMissingOutput.nestMissingOutput = e.nestMissingOutput
  | .withContext c e => congrArg (Error.withContext c) (nest_nest e)
  | .missingOutput _ => rfl
  | e => by cases e <;> first | rfl | exact congrArg (Error.withContext _) (nest_nest _)

theorem nested_run {α : Type} (m : EvalM α) (s : EvalState) : (withNestedMissingOutput m).runState s =
    match m.runState s with
    | (.ok r, t) => (.ok r, t)
    | (.error e, t) => (.error e.nestMissingOutput, t)
    | (.incomplete, t) => (.incomplete, t) := by
  unfold withNestedMissingOutput
  rw [EvalM.bind_runState]
  simp only [evalAttempt]
  rcases m.runState s with ⟨_ | _ | _, t⟩ <;> rfl

/-- The demand nests a missing output already: nesting it inside changes nothing. -/
theorem demanded_nested (a : Nat) (m : EvalM CountedResult) (s : EvalState) :
    demanded a (withNestedMissingOutput m) s = demanded a m s := by
  unfold demanded
  rw [nested_run]
  rcases m.runState (marked a s) with ⟨_ | _ | _, t⟩
  · simp only [nest_nest]
  · rfl
  · rfl

/-- **The demand of a deferred application**, whatever its callee: ONE ordinary dispatch of the supply it
    holds, from the state with the cell marked; the value recounted, or the error nested; the outcome
    published in that cell. An incomplete demand keeps its entry state. -/
theorem demand_applied {a : Nat} {s : EvalState} {cell : NeedCell} (hc : s.needs[a]? = some cell)
    (hs : cell.state = .suspended) {callee : Algorithm} {cells : List NeedSupply.Sourced} {ctx : EvalCtx}
    {env : ValEnv} {name : String} (happ : cell.suspension = .applied callee cells ctx env name) :
    (demandNeedRecursive a).runState s = demanded a (evalSuppliedCallCounted .none callee cells ctx env name) s := by
  unfold demanded
  have hbody : evalUnbounded (.demandNeedRecursive a) = settled (evalStep evalUnbounded (.demandNeedRecursive a)) :=
    production_is_settled _
  have hsv : (NeedDemand.suspendedValue (EvalRec.evalSuppliedAt evalUnbounded a) (EvalRec.planRoute evalUnbounded)
      (EvalRec.demandNeedRecursive evalUnbounded) a cell.suspension).runState (marked a s) =
      match (evalSuppliedCallCounted .none callee cells ctx env name).runState (marked a s) with
      | (.ok r, t) => (.ok (reCountValueBoundary r), t)
      | (.error e, t) => (.error e.nestMissingOutput, t)
      | (.incomplete, t) => (.incomplete, t) := by
    rw [happ]
    show (reCountValueBoundary <$> withNestedMissingOutput
      (evalSuppliedCallCounted .none callee cells ctx env name)).runState (marked a s) = _
    show ((withNestedMissingOutput (evalSuppliedCallCounted .none callee cells ctx env name)) >>= _).runState _ = _
    rw [EvalM.bind_runState, nested_run]
    rcases (evalSuppliedCallCounted .none callee cells ctx env name).runState (marked a s) with ⟨_ | _ | _, t⟩ <;> rfl
  show (evalUnbounded (.demandNeedRecursive a)).runState s = _
  rw [hbody, settled_run]
  rw [show evalStep evalUnbounded (.demandNeedRecursive a) = NeedDemand.step (EvalRec.evalSuppliedAt evalUnbounded a)
    (EvalRec.planRoute evalUnbounded) (EvalRec.demandNeedRecursive evalUnbounded) a from rfl]
  rcases hr : (evalSuppliedCallCounted .none callee cells ctx env name).runState (marked a s) with ⟨e | r | _, t⟩
  · rw [hr] at hsv
    rw [KatLang.NeedControl.Memo.suspended_retains_state _ _ _ a s t cell (.error e.nestMissingOutput) hc hs hsv]
    rfl
  · rw [hr] at hsv
    rw [KatLang.NeedControl.Memo.suspended_retains_state _ _ _ a s t cell (.ok (reCountValueBoundary r)) hc hs hsv]
    rfl
  · rw [hr] at hsv
    rw [KatLang.NeedControl.Memo.suspended_incomplete _ _ _ a s t cell hc hs hsv]

/-- Completion of the demand and of its invocation, in both directions. -/
theorem demand_applied_completes_iff {a : Nat} {s : EvalState} {cell : NeedCell} (hc : s.needs[a]? = some cell)
    (hs : cell.state = .suspended) {callee : Algorithm} {cells : List NeedSupply.Sourced} {ctx : EvalCtx}
    {env : ValEnv} {name : String} (happ : cell.suspension = .applied callee cells ctx env name) :
    ProductionCompletes (demandNeedRecursive a) s ↔
      ProductionCompletes (evalSuppliedCallCounted .none callee cells ctx env name) (marked a s) := by
  unfold ProductionCompletes
  rw [demand_applied hc hs happ, demanded]
  rcases (evalSuppliedCallCounted .none callee cells ctx env name).runState (marked a s) with ⟨_ | _ | _, t⟩ <;> simp

/-- A cell a disciplined computation started from is still there when it ends, so publication reaches it. -/
theorem published {a : Nat} {s : EvalState} {cell : NeedCell} (hc : s.needs[a]? = some cell) {α : Type}
    (m : EvalM α) (hm : KatLang.CallPlan.Disciplined m) (outcome : Except Error CountedResult) :
    ∃ cell', (publish a outcome (m.runState (marked a s)).2).needs[a]? = some cell' ∧
      cell'.state = .completed outcome := by
  have hmarked : (marked a s).needs[a]? = some { cell with state := .evaluating } := by
    simp [marked, Array.getElem?_modify, hc]
  obtain ⟨current, hcurrent, _⟩ := hm _ _ _ hmarked
  exact ⟨_, KatLang.NeedControl.Schedule.completion_publication _ a current outcome hcurrent, rfl⟩

/-- **LATER REUSE.** Once a deferred application has been demanded, every later demand of its cell, after any
    production computation (any `Disciplined` one), returns the published outcome, runs no call and changes
    nothing. -/
theorem demand_applied_reused {a : Nat} {s t : EvalState} {cell : NeedCell} (hc : s.needs[a]? = some cell)
    (hs : cell.state = .suspended) {callee : Algorithm} {cells : List NeedSupply.Sourced} {ctx : EvalCtx}
    {env : ValEnv} {name : String} (happ : cell.suspension = .applied callee cells ctx env name)
    {outcome : Except Error CountedResult} (hrun : (demandNeedRecursive a).runState s = (.ofExcept outcome, t))
    {α : Type} (between : EvalM α) (hbetween : KatLang.CallPlan.Disciplined between) :
    (demandNeedRecursive a).runState (between.runState t).2 = (.ofExcept outcome, (between.runState t).2) := by
  have hp := published hc _
    (EvaluatorDiscipline.evalUnbounded_disciplined (.evalSuppliedCallCounted .none callee cells ctx env name))
  rw [demand_applied hc hs happ, demanded] at hrun
  have hfinal : ∃ cell', t.needs[a]? = some cell' ∧ cell'.state = .completed outcome := by
    change ∀ o, ∃ cell', (publish a o ((evalSuppliedCallCounted .none callee cells ctx env name).runState
      (marked a s)).2).needs[a]? = some cell' ∧ cell'.state = .completed o at hp
    rcases hr : (evalSuppliedCallCounted .none callee cells ctx env name).runState (marked a s) with ⟨e | r | _, u⟩ <;>
      rw [hr] at hrun hp <;> cases outcome <;> cases hrun
    · exact hp _
    · exact hp _
  obtain ⟨cell', hcell, hstate⟩ := hfinal
  exact WhileRoundProduction.completed_cell_reused_after between hbetween a t cell' outcome hcell hstate

/-- **A deferred application is a VALUE only.** Its cell never projects a callable: an unprojected one answers
    `none`, and records it, without running the call. The same holds for a Ready cell. -/
theorem value_only_cell {a : Nat} {s : EvalState} {cell : NeedCell} (hc : s.needs[a]? = some cell)
    (hkind : (∃ v, cell.suspension = .ready v) ∨
      ∃ callee cells ctx env name, cell.suspension = .applied callee cells ctx env name)
    (hfresh : cell.callable = .unprojected) :
    (projectNeedCallable a).runState s =
      (.ok none, KatLang.NeedControl.Projection.setCallable a (.projected (.ok none)) s) := by
  rw [KatLang.SupplyCorrespondence.Production.production_projection_run a s cell hc ?_]
  · unfold KatLang.SupplyCorrespondence.Production.projectionRun; rw [hfresh]
  · intro source caller values h
    rcases hkind with ⟨v, hv⟩ | ⟨callee, cells, ctx, env, name, hv⟩ <;> rw [hv] at h <;> cases h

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

/-- The suspended application of the reducer to an element's cell and an accumulator's cell. -/
def stepCell (reducer : Algorithm) (ctx : EvalCtx) (env : ValEnv) (element accumulator : Nat) : NeedCell :=
  { suspension := .applied reducer [(element, none), (accumulator, none)] ctx env "reduce step" }

/-- The cells a fold's chain allocates after the accumulator cell at address `accumulator`: per item its Ready
    cell, then the step over that cell and the preceding accumulator cell. -/
def foldCells (reducer : Algorithm) (ctx : EvalCtx) (env : ValEnv) : Nat → List CountedResult → List NeedCell
  | _, [] => []
  | accumulator, item :: rest =>
    readyCell (countedSequenceCallbackItem item) :: stepCell reducer ctx env (accumulator + 1) accumulator ::
      foldCells reducer ctx env (accumulator + 2) rest

/-- Item `i` of a fold sits at offset `2 i`, and its step, over that item and the accumulator before it, next to it. -/
theorem foldCells_at (reducer : Algorithm) (ctx : EvalCtx) (env : ValEnv) : ∀ (items : List CountedResult)
    (accumulator i : Nat) (item : CountedResult), items[i]? = some item →
    (foldCells reducer ctx env accumulator items)[2 * i]? = some (readyCell (countedSequenceCallbackItem item)) ∧
    (foldCells reducer ctx env accumulator items)[2 * i + 1]? =
      some (stepCell reducer ctx env (accumulator + 2 * i + 1) (accumulator + 2 * i))
  | [], _, _, _, h => by simp at h
  | x :: rest, accumulator, 0, item, h => by
    simp at h; subst h; exact ⟨rfl, rfl⟩
  | x :: rest, accumulator, .succ i, item, h => by
    have ih := foldCells_at reducer ctx env rest (accumulator + 2) i item (by simpa using h)
    rw [show 2 * Nat.succ i = (2 * i + 1 + 1 : Nat) by omega]
    simp only [foldCells, List.getElem?_cons_succ]
    rw [ih.1, ih.2]
    exact ⟨rfl, by rw [show (accumulator + 2 + 2 * i : Nat) = accumulator + (2 * i + 1 + 1) by omega]⟩

theorem foldCells_length (reducer : Algorithm) (ctx : EvalCtx) (env : ValEnv) : ∀ (items : List CountedResult)
    (accumulator : Nat), (foldCells reducer ctx env accumulator items).length = 2 * items.length
  | [], _ => rfl
  | _ :: rest, accumulator => by
    simp only [foldCells, List.length_cons, foldCells_length reducer ctx env rest]; omega

/-- **The chain, exactly**: the cells above and the address of the last accumulator. Nothing is evaluated,
    projected or demanded, and nothing else of the state changes. -/
theorem chain_run (reducer : Algorithm) (ctx : EvalCtx) (env : ValEnv) : ∀ (items : List CountedResult)
    (accumulator : Nat) (s : EvalState), s.needs.size = accumulator + 1 →
    (EvalBody.evalReduceCounted.chain reducer ctx env accumulator items).runState s =
      (.ok (accumulator + 2 * items.length),
        { s with needs := s.needs ++ (foldCells reducer ctx env accumulator items).toArray })
  | [], accumulator, s, _ => by
    simp [EvalBody.evalReduceCounted.chain, foldCells]
  | item :: rest, accumulator, s, h => by
    rw [reduce_chain_step, EvalM.bind_runState]
    rw [show (readyNeed (countedSequenceCallbackItem item)).runState s = (.ok s.needs.size,
      { s with needs := s.needs.push (readyCell (countedSequenceCallbackItem item)) }) from rfl]
    dsimp only
    rw [EvalM.bind_runState]
    have hstep : (allocateNeed (.applied reducer [(s.needs.size, none), (accumulator, none)] ctx env
        "reduce step")).runState { s with needs := s.needs.push (readyCell (countedSequenceCallbackItem item)) } =
      (.ok (s.needs.push (readyCell (countedSequenceCallbackItem item))).size,
        let needs := (s.needs.push (readyCell (countedSequenceCallbackItem item))).push
          (stepCell reducer ctx env s.needs.size accumulator)
        { s with needs }) := rfl
    rw [hstep]
    dsimp only
    rw [Array.size_push, h, chain_run reducer ctx env rest (accumulator + 1 + 1) _ (by simp [h])]
    simp only [foldCells, List.length_cons]
    refine Prod.ext (congrArg EvalOutcome.ok ?_) ?_
    · show (accumulator + 1 + 1 + 2 * rest.length : Nat) = _; omega
    · simp

/-- The fold's START: the deferred application of `reduce` itself to the empty collection and the supplied
    `initial` cell. -/
def startCell (empty : Nat) (start : NeedSupply.Sourced) (ctx : EvalCtx) (env : ValEnv) : NeedCell :=
  { suspension := .applied (.builtin .reduceBuiltin) [(empty, none), (empty, none), start] ctx env "reduce" }

/-- The state in which a fold over `items` begins to demand: the empty collection's cell, the start, the chain. -/
def foldState (items : List CountedResult) (reducer : Algorithm) (start : NeedSupply.Sourced) (ctx : EvalCtx)
    (env : ValEnv) (s : EvalState) : EvalState :=
  let cells := readyCell (.sequenceValue [], 0) :: startCell s.needs.size start ctx env ::
    foldCells reducer ctx env (s.needs.size + 1) items
  { s with needs := s.needs ++ cells.toArray }

theorem appended_cell (heap : Array NeedCell) (cells : List NeedCell) (j : Nat) {c : NeedCell}
    (h : cells[j]? = some c) : (heap ++ cells.toArray)[heap.size + j]? = some c := by
  rw [Array.getElem?_append_right (by omega), Nat.add_sub_cancel_left]; simpa using h

/-- Where the fold keeps item `i`, the accumulator before it and the step over both. -/
theorem fold_step (items : List CountedResult) (reducer : Algorithm) (start : NeedSupply.Sourced) (ctx : EvalCtx)
    (env : ValEnv) (s : EvalState) {i : Nat} {item : CountedResult} (hi : items[i]? = some item) :
    let base : Nat := s.needs.size + 1 + 2 * i
    (foldState items reducer start ctx env s).needs[base + 1]? =
        some (readyCell (countedSequenceCallbackItem item)) ∧
      (foldState items reducer start ctx env s).needs[base + 2]? = some (stepCell reducer ctx env (base + 1) base) := by
  obtain ⟨h1, h2⟩ := foldCells_at reducer ctx env items (s.needs.size + 1) i item hi
  have at_offset := fun j c h => appended_cell s.needs (readyCell (.sequenceValue [], 0) ::
    startCell s.needs.size start ctx env :: foldCells reducer ctx env (s.needs.size + 1) items) j (c := c) h
  have move : ∀ {m n : Nat} {c : NeedCell}, m = n → (foldState items reducer start ctx env s).needs[n]? = some c →
      (foldState items reducer start ctx env s).needs[m]? = some c := fun h hn => h ▸ hn
  exact ⟨move (by omega) (at_offset (2 * i + 1 + 1) _ h1), move (by omega) (at_offset (2 * i + 1 + 1 + 1) _ h2)⟩

/-- The accumulator before the first item is the fold's start, undemanded. -/
theorem fold_start (items : List CountedResult) (reducer : Algorithm) (start : NeedSupply.Sourced) (ctx : EvalCtx)
    (env : ValEnv) (s : EvalState) : (foldState items reducer start ctx env s).needs[s.needs.size + 1]? =
      some (startCell s.needs.size start ctx env) :=
  appended_cell s.needs _ 1 rfl

/-- At the end of chain construction, every accumulator (the start at zero, then each preceding
    step) is suspended and VALUE-only. The three observations below are independent reads from this
    same state. None runs the application or demands its initial argument. -/
theorem fold_accumulator (items : List CountedResult) (reducer : Algorithm) (start : NeedSupply.Sourced)
    (ctx : EvalCtx) (env : ValEnv) (s : EvalState) (i : Nat) (hi : i ≤ items.length) :
    let a : Nat := s.needs.size + 1 + 2 * i
    let t := foldState items reducer start ctx env s
    (∃ callee cells name, t.needs[a]? = some { suspension := .applied callee cells ctx env name }) ∧
      (projectNeedCallable a).runState t =
        (.ok none, KatLang.NeedControl.Projection.setCallable a (.projected (.ok none)) t) ∧
      (NeedPlan.reference a).runState t = (.error NeedPlan.metaRefusal, t) ∧
      (EvalBody.retainedSliceAt? evalUnbounded a).runState t = (.ok none, t) := by
  intro a t
  have allocated : ∃ callee cells name, t.needs[a]? = some { suspension := .applied callee cells ctx env name } := by
    unfold a t
    cases i with
    | zero => exact ⟨_, _, _, fold_start items reducer start ctx env s⟩
    | succ j =>
      have hj : j < items.length := hi
      have h := (fold_step items reducer start ctx env s (i := j) (item := items[j])
        (by simp [hj])).2
      rw [Nat.mul_succ, ← Nat.add_assoc]
      exact ⟨_, _, _, h⟩
  refine ⟨allocated, ?_⟩
  obtain ⟨callee, cells, name, hc⟩ := allocated
  refine ⟨value_only_cell hc (.inr ⟨_, _, _, _, _, rfl⟩) rfl, CallReferenceLaws.capture_refuses a t ?_,
    HeapInsertionControls.retainedSliceAt_inert evalUnbounded a t ?_⟩
  · unfold NeedPlan.shapeAt?
    rw [hc]
    exact deferred_application_is_no_plan callee cells ctx env name
  · intro cell h
    rw [hc] at h
    cases h
    trivial

/-- **A DEMANDED `reduce` STEP IS THE ORDINARY CALL OF THE REDUCER ON ITS TWO CELLS**. Dispatch passes
    the element first and the existing accumulator second. The reducer decides what to demand. A prior
    CALLABLE projection of the step cell does not affect the equation. -/
theorem demand_reduce_step {a : Nat} {s : EvalState} {reducer : Algorithm} {ctx : EvalCtx} {env : ValEnv}
    {element accumulator : Nat} {cell : NeedCell} (hc : s.needs[a]? = some cell) (hs : cell.state = .suspended)
    (happ : cell.suspension = .applied reducer [(element, none), (accumulator, none)] ctx env "reduce step") :
    (demandNeedRecursive a).runState s = demanded a
      (evalSuppliedCallCounted .none reducer [(element, none), (accumulator, none)] ctx env "reduce step") s :=
  demand_applied hc hs happ

/-- `reduce` before its demand: the fold's cells, and the one demand of its last cell. -/
theorem reduce_production (items : List CountedResult) (reducer : Algorithm) (start : NeedSupply.Sourced)
    (ctx : EvalCtx) (env : ValEnv) (s : EvalState) :
    (EvalBody.evalReduceCounted evalUnbounded items reducer start ctx env).runState s =
      ((if items.isEmpty then demandNeedRecursive (s.needs.size + 1 + 2 * items.length)
        else withCtx reduceStepContext (demandNeedRecursive (s.needs.size + 1 + 2 * items.length))) >>= fun result =>
          pure (reCountValueBoundary result)).runState (foldState items reducer start ctx env s) := by
  rw [reduce_fold_installs, EvalM.bind_runState]
  rw [show (readyNeed (Result.sequenceValue [], 0)).runState s = (.ok s.needs.size,
    { s with needs := s.needs.push (readyCell (.sequenceValue [], 0)) }) from rfl]
  dsimp only
  rw [EvalM.bind_runState]
  have hstart : (allocateNeed (.applied (.builtin .reduceBuiltin) [(s.needs.size, none), (s.needs.size, none), start]
      ctx env "reduce")).runState { s with needs := s.needs.push (readyCell (.sequenceValue [], 0)) } =
    (.ok (s.needs.push (readyCell (.sequenceValue [], 0))).size,
      let needs := (s.needs.push (readyCell (.sequenceValue [], 0))).push (startCell s.needs.size start ctx env)
      { s with needs }) := rfl
  rw [hstart]
  dsimp only
  rw [EvalM.bind_runState, Array.size_push, chain_run reducer ctx env items (s.needs.size + 1) _ (by simp)]
  dsimp only
  have hneeds : (s.needs.push (readyCell (.sequenceValue [], 0))).push (startCell s.needs.size start ctx env) ++
      (foldCells reducer ctx env (s.needs.size + 1) items).toArray =
      s.needs ++ (readyCell (.sequenceValue [], 0) :: startCell s.needs.size start ctx env ::
        foldCells reducer ctx env (s.needs.size + 1) items).toArray := by simp
  rw [hneeds]
  cases items <;> rfl

/-- **`reduce` OVER A NONEMPTY COLLECTION IS ITS LAST STEP'S ORDINARY CALL.** From every entry state: the fold
    allocates its cells, then the reducer is called, as an ordinary callee, on the last item's Ready cell and the
    preceding accumulator's SUSPENDED cell. Its value is recounted, or its error nested and put under the one
    reduce step frame, and its outcome published in the step's cell. Every earlier step and the start run only
    if that call demands them. -/
theorem reduce_is_last_step (items : List CountedResult) (k : Nat) (hk : items.length = k + 1) (reducer : Algorithm)
    (start : NeedSupply.Sourced) (ctx : EvalCtx) (env : ValEnv) (s : EvalState) :
    let base : Nat := s.needs.size + 1 + 2 * k
    (evalReduceCounted items reducer start ctx env).runState s =
      match demanded (base + 2)
        (evalSuppliedCallCounted .none reducer [(base + 1, none), (base, none)] ctx env "reduce step")
        (foldState items reducer start ctx env s) with
      | (.ok r, t) => (.ok r, t)
      | (.error e, t) => (.error (.withContext reduceStepContext e), t)
      | (.incomplete, _) => (.incomplete, s) := by
  intro base
  have hitem : ∃ item, items[k]? = some item := ⟨items[k], by simp [hk]⟩
  obtain ⟨item, hitem⟩ := hitem
  have hcell := (fold_step items reducer start ctx env s hitem).2
  have hne : items.isEmpty = false := by cases items <;> first | rfl | cases hk
  show (evalUnbounded (.evalReduceCounted items reducer start ctx env)).runState s = _
  rw [production_is_settled, settled_run]
  rw [show (evalStep evalUnbounded (.evalReduceCounted items reducer start ctx env)).runState s =
    (EvalBody.evalReduceCounted evalUnbounded items reducer start ctx env).runState s from rfl]
  rw [reduce_production, hne, hk, show (s.needs.size + 1 + 2 * (k + 1) : Nat) = base + 2 by omega]
  simp only [Bool.false_eq_true, ite_false, EvalM.bind_runState, KatLang.withCtx, evalAttempt]
  rw [demand_reduce_step hcell rfl rfl]
  unfold demanded
  rcases (evalSuppliedCallCounted .none reducer [(base + 1, none), (base, none)] ctx env "reduce step").runState
    (marked (base + 2) (foldState items reducer start ctx env s)) with ⟨_ | _ | _, t⟩ <;> rfl

/-- **The empty collection calls no reducer**: its fold is the start, whatever the reducer, and no step cell
    exists. -/
theorem reduce_empty_calls_no_reducer (reducer reducer' : Algorithm) (start : NeedSupply.Sourced) (ctx : EvalCtx)
    (env : ValEnv) : evalReduceCounted [] reducer start ctx env = evalReduceCounted [] reducer' start ctx env := by
  refine Same.eq (.trans (same_body (.evalReduceCounted [] reducer start ctx env)) (.trans (.of_eq ?_)
    (same_body (.evalReduceCounted [] reducer' start ctx env)).symm))
    (production_keeps (.evalReduceCounted [] reducer start ctx env))
    (production_keeps (.evalReduceCounted [] reducer' start ctx env))
  apply EvalM.ext; intro s
  exact (reduce_production [] reducer start ctx env s).trans (reduce_production [] reducer' start ctx env s).symm

/-! ### The same two cells, supplied by a WRITTEN call -/

/-- **The written call that forwards the step's own two cells runs as the step's call.** Where the parameters `x` and
    `y` hold the element's and the accumulator's cells, `R(x, y)` supplies those very cells, undemanded, and is the
    dispatch a demanded `reduce` step runs. The supplies differ in one thing, the written slot each cell is paired
    with; a user algorithm and a clause family never read it, and a builtin may, so a builtin is excluded. -/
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
