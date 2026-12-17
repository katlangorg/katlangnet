import KatLangArityLaws.ArgumentView
import KatLangArityLaws.EvaluatorCore

open KatLang KatLang.CallPlan KatLang.EvaluatorCore

/-!
# Assignment deconstruction unpacks an argument view lazily (issue #207, Constitution Q-84)

`t1, …, tn = RHS` elaborates to one helper per target whose single parameter is the unpacking
receiver, applied to the hoisted right-hand side (VAR-05). When the right-hand side's VALUE is an
argument view `Result.argView plan`, the helper's head is bound from the view's effective argument
POSITIONS instead of from the view as one item. The authoritative definitions are
`EvalBody.unpackedHead` (the unpacking step), `EvalBody.bindUserHead` (that step, then the ONE
binder; the ordinary call and the loop step bind through it), `unpackingHead?`, `viewTargetValues`
and `NeedPattern.fixedBinder` in `lean/KatLang.lean`. Every theorem below is about them. Proved
here:

* WHICH HEADS: only a head that is exactly the unpacking receiver over one supplied cell is
  inspected (`unpackingHead?_eq_some_iff`, in `EvaluatorCore`); a head of plain binders, a head of
  several patterns and every supply of another length are returned unchanged, with no effect
  (`flat_head_is_not_unpacked`, `two_patterns_are_not_unpacked`), so they are bound by the binder
  exactly as before (`EvaluatorCore.EvalBody.bindUserHead_ordinary`);
* THE STEP, as runs of the production definition: a right-hand side whose VALUE demand fails
  fails the step with that failure (`rhs_failure_is_the_steps`); a VALUE that is no view leaves the
  head and the supply as they are, in the state the demand left (`non_view_is_left_alone`); a view
  reads the plan's supply and nothing else before the cardinality gate, whose rejection is the
  `arityMismatch` of the targets' minimum against the number of positions, raised in the state the
  supply left — no cell is allocated and no position demanded (`wrong_count_is_rejected_first`);
  an accepted view only ALLOCATES Ready cells, one per target (`accepted_view_only_allocates`);
* ALLOCATION is the ordinary one (VAR-02): without a collector every target takes its own position
  (`fixed_targets_take_their_positions`); around the collector the fixed targets take the leading
  and the trailing positions and the collector takes the exact slice between them AS ONE LIST of
  deferred items (`targets_around_the_collector`); a lone collector lists every position
  (`lone_collector_lists_every_position`); every target gets exactly one value
  (`one_value_per_target`);
* DEMAND: the Ready cell of a fixed target IS its position — its VALUE is the original cell's own
  VALUE demand, so the target and the view share one completion (`target_value_is_its_position`);
  the Ready cell of a collecting target holds the list as a value, and reading it demands nothing
  (`collected_list_reads_nothing`); the list has one position per collected cell without any demand
  (`collected_list_counts_without_demand`), and reading one position is that cell's VALUE demand
  alone (`collected_position_is_its_cell`).

That the evaluator's ordinary call and loop step bind through these definitions is proved in
`KatLangArityLaws/EvaluatorInstallation.lean` (`user_supply_binds`, `user_step_binds`,
`user_head_binds`, `view_unpacking_installs`); `ArgumentViewUnpackingGuards.lean` runs whole
programs and observes which argument cells ran. Run identity, cancellation and the reservation of
the collected list are properties of the host implementation.
-/

namespace KatLang.ArgumentViewUnpacking

/-! ## Which heads are unpacked -/

/-- A head whose one pattern is a plain or collecting binder is not unpacked. -/
theorem flat_head_is_not_unpacked (name : Ident) (collecting : Bool) (cells : List Nat) :
    unpackingHead? [.bind name collecting] cells = none := by
  cases cells with
  | nil => rfl
  | cons c rest => cases rest <;> rfl

/-- A head of two or more patterns is not unpacked, whatever its first pattern is. -/
theorem two_patterns_are_not_unpacked (p q : NeedPattern) (rest : List NeedPattern) (cells : List Nat) :
    unpackingHead? (p :: q :: rest) cells = none := by
  unfold unpackingHead?
  split
  · rename_i h; cases h
  · rfl

/-- The unpacking receiver over two or more cells is not unpacked (the binder's gate rejects it). -/
theorem two_cells_are_not_unpacked (patterns : List NeedPattern) (c d : Nat) (rest : List Nat) :
    unpackingHead? patterns (c :: d :: rest) = none := by
  unfold unpackingHead?
  split
  · rename_i h; cases h
  · rfl

/-! ## The step, as runs of the production definition -/

/-- The step over the unpacking receiver and one cell, with its first effect exposed. -/
theorem unpackedHead_run (rec : EvalRec) (targets : List NeedPattern) (cell : Nat) (s : EvalState) :
    (EvalBody.unpackedHead rec [.unpack targets] [cell]).runState s =
      (match (rec.demandNeedRecursive cell).runState s with
       | (.ok (value, _), t) =>
         (match value with
          | .argView plan => (do
              let positions <- rec.argumentViewCells plan
              let _ <- needCardinalityGate targets positions.length false (pure (some ()))
              let opened <- (viewTargetValues targets (positions.map Prod.fst)).mapM readyNeed
              pure (targets.map NeedPattern.fixedBinder, opened) : EvalM (List NeedPattern × List Nat))
          | _ => pure ([.unpack targets], [cell])).runState t
       | (.error e, t) => (.error e, t)
       | (.incomplete, t) => (.incomplete, t)) := by
  show ((rec.demandNeedRecursive cell >>= fun r =>
      (match r.fst with
       | .argView plan => (do
           let positions <- rec.argumentViewCells plan
           let _ <- needCardinalityGate targets positions.length false (pure (some ()))
           let opened <- (viewTargetValues targets (positions.map Prod.fst)).mapM readyNeed
           pure (targets.map NeedPattern.fixedBinder, opened) : EvalM (List NeedPattern × List Nat))
       | _ => pure ([.unpack targets], [cell]))) : EvalM (List NeedPattern × List Nat)).runState s = _
  rw [EvalM.bind_runState]
  rcases (rec.demandNeedRecursive cell).runState s with ⟨_ | ⟨value, n⟩, t⟩
  · rfl
  · rfl
  · rfl

/-- The right-hand side's own failure is the step's failure: nothing else runs. -/
theorem rhs_failure_is_the_steps (rec : EvalRec) (targets : List NeedPattern) (cell : Nat)
    (s t : EvalState) (e : Error)
    (hvalue : (rec.demandNeedRecursive cell).runState s = (.error e, t)) :
    (EvalBody.unpackedHead rec [.unpack targets] [cell]).runState s = (.error e, t) := by
  rw [unpackedHead_run, hvalue]

/-- A VALUE that is no argument view — a sequence, a list, a scalar, a list that contains a view —
    leaves the head and the supply as they are, in the state the VALUE demand left. -/
theorem non_view_is_left_alone (rec : EvalRec) (targets : List NeedPattern) (cell : Nat)
    (s t : EvalState) (value : Result) (n : Nat)
    (hvalue : (rec.demandNeedRecursive cell).runState s = (.ok (value, n), t))
    (hview : ∀ plan, value ≠ .argView plan) :
    (EvalBody.unpackedHead rec [.unpack targets] [cell]).runState s = (.ok ([.unpack targets], [cell]), t) := by
  rw [unpackedHead_run, hvalue]
  cases value <;> first | rfl | exact absurd rfl (hview _)

/-- A view's step after the VALUE demand: the supply, the gate, the allocation. -/
theorem view_run (rec : EvalRec) (targets : List NeedPattern) (cell plan : Nat)
    (s t : EvalState) (n : Nat)
    (hvalue : (rec.demandNeedRecursive cell).runState s = (.ok (.argView plan, n), t)) :
    (EvalBody.unpackedHead rec [.unpack targets] [cell]).runState s =
      (match (rec.argumentViewCells plan).runState t with
       | (.ok positions, u) =>
         ((do
            let _ <- needCardinalityGate targets positions.length false (pure (some ()))
            let opened <- (viewTargetValues targets (positions.map Prod.fst)).mapM readyNeed
            pure (targets.map NeedPattern.fixedBinder, opened)) : EvalM (List NeedPattern × List Nat)).runState u
       | (.error e, u) => (.error e, u)
       | (.incomplete, u) => (.incomplete, u)) := by
  rw [unpackedHead_run, hvalue]
  show ((rec.argumentViewCells plan >>= fun positions => (do
      let _ <- needCardinalityGate targets positions.length false (pure (some ()))
      let opened <- (viewTargetValues targets (positions.map Prod.fst)).mapM readyNeed
      pure (targets.map NeedPattern.fixedBinder, opened) : EvalM (List NeedPattern × List Nat))) :
        EvalM (List NeedPattern × List Nat)).runState t = _
  rw [EvalM.bind_runState]
  rcases (rec.argumentViewCells plan).runState t with ⟨_ | positions, u⟩ <;> rfl

/-- A failure of the view's supply — route resolution, an explicit spread of the captured call —
    is the step's failure, before any target is judged. -/
theorem supply_failure_is_the_steps (rec : EvalRec) (targets : List NeedPattern) (cell plan : Nat)
    (s t u : EvalState) (n : Nat) (e : Error)
    (hvalue : (rec.demandNeedRecursive cell).runState s = (.ok (.argView plan, n), t))
    (hcells : (rec.argumentViewCells plan).runState t = (.error e, u)) :
    (EvalBody.unpackedHead rec [.unpack targets] [cell]).runState s = (.error e, u) := by
  rw [view_run rec targets cell plan s t n hvalue, hcells]

/-- A WRONG TARGET COUNT IS REJECTED FIRST: the assignment's `arityMismatch`, of the targets'
    minimum against the number of positions, in the very state the supply left. No cell is
    allocated and no position is demanded. -/
theorem wrong_count_is_rejected_first (rec : EvalRec) (targets : List NeedPattern) (cell plan : Nat)
    (s t u : EvalState) (n : Nat) (positions : List NeedSupply.Sourced)
    (hvalue : (rec.demandNeedRecursive cell).runState s = (.ok (.argView plan, n), t))
    (hcells : (rec.argumentViewCells plan).runState t = (.ok positions, u))
    (hcount : needAcceptsCardinality targets positions.length = false) :
    (EvalBody.unpackedHead rec [.unpack targets] [cell]).runState s =
      (.error (Error.arityMismatch (needMinimumSuppliedSlots targets) positions.length), u) := by
  rw [view_run rec targets cell plan s t n hvalue, hcells]
  simp [needCardinalityGate, NeedBinder.cardinalityGate, hcount, EvalM.bind_runState]
  rfl

/-- AN ACCEPTED VIEW ONLY ALLOCATES: after the supply, the step is one Ready cell per target value
    and the head of fixed binders. It demands no cell. -/
theorem accepted_view_only_allocates (rec : EvalRec) (targets : List NeedPattern) (cell plan : Nat)
    (s t u : EvalState) (n : Nat) (positions : List NeedSupply.Sourced)
    (hvalue : (rec.demandNeedRecursive cell).runState s = (.ok (.argView plan, n), t))
    (hcells : (rec.argumentViewCells plan).runState t = (.ok positions, u))
    (hcount : needAcceptsCardinality targets positions.length = true) :
    (EvalBody.unpackedHead rec [.unpack targets] [cell]).runState s =
      ((do
        let opened <- (viewTargetValues targets (positions.map Prod.fst)).mapM readyNeed
        pure (targets.map NeedPattern.fixedBinder, opened)) : EvalM (List NeedPattern × List Nat)).runState u := by
  rw [view_run rec targets cell plan s t n hvalue, hcells]
  simp [needCardinalityGate, NeedBinder.cardinalityGate, hcount]

/-! ## Allocation: the ordinary one, over positions -/

/-- A position as a target's value: the deferred item over its cell, counted once. -/
def positionValue (cell : Nat) : CountedResult := (Result.deferred cell, 1)

/-- Cell sources over deferred positions give those positions as target values. -/
private theorem cell_sources_give_positions (F : NeedSource Result → Option CountedResult)
    (hF : ∀ c, F (.cell (Result.deferred c)) = some (positionValue c)) (cells : List Nat) :
    ((cells.map Result.deferred).map NeedSource.cell).filterMap F = cells.map positionValue := by
  induction cells with
  | nil => rfl
  | cons c rest ih =>
    rw [List.map_cons, List.map_cons, List.filterMap_cons, hF c]
    exact congrArg (positionValue c :: ·) ih

/-- WITHOUT A COLLECTOR and with as many positions as targets, target `i` takes position `i`. -/
theorem fixed_targets_take_their_positions (targets : List NeedPattern) (positions : List Nat)
    (hnone : targets.findIdx? NeedPattern.isCollecting = none) (hlen : positions.length = targets.length) :
    viewTargetValues targets positions = positions.map positionValue := by
  unfold viewTargetValues
  rw [need_level_sources_without_collector targets (positions.map Result.deferred) hnone (by simpa using hlen)]
  exact cell_sources_give_positions _ (fun _ => rfl) positions

/-- AROUND THE COLLECTOR (VAR-02): the targets before it take the leading positions, the targets
    after it the trailing ones, and the collector takes the exact slice between them as ONE LIST of
    deferred items — possibly empty, never opened. -/
theorem targets_around_the_collector (targets : List NeedPattern) (positions : List Nat) (c : Nat)
    (hc : targets.findIdx? NeedPattern.isCollecting = some c)
    (hlen : targets.length ≤ positions.length + 1) :
    viewTargetValues targets positions
      = (positions.take c).map positionValue
          ++ (Result.listValue (((positions.drop c).take (positions.length + 1 - targets.length)).map
                Result.deferred), 1)
          :: (positions.drop (c + (positions.length + 1 - targets.length))).map positionValue := by
  unfold viewTargetValues
  rw [need_level_sources_around_the_collector targets (positions.map Result.deferred) c hc (by simpa using hlen)]
  rw [List.length_map, List.filterMap_append, List.filterMap_cons]
  rw [← List.map_take, ← List.map_drop, ← List.map_drop, ← List.map_take]
  rw [cell_sources_give_positions _ (fun _ => rfl), cell_sources_give_positions _ (fun _ => rfl)]

/-- A lone collecting target lists every position, in order; an empty view gives the empty list. -/
theorem lone_collector_lists_every_position (name : Ident) (positions : List Nat) :
    viewTargetValues [.bind name true] positions = [(Result.listValue (positions.map Result.deferred), 1)] := by
  have h := targets_around_the_collector [.bind name true] positions 0 (by rfl) (by simp)
  simpa using h

/-- Every target gets exactly one value on an accepted supply. -/
theorem one_value_per_target (targets : List NeedPattern) (positions : List Nat)
    (hgate : (targets.filter NeedPattern.isCollecting).length ≤ 1)
    (haccept : needAcceptsCardinality targets positions.length = true) :
    (viewTargetValues targets positions).length = targets.length := by
  have hmissing := (need_level_sources_conserve_the_supply targets (positions.map Result.deferred) hgate
    (by simpa using haccept)).2
  unfold viewTargetValues
  have hlen := need_level_sources_length targets (positions.map Result.deferred)
  generalize needLevelSources targets (positions.map Result.deferred) = sources at hmissing hlen
  rw [← hlen]
  clear hlen
  induction sources with
  | nil => rfl
  | cons source rest ih =>
    have hrest : NeedSource.missing ∉ rest := fun m => hmissing (List.mem_cons_of_mem _ m)
    cases source with
    | cell item => simp [ih hrest]
    | collector slice => simp [ih hrest]
    | missing => exact absurd List.mem_cons_self hmissing

/-! ## Demand: a target is its position, and the collected list is a value -/

/-- THE READY CELL OF A FIXED TARGET IS ITS POSITION: its VALUE is the original cell's own VALUE
    demand — one completion, shared with every other reader of the view — whatever evaluator,
    route and cell address it is asked through. -/
theorem target_value_is_its_position (ev : Expr → EvalCtx → ValEnv → EvalM CountedResult)
    (route : NeedPlan.Route) (demand : Nat → EvalM CountedResult) (address cell : Nat) :
    NeedDemand.suspendedValue ev route demand address (.ready (positionValue cell)) = demand cell := rfl

/-- THE READY CELL OF A COLLECTING TARGET HOLDS THE LIST AS A VALUE: reading it demands nothing,
    however many positions were collected. -/
theorem collected_list_reads_nothing (ev : Expr → EvalCtx → ValEnv → EvalM CountedResult)
    (route : NeedPlan.Route) (demand : Nat → EvalM CountedResult) (address : Nat) (slice : List Nat) :
    NeedDemand.suspendedValue ev route demand address (.ready (Result.listValue (slice.map Result.deferred), 1))
      = pure (Result.listValue (slice.map Result.deferred), 1) := rfl

/-- The collected list has one position per collected cell, known without any demand. -/
theorem collected_list_counts_without_demand (slice : List Nat) :
    (Result.listValue (slice.map Result.deferred)).projectionItems.length = slice.length := by
  simp [Result.projectionItems]

/-- Reading ONE collected position is that cell's VALUE demand alone. -/
theorem collected_position_is_its_cell (demand : Nat → EvalM CountedResult) (cell : Nat) :
    forcePosition demand (Result.deferred cell) = withNestedMissingOutput (Prod.fst <$> demand cell) := rfl

end KatLang.ArgumentViewUnpacking
