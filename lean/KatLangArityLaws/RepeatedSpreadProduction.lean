import KatLangArityLaws.EvaluatorInstallation

open KatLang KatLang.EvaluatorCore KatLang.EvaluatorInstallation KatLang.ArgumentViewLaws

/-!
# Repeated spread through expression evaluation: `E**` is `(E*)*` (Q-66 item 4, December 2026)

`KatLangArityLaws.lean` § Repeated spread over the real model and `ArgumentView.lean` prove that the
two spellings open a VALUE alike (`grouped_spread_layer_is_reopen`,
`stacked_star_is_grouped_recapture`), and `EvaluatorInstallation.lean` proves which helper each
evaluator body calls. This module relates the two ROUTES over the production evaluator, for every
operand expression `e`, context, environment and entry state, with no premise.

`stacked m e` is `e*` under `m + 1` further stars, and `grouped m e` is the capture `(e*)` under the
same stars, in the actual AST (`.sequenceSpread`, `.capture [.sequenceSpread e]`). The case
`E**` against `(E*)*` is `m = 0`; `m > 0` covers the mixed spellings such as `E***` against `(E*)**`.
`e` itself may be a spread: `spreadBase e` and `writtenStars e` peel it, and `stars_spreadBase`
recovers it.

## What is proved

1. **Routes** (`stacked_production`, `grouped_production`; equations). With
   `F = firstLayers e` (ONE evaluation of the base operand, then the opening of every star of `e*`)
   and `L` opening the remaining stars (`outerStars forceProduction m`) and returning
   `spreadSupplyResult` of their items,
   `evalCounted (stacked m e)` is `F >>= L` and `evalCounted (grouped m e)` is
   `mapFailure (groupedFailure e) F >>= L`, both read as production reads a body (`settled`: an
   incomplete run keeps the entry state). The two routes differ ONLY in how a failure of `F` is
   framed.
2. **Expression comparison** (`repeated_spread_expression`): the same final state in every case, and
   outcomes that are both incomplete, the same value with the same emitted count, or failures related
   by `FailsAs e`. Read off: `repeated_spread_completes_iff`, `repeated_spread_ok_iff`,
   `repeated_spread_error`, `repeated_spread_state`.
3. **Errors** (`groupedFailure_eq`, `groupedFailure_semantic`, `groupedFailure_innermost`). The capture
   is one more consuming computation: a failure of `F` that is no missing output is UNCHANGED, and a
   missing output is nested and gains the frame `CtxMsg.spread (.capture [.sequenceSpread e])`.
   The semantic error (the innermost
   error, context frames discarded, every payload kept, the origin mark of `missingOutput` erased) is
   therefore always the same, which is finer than FORMAL-06's category. In particular
   `spreadMissingOutput` (the operand's OWN missing output) and `missingOutput` (a nested one) are never
   exchanged. The internal ORIGIN mark of a `missingOutput` is kept too, except that a raw
   `missingOutput .own` raised by `F` becomes a nested one: that is the only possible difference
   (`groupedFailure_innermost`). No operand but an inline algorithm block and no known list position can
   raise one (`operand_never_own`, `forced_position_never_own`); a pending list whose verdict cell
   stores one can, and `RepeatedSpreadProductionGuards.lean` runs such a hand-made state. That no
   reachable state does is NOT proved here, and only the conditional `origin_exact` needs it.
4. **Demand and effects.** `first_layers_split` and `first_layers_split_supply` hold for EVERY operand
   computation and EVERY forcing operation, whatever effects they have, so both routes force the same
   levels in the same order and stop at the same first failure. `operand_enters_once` and
   `grouped_operand_enters_once`: an arbitrary state change attached to the operand computation is
   applied exactly once, first, on either route. `one_operand_run` reads this at production: after the
   base operand's one run, the rest of both runs is a function of its VALUE and exit state.
5. **Supply comparison** (`repeated_spread_supply`, `repeated_spread_slot`, `repeated_spread_formation`).
   The same agreement for the spread capability `evalSupplySpread`, for one supply slot, and for a whole
   formation in which any number of slots are respelled among arbitrary other written slots: the same
   cells with the same written sources in the same state, so whatever consumes the supply next agrees
   too (`formed_supply_continuation`).
6. **Slices and views.** Neither spelling takes the known-slice shortcut of `xs*`: a star whose operand
   is itself a spread or a capture is computed (`no_known_slice`, `no_transparent_slice`). An ARGUMENT
   VIEW opened by an inner star is refused by both spellings with the same error (`view_operand_refused`);
   one that the LAST supply star opens transports the plan's original cells in both
   (`last_view_transported`, `last_view_slot_cells`), where the same expression in value position is refused
   (`last_view_refused_as_value`).

## What is not claimed

No premise on values or states is used: canonical and reachable inputs are special cases. Nothing here
bounds fuel or infers divergence: both runs are production runs, incompleteness is `.incomplete`, and
agreement of incomplete runs says only that neither completes. Diagnostics are outside: the grouped
spelling adds a frame only on a `missingOutput` from the shared layers. Resources are outside and FALSE for C#, whose
routes charge 6 and 8 materialized items
(`CaptureSpreadReviewTests.StackedAndGroupedSpreadAgreeInValueButCanDifferUnderAResourceLimit`). No
theorem here is about C#.
-/

namespace KatLang.RepeatedSpread

/-! ## 1. Reading a body at production, and reframing a failure -/

/-- The failures of `m`, reframed by `g`. Values, states and incompleteness are unchanged. -/
def mapFailure {α : Type} (g : Error → Error) (m : EvalM α) : EvalM α :=
  ⟨fun s => match m.runState s with
    | (.error e, t) => (.error (g e), t)
    | (.ok a, t) => (.ok a, t)
    | (.incomplete, t) => (.incomplete, t)⟩

/-- `m` as production reads a body: a completed run is kept, and an incomplete one keeps the ENTRY
    state (`EvaluatorCore.production_incomplete_state`). -/
def settled {α : Type} (m : EvalM α) : EvalM α :=
  ⟨fun s => match m.runState s with
    | (.error e, t) => (.error e, t)
    | (.ok a, t) => (.ok a, t)
    | (.incomplete, _) => (.incomplete, s)⟩

theorem mapFailure_run {α : Type} (g : Error → Error) (m : EvalM α) (s : EvalState) :
    (mapFailure g m).runState s = match m.runState s with
      | (.error e, t) => (.error (g e), t)
      | (.ok a, t) => (.ok a, t)
      | (.incomplete, t) => (.incomplete, t) := rfl

theorem settled_run {α : Type} (m : EvalM α) (s : EvalState) :
    (settled m).runState s = match m.runState s with
      | (.error e, t) => (.error e, t)
      | (.ok a, t) => (.ok a, t)
      | (.incomplete, _) => (.incomplete, s) := rfl

/-- **Every production operation IS its settled body over production**, for every call and state:
    `production_eq_step_or_entry` as one equation. -/
theorem production_is_settled (c : EvalCall) : evalUnbounded c = settled (evalStep evalUnbounded c) := by
  apply EvalM.ext; intro s
  rw [production_eq_step_or_entry, settled_run]
  rcases (evalStep evalUnbounded c).runState s with ⟨_ | _ | _, t⟩ <;> rfl

theorem settled_settled {α : Type} (m : EvalM α) : settled (settled m) = settled m := by
  apply EvalM.ext; intro s
  simp only [settled_run]
  rcases m.runState s with ⟨_ | _ | _, t⟩ <;> rfl

theorem settled_bind_left {α β : Type} (m : EvalM α) (f : α → EvalM β) :
    settled (settled m >>= f) = settled (m >>= f) := by
  apply EvalM.ext; intro s
  simp only [settled_run, EvalM.bind_runState]
  rcases m.runState s with ⟨_ | _ | _, t⟩ <;> rfl

theorem settled_bind_pure {α β : Type} (m : EvalM α) (f : α → β) :
    (settled m >>= fun a => pure (f a)) = settled (m >>= fun a => pure (f a)) := by
  apply EvalM.ext; intro s
  simp only [EvalM.bind_runState, settled_run]
  rcases m.runState s with ⟨_ | _ | _, t⟩ <;> rfl

theorem settled_mapFailure {α : Type} (g : Error → Error) (m : EvalM α) :
    settled (mapFailure g m) = mapFailure g (settled m) := by
  apply EvalM.ext; intro s
  simp only [settled_run, mapFailure_run]
  rcases m.runState s with ⟨_ | _ | _, t⟩ <;> rfl

theorem mapFailure_comp {α : Type} (g h : Error → Error) (m : EvalM α) :
    mapFailure g (mapFailure h m) = mapFailure (fun e => g (h e)) m := by
  apply EvalM.ext; intro s
  simp only [mapFailure_run]
  rcases m.runState s with ⟨_ | _ | _, t⟩ <;> rfl

theorem mapFailure_bind_pure {α β : Type} (g : Error → Error) (m : EvalM α) (f : α → β) :
    (mapFailure g m >>= fun a => pure (f a)) = mapFailure g (m >>= fun a => pure (f a)) := by
  apply EvalM.ext; intro s
  simp only [EvalM.bind_runState, mapFailure_run]
  rcases m.runState s with ⟨_ | _ | _, t⟩ <;> rfl

theorem nested_is_mapFailure {α : Type} (m : EvalM α) :
    withNestedMissingOutput m = mapFailure Error.nestMissingOutput m := by
  apply EvalM.ext; intro s
  simp only [withNestedMissingOutput, EvalM.bind_runState, mapFailure_run, evalAttempt]
  rcases m.runState s with ⟨_ | _ | _, t⟩ <;> rfl

theorem attempt_is_mapFailure {α : Type} (g : Error → Error) (m : EvalM α) :
    (evalAttempt m >>= fun r => match r with
      | .ok value => pure value
      | .error err => .error (g err)) = mapFailure g m := by
  apply EvalM.ext; intro s
  simp only [EvalM.bind_runState, mapFailure_run, evalAttempt]
  rcases m.runState s with ⟨_ | _ | _, t⟩ <;> rfl

/-! ## 2. The layers of a spread, for every operand computation and every forcing operation -/

/-- Ordinary capture of an item supply, the value each further star opens (`reopenSpreadItems`). -/
abbrev recapture (items : List Result) : Result := Result.normalize (Result.sequenceValue items)

/-- The operand evaluated ONCE, then `layers + 1` written stars opened: the route of
    `EvaluatorInstallation.spread_installs`, over any operand computation and any forcing operation. -/
def openedLayers (operand : EvalM Result) (force : Result → EvalM Result) (layers : Nat) :
    EvalM (List Result) := do
  let value ← operand
  let (remaining, opened) ← peelSpreadLayers force layers value
  openSpreadItems remaining opened

/-- `outer + 1` further stars over a supply: it is recaptured and opened as a spread's value is. -/
def outerStars (force : Result → EvalM Result) (outer : Nat) (items : List Result) : EvalM (List Result) := do
  let (remaining, opened) ← peelSpreadLayers force outer (recapture items)
  openSpreadItems remaining opened

/-- `outerStars` in a supply, where the LAST star may transport an argument view. -/
def outerSupplyStars (force : Result → EvalM Result) (outer : Nat) (items : List Result) :
    EvalM SpreadOpening := do
  let (remaining, opened) ← peelSpreadLayers force outer (recapture items)
  openSupplySpread remaining opened

/-- **The stars of a spread split anywhere**: opening `n + 1 + outer + 1` stars is opening the first
    `n + 1` and then the rest over the recaptured items, for every forcing operation. An argument view
    met by an inner star is refused at the same point either way. -/
theorem peel_split (force : Result → EvalM Result) (outer : Nat) : ∀ (n : Nat) (v : Result),
    (peelSpreadLayers force (n + 1 + outer) v >>= fun p => (openSpreadItems p.1 p.2 : EvalM (List Result))) =
      ((peelSpreadLayers force n v >>= fun p => (openSpreadItems p.1 p.2 : EvalM (List Result))) >>=
        outerStars force outer)
  | 0, v => by
    apply EvalM.ext; intro s
    rw [show 0 + 1 + outer = outer + 1 by omega]
    simp only [peelSpreadLayers, EvalM.bind_runState]
    rcases (force v).runState s with ⟨_ | opened | _, t⟩
    · rfl
    · cases opened <;> rfl
    · rfl
  | Nat.succ n, v => by
    apply EvalM.ext; intro s
    rw [show Nat.succ n + 1 + outer = (n + 1 + outer) + 1 by omega, peelSpreadLayers, peelSpreadLayers]
    simp only [EvalM.bind_assoc]
    rw [EvalM.bind_runState, EvalM.bind_runState]
    rcases (force v).runState s with ⟨_ | opened | _, t⟩
    · rfl
    · have ih := fun w => congrArg (fun m => m.runState t) (peel_split force outer n w)
      simp only [EvalM.bind_assoc] at ih
      cases opened <;> first | exact ih _ | rfl
    · rfl

/-- `peel_split` for a supply: only the outer part may transport a view. -/
theorem peel_split_supply (force : Result → EvalM Result) (outer : Nat) : ∀ (n : Nat) (v : Result),
    (peelSpreadLayers force (n + 1 + outer) v >>= fun p => (openSupplySpread p.1 p.2 : EvalM SpreadOpening)) =
      ((peelSpreadLayers force n v >>= fun p => (openSpreadItems p.1 p.2 : EvalM (List Result))) >>=
        outerSupplyStars force outer)
  | 0, v => by
    apply EvalM.ext; intro s
    rw [show 0 + 1 + outer = outer + 1 by omega]
    simp only [peelSpreadLayers, EvalM.bind_runState]
    rcases (force v).runState s with ⟨_ | opened | _, t⟩
    · rfl
    · cases opened <;> rfl
    · rfl
  | Nat.succ n, v => by
    apply EvalM.ext; intro s
    rw [show Nat.succ n + 1 + outer = (n + 1 + outer) + 1 by omega, peelSpreadLayers, peelSpreadLayers]
    simp only [EvalM.bind_assoc]
    rw [EvalM.bind_runState, EvalM.bind_runState]
    rcases (force v).runState s with ⟨_ | opened | _, t⟩
    · rfl
    · have ih := fun w => congrArg (fun m => m.runState t) (peel_split_supply force outer n w)
      simp only [EvalM.bind_assoc] at ih
      cases opened <;> first | exact ih _ | rfl
    · rfl

/-- **The same forcing operations, for every operand and every forcing operation.** Both arguments are
    arbitrary computations, so the equation also holds when they record what they are asked: the stacked
    route requests exactly the levels of the shared layers and then those of the outer stars, in that
    order, and the first failure ends it. -/
theorem first_layers_split (operand : EvalM Result) (force : Result → EvalM Result) (n outer : Nat) :
    openedLayers operand force (n + 1 + outer) = openedLayers operand force n >>= outerStars force outer := by
  unfold openedLayers
  rw [EvalM.bind_assoc]
  congr 1; funext v
  exact peel_split force outer n v

theorem first_layers_split_supply (operand : EvalM Result) (force : Result → EvalM Result) (n outer : Nat) :
    (operand >>= fun v => peelSpreadLayers force (n + 1 + outer) v >>= fun p =>
        (openSupplySpread p.1 p.2 : EvalM SpreadOpening)) =
      openedLayers operand force n >>= outerSupplyStars force outer := by
  unfold openedLayers
  rw [EvalM.bind_assoc]
  congr 1; funext v
  exact peel_split_supply force outer n v

/-- **One use of the operand.** An arbitrary state change `f` attached to the operand computation is
    applied exactly once, before everything else. A route that ran its operand twice, or not at all,
    would not satisfy this for every `f`. -/
theorem operand_enters_once (f : EvalState → EvalState) (operand : EvalM Result)
    (force : Result → EvalM Result) (n : Nat) :
    openedLayers (modify f >>= fun _ => operand) force n =
      (modify f >>= fun _ => openedLayers operand force n) := by
  unfold openedLayers
  rw [EvalM.bind_assoc]

/-- The same for the grouped route: the capture evaluates its one row, and so the operand, once. -/
theorem grouped_operand_enters_once (f : EvalState → EvalState) (g : Error → Error) (operand : EvalM Result)
    (force : Result → EvalM Result) (n outer : Nat) :
    (mapFailure g (openedLayers (modify f >>= fun _ => operand) force n) >>= outerStars force outer) =
      (modify f >>= fun _ => mapFailure g (openedLayers operand force n) >>= outerStars force outer) := by
  rw [operand_enters_once]
  rfl

/-! ## 3. The two spellings -/

/-- `n` written stars over `e`. -/
def stars : Nat → Expr → Expr
  | 0, e => e
  | Nat.succ n, e => .sequenceSpread (stars n e)

/-- `e*` under `outer + 1` further stars: `E**` is `stacked 0 E`. -/
def stacked (outer : Nat) (e : Expr) : Expr := stars (outer + 1) (.sequenceSpread e)

/-- The capture `(e*)` under `outer + 1` stars: `(E*)*` is `grouped 0 E`. -/
def grouped (outer : Nat) (e : Expr) : Expr := stars (outer + 1) (.capture [.sequenceSpread e])

theorem stacked_zero (e : Expr) : stacked 0 e = .sequenceSpread (.sequenceSpread e) := rfl
theorem grouped_zero (e : Expr) : grouped 0 e = .sequenceSpread (.capture [.sequenceSpread e]) := rfl

/-- The innermost operand that is no spread, and the number of stars written over it. -/
def spreadBase (e : Expr) : Expr := (peelSequenceSpreadLayers e 0).1
@[inherit_doc spreadBase] def writtenStars (e : Expr) : Nat := (peelSequenceSpreadLayers e 0).2

theorem peel_shift (e : Expr) (n m : Nat) : peelSequenceSpreadLayers e (n + m) =
    ((peelSequenceSpreadLayers e n).1, (peelSequenceSpreadLayers e n).2 + m) := by
  fun_induction peelSequenceSpreadLayers e n with
  | case1 operand n ih =>
    rw [← ih, show n + 1 + m = (n + m) + 1 by omega]; rfl
  | case2 e n h =>
    unfold peelSequenceSpreadLayers
    split
    · exact absurd rfl (h _)
    · rfl

theorem peel_stars : ∀ (n : Nat) (e : Expr) (k : Nat),
    peelSequenceSpreadLayers (stars n e) k = peelSequenceSpreadLayers e (k + n)
  | 0, _, _ => rfl
  | Nat.succ n, e, k => by
    show peelSequenceSpreadLayers (stars n e) (k + 1) = _
    rw [peel_stars n e (k + 1), show k + 1 + n = k + Nat.succ n by omega]

/-- The base of an expression is no spread, so `spreadBase` has peeled every star. -/
theorem spreadBase_not_spread (e x : Expr) : spreadBase e ≠ .sequenceSpread x := by
  unfold spreadBase
  generalize 0 = n
  fun_induction peelSequenceSpreadLayers e n with
  | case1 _ _ ih => exact ih
  | case2 e n h => exact h x

/-- **Peeling loses nothing**: an expression is its base under its written stars. -/
theorem stars_spreadBase (e : Expr) : stars (writtenStars e) (spreadBase e) = e := by
  suffices h : ∀ (e : Expr) (n : Nat), stars (peelSequenceSpreadLayers e n).2 (peelSequenceSpreadLayers e n).1 =
      stars n e from h e 0
  intro e n
  fun_induction peelSequenceSpreadLayers e n with
  | case1 operand n ih =>
    rw [ih]
    clear ih
    induction n with
    | zero => rfl
    | succ k ihk => exact congrArg Expr.sequenceSpread ihk
  | case2 => rfl

theorem peel_stacked (outer : Nat) (e : Expr) :
    peelSequenceSpreadLayers (stacked outer e) 0 = (spreadBase e, writtenStars e + 1 + outer + 1) := by
  unfold stacked
  rw [peel_stars]
  show peelSequenceSpreadLayers e (0 + (outer + 1) + 1) = _
  rw [show 0 + (outer + 1) + 1 = 0 + (outer + 1 + 1) by omega, peel_shift]
  show (spreadBase e, writtenStars e + (outer + 1 + 1)) = _
  rw [show writtenStars e + (outer + 1 + 1) = writtenStars e + 1 + outer + 1 by omega]

theorem peel_grouped (outer : Nat) (e : Expr) :
    peelSequenceSpreadLayers (grouped outer e) 0 = (.capture [.sequenceSpread e], outer + 1) := by
  unfold grouped
  rw [peel_stars, show 0 + (outer + 1) = outer + 1 by omega]
  rfl

theorem peel_spread (e : Expr) :
    peelSequenceSpreadLayers (.sequenceSpread e) 0 = (spreadBase e, writtenStars e + 1) :=
  peel_shift e 0 1

/-! ## 4. The production routes -/

/-- The production evaluation of `e`'s base operand, its failure already reported as a spread's
    (`spreadOperandFailure`, Q-36). -/
abbrev operandOf (e : Expr) (ctx : EvalCtx) (env : ValEnv) : EvalM Result :=
  evalSequenceSpreadOperandValue (spreadBase e) ctx env

/-- The production forcing of one level: every position of a list read in order. -/
abbrev forceProduction : Result → EvalM Result := forceLevel demandNeedRecursive

/-- **The shared part of both routes**: the base operand of `e*` evaluated once and every star of
    `e*` opened. -/
def firstLayers (e : Expr) (ctx : EvalCtx) (env : ValEnv) : EvalM (List Result) :=
  openedLayers (operandOf e ctx env) forceProduction (writtenStars e)

/-- What the capture `(e*)`, read as a spread operand, reports for a failure of `e*`: its row is a
    subordinate computation (`nestMissingOutput`), and its own failure is a spread operand's. -/
def groupedFailure (e : Expr) (err : Error) : Error :=
  spreadOperandFailure (.capture [.sequenceSpread e]) err.nestMissingOutput

theorem spread_production (e : Expr) (ctx : EvalCtx) (env : ValEnv) :
    evalCounted (.sequenceSpread e) ctx env =
      settled (firstLayers e ctx env >>= fun items => pure (spreadSupplyResult items)) := by
  have h1 : evalCounted (.sequenceSpread e) ctx env =
      settled (evalSequenceSpreadCounted (.sequenceSpread e) ctx env) := production_is_settled _
  have h2 : evalSequenceSpreadCounted (.sequenceSpread e) ctx env =
      settled (EvalBody.evalSequenceSpreadCounted evalUnbounded (.sequenceSpread e) ctx env) :=
    production_is_settled _
  rw [h1, h2, settled_settled, spread_installs, peel_spread]
  congr 1
  simp only [firstLayers, openedLayers, EvalM.bind_assoc]
  rfl

/-- **The stacked route**: the shared layers, then the outer stars. -/
theorem stacked_production (outer : Nat) (e : Expr) (ctx : EvalCtx) (env : ValEnv) :
    evalCounted (stacked outer e) ctx env =
      settled (firstLayers e ctx env >>= fun items =>
        outerStars forceProduction outer items >>= fun supplied => pure (spreadSupplyResult supplied)) := by
  have h1 : evalCounted (stacked outer e) ctx env =
      settled (evalSequenceSpreadCounted (stacked outer e) ctx env) := production_is_settled _
  have h2 : evalSequenceSpreadCounted (stacked outer e) ctx env =
      settled (EvalBody.evalSequenceSpreadCounted evalUnbounded (stacked outer e) ctx env) :=
    production_is_settled _
  rw [h1, h2, settled_settled, spread_installs, peel_stacked]
  congr 1
  have hs := first_layers_split (operandOf e ctx env) forceProduction (writtenStars e) outer
  show (operandOf e ctx env >>= fun value =>
      peelSpreadLayers forceProduction (writtenStars e + 1 + outer) value >>= fun p =>
        (openSpreadItems p.1 p.2 : EvalM (List Result)) >>= fun items => pure (spreadSupplyResult items)) = _
  rw [← EvalM.bind_assoc (firstLayers e ctx env)]
  show _ = ((openedLayers (operandOf e ctx env) forceProduction (writtenStars e) >>=
    outerStars forceProduction outer) >>= _)
  rw [← hs]
  simp only [openedLayers, EvalM.bind_assoc]

/-- The capture arm combines the row's recovered items into exactly the recaptured value
    (`grouped_spread_layer_is_reopen` before its final spread view). -/
theorem combined_row_is_recapture (items : List Result) :
    combineOutputSlots (countedTopLevelValues (spreadSupplyResult items)) = recapture items := by
  rw [countedTopLevelValues_spreadSupplyResult,
    ← normalize_sequenceValue_eq_combineOutputSlots_map_normalize]

/-- The capture `(e*)`: its one row evaluated once as a subordinate computation, recaptured. -/
theorem capture_row_production (e : Expr) (ctx : EvalCtx) (env : ValEnv) :
    evalCaptureValue [.sequenceSpread e] ctx env =
      settled (mapFailure Error.nestMissingOutput (firstLayers e ctx env) >>= fun items =>
        pure (recapture items)) := by
  have h1 : evalOutputRowsPreparedCore [.sequenceSpread e] ctx env =
      settled (EvalBody.evalOutputRowsPreparedCore evalUnbounded [.sequenceSpread e] ctx env) :=
    production_is_settled _
  have h2 : EvalBody.evalOutputRowsPreparedCore evalUnbounded [.sequenceSpread e] ctx env =
      (withNestedMissingOutput (evalCounted (.sequenceSpread e) ctx env) >>= fun out =>
        pure { counted := (combineOutputSlots (countedTopLevelValues out), 0 + out.snd),
               outputSlots := countedTopLevelValues out }) := by
    rw [capture_rows_install, rows_step]
    show (withNestedMissingOutput (evalCounted (.sequenceSpread e) ctx env) >>= fun out =>
      EvalBody.evalOutputRowsPreparedCore.collect evalUnbounded ctx env []
        ((countedTopLevelValues out).reverse ++ []) (0 + out.snd)) = _
    congr 1; funext out
    rw [rows_combine_shallowly]
    simp only [List.append_nil, List.reverse_reverse]
  show ((evalOutputRowsPreparedCore [.sequenceSpread e] ctx env >>= fun out => pure out.counted) >>=
    fun out => pure out.fst) = _
  rw [h1, h2, spread_production, nested_is_mapFailure, ← settled_mapFailure, settled_bind_left,
    EvalM.bind_assoc]
  simp only [EvalM.pure_bind]
  rw [settled_bind_pure, ← mapFailure_bind_pure]
  simp only [EvalM.bind_assoc, EvalM.pure_bind, combined_row_is_recapture]

/-- As a standalone expression the capture recounts its value. The outer spread goes directly
    through the same `evalCaptureValue` and opens that value regardless of this count. -/
theorem capture_counted_production (e : Expr) (ctx : EvalCtx) (env : ValEnv) :
    evalCounted (.capture [.sequenceSpread e]) ctx env =
      settled (mapFailure Error.nestMissingOutput (firstLayers e ctx env) >>= fun items =>
        pure (recapture items, Result.valueCount (recapture items))) := by
  have h : evalCounted (.capture [.sequenceSpread e]) ctx env =
      settled (EvalBody.evalCounted evalUnbounded (.capture [.sequenceSpread e]) ctx env) :=
    production_is_settled _
  rw [h, capture_arm]
  show settled (evalCaptureValue [.sequenceSpread e] ctx env >>= fun r => pure (r, Result.valueCount r)) = _
  rw [capture_row_production, settled_bind_left, EvalM.bind_assoc]
  simp only [EvalM.pure_bind]

/-- The grouped spelling's operand: the capture's value, its failure reported as a spread's. -/
theorem captured_operand_production (e : Expr) (ctx : EvalCtx) (env : ValEnv) :
    evalSequenceSpreadOperandValue (.capture [.sequenceSpread e]) ctx env =
      settled (mapFailure (groupedFailure e) (firstLayers e ctx env) >>= fun items =>
        pure (recapture items)) := by
  have h1 : evalSequenceSpreadOperandValue (.capture [.sequenceSpread e]) ctx env =
      settled (EvalBody.evalSequenceSpreadOperandValue evalUnbounded (.capture [.sequenceSpread e]) ctx env) :=
    production_is_settled _
  have h2 : EvalBody.evalSequenceSpreadOperandValue evalUnbounded (.capture [.sequenceSpread e]) ctx env =
      mapFailure (spreadOperandFailure (.capture [.sequenceSpread e]))
        (evalCaptureValue [.sequenceSpread e] ctx env) := by
    rw [← attempt_is_mapFailure]
    show (evalAttempt (evalCaptureValue [.sequenceSpread e] ctx env) >>= _) = _
    congr 1; funext r; cases r <;> rfl
  rw [h1, h2, capture_row_production, ← settled_mapFailure, settled_settled,
    mapFailure_bind_pure, mapFailure_comp, ← mapFailure_bind_pure]
  rfl

/-- **The grouped route**: the SAME shared layers, their failure reframed, then the same outer stars. -/
theorem grouped_production (outer : Nat) (e : Expr) (ctx : EvalCtx) (env : ValEnv) :
    evalCounted (grouped outer e) ctx env =
      settled (mapFailure (groupedFailure e) (firstLayers e ctx env) >>= fun items =>
        outerStars forceProduction outer items >>= fun supplied => pure (spreadSupplyResult supplied)) := by
  have h1 : evalCounted (grouped outer e) ctx env =
      settled (evalSequenceSpreadCounted (grouped outer e) ctx env) := production_is_settled _
  have h2 : evalSequenceSpreadCounted (grouped outer e) ctx env =
      settled (EvalBody.evalSequenceSpreadCounted evalUnbounded (grouped outer e) ctx env) :=
    production_is_settled _
  rw [h1, h2, settled_settled, spread_installs, peel_grouped]
  show settled (evalSequenceSpreadOperandValue (.capture [.sequenceSpread e]) ctx env >>= fun value =>
      peelSpreadLayers forceProduction outer value >>= fun p =>
        (openSpreadItems p.1 p.2 : EvalM (List Result)) >>= fun items => pure (spreadSupplyResult items)) = _
  rw [captured_operand_production, settled_bind_left]
  simp only [EvalM.bind_assoc, EvalM.pure_bind, outerStars]

/-! ## 5. Agreement of two computations -/

/-- Outcomes that agree: the same value, failures related by `R`, or both incomplete. -/
inductive OutcomeAgree {α : Type} (R : Error → Error → Prop) : EvalOutcome α → EvalOutcome α → Prop where
  | ok (value : α) : OutcomeAgree R (.ok value) (.ok value)
  | error {err err' : Error} : R err err' → OutcomeAgree R (.error err) (.error err')
  | incomplete : OutcomeAgree R .incomplete .incomplete

/-- **Agreement from every entry state**: the same final state, whatever the outcome, and agreeing
    outcomes. -/
def AgreeUpTo {α : Type} (R : Error → Error → Prop) (m m' : EvalM α) : Prop :=
  ∀ s, (m'.runState s).2 = (m.runState s).2 ∧ OutcomeAgree R (m.runState s).1 (m'.runState s).1

section Agree
variable {α β : Type} {R : Error → Error → Prop}

theorem AgreeUpTo.cases {m m' : EvalM α} (a : AgreeUpTo R m m') (s : EvalState) :
    (∃ v t, m.runState s = (.ok v, t) ∧ m'.runState s = (.ok v, t)) ∨
    (∃ e e' t, R e e' ∧ m.runState s = (.error e, t) ∧ m'.runState s = (.error e', t)) ∨
    (∃ t, m.runState s = (.incomplete, t) ∧ m'.runState s = (.incomplete, t)) := by
  obtain ⟨hs, ho⟩ := a s
  rcases hm : m.runState s with ⟨o, t⟩
  rcases hm' : m'.runState s with ⟨o', t'⟩
  rw [hm, hm'] at hs ho
  simp only at hs ho
  subst hs
  cases ho with
  | ok v => exact .inl ⟨v, _, rfl, rfl⟩
  | error he => exact .inr (.inl ⟨_, _, _, he, rfl, rfl⟩)
  | incomplete => exact .inr (.inr ⟨_, rfl, rfl⟩)

theorem AgreeUpTo.refl (hR : ∀ e, R e e) (m : EvalM α) : AgreeUpTo R m m := by
  intro s
  rcases m.runState s with ⟨e | v | _, t⟩
  · exact ⟨rfl, .error (hR e)⟩
  · exact ⟨rfl, .ok v⟩
  · exact ⟨rfl, .incomplete⟩

theorem AgreeUpTo.mono {Q : Error → Error → Prop} (h : ∀ e e', R e e' → Q e e') {m m' : EvalM α}
    (a : AgreeUpTo R m m') : AgreeUpTo Q m m' := by
  intro s
  rcases a.cases s with ⟨v, t, h1, h2⟩ | ⟨e, e', t, hr, h1, h2⟩ | ⟨t, h1, h2⟩ <;> rw [h1, h2]
  · exact ⟨rfl, .ok v⟩
  · exact ⟨rfl, .error (h _ _ hr)⟩
  · exact ⟨rfl, .incomplete⟩

theorem AgreeUpTo.trans (hR : ∀ a b c, R a b → R b c → R a c) {m₁ m₂ m₃ : EvalM α}
    (a : AgreeUpTo R m₁ m₂) (b : AgreeUpTo R m₂ m₃) : AgreeUpTo R m₁ m₃ := by
  intro s
  rcases a.cases s with ⟨v, t, h1, h2⟩ | ⟨e, e', t, hr, h1, h2⟩ | ⟨t, h1, h2⟩ <;>
    rcases b.cases s with ⟨v', t', h3, h4⟩ | ⟨x, x', t', hr', h3, h4⟩ | ⟨t', h3, h4⟩ <;>
    rw [h2] at h3 <;> cases h3 <;> rw [h1, h4]
  · exact ⟨rfl, .ok _⟩
  · exact ⟨rfl, .error (hR _ _ _ hr hr')⟩
  · exact ⟨rfl, .incomplete⟩

theorem AgreeUpTo.bind {m m' : EvalM α} {f f' : α → EvalM β} (a : AgreeUpTo R m m')
    (hf : ∀ v, AgreeUpTo R (f v) (f' v)) : AgreeUpTo R (m >>= f) (m' >>= f') := by
  intro s
  rw [EvalM.bind_runState, EvalM.bind_runState]
  rcases a.cases s with ⟨v, t, h1, h2⟩ | ⟨e, e', t, hr, h1, h2⟩ | ⟨t, h1, h2⟩ <;> rw [h1, h2]
  · exact hf v t
  · exact ⟨rfl, .error hr⟩
  · exact ⟨rfl, .incomplete⟩

theorem AgreeUpTo.settled {m m' : EvalM α} (a : AgreeUpTo R m m') :
    AgreeUpTo R (RepeatedSpread.settled m) (RepeatedSpread.settled m') := by
  intro s
  rw [settled_run, settled_run]
  rcases a.cases s with ⟨v, t, h1, h2⟩ | ⟨e, e', t, hr, h1, h2⟩ | ⟨t, h1, h2⟩ <;> rw [h1, h2]
  · exact ⟨rfl, .ok v⟩
  · exact ⟨rfl, .error hr⟩
  · exact ⟨rfl, .incomplete⟩

theorem AgreeUpTo.of_mapFailure (g : Error → Error) (m : EvalM α) :
    AgreeUpTo (fun err err' => err' = g err) m (mapFailure g m) := by
  intro s
  rw [mapFailure_run]
  rcases m.runState s with ⟨e | v | _, t⟩
  · exact ⟨rfl, .error rfl⟩
  · exact ⟨rfl, .ok v⟩
  · exact ⟨rfl, .incomplete⟩

/-- Completion in both directions. -/
theorem AgreeUpTo.completes_iff {m m' : EvalM α} (a : AgreeUpTo R m m') (s : EvalState) :
    ProductionCompletes m s ↔ ProductionCompletes m' s := by
  unfold ProductionCompletes
  rcases a.cases s with ⟨v, t, h1, h2⟩ | ⟨e, e', t, hr, h1, h2⟩ | ⟨t, h1, h2⟩ <;> rw [h1, h2]
  exact ⟨fun _ => nofun, fun _ => nofun⟩

/-- The same successes: value, count and final state, in both directions. -/
theorem AgreeUpTo.ok_iff {m m' : EvalM α} (a : AgreeUpTo R m m') (s t : EvalState) (v : α) :
    m.runState s = (.ok v, t) ↔ m'.runState s = (.ok v, t) := by
  rcases a.cases s with ⟨v, t, h1, h2⟩ | ⟨e, e', t, hr, h1, h2⟩ | ⟨t, h1, h2⟩ <;> rw [h1, h2]
  exact ⟨nofun, nofun⟩

/-- Corresponding failures in the same final state, in both directions. -/
theorem AgreeUpTo.error_iff {m m' : EvalM α} (a : AgreeUpTo R m m') (s t : EvalState) :
    (∀ e, m.runState s = (.error e, t) → ∃ e', R e e' ∧ m'.runState s = (.error e', t)) ∧
    (∀ e', m'.runState s = (.error e', t) → ∃ e, R e e' ∧ m.runState s = (.error e, t)) := by
  rcases a.cases s with ⟨v, t, h1, h2⟩ | ⟨e, e', t, hr, h1, h2⟩ | ⟨t, h1, h2⟩ <;> rw [h1, h2]
  · exact ⟨nofun, nofun⟩
  · refine ⟨fun x h => ?_, fun x h => ?_⟩ <;> cases h
    · exact ⟨e', hr, rfl⟩
    · exact ⟨e, hr, rfl⟩
  · exact ⟨nofun, nofun⟩

end Agree

/-! ## 6. Errors -/

/-- The innermost error: every context frame discarded. -/
def innermost : Error → Error
  | .withContext _ err => innermost err
  | err => err

/-- The SEMANTIC error of a failure: the innermost error with every payload, the internal origin mark
    of a missing output erased (`MissingOutputOrigin`: both origins are the public category
    `missingOutput`). Finer than FORMAL-06's category, which also collapses the arity kinds and drops
    payloads. `spreadMissingOutput`, the OWN missing output of a spread operand, stays distinct. -/
def semanticError (err : Error) : Error :=
  match innermost err with
  | .missingOutput _ => .missingOutput .nested
  | other => other

theorem isMissingOutputError_innermost : ∀ err : Error,
    isMissingOutputError err = isMissingOutputError (innermost err)
  | .withContext _ err => isMissingOutputError_innermost err
  | .unknownName _ | .unknownProperty _ _ | .notPublicProperty _ _ | .localOnlyProperty _ _ _
  | .notAnAlgorithm _ | .illegalInOpen _ | .badOpenForm _ | .illegalInEval _ | .ambiguousOpen _ _
  | .arityMismatch _ _ | .badArity | .typeMismatch _ | .badIndex | .divByZero | .demandCycle
  | .noMatchingBranch _ | .branchArityMismatch _ _ _ | .branchOutputArityMismatch _ _ _
  | .duplicateProperty _ | .duplicateBranchPattern | .explicitParamsRequireOutput | .missingOutput _
  | .spreadMissingOutput | .unresolvedImplicitParams _ => rfl

theorem isOwnMissingOutputError_innermost (err : Error) :
    isOwnMissingOutputError err = true ↔ innermost err = .missingOutput .own := by
  induction err with
  | withContext _ _ ih => exact ih
  | missingOutput o => cases o <;> simp [isOwnMissingOutputError, innermost]
  | _ => simp [isOwnMissingOutputError, innermost]

/-- Nesting changes nothing but a missing output's origin. -/
theorem nest_of_not_missing {err : Error} (h : isMissingOutputError err = false) :
    err.nestMissingOutput = err := by
  induction err with
  | withContext c inner ih => exact congrArg (Error.withContext c) (ih h)
  | missingOutput o => cases h
  | _ => rfl

theorem nest_innermost {err : Error} (h : isMissingOutputError err = true) :
    innermost err.nestMissingOutput = .missingOutput .nested := by
  induction err with
  | withContext c inner ih => exact ih h
  | missingOutput o => rfl
  | _ => cases h

theorem missing_innermost {err : Error} (h : isMissingOutputError err = true) :
    ∃ origin, innermost err = .missingOutput origin := by
  induction err with
  | withContext c inner ih => exact ih h
  | missingOutput o => exact ⟨o, rfl⟩
  | _ => cases h

theorem nest_never_own (err : Error) : isOwnMissingOutputError err.nestMissingOutput = false := by
  induction err with
  | withContext c inner ih => exact ih
  | _ => rfl

theorem nest_missing (err : Error) : isMissingOutputError err.nestMissingOutput = isMissingOutputError err := by
  induction err with
  | withContext c inner ih => exact ih
  | _ => rfl

/-- **What the grouped spelling reports**: any failure but a missing output unchanged; a missing output
    nested, under the one extra frame naming the spread operand `(e*)`. -/
theorem groupedFailure_eq (e : Expr) (err : Error) :
    groupedFailure e err =
      if isMissingOutputError err then
        .withContext (CtxMsg.spread (.capture [.sequenceSpread e])) err.nestMissingOutput
      else err := by
  unfold groupedFailure spreadOperandFailure
  rw [nest_never_own, nest_missing]
  cases h : isMissingOutputError err with
  | true => rfl
  | false => exact nest_of_not_missing h

/-- **The innermost error is the same**, except that a raw OWN missing output becomes a nested one. -/
theorem groupedFailure_innermost (e : Expr) (err : Error) :
    innermost (groupedFailure e err) =
      if isOwnMissingOutputError err then .missingOutput .nested else innermost err := by
  rw [groupedFailure_eq]
  cases hm : isMissingOutputError err with
  | false =>
    cases ho : isOwnMissingOutputError err with
    | false => rfl
    | true =>
      rw [isMissingOutputError_innermost, (isOwnMissingOutputError_innermost err).1 ho] at hm
      cases hm
  | true =>
    show innermost err.nestMissingOutput = _
    rw [nest_innermost hm]
    cases ho : isOwnMissingOutputError err with
    | true => rfl
    | false =>
      obtain ⟨origin, hi⟩ := missing_innermost hm
      cases origin with
      | own => rw [(isOwnMissingOutputError_innermost err).2 hi] at ho; cases ho
      | nested => exact hi.symm

/-- **The semantic error is always the same**, with no premise. -/
theorem groupedFailure_semantic (e : Expr) (err : Error) :
    semanticError (groupedFailure e err) = semanticError err := by
  unfold semanticError
  rw [groupedFailure_innermost]
  cases ho : isOwnMissingOutputError err with
  | false => rfl
  | true => rw [(isOwnMissingOutputError_innermost err).1 ho]; rfl

/-- The operand's OWN missing output is reported as such by one spelling exactly when it is by the
    other: it is never confused with a nested missing output. -/
theorem groupedFailure_own_output (e : Expr) (err : Error) :
    innermost (groupedFailure e err) = .spreadMissingOutput ↔ innermost err = .spreadMissingOutput := by
  rw [groupedFailure_innermost]
  cases ho : isOwnMissingOutputError err with
  | false => exact Iff.rfl
  | true => rw [(isOwnMissingOutputError_innermost err).1 ho]; exact ⟨nofun, nofun⟩

/-- How a failure of the stacked spelling reads in the grouped one: unchanged (the outer stars
    failed), or reframed (the shared layers failed). -/
def FailsAs (e : Expr) (err err' : Error) : Prop := err' = err ∨ err' = groupedFailure e err

/-- The same semantic error. An equivalence, so it composes across several respelled spreads. -/
def SameSemanticError (err err' : Error) : Prop := semanticError err' = semanticError err

theorem SameSemanticError.refl (err : Error) : SameSemanticError err err := rfl
theorem SameSemanticError.trans (a b c : Error) (h : SameSemanticError a b) (k : SameSemanticError b c) :
    SameSemanticError a c := Eq.trans k h

theorem FailsAs.semantic {e : Expr} {err err' : Error} (h : FailsAs e err err') : SameSemanticError err err' := by
  rcases h with rfl | rfl
  · rfl
  · exact groupedFailure_semantic e err

/-! ### Where the internal origin mark can differ -/

/-- A spread operand's failure never carries a raw own missing output: it is the operand's
    `spreadMissingOutput`, or a nested one. -/
theorem spreadOperandFailure_never_own (operand : Expr) (err : Error) :
    isOwnMissingOutputError (spreadOperandFailure operand err) = false := by
  unfold spreadOperandFailure
  split
  · rename_i h
    induction err with
    | withContext c inner ih => exact ih h
    | missingOutput o => cases o with
      | own => rfl
      | nested => cases h
    | _ => cases h
  · rename_i h
    split
    · exact Bool.eq_false_iff.2 h
    · exact Bool.eq_false_iff.2 h

/-- **No operand but an inline algorithm block reports a raw own missing output**, from every state:
    its evaluation fails through `spreadOperandFailure`. The block is excepted because resolving an
    inline alias chain reports its failure directly. -/
theorem operand_never_own (operand : Expr) (ctx : EvalCtx) (env : ValEnv) (h : ∀ a, operand ≠ .algorithmExpr a)
    (s t : EvalState) (err : Error)
    (run : (evalSequenceSpreadOperandValue operand ctx env).runState s = (.error err, t)) :
    isOwnMissingOutputError err = false := by
  have key : ∃ m : EvalM Result, evalSequenceSpreadOperandValue operand ctx env =
      settled (mapFailure (spreadOperandFailure operand) m) := by
    have h1 : evalSequenceSpreadOperandValue operand ctx env =
        settled (EvalBody.evalSequenceSpreadOperandValue evalUnbounded operand ctx env) := production_is_settled _
    rw [h1]
    cases hop : operand with
    | algorithmExpr a => exact absurd hop (h a)
    | capture rows =>
      refine ⟨EvalRec.evalCaptureValue evalUnbounded rows ctx env, ?_⟩
      rw [← attempt_is_mapFailure]
      refine congrArg settled ?_
      show (evalAttempt _ >>= _) = _
      congr 1; funext r; cases r <;> rfl
    | _ =>
      refine ⟨EvalRec.eval evalUnbounded operand ctx env, ?_⟩
      rw [hop]
      rw [← attempt_is_mapFailure]
      refine congrArg settled ?_
      show (evalAttempt _ >>= _) = _
      congr 1; funext r; cases r <;> rfl
  obtain ⟨m, hm⟩ := key
  rw [hm, settled_run, mapFailure_run] at run
  rcases hm' : m.runState s with ⟨e | v | _, u⟩ <;> rw [hm'] at run <;> cases run
  exact spreadOperandFailure_never_own operand e

/-- A position of a known list is a subordinate computation: its missing output is a nested one, for
    every demand. -/
theorem forced_position_never_own (demand : Nat → EvalM CountedResult) (item : Result) (s t : EvalState)
    (err : Error) (run : (forcePosition demand item).runState s = (.error err, t)) :
    isOwnMissingOutputError err = false := by
  cases item with
  | deferred cell =>
    change (withNestedMissingOutput (Prod.fst <$> demand cell)).runState s = _ at run
    rw [nested_is_mapFailure, mapFailure_run] at run
    rcases hd : (Prod.fst <$> demand cell : EvalM Result).runState s with ⟨e | v | _, u⟩ <;>
      rw [hd] at run <;> cases run
    exact nest_never_own e
  | _ => cases run

/-- The innermost error is IDENTICAL, origin mark included, whenever the shared layers' failure is no
    raw own missing output. This premise is about the one shared failure, not about the comparison. -/
theorem origin_exact (e : Expr) (err : Error) (h : isOwnMissingOutputError err = false) :
    innermost (groupedFailure e err) = innermost err := by
  rw [groupedFailure_innermost, h]; rfl

/-! ## 7. The expression comparison -/

/-- One shared computation, its failure reframed, then one continuation. -/
theorem shared_route {β : Type} (e : Expr) (layers : EvalM (List Result)) (rest : List Result → EvalM β) :
    AgreeUpTo (FailsAs e) (layers >>= rest) (mapFailure (groupedFailure e) layers >>= rest) :=
  ((AgreeUpTo.of_mapFailure (groupedFailure e) layers).mono fun _ _ h => .inr h).bind
    fun v => AgreeUpTo.refl (fun _ => .inl rfl) (rest v)

/-- **`E**` IS `(E*)*` AT PRODUCTION**, for every operand expression `e` (an already spread one
    included), every number of further stars, every context, environment and entry state. Both runs end
    in the same state; they are both incomplete, both the same value with the same emitted count, or
    failures related by `FailsAs e`. -/
theorem repeated_spread_expression (outer : Nat) (e : Expr) (ctx : EvalCtx) (env : ValEnv) :
    AgreeUpTo (FailsAs e) (evalCounted (stacked outer e) ctx env) (evalCounted (grouped outer e) ctx env) := by
  rw [stacked_production, grouped_production]
  exact (shared_route e _ _).settled

/-- The two written spellings of the Constitution's `E** ≡ (E*)*`, spelled out. -/
theorem stacked_star_is_grouped_star (e : Expr) (ctx : EvalCtx) (env : ValEnv) :
    AgreeUpTo (FailsAs e) (evalCounted (.sequenceSpread (.sequenceSpread e)) ctx env)
      (evalCounted (.sequenceSpread (.capture [.sequenceSpread e])) ctx env) :=
  repeated_spread_expression 0 e ctx env

theorem repeated_spread_completes_iff (outer : Nat) (e : Expr) (ctx : EvalCtx) (env : ValEnv) (s : EvalState) :
    ProductionCompletes (evalCounted (stacked outer e) ctx env) s ↔
      ProductionCompletes (evalCounted (grouped outer e) ctx env) s :=
  (repeated_spread_expression outer e ctx env).completes_iff s

theorem repeated_spread_ok_iff (outer : Nat) (e : Expr) (ctx : EvalCtx) (env : ValEnv) (s t : EvalState)
    (r : CountedResult) :
    (evalCounted (stacked outer e) ctx env).runState s = (.ok r, t) ↔
      (evalCounted (grouped outer e) ctx env).runState s = (.ok r, t) :=
  (repeated_spread_expression outer e ctx env).ok_iff s t r

/-- A failure of either spelling is a failure of the other in the same state, related by `FailsAs e`;
    so both have the same semantic error (`FailsAs.semantic`). -/
theorem repeated_spread_error (outer : Nat) (e : Expr) (ctx : EvalCtx) (env : ValEnv) (s t : EvalState) :
    (∀ err, (evalCounted (stacked outer e) ctx env).runState s = (.error err, t) →
      ∃ err', FailsAs e err err' ∧ (evalCounted (grouped outer e) ctx env).runState s = (.error err', t)) ∧
    (∀ err', (evalCounted (grouped outer e) ctx env).runState s = (.error err', t) →
      ∃ err, FailsAs e err err' ∧ (evalCounted (stacked outer e) ctx env).runState s = (.error err, t)) :=
  (repeated_spread_expression outer e ctx env).error_iff s t

/-- The same final state, whatever the outcome: every later demand starts from one state. -/
theorem repeated_spread_state (outer : Nat) (e : Expr) (ctx : EvalCtx) (env : ValEnv) (s : EvalState) :
    ((evalCounted (grouped outer e) ctx env).runState s).2 =
      ((evalCounted (stacked outer e) ctx env).runState s).2 :=
  (repeated_spread_expression outer e ctx env s).1

/-- The comparison for the plain evaluator `eval`, the value projection of the counted one. -/
theorem repeated_spread_value (outer : Nat) (e : Expr) (ctx : EvalCtx) (env : ValEnv) :
    AgreeUpTo (FailsAs e) (eval (stacked outer e) ctx env) (eval (grouped outer e) ctx env) := by
  rw [eval_is_counted_projection, eval_is_counted_projection]
  exact (repeated_spread_expression outer e ctx env).bind fun _ => AgreeUpTo.refl (fun _ => .inl rfl) _

/-- Three written stars agree with two successive recaptures: `E***` and `((E*)*)*`.
    Up to the semantic error the spellings form one class, by `AgreeUpTo.trans`. -/
theorem three_stars_agree (e : Expr) (ctx : EvalCtx) (env : ValEnv) :
    AgreeUpTo SameSemanticError (evalCounted (stars 3 e) ctx env)
      (evalCounted (.sequenceSpread (.capture [.sequenceSpread (.capture [.sequenceSpread e])])) ctx env) :=
  AgreeUpTo.trans SameSemanticError.trans
    ((repeated_spread_expression 1 e ctx env).mono fun _ _ h => h.semantic)
    ((repeated_spread_expression 0 (.capture [.sequenceSpread e]) ctx env).mono fun _ _ h => h.semantic)

/-! ### Which phase ended the run, and the one run of the operand -/

/-- **First failure.** A failure of the shared layers ends both runs there; otherwise the outer stars
    decide both runs alike, their failure included. -/
theorem repeated_spread_phases (outer : Nat) (e : Expr) (ctx : EvalCtx) (env : ValEnv) (s t : EvalState) :
    (∀ err, (firstLayers e ctx env).runState s = (.error err, t) →
      (evalCounted (stacked outer e) ctx env).runState s = (.error err, t) ∧
      (evalCounted (grouped outer e) ctx env).runState s = (.error (groupedFailure e err), t)) ∧
    (∀ items, (firstLayers e ctx env).runState s = (.ok items, t) →
      (evalCounted (grouped outer e) ctx env).runState s = (evalCounted (stacked outer e) ctx env).runState s) ∧
    ((firstLayers e ctx env).runState s = (.incomplete, t) →
      (evalCounted (stacked outer e) ctx env).runState s = (.incomplete, s) ∧
      (evalCounted (grouped outer e) ctx env).runState s = (.incomplete, s)) := by
  rw [stacked_production, grouped_production]
  simp only [settled_run, EvalM.bind_runState, mapFailure_run]
  refine ⟨fun err h => ?_, fun items h => ?_, fun h => ?_⟩ <;> rw [h]
  · exact ⟨rfl, rfl⟩
  · exact ⟨rfl, rfl⟩

/-- The rest of the shared layers, from the operand's VALUE: no operand computation occurs in it. -/
def layersOf (e : Expr) (value : Result) : EvalM (List Result) :=
  peelSpreadLayers forceProduction (writtenStars e) value >>= fun p => openSpreadItems p.1 p.2

/-- **ONE RUN OF THE OPERAND.** From every entry state both spellings first run the base operand, once.
    Its failure is their failure, its incompleteness theirs, and after its value `v` in the state `t`
    the shared layers are a function of `v` run from `t` (`layersOf`): nothing evaluates the operand
    again. -/
theorem one_operand_run (e : Expr) (ctx : EvalCtx) (env : ValEnv) (s : EvalState) :
    (firstLayers e ctx env).runState s =
      match (operandOf e ctx env).runState s with
      | (.ok v, t) => (layersOf e v).runState t
      | (.error err, t) => (.error err, t)
      | (.incomplete, t) => (.incomplete, t) := by
  show ((operandOf e ctx env) >>= layersOf e).runState s = _
  rw [EvalM.bind_runState]
  rcases (operandOf e ctx env).runState s with ⟨_ | _ | _, t⟩ <;> rfl

/-- The operand's failure is the failure of both spellings, reframed in the grouped one. -/
theorem operand_failure (outer : Nat) (e : Expr) (ctx : EvalCtx) (env : ValEnv) (s t : EvalState) (err : Error)
    (h : (operandOf e ctx env).runState s = (.error err, t)) :
    (evalCounted (stacked outer e) ctx env).runState s = (.error err, t) ∧
    (evalCounted (grouped outer e) ctx env).runState s = (.error (groupedFailure e err), t) :=
  (repeated_spread_phases outer e ctx env s t).1 err (by rw [one_operand_run, h])

/-! ## 8. The supply comparison -/

/-- What the opening of a computed spread slot contributes: its items' values, or the original cells of
    the view its last star opened. VALUES and CELL TRANSPORT stay two alternatives. -/
def supplyContribution : SpreadOpening → EvalM SpreadSupply
  | .items supplied => pure (.items (countedTopLevelValues (spreadSupplyResult supplied)))
  | .view a => NeedPlan.viewSupply evalSupplySpread productionPlanRoute.classify a

/-- **No transparent slice.** The operand of the outermost star is a spread or a capture, never a
    written reference, so the retained-collector reading of a single star (A-2) does not apply to
    either spelling, for every evaluator answer. It applies to `xs*` alone. -/
theorem no_transparent_slice (rec : EvalRec) (outer : Nat) (e : Expr) (ctx : EvalCtx) :
    EvalBody.transparentCollectorSlice? rec (stacked outer e) ctx = pure none ∧
    EvalBody.transparentCollectorSlice? rec (grouped outer e) ctx = pure none := by
  cases outer <;> exact ⟨rfl, rfl⟩

/-- **No known slice.** The direct shortcut of supply formation (`xs*` over a collecting parameter)
    reads a parameter operand only, so neither spelling takes it, whatever `e` is. -/
theorem no_known_slice (outer : Nat) (e : Expr) (ctx : EvalCtx) :
    spreadCollectorSlice? (stars outer (.sequenceSpread e)) ctx = pure none ∧
    spreadCollectorSlice? (stars outer (.capture [.sequenceSpread e])) ctx = pure none := by
  cases outer <;> exact ⟨rfl, rfl⟩

theorem stacked_supply_production (outer : Nat) (e : Expr) (ctx : EvalCtx) (env : ValEnv) :
    evalSupplySpread (stacked outer e) ctx env =
      settled (firstLayers e ctx env >>= fun items =>
        outerSupplyStars forceProduction outer items >>= supplyContribution) := by
  have h1 : evalSupplySpread (stacked outer e) ctx env =
      settled (EvalBody.evalSupplySpread evalUnbounded (stacked outer e) ctx env) := production_is_settled _
  rw [h1, supply_spread_installs, (no_transparent_slice evalUnbounded outer e ctx).1, peel_stacked]
  congr 1
  have hs := first_layers_split_supply (operandOf e ctx env) forceProduction (writtenStars e) outer
  show (operandOf e ctx env >>= fun value =>
      peelSpreadLayers forceProduction (writtenStars e + 1 + outer) value >>= fun p =>
        (openSupplySpread p.1 p.2 : EvalM SpreadOpening) >>= _) = _
  rw [← EvalM.bind_assoc (firstLayers e ctx env)]
  show _ = ((openedLayers (operandOf e ctx env) forceProduction (writtenStars e) >>=
    outerSupplyStars forceProduction outer) >>= _)
  rw [← hs]
  simp only [EvalM.bind_assoc]
  congr 1

theorem grouped_supply_production (outer : Nat) (e : Expr) (ctx : EvalCtx) (env : ValEnv) :
    evalSupplySpread (grouped outer e) ctx env =
      settled (mapFailure (groupedFailure e) (firstLayers e ctx env) >>= fun items =>
        outerSupplyStars forceProduction outer items >>= supplyContribution) := by
  have h1 : evalSupplySpread (grouped outer e) ctx env =
      settled (EvalBody.evalSupplySpread evalUnbounded (grouped outer e) ctx env) := production_is_settled _
  rw [h1, supply_spread_installs, (no_transparent_slice evalUnbounded outer e ctx).2, peel_grouped]
  show settled (evalSequenceSpreadOperandValue (.capture [.sequenceSpread e]) ctx env >>= fun value =>
    peelSpreadLayers forceProduction outer value >>= fun p =>
      (openSupplySpread p.1 p.2 : EvalM SpreadOpening) >>= _) = _
  rw [captured_operand_production, settled_bind_left]
  simp only [EvalM.bind_assoc, EvalM.pure_bind, outerSupplyStars]
  congr 2

/-- **The spread capability agrees**: the same contributed values, or the same transported cells with
    their own written sources, in the same state. -/
theorem repeated_spread_supply (outer : Nat) (e : Expr) (ctx : EvalCtx) (env : ValEnv) :
    AgreeUpTo (FailsAs e) (evalSupplySpread (stacked outer e) ctx env)
      (evalSupplySpread (grouped outer e) ctx env) := by
  rw [stacked_supply_production, grouped_supply_production]
  exact (shared_route e _ _).settled

/-- What a computed spread slot does with its contribution: one fresh Ready cell per value, without a
    written source, or the transported cells as they are. -/
def slotCells : SpreadSupply → EvalM (List NeedSupply.Sourced)
  | .items values => values.mapM (fun v => do pure (← readyNeed (v, Result.valueCount v), none))
  | .cells cells => pure cells

/-- A spread slot without a known slice is its capability's contribution, for every capability. -/
theorem slot_of_no_slice (spread : NeedSupply.SpreadEval) (ctx : EvalCtx) (env : ValEnv) (operand : Expr)
    (h : spreadCollectorSlice? operand ctx = pure none) :
    NeedSupply.slot spread ctx env (.sequenceSpread operand) =
      (spread (.sequenceSpread operand) ctx env >>= slotCells) := by
  simp only [NeedSupply.slot, h, EvalM.pure_bind]
  congr 1

/-- **One supply slot agrees**: the same cells, in the same order, with the same written sources. -/
theorem repeated_spread_slot (outer : Nat) (e : Expr) (ctx : EvalCtx) (env : ValEnv) :
    AgreeUpTo (FailsAs e) (NeedSupply.slot evalSupplySpread ctx env (stacked outer e))
      (NeedSupply.slot evalSupplySpread ctx env (grouped outer e)) := by
  have h1 : NeedSupply.slot evalSupplySpread ctx env (stacked outer e) =
      (evalSupplySpread (stacked outer e) ctx env >>= slotCells) :=
    slot_of_no_slice _ _ _ _ (no_known_slice outer e ctx).1
  have h2 : NeedSupply.slot evalSupplySpread ctx env (grouped outer e) =
      (evalSupplySpread (grouped outer e) ctx env >>= slotCells) :=
    slot_of_no_slice _ _ _ _ (no_known_slice outer e ctx).2
  rw [h1, h2]
  exact (repeated_spread_supply outer e ctx env).bind fun _ => AgreeUpTo.refl (fun _ => .inl rfl) _

/-- Two written slots: the same slot, or one repeated spread in its two spellings. -/
inductive Respelled : Expr → Expr → Prop where
  | same (e : Expr) : Respelled e e
  | spread (outer : Nat) (e : Expr) : Respelled (stacked outer e) (grouped outer e)

/-- Two written supplies that differ only in how some repeated spreads are spelled. -/
inductive RespelledRow : OutputBundle → OutputBundle → Prop where
  | nil : RespelledRow [] []
  | cons {slot slot' : Expr} {rest rest' : OutputBundle} :
      Respelled slot slot' → RespelledRow rest rest' → RespelledRow (slot :: rest) (slot' :: rest')

theorem RespelledRow.refl : ∀ args : OutputBundle, RespelledRow args args
  | [] => .nil
  | slot :: rest => .cons (.same slot) (RespelledRow.refl rest)

/-- A failure is unchanged or reframed by a grouped slot. The relation forgets the slot index. -/
def FormationFailsAs (err err' : Error) : Prop := ∃ e, FailsAs e err err'

theorem FormationFailsAs.refl (err : Error) : FormationFailsAs err err := ⟨.emptySequence, .inl rfl⟩
theorem FormationFailsAs.semantic {err err' : Error} (h : FormationFailsAs err err') : SameSemanticError err err' :=
  h.elim fun _ h => h.semantic

/-- **The correspondence composes with the other written slots.** Two written supplies that differ only
    in respelled repeated spreads, at any positions among arbitrary other slots, form the same cells with
    the same written sources in the same final state, stop at the same slot, or are both incomplete. -/
theorem repeated_spread_formation {args args' : OutputBundle} (h : RespelledRow args args')
    (ctx : EvalCtx) (env : ValEnv) :
    AgreeUpTo FormationFailsAs (formNeedSupplySourced args ctx env) (formNeedSupplySourced args' ctx env) := by
  show AgreeUpTo FormationFailsAs (NeedSupply.form evalSupplySpread ctx env args)
    (NeedSupply.form evalSupplySpread ctx env args')
  induction h with
  | nil => exact AgreeUpTo.refl FormationFailsAs.refl _
  | @cons slot slot' rest rest' hslot _ ih =>
    have hs : AgreeUpTo FormationFailsAs (NeedSupply.slot evalSupplySpread ctx env slot)
        (NeedSupply.slot evalSupplySpread ctx env slot') := by
      cases hslot with
      | same => exact AgreeUpTo.refl FormationFailsAs.refl _
      | spread outer e => exact (repeated_spread_slot outer e ctx env).mono fun _ _ h => ⟨e, h⟩
    exact hs.bind fun _ => ih.bind fun _ => AgreeUpTo.refl FormationFailsAs.refl _

/-- …so whatever consumes the formed supply agrees: it receives the same cells in the same state. -/
theorem formed_supply_continuation {β : Type} {args args' : OutputBundle} (h : RespelledRow args args')
    (ctx : EvalCtx) (env : ValEnv) (consume : List NeedSupply.Sourced → EvalM β) :
    AgreeUpTo FormationFailsAs (formNeedSupplySourced args ctx env >>= consume)
      (formNeedSupplySourced args' ctx env >>= consume) :=
  (repeated_spread_formation h ctx env).bind fun _ => AgreeUpTo.refl FormationFailsAs.refl _

/-! ### Argument views: refused by an inner star, transported by the last one -/

theorem groupedFailure_typeMismatch (e : Expr) (message : String) :
    groupedFailure e (.typeMismatch message) = .typeMismatch message := rfl

/-- A view that the operand's value IS meets an inner star, so the shared layers refuse it. -/
theorem layers_refuse_view (e : Expr) (a : Nat) (t : EvalState) :
    (layersOf e (.argView a)).runState t = (.error (.typeMismatch argumentViewSpreadMessage), t) := by
  unfold layersOf
  cases writtenStars e <;> rfl

/-- **An inner star refuses a view**, in value position and in a supply, with one error. -/
theorem view_operand_refused (outer : Nat) (e : Expr) (ctx : EvalCtx) (env : ValEnv) (s t : EvalState) (a : Nat)
    (h : (operandOf e ctx env).runState s = (.ok (.argView a), t)) :
    (evalCounted (stacked outer e) ctx env).runState s = (.error (.typeMismatch argumentViewSpreadMessage), t) ∧
    (evalCounted (grouped outer e) ctx env).runState s = (.error (.typeMismatch argumentViewSpreadMessage), t) ∧
    (evalSupplySpread (stacked outer e) ctx env).runState s =
      (.error (.typeMismatch argumentViewSpreadMessage), t) ∧
    (evalSupplySpread (grouped outer e) ctx env).runState s =
      (.error (.typeMismatch argumentViewSpreadMessage), t) := by
  have hf : (firstLayers e ctx env).runState s = (.error (.typeMismatch argumentViewSpreadMessage), t) := by
    rw [one_operand_run, h]; exact layers_refuse_view e a t
  obtain ⟨h1, h2⟩ := (repeated_spread_phases outer e ctx env s t).1 _ hf
  refine ⟨h1, h2, ?_, ?_⟩
  · rw [stacked_supply_production]; simp only [settled_run, EvalM.bind_runState, hf]
  · rw [grouped_supply_production]; simp only [settled_run, EvalM.bind_runState, mapFailure_run, hf]; rfl

/-- A lone view among the opened items is recaptured as that view. -/
theorem recapture_lone_view (a : Nat) : recapture [.argView a] = .argView a := by
  simp [recapture, Result.normalize]

/-- **The last supply star transports a view.** When the shared layers leave the lone view `a`, the last
    star contributes plan `a`'s ORIGINAL cells in both spellings: one reading of the plan's sticky supply
    from the same state, no VALUE opened. -/
theorem last_view_transported (e : Expr) (ctx : EvalCtx) (env : ValEnv) (s t u : EvalState) (a : Nat)
    (cells : SpreadSupply) (h : (firstLayers e ctx env).runState s = (.ok [.argView a], t))
    (hcells : (NeedPlan.viewSupply evalSupplySpread productionPlanRoute.classify a).runState t = (.ok cells, u)) :
    (evalSupplySpread (stacked 0 e) ctx env).runState s = (.ok cells, u) ∧
    (evalSupplySpread (grouped 0 e) ctx env).runState s = (.ok cells, u) := by
  have ho : (outerSupplyStars forceProduction 0 [.argView a] >>= supplyContribution).runState t = (.ok cells, u) := by
    unfold outerSupplyStars
    rw [recapture_lone_view]
    exact hcells
  rw [stacked_supply_production, grouped_supply_production]
  simp only [settled_run, EvalM.bind_runState, mapFailure_run, h]
  rw [EvalM.bind_runState] at ho
  rw [ho]
  exact ⟨rfl, rfl⟩

/-- A successful view read may have prepared the supply or reused it. Either way both slots
    retain every address in order, read its own source from the resulting heap, and leave the
    state of that read unchanged. -/
theorem last_view_slot_cells (e : Expr) (ctx : EvalCtx) (env : ValEnv) (s t u : EvalState) (a : Nat)
    (cells : List NeedSupply.Sourced) (h : (firstLayers e ctx env).runState s = (.ok [.argView a], t))
    (hcells : (NeedPlan.viewCells evalSupplySpread productionPlanRoute.classify a).runState t = (.ok cells, u)) :
    let sourced := cells.map fun p => (p.1, KatLang.NeedControl.Provenance.sourceAt u.needs p.1)
    (NeedSupply.slot evalSupplySpread ctx env (stacked 0 e)).runState s = (.ok sourced, u) ∧
    (NeedSupply.slot evalSupplySpread ctx env (grouped 0 e)).runState s = (.ok sourced, u) := by
  intro sourced
  have hv : (NeedPlan.viewSupply evalSupplySpread productionPlanRoute.classify a).runState t =
      (.ok (.cells sourced), u) := by
    simp only [NeedPlan.viewSupply, EvalM.bind_runState, hcells, sourced_map_run]
    rfl
  obtain ⟨hs, hg⟩ := last_view_transported e ctx env s t u a _ h hv
  exact ⟨KatLang.NeedControl.Formation.computed_spread_transports evalSupplySpread ctx env
           (.sequenceSpread e) sourced s u rfl hs,
         KatLang.NeedControl.Formation.computed_spread_transports evalSupplySpread ctx env
           (.capture [.sequenceSpread e]) sourced s u rfl hg⟩

/-- The same spelling in VALUE position is refused: a view is never opened into values. -/
theorem last_view_refused_as_value (e : Expr) (ctx : EvalCtx) (env : ValEnv) (s t : EvalState) (a : Nat)
    (h : (firstLayers e ctx env).runState s = (.ok [.argView a], t)) :
    (evalCounted (stacked 0 e) ctx env).runState s = (.error (.typeMismatch argumentViewSpreadMessage), t) ∧
    (evalCounted (grouped 0 e) ctx env).runState s = (.error (.typeMismatch argumentViewSpreadMessage), t) := by
  have hs : (evalCounted (stacked 0 e) ctx env).runState s =
      (.error (.typeMismatch argumentViewSpreadMessage), t) := by
    rw [stacked_production]
    simp only [settled_run, EvalM.bind_runState, h, outerStars, recapture_lone_view]
    rfl
  exact ⟨hs, ((repeated_spread_phases 0 e ctx env s t).2.1 _ h).trans hs⟩

/-! ## 9. Axioms -/

/-- info: 'KatLang.RepeatedSpread.repeated_spread_expression' depends on axioms: [propext, Classical.choice, Quot.sound] -/
#guard_msgs (whitespace := lax) in
#print axioms repeated_spread_expression

/-- info: 'KatLang.RepeatedSpread.repeated_spread_formation' depends on axioms: [propext, Classical.choice, Quot.sound] -/
#guard_msgs (whitespace := lax) in
#print axioms repeated_spread_formation

end KatLang.RepeatedSpread
