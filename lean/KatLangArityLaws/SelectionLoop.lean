import KatLangArityLaws
import KatLangArityLaws.EvaluatorCore

open KatLang KatLang.EvaluatorCore

/-!
# The ONE ordered selection loop
Every selector is demanded and validated before the next request.
The two readers operate on completed data or original cells. The equivalence below
compares their loop bodies on the same completed receiver. -/

namespace KatLang.SelectionLoop

/-! ## 1. Every reader is the loop -/

/-- The request of `selectViewWith` for one validated position: ask for the supply (`cellsOf`),
    demand only the original cell at the position (`demandCell`), `badIndex` past the supply. -/
def viewAt (cellsOf : EvalM (List NeedSupply.Sourced)) (demandCell : Nat → EvalM Result) (n : Nat) :
    EvalM Result := do
  let cells ← cellsOf
  match cells[n]? with
  | some (cell, _) => demandCell cell
  | none => .error Error.badIndex

theorem selectWith_is_the_loop {α : Type} (demand : α → EvalM Result) (receiver : Result) :
    selectWith demand receiver = selectMany demand (selectAt receiver) := rfl

theorem selectViewWith_is_the_loop {α : Type} (demand : α → EvalM Result)
    (cellsOf : EvalM (List NeedSupply.Sourced)) (demandCell : Nat → EvalM Result) :
    selectViewWith demand cellsOf demandCell = selectMany demand (viewAt cellsOf demandCell) := rfl

/-- One round over a value in hand is `selectPosition`: the validation, then `selectAt`. -/
theorem selectPosition_is_one_round (receiver selector : Result) :
    selectPosition receiver selector = (selectorIndex selector >>= selectAt receiver) := rfl

/-! ## 2. The discriminating laws, for every callback -/

/-- **EMPTY.** An empty selector supply makes no request, for every reader: no selector demand, no
    position found or read, no supply prepared — the entry state is the exit state. -/
theorem empty_requests_nothing {α : Type} (demand : α → EvalM Result) (receiver : Result)
    (cellsOf : EvalM (List NeedSupply.Sourced)) (demandCell : Nat → EvalM Result) (s : EvalState) :
    (selectWith demand receiver ([] : List α)).runState s = (.ok [], s) ∧
    (selectViewWith demand cellsOf demandCell ([] : List α)).runState s = (.ok [], s) :=
  ⟨rfl, rfl⟩

/-- **INVALID SELECTOR.** A demanded selector whose VALUE fails `selectorIndex` (a non-number, a
    negative number) ends the selection with that failure, from the state the validation left, for
    every reader and every per-position callback: no position is found or read, no supply is
    prepared, no cell is demanded and no later selector is demanded. -/
theorem invalid_selector_requests_no_position {α : Type} (demand : α → EvalM Result)
    (receiver : Result)
    (cellsOf : EvalM (List NeedSupply.Sourced)) (demandCell : Nat → EvalM Result) (x : α)
    (rest : List α) (v : Result) (e : Error) (s t u : EvalState)
    (hd : (demand x).runState s = (.ok v, t)) (hi : (selectorIndex v).runState t = (.error e, u)) :
    (selectWith demand receiver (x :: rest)).runState s = (.error e, u) ∧
    (selectViewWith demand cellsOf demandCell (x :: rest)).runState s = (.error e, u) :=
  ⟨selectMany_invalid_selector_reads_no_position demand _ x rest v e s t u hd hi,
   selectMany_invalid_selector_reads_no_position demand _ x rest v e s t u hd hi⟩

/-- A round whose validated position request fails ends the selection there. -/
private theorem round_fails {α : Type} (demand : α → EvalM Result) (atIndex : Nat → EvalM Result)
    (x : α) (rest : List α) (v : Result) (n : Nat) (e : Error) (s t t' u : EvalState)
    (hd : (demand x).runState s = (.ok v, t)) (hi : (selectorIndex v).runState t = (.ok n, t'))
    (ha : (atIndex n).runState t' = (.error e, u)) :
    (selectMany demand atIndex (x :: rest)).runState s = (.error e, u) :=
  selectMany_failing_selection_ends_it demand atIndex x rest v e s t u hd
    (by rw [EvalM.bind_runState, hi]; exact ha)

/-- **OUT OF RANGE, value in hand.** A valid index past the receiver's positional view is
    `badIndex`, raised from the state the validation left; no later selector is demanded. -/
theorem value_out_of_range {α : Type} (demand : α → EvalM Result) (receiver : Result) (x : α)
    (rest : List α) (v : Result) (n : Nat) (s t t' : EvalState)
    (hd : (demand x).runState s = (.ok v, t)) (hi : (selectorIndex v).runState t = (.ok n, t'))
    (hn : Result.select? receiver n = none) :
    (selectWith demand receiver (x :: rest)).runState s = (.error .badIndex, t') :=
  round_fails demand _ x rest v n .badIndex s t t' t' hd hi (by simp only [selectAt, hn]; rfl)

/-- **OUT OF RANGE, argument view.** A valid index past the view's supply fails with `badIndex`
    from the state the supply request left (a prepared plan, or a sticky preparation failure, is
    kept); no cell is demanded. -/
theorem view_out_of_range {α : Type} (demand : α → EvalM Result)
    (cellsOf : EvalM (List NeedSupply.Sourced)) (demandCell : Nat → EvalM Result) (x : α)
    (rest : List α) (v : Result) (n : Nat) (cells : List NeedSupply.Sourced) (s t t' u : EvalState)
    (hd : (demand x).runState s = (.ok v, t)) (hi : (selectorIndex v).runState t = (.ok n, t'))
    (hc : cellsOf.runState t' = (.ok cells, u)) (hn : cells.length ≤ n) :
    (selectViewWith demand cellsOf demandCell (x :: rest)).runState s = (.error .badIndex, u) :=
  round_fails demand _ x rest v n .badIndex s t t' u hd hi
    (by simp only [EvalM.bind_runState, hc, List.getElem?_eq_none hn]; rfl)

/-- **REPEATED SELECTORS, argument view.** `[x, x]` asks for the view's supply twice — once per
    valid selector, after its validation — and demands the selected cell twice (the second demand
    finds the cell's memo). -/
theorem view_repeats_requests {α : Type} (demand : α → EvalM Result)
    (cellsOf : EvalM (List NeedSupply.Sourced)) (demandCell : Nat → EvalM Result) (x : α) :
    selectViewWith demand cellsOf demandCell [x, x]
      = (do
          let first ← viewAt cellsOf demandCell (← selectorIndex (← demand x))
          let second ← viewAt cellsOf demandCell (← selectorIndex (← demand x))
          pure [first, second]) :=
  selectMany_repeats_requests demand (viewAt cellsOf demandCell) x


/-! ## 3. Executed over recording callbacks

Every callback below appends one digit to the run's counter (`EvalState.tickCounter`, used here as
a scratch register), so a run's final counter spells its requests in order: `1` a selector demand,
`2`–`4` the loop's position request for index 0–2, `5` a position search, `6` a position read, `8`
a supply request and `9` a cell demand. Each guard pins the outcome AND the request word. -/

/-- Appends the digit `d` to the request word. -/
def note (d : Nat) : EvalM Unit := modify fun s => { s with tickCounter := s.tickCounter * 10 + d }

/-- The run of `m` from the empty state: its outcome, rendered, and its request word. -/
def observe {α : Type} [Repr α] (m : EvalM α) : String × Nat :=
  match m.runState EvalState.empty with
  | (outcome, s) => (reprStr outcome, s.tickCounter)

def okWith (xs : List Result) (word : Nat) : String × Nat :=
  (reprStr (EvalOutcome.ok xs), word)

def failsWith (e : Error) (word : Nat) : String × Nat :=
  (reprStr (EvalOutcome.error e : EvalOutcome (List Result)), word)

def notANumber : Error := Error.typeMismatch "Expected a number, got a Boolean value"

/-- A selector demand: notes `1`; the selector is its own value. -/
def demandSelector (x : Result) : EvalM Result := do note 1; pure x

/-- The loop's position request for index `n`: notes `n + 2`; positions 0–2 hold 10–12. -/
def requestAt (n : Nat) : EvalM Result := do
  note (n + 2)
  if n < 3 then pure (.atom (10 + n)) else .error Error.badIndex

/-- A supply request (notes `8`): two original cells, 0 and 1. -/
def supplyCells : EvalM (List NeedSupply.Sourced) := do note 8; pure [(0, none), (1, none)]

/-- A cell demand (notes `9`): cell `c` holds `30 + c`. -/
def demandCellAt (c : Nat) : EvalM Result := do note 9; pure (.atom (30 + c))

def loop (xs : List Result) := observe (selectMany demandSelector requestAt xs)
def inHand (xs : List Result) := observe (selectWith demandSelector (.listValue [.atom 40, .atom 41]) xs)
def view (xs : List Result) := observe (selectViewWith demandSelector supplyCells demandCellAt xs)

-- EMPTY: no request at all, for every reader.
#guard loop [] == okWith [] 0
#guard inHand [] == okWith [] 0
#guard view [] == okWith [] 0

-- ORDER: each selector's demand, then its position request, then the next selector.
#guard loop [.atom 2, .atom 0] == okWith [.atom 12, .atom 10] 1412
#guard view [.atom 1, .atom 0] == okWith [.atom 31, .atom 30] 189189

-- REPEATED: the whole round again, nothing merged.
#guard loop [.atom 1, .atom 1] == okWith [.atom 11, .atom 11] 1313
#guard inHand [.atom 1, .atom 1] == okWith [.atom 41, .atom 41] 11
#guard view [.atom 0, .atom 0] == okWith [.atom 30, .atom 30] 189189

-- INVALID: the first selector's validation fails before any position request — no search, no
-- supply request — and the second selector is never demanded.
#guard loop [.atom (-1), .atom 0] == failsWith .badIndex 1
#guard loop [.bool true, .atom 0] == failsWith notANumber 1
#guard view [.atom (-1), .atom 0] == failsWith .badIndex 1
#guard view [.bool true, .atom 0] == failsWith notANumber 1
-- … and a later invalid selector after the earlier rounds completed.
#guard view [.atom 1, .bool true, .atom 0] == failsWith notANumber 1891

-- OUT OF RANGE: the reader's own `badIndex`, after its own request; the rest is never demanded.
#guard loop [.atom 0, .atom 5, .atom 1] == failsWith .badIndex 1217
#guard inHand [.atom 0, .atom 2, .atom 1] == failsWith .badIndex 11
#guard view [.atom 0, .atom 2, .atom 1] == failsWith .badIndex 18918

/-! ### Negative controls

The same observations reject the two plausible wrong loops: one that demands and validates every
selector before any position request (the order of the retired eager forms), and a view read that
prepares the supply before it validates the selector. -/

/-- Every selector demanded and validated first, then every position requested. -/
def demandAllFirst {α : Type} (demand : α → EvalM Result) (atIndex : Nat → EvalM Result)
    (xs : List α) : EvalM (List Result) := do
  let ns ← xs.mapM (fun x => do selectorIndex (← demand x))
  ns.mapM atIndex

/-- The supply prepared before the selector is validated. -/
def prepareFirst {α : Type} (demand : α → EvalM Result) (cellsOf : EvalM (List NeedSupply.Sourced))
    (demandCell : Nat → EvalM Result) : List α → EvalM (List Result)
  | [] => pure []
  | x :: rest => do
      let v ← demand x
      let cells ← cellsOf
      let n ← selectorIndex v
      let selected ←
        match cells[n]? with
        | some (cell, _) => demandCell cell
        | none => .error Error.badIndex
      let tail ← prepareFirst demand cellsOf demandCell rest
      pure (selected :: tail)

-- Same values, different request words: the order is what the guards above pin.
#guard observe (demandAllFirst demandSelector requestAt [.atom 2, .atom 0]) == okWith [.atom 12, .atom 10] 1142
#guard observe (demandAllFirst demandSelector requestAt [.atom 0, .atom 5, .atom 1]) == failsWith .badIndex 11127
#guard observe (prepareFirst demandSelector supplyCells demandCellAt [.bool true, .atom 0]) == failsWith notANumber 18
#guard observe (prepareFirst demandSelector supplyCells demandCellAt ([] : List Result)) == okWith [] 0

/-! ## 4. Old/new equations

The three loops and the one-selector round as they stood before this refactor (HEAD `1254618d`),
frozen verbatim (the precedent of `BodyAdmission.lean` § 4). -/

def legacySelectPosition (receiver : Result) (selector : Result) : EvalM Result := do
  let n <- expectInt selector
  if n < 0 then
    .error Error.badIndex
  else
    match Result.select? receiver (Int.toNat n) with
    | some selected => pure selected
    | none => .error Error.badIndex

def legacySelectWith {α : Type} (demand : α -> EvalM Result) (receiver : Result) :
    List α -> EvalM (List Result)
  | [] => pure []
  | cell :: rest => do
      let selected <- legacySelectPosition receiver (<- demand cell)
      let tail <- legacySelectWith demand receiver rest
      pure (selected :: tail)

def legacySelectViewWith {α : Type} (demand : α -> EvalM Result) (cellsOf : EvalM (List NeedSupply.Sourced))
    (demandCell : Nat -> EvalM Result) : List α -> EvalM (List Result)
  | [] => pure []
  | selector :: rest => do
      let n <- selectorIndex (<- demand selector)
      let cells <- cellsOf
      let selected <-
        match cells[n]? with
        | some (cell, _) => demandCell cell
        | none => .error Error.badIndex
      let tail <- legacySelectViewWith demand cellsOf demandCell rest
      pure (selected :: tail)

private theorem bind_congr' {α β : Type} (m : EvalM α) {f g : α → EvalM β} (h : ∀ a, f a = g a) :
    m >>= f = m >>= g := by rw [funext h]

/-- The one-selector round over a value in hand IS the legacy one. -/
theorem legacySelectPosition_eq (receiver selector : Result) :
    legacySelectPosition receiver selector = selectPosition receiver selector := by
  unfold legacySelectPosition selectPosition selectorIndex selectAt
  rw [EvalM.bind_assoc]
  congr 1
  funext n
  split <;> rfl

/-- **The value-in-hand reader**: for every demand and every selector list, the legacy loop. -/
theorem legacySelectWith_eq {α : Type} (demand : α → EvalM Result) (receiver : Result) :
    ∀ cells : List α, legacySelectWith demand receiver cells = selectWith demand receiver cells
  | [] => rfl
  | cell :: rest => by
    simp only [legacySelectWith, legacySelectPosition_eq, legacySelectWith_eq demand receiver rest,
      selectPosition, EvalM.bind_assoc]
    rfl

/-- **The view reader**: for every demand, supply request and cell demand, the legacy loop. -/
theorem legacySelectViewWith_eq {α : Type} (demand : α → EvalM Result)
    (cellsOf : EvalM (List NeedSupply.Sourced)) (demandCell : Nat → EvalM Result) :
    ∀ selectors : List α,
      legacySelectViewWith demand cellsOf demandCell selectors =
        selectViewWith demand cellsOf demandCell selectors
  | [] => rfl
  | selector :: rest => by
    unfold selectViewWith
    simp only [legacySelectViewWith, legacySelectViewWith_eq demand cellsOf demandCell rest, selectMany,
      EvalM.bind_assoc]
    refine bind_congr' _ (fun v => bind_congr' _ (fun n => bind_congr' _ (fun cells => ?_)))
    cases cells[n]? with
    | none => rfl
    | some p => rfl

/-- The `.index` arm of `evalCounted` as it stood before this refactor: the production text with the
    legacy loops (`EvaluatorInstallation.index_arm` states the current one). -/
def legacyIndexArm (rec : EvalRec) (receiver : Expr) (selectors : OutputBundle) (ctx : EvalCtx)
    (env : ValEnv) : EvalM CountedResult :=
  withNestedMissingOutput do
        if let some slice <- EvalBody.writtenCollectorSlice? rec receiver ctx then
          let cells <- NeedSupply.addresses rec.evalSupplySpread ctx env selectors
          let demandCell := fun cell => Prod.fst <$> rec.demandNeedRecursive cell
          return selectionResult (<- legacySelectViewWith demandCell (pure (retainedSourced slice)) demandCell cells)
        let value <- rec.eval receiver ctx env
        let cells <- NeedSupply.addresses rec.evalSupplySpread ctx env selectors
        let selected <-
          match value with
          | .argView a =>
              legacySelectViewWith (fun cell => Prod.fst <$> rec.demandNeedRecursive cell)
                (rec.argumentViewCells a) (fun cell => Prod.fst <$> rec.demandNeedRecursive cell) cells
          | _ =>
              legacySelectWith (fun cell => Prod.fst <$> rec.demandNeedRecursive cell) value cells
        pure (selectionResult selected)

/-- One evaluator step of the `.index` arm IS the legacy arm over the same answer `rec` — the same
    recursive requests (receiver, selector supply, selector and cell demands, discovery), in the
    same order, from the same states, with the same outcome and exit state. -/
theorem step_eq_legacy (rec : EvalRec) (receiver : Expr) (selectors : OutputBundle) (ctx : EvalCtx)
    (env : ValEnv) :
    evalStep rec (.evalCounted (.index receiver selectors) ctx env) =
      legacyIndexArm rec receiver selectors ctx env := by
  have hv : ∀ {α : Type} (d : α → EvalM Result) c dc,
      legacySelectViewWith d c dc = selectViewWith d c dc :=
    fun d c dc => funext (legacySelectViewWith_eq d c dc)
  have hp : ∀ {α : Type} (d : α → EvalM Result) r,
      legacySelectWith d r = selectWith d r :=
    fun d r => funext (legacySelectWith_eq d r)
  unfold legacyIndexArm
  simp only [hv, hp]
  rfl

/-- At EVERY fuel, the arm is the legacy arm over the children one fuel lower. -/
theorem fuel_eq_legacy (n : Nat) (receiver : Expr) (selectors : OutputBundle) (ctx : EvalCtx)
    (env : ValEnv) :
    evalFuel (n + 1) (.evalCounted (.index receiver selectors) ctx env) =
      (legacyIndexArm (evalFuel n) receiver selectors ctx env).normalizeIncomplete := by
  rw [evalFuel_succ, step_eq_legacy]

/-- Every COMPLETED production run of the arm is the legacy arm over production, outcome and exit
    state. -/
theorem production_eq_legacy (receiver : Expr) (selectors : OutputBundle) (ctx : EvalCtx)
    (env : ValEnv) (s : EvalState)
    (hc : ProductionCompletes (evalCounted (.index receiver selectors) ctx env) s) :
    (evalCounted (.index receiver selectors) ctx env).runState s =
      (legacyIndexArm evalUnbounded receiver selectors ctx env).runState s := by
  rw [← step_eq_legacy]
  exact (production_unfolds (.evalCounted (.index receiver selectors) ctx env) s hc).symm

end KatLang.SelectionLoop
