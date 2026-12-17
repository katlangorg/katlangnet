import KatLangArityLaws
import KatLangArityLaws.EvaluatorCore

open KatLang KatLang.EvaluatorCore

/-!
# The ONE ordered selection loop

Postfix selection `r[s₁, …, sₖ]` has three readers, one per kind of receiver: a VALUE IN HAND
(`selectWith`), a receiver whose positions are read ON DEMAND — a pending `filter`/`map` stage is
discovered only up to the selected position (`selectPositionsWith`) — and an ARGUMENT VIEW or a
retained collector slice, whose supply is prepared only for a valid selector and whose selected
ORIGINAL cell alone is demanded (`selectViewWith`). Each used to be its own recursive loop. ONE
definition, `selectMany demand atIndex`, now owns the ORDER: for each supplied selector in turn, its
demand, its validation (`selectorIndex`), the request for EXACTLY the position it names
(`atIndex n`), and only then the next selector. Each reader is that loop with its own request for
one validated position:

| reader | its `atIndex n` |
|---|---|
| `selectWith demand receiver` | `selectAt receiver n`: the stored element, `badIndex` past the view |
| `selectPositionsWith demand positionAt read` | `positionsAt positionAt read n`: find the position, read only it, `badIndex` if there is none |
| `selectViewWith demand cellsOf demandCell` | `viewAt cellsOf demandCell n`: ask for the supply, demand only the original cell at `n`, `badIndex` past it |

The receiver's demand, the formation of the selector supply, the choice of reader by value kind,
spread cell transport and whole-value materialization stay where they were
(`EvaluatorInstallation.index_arm`): the loop receives a formed supply and a per-position request.

Proved here:

* § 1 every reader IS the loop with its request (`*_is_the_loop`, by `rfl`); so every law of the
  root file's § "The ordered selection loop" (`selectMany_*`) holds for all three readers;
* § 2 the discriminating laws, for EVERY selector demand and EVERY per-position callback: an empty
  supply makes no request (`empty_requests_nothing`); an invalid selector ends the selection before
  any position request (`invalid_selector_requests_no_position`); an out-of-range index is the
  reader's own `badIndex`, from the state its request left (`*_out_of_range`); a repeated selector
  makes its whole round of requests again (`*_repeats_requests`); a pending list's position request
  looks at no candidate after the one that completes the needed prefix
  (`pending_position_ignores_later_candidates`, from `discover_ignores_after_limit`);
* § 3 the same, EXECUTED over recording callbacks whose run spells its requests in order, with
  negative controls (a loop that demands every selector first, a view read that prepares before it
  validates) that the same observations reject;
* § 4 the old/new equations: the three removed loops and `selectPosition` as they stood before this
  refactor (HEAD `1254618d`, frozen verbatim as `legacy*`) are EQUAL, as `EvalM` values, to the
  current definitions, for every callback and every selector list (`legacy*_eq`), so for every entry
  state every outcome — success, every error kind with its payload and context, the incomplete
  outcome — and every exit state agree; the `.index` arm of one evaluator step IS the arm written
  over the legacy loops, for every evaluator answer `rec` (`step_eq_legacy`: the same recursive
  requests, in the same order, from the same states), at every fuel (`fuel_eq_legacy`) and for every
  completed production run (`production_eq_legacy`).

Production programs that discriminate the same properties — pending filters, argument views,
effectful and repeated selectors — run in `SelectionLoopGuards.lean`.
-/

namespace KatLang.SelectionLoop

/-! ## 1. Every reader is the loop -/

/-- The request of `selectPositionsWith` for one validated position: find it (`positionAt`), read
    only it (`read`), `badIndex` when there is no such position. -/
def positionsAt (positionAt : Nat → EvalM (Option Result)) (read : Result → EvalM Result) (n : Nat) :
    EvalM Result := do
  match ← positionAt n with
  | some item => read item
  | none => .error Error.badIndex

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

theorem selectPositionsWith_is_the_loop {α : Type} (demand : α → EvalM Result)
    (positionAt : Nat → EvalM (Option Result)) (read : Result → EvalM Result) :
    selectPositionsWith demand positionAt read = selectMany demand (positionsAt positionAt read) := rfl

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
    (positionAt : Nat → EvalM (Option Result)) (read : Result → EvalM Result)
    (cellsOf : EvalM (List NeedSupply.Sourced)) (demandCell : Nat → EvalM Result) (s : EvalState) :
    (selectWith demand receiver ([] : List α)).runState s = (.ok [], s) ∧
    (selectPositionsWith demand positionAt read ([] : List α)).runState s = (.ok [], s) ∧
    (selectViewWith demand cellsOf demandCell ([] : List α)).runState s = (.ok [], s) :=
  ⟨rfl, rfl, rfl⟩

/-- **INVALID SELECTOR.** A demanded selector whose VALUE fails `selectorIndex` (a non-number, a
    negative number) ends the selection with that failure, from the state the validation left, for
    every reader and every per-position callback: no position is found or read, no supply is
    prepared, no cell is demanded and no later selector is demanded. -/
theorem invalid_selector_requests_no_position {α : Type} (demand : α → EvalM Result)
    (receiver : Result) (positionAt : Nat → EvalM (Option Result)) (read : Result → EvalM Result)
    (cellsOf : EvalM (List NeedSupply.Sourced)) (demandCell : Nat → EvalM Result) (x : α)
    (rest : List α) (v : Result) (e : Error) (s t u : EvalState)
    (hd : (demand x).runState s = (.ok v, t)) (hi : (selectorIndex v).runState t = (.error e, u)) :
    (selectWith demand receiver (x :: rest)).runState s = (.error e, u) ∧
    (selectPositionsWith demand positionAt read (x :: rest)).runState s = (.error e, u) ∧
    (selectViewWith demand cellsOf demandCell (x :: rest)).runState s = (.error e, u) :=
  ⟨selectMany_invalid_selector_reads_no_position demand _ x rest v e s t u hd hi,
   selectMany_invalid_selector_reads_no_position demand _ x rest v e s t u hd hi,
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

/-- **OUT OF RANGE, positions read on demand.** When the position request finds no position (a
    pending list's discovery ended before it), the selection fails with `badIndex` from the state
    that request left — its discovery is kept, nothing is read. -/
theorem positions_out_of_range {α : Type} (demand : α → EvalM Result)
    (positionAt : Nat → EvalM (Option Result)) (read : Result → EvalM Result) (x : α) (rest : List α)
    (v : Result) (n : Nat) (s t t' u : EvalState)
    (hd : (demand x).runState s = (.ok v, t)) (hi : (selectorIndex v).runState t = (.ok n, t'))
    (hp : (positionAt n).runState t' = (.ok none, u)) :
    (selectPositionsWith demand positionAt read (x :: rest)).runState s = (.error .badIndex, u) :=
  round_fails demand _ x rest v n .badIndex s t t' u hd hi
    (by simp only [EvalM.bind_runState, hp]; rfl)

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

/-- **REPEATED SELECTORS, positions read on demand.** Nothing is merged: `[x, x]` demands and
    validates `x` twice and requests the position twice, in order (the second request finds a
    pending list's memoized discovery). -/
theorem positions_repeats_requests {α : Type} (demand : α → EvalM Result)
    (positionAt : Nat → EvalM (Option Result)) (read : Result → EvalM Result) (x : α) :
    selectPositionsWith demand positionAt read [x, x]
      = (do
          let first ← positionsAt positionAt read (← selectorIndex (← demand x))
          let second ← positionsAt positionAt read (← selectorIndex (← demand x))
          pure [first, second]) :=
  selectMany_repeats_requests demand (positionsAt positionAt read) x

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

/-- **Discovery stops at its limit.** Discovery up to `k` accepted positions that accepts `k` of
    them among the candidates `cs` looks at no later candidate: over `cs ++ more` it has the same
    outcome and the same exit state, whatever `more` is — no later verdict is demanded and no later
    position visited. -/
theorem discover_ignores_after_limit (demand : Nat → EvalM CountedResult)
    (visit : Nat → EvalM Result) :
    ∀ (cs more : List (Nat × Nat)) (k : Nat) (s t : EvalState) (xs : List Result),
      (LazyList.discover demand visit (some k) cs).runState s = (.ok xs, t) → xs.length = k →
      (LazyList.discover demand visit (some k) (cs ++ more)).runState s = (.ok xs, t)
  | [], more, k, s, t, xs, h, hlen => by
      simp only [LazyList.discover] at h
      cases h
      subst hlen
      cases more with
      | nil => rfl
      | cons c rest => obtain ⟨cell, verdictCell⟩ := c; rfl
  | (cell, verdictCell) :: rest, more, k, s, t, xs, h, hlen => by
      cases k with
      | zero =>
          simp only [LazyList.discover] at h
          cases h
          rfl
      | succ k =>
          simp only [List.cons_append]
          simp only [LazyList.discover, Option.map] at h ⊢
          simp only [show (some (k + 1) == some 0) = false from rfl, Bool.false_eq_true, ↓reduceIte]
            at h ⊢
          rw [EvalM.bind_runState] at h ⊢
          rcases hv : (demand verdictCell).runState s with ⟨_ | r, s₁⟩
          · rw [hv] at h; cases h
          · rw [hv] at h
            simp only at h ⊢
            rw [EvalM.bind_runState] at h ⊢
            rcases hb : (LazyList.verdict r.fst).runState s₁ with ⟨_ | b, s₂⟩
            · rw [hb] at h; cases h
            · rw [hb] at h
              simp only at h ⊢
              cases b with
              | false =>
                  simp only [Bool.false_eq_true, ↓reduceIte] at h ⊢
                  exact discover_ignores_after_limit demand visit rest more (k + 1) s₂ t xs h hlen
              | true =>
                  simp only [↓reduceIte] at h ⊢
                  rw [EvalM.bind_runState] at h ⊢
                  rcases hi : (visit cell).runState s₂ with ⟨_ | item, s₃⟩
                  · rw [hi] at h; cases h
                  · rw [hi] at h
                    simp only at h ⊢
                    rw [EvalM.bind_runState] at h ⊢
                    rcases ht : (LazyList.discover demand visit (some (k + 1 - 1)) rest).runState s₃
                      with ⟨_ | tail, s₄⟩
                    · rw [ht] at h; cases h
                    · rw [ht] at h
                      cases h
                      have hlen' : tail.length = k + 1 - 1 := by
                        simp only [List.length_cons] at hlen; omega
                      rw [discover_ignores_after_limit demand visit rest more (k + 1 - 1) s₃ _ tail ht
                        hlen']
                      rfl
                    · rw [ht] at h; cases h
                  · rw [hi] at h; cases h
            · rw [hb] at h; cases h
          · rw [hv] at h; cases h

/-- **A PENDING LIST'S SELECTION DISCOVERS ONLY THE NECESSARY PREFIX.** The `.index` arm requests
    position `n` of a pending list by discovering up to `n + 1` accepted positions. Once a prefix
    `cs` of its candidates accepts them, that request — its outcome and its exit state — is the same
    whatever candidates follow: no later verdict is demanded and no later position is visited. -/
theorem pending_position_ignores_later_candidates (need : Nat → EvalM CountedResult) (n : Nat)
    (cs more : List (Nat × Nat)) (s t : EvalState) (xs : List Result)
    (h : (LazyList.positions need (some (n + 1)) cs).runState s = (.ok xs, t))
    (hlen : xs.length = n + 1) :
    (positionsAt (fun n => do pure (← discoveredPositions need (some (n + 1)) (.pendingList (cs ++ more)))[n]?)
        (forcePosition need) n).runState s =
      (positionsAt (fun n => do pure (← discoveredPositions need (some (n + 1)) (.pendingList cs))[n]?)
        (forcePosition need) n).runState s := by
  simp only [LazyList.positions] at h
  have hm := discover_ignores_after_limit need (fun cell => pure (.deferred cell)) cs more (n + 1) s t xs
    h hlen
  simp only [positionsAt, discoveredPositions, LazyList.positions, EvalM.bind_runState, hm, h]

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

/-- A position search (notes `5`): two positions, holding 20 and 21. -/
def searchAt (n : Nat) : EvalM (Option Result) := do
  note 5
  pure (if n < 2 then some (.atom (20 + n)) else none)

/-- A position read (notes `6`). -/
def readItem (item : Result) : EvalM Result := do note 6; pure item

/-- A supply request (notes `8`): two original cells, 0 and 1. -/
def supplyCells : EvalM (List NeedSupply.Sourced) := do note 8; pure [(0, none), (1, none)]

/-- A cell demand (notes `9`): cell `c` holds `30 + c`. -/
def demandCellAt (c : Nat) : EvalM Result := do note 9; pure (.atom (30 + c))

def loop (xs : List Result) := observe (selectMany demandSelector requestAt xs)
def inHand (xs : List Result) := observe (selectWith demandSelector (.listValue [.atom 40, .atom 41]) xs)
def onDemand (xs : List Result) := observe (selectPositionsWith demandSelector searchAt readItem xs)
def view (xs : List Result) := observe (selectViewWith demandSelector supplyCells demandCellAt xs)

-- EMPTY: no request at all, for every reader.
#guard loop [] == okWith [] 0
#guard inHand [] == okWith [] 0
#guard onDemand [] == okWith [] 0
#guard view [] == okWith [] 0

-- ORDER: each selector's demand, then its position request, then the next selector.
#guard loop [.atom 2, .atom 0] == okWith [.atom 12, .atom 10] 1412
#guard onDemand [.atom 1, .atom 0] == okWith [.atom 21, .atom 20] 156156
#guard view [.atom 1, .atom 0] == okWith [.atom 31, .atom 30] 189189

-- REPEATED: the whole round again, nothing merged.
#guard loop [.atom 1, .atom 1] == okWith [.atom 11, .atom 11] 1313
#guard inHand [.atom 1, .atom 1] == okWith [.atom 41, .atom 41] 11
#guard onDemand [.atom 0, .atom 0] == okWith [.atom 20, .atom 20] 156156
#guard view [.atom 0, .atom 0] == okWith [.atom 30, .atom 30] 189189

-- INVALID: the first selector's validation fails before any position request — no search, no
-- supply request — and the second selector is never demanded.
#guard loop [.atom (-1), .atom 0] == failsWith .badIndex 1
#guard loop [.bool true, .atom 0] == failsWith notANumber 1
#guard onDemand [.atom (-1), .atom 0] == failsWith .badIndex 1
#guard onDemand [.bool true, .atom 0] == failsWith notANumber 1
#guard view [.atom (-1), .atom 0] == failsWith .badIndex 1
#guard view [.bool true, .atom 0] == failsWith notANumber 1
-- … and a later invalid selector after the earlier rounds completed.
#guard view [.atom 1, .bool true, .atom 0] == failsWith notANumber 1891

-- OUT OF RANGE: the reader's own `badIndex`, after its own request; the rest is never demanded.
#guard loop [.atom 0, .atom 5, .atom 1] == failsWith .badIndex 1217
#guard inHand [.atom 0, .atom 2, .atom 1] == failsWith .badIndex 11
#guard onDemand [.atom 0, .atom 2, .atom 1] == failsWith .badIndex 15615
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

def legacySelectPositionsWith {α : Type} (demand : α → EvalM Result)
    (positionAt : Nat → EvalM (Option Result)) (read : Result → EvalM Result) :
    List α → EvalM (List Result)
  | [] => pure []
  | selector :: rest => do
      let n ← selectorIndex (← demand selector)
      let selected ←
        match ← positionAt n with
        | some item => read item
        | none => .error Error.badIndex
      let tail ← legacySelectPositionsWith demand positionAt read rest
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

/-- **The on-demand reader**: for every demand, position search and read, the legacy loop. -/
theorem legacySelectPositionsWith_eq {α : Type} (demand : α → EvalM Result)
    (positionAt : Nat → EvalM (Option Result)) (read : Result → EvalM Result) :
    ∀ selectors : List α,
      legacySelectPositionsWith demand positionAt read selectors =
        selectPositionsWith demand positionAt read selectors
  | [] => rfl
  | selector :: rest => by
    unfold selectPositionsWith
    simp only [legacySelectPositionsWith, legacySelectPositionsWith_eq demand positionAt read rest,
      selectMany, EvalM.bind_assoc]
    refine bind_congr' _ (fun v => bind_congr' _ (fun n => bind_congr' _ (fun o => ?_)))
    cases o <;> rfl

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
              legacySelectPositionsWith (fun cell => Prod.fst <$> rec.demandNeedRecursive cell)
                (fun n => do
                  pure (<- discoveredPositions rec.demandNeedRecursive (some (n + 1)) value)[n]?)
                (forcePosition rec.demandNeedRecursive) cells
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
  have hp : ∀ {α : Type} (d : α → EvalM Result) p r,
      legacySelectPositionsWith d p r = selectPositionsWith d p r :=
    fun d p r => funext (legacySelectPositionsWith_eq d p r)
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
