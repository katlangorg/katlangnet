import KatLangArityLaws.BreakpointReplay
import KatLangArityLaws.HeapInsertionCalls
import KatLangArityLaws.CanonicalValuesTactic
import KatLangArityLaws.HandBuiltCallbackStages

open KatLang

/-!
# The bound collection as a sum of its alternatives (ledger E-33)

`BoundSequenceBuiltinArguments` was a record: the prepared input, the prepared controls and three
independent optional fields `view?`, `slice?` and `pending?`. The producer set at most one of them; beside
one it prepared no item, and beside an argument view no control either. The consumer read the fields in a
fixed PRECEDENCE: an argument view, then a retained slice, then a pending list, and only otherwise the
prepared items. The type is now a sum of exactly the binder's four alternatives (`ordinary`,
`argumentView`, `retainedSlice`, `pendingCandidates`), and the consumer matches them exhaustively.

This module keeps the former record, producer and consumer, frozen verbatim from HEAD `b0bf7b1d` (§ 1),
and relates them to the current definitions:

* § 2 THE TRANSLATIONS. `ofProduct` reads a former record in the former consumer's precedence; `toProduct`
  builds the record the former producer built for each alternative. `ofProduct` undoes `toProduct` on EVERY
  alternative (`ofProduct_toProduct`). The records `toProduct` builds are exactly the `WellFormed` ones
  (`wellFormed_iff`). `contradictoryRecord` sets all three fields beside prepared items and a control: it is
  not well-formed, and `ofProduct` reads it as its argument view.
* § 3 THE PRODUCER (`productBind_eq`): for EVERY oracle, the frozen producer is `toProduct` of the current one,
  outcome, error and state alike. Every record it completes with is well-formed (`productBind_wellFormed`).
* § 4 THE CONSUMER (`productApply_eq`): for EVERY oracle and EVERY former binding answer, contradictory
  records included, the frozen consumer IS the sum type's consumer over the answer's `ofProduct`: the same
  requests in the same order, the same outcomes, errors and states.
* § 5 THE FORMER STEP is the frozen producer and consumer beside the shared bodies (`evalStep` over the
  oracle that answers the binding request with `ofProduct`). For EVERY former oracle it is the translation of
  the sum type's step (`productStep_eq`): no domain condition, since the former consumer read no more of a
  record than its alternative. A former oracle recovers its binding replies from their translations exactly
  when they are well-formed (`ProductOracle.wellFormed_iff`). Equality of the whole oracle also checks its
  unused binding entry in `other` (`translate_erased_iff`). A contradictory binding reply still gives a
  translated step.
* § 6 THE FORMER EVALUATOR at every fuel (`productFuel_eq`) and its breakpoint replay for every predicate
  (`productBreakAt_eq`) are the translations of the sum type's fuel evaluator and breakpoint replay.
* § 7 THE CONTRACTS: the former address and canonicality contracts equal the current ones on the records
  `toProduct` builds. On EVERY former record they imply the current contracts of its `ofProduct`. The converse
  holds on well-formed records and fails on `contradictoryRecord`. The former heap shift commutes with
  `ofProduct` on EVERY record using `HeapInsertion.historicalShiftBound`. The current shift also translates
  pending candidates (`HeapInsertionPendingCandidates.lean`).
  `BoundCollectionAlternativesContracts.lean` checks the former consumer's independent contracts on arbitrary
  former binding answers and transports the whole-step address and canonicality laws to every former oracle.

THE SUM TYPE'S CONSUMER, STEP, FUEL EVALUATOR AND REPLAY in §§ 4–6 are the ones this layer proved: the consumer
as it stood until 2026-12-05, frozen verbatim from HEAD `ba7a8ffd` in `HandBuiltCallbackStages.lean`
(`historicalApplyBuiltinCountedSequence`, and over it `historicalEvalStep`, `historicalEvalFuel` and
`historicalOpenBreakAt`). The owner decision of 2026-12-05 (option 2) builds the lazy stage for a `map` or
`filter` callback without a cell, where that consumer took an eager fallback. The statements keep their names and
meaning (ledger § Retaining frozen proof layers). On every binding answer that takes no eager fallback
(`HandBuiltCallbackStages.CellCallback`) the consumer and the step equal the ones that stood until the owner
decision of 2026-12-08 (option 1), frozen verbatim from `aa0d9b85` in `StageControlCheck.lean`
(`productApply_translate_current`, `productStep_eq_current`, which keep their names and meaning). The CURRENT
evaluator also makes the stage control check, and equals them where the binding answers also pass it
(`StageControlCheck.CheckedCallback`; `productApply_translate_checked`, `productStep_eq_checked`,
`contradictoryOracle_step`). A hand-built `map` separates the steps (`productStep_translate_differs`).

The shared suffix accessor agrees with the former one on every heap using the original cell roles
(`HandBuiltCallbackStages.historicalAccessor_on_original_heap`). Identification of the other shared bodies with revision `b0bf7b1d` is source evidence: the
change to `KatLang.lean` touches the type, its producer and its consumer only. Concrete runs are in
`BoundCollectionAlternativesGuards.lean`.
-/

namespace KatLang.BoundCollectionAlternatives

/-! ## 1. The former representation, frozen verbatim (HEAD `b0bf7b1d`)

The record, its derived view, its producer and its consumer as they stood before the sum type. The copies
differ from HEAD's text only in their names (a `Product`/`product` prefix) and in the consumer's binding
request: the former oracle answered `EvalCall.bindSequenceBuiltinArguments` with the former record, so the
frozen consumer receives that answer as an explicit argument (`ProductBindOracle`) and every other recursive
request, whose result type is unchanged, from the current oracle `rec`. The frozen producer asks no binding
request, so it runs over the current oracle as it stands. -/

/-- The arguments `bindSequenceBuiltinArguments` binds for a collection builtin: the prepared input
    (the bound collection's one-level items), the prepared controls, and at most one of the
    whole-collection alternatives below, each of which binds no prepared items. The counted items a
    callback builtin iterates are not stored beside the prepared items: they are their derived view
    (`BoundSequenceBuiltinArguments.iterationItems`, ledger E-32). -/
structure ProductBoundSequenceBuiltinArguments where
  preparedInput : PreparedSequenceBuiltinInput
  suffixArgs : List PreparedSequenceBuiltinSuffixArg
  /-- The plan of an ARGUMENT VIEW bound as the whole collection of `count`, `first` or `last`
      (CallReference S2): the builtin then reads the view's cells, not a collection value. -/
  view? : Option Nat := none
  /-- The RETAINED COLLECTOR slice bound as the whole collection of `count`, `first`, `last` or
      `take` (selective collector reads, November 2026): the builtin then reads those cells
      (`retainedCollectorBuiltin`), not a collection value. -/
  slice? : Option (List Nat) := none
  /-- The candidates of a PENDING LIST bound as the whole collection of `map`, `filter` or `take`
      (lazy collections, issue #204): the builtin then returns a lazy stage over those candidates
      (`LazyList.mapCandidates`, …) and discovers none of them. -/
  pending? : Option (List (Nat × Nat)) := none
  deriving Repr

/-- THE ITERATION VIEW of a bound collection: the counted items a callback builtin iterates, item
    `i` being the prepared input's item `i` with emitted count 1, exactly as collected (`reduce`'s
    fold, `evalReduceCounted`, receives it). DERIVED from the prepared items on demand, never stored
    beside them (ledger E-32): binding builds no second list, and a builtin that never iterates
    never makes it. An argument view, a retained slice and a pending list bind no prepared items, so
    their view is empty. C#: `Evaluator.CollectionIterationItems`, made in the callback arm. -/
def ProductBoundSequenceBuiltinArguments.iterationItems (bound : ProductBoundSequenceBuiltinArguments) :
    List CountedResult :=
  bound.preparedInput.items.map (fun value => (value, 1))

/-- The former oracle's answer to the binding request: the former record. -/
abbrev ProductBindOracle :=
  Builtin → SequenceBuiltinMetadata → List ResolvedArgumentAlgorithm → EvalCtx → ValEnv →
    EvalM ProductBoundSequenceBuiltinArguments

    def productBindSequenceBuiltinArguments (rec : EvalRec) (b : Builtin) (metadata : SequenceBuiltinMetadata) (args : List ResolvedArgumentAlgorithm) (ctx : EvalCtx) (env : ValEnv) : EvalM ProductBoundSequenceBuiltinArguments := do
    let items := collectSequenceCallableCallItems args
    -- A collection builtin is an ordinary fixed-arity callable: exactly one
    -- collection argument followed by its fixed control arguments
    -- (`count(collection)`, `take(collection, count)`,
    -- `map(collection, mapper)`). An unspread sequence or list value is ONE
    -- argument at this call boundary, exactly like at every other call
    -- boundary; only explicit caller-site spread alters argument boundaries,
    -- and the spread items obey the same fixed arity
    -- (`count([1, 2, 3]*)` supplies three arguments and is an arity error).
    -- Nothing is opened before binding.
    let expectedArgCount := 1 + metadata.suffixArgs.length
    if items.length != expectedArgCount then
      .error (Error.arityMismatch expectedArgCount items.length)
    match items with
    | [] => .error (Error.arityMismatch expectedArgCount 0)
    | collectionItem :: controlItems => do
        let rec prepareControls :
            List SequenceBuiltinSuffixArgDescriptor ->
            List CallableCallItem ->
            EvalM (List PreparedSequenceBuiltinSuffixArg)
          | [], [] => pure []
          | descriptor :: descriptors, item :: rest => do
              -- A `.value` / `.wholeNumber` control is a VALUE position, so it is
              -- demanded through the ONE law; an `.algorithm` control is a
              -- CALLBACK slot and is never demanded. A DEFERRED value control
              -- (`reduce`'s `initial`) is retained undemanded: the builtin demands
              -- it through the same law when its execution needs the value.
              let item <-
                match descriptor.kind with
                | .algorithm => pure item
                | _ => if descriptor.deferred then pure item else rec.demandSequenceBuiltinCallItemValue item ctx env
              let prepared <- prepareSequenceBuiltinSuffixArgItem b descriptor item
              let tail <- prepareControls descriptors rest
              pure (prepared :: tail)
          | _, _ =>
              internalSequenceBuiltinSuffixArgMetadataError b "mismatched control arguments"
        -- A RETAINED COLLECTOR bound as the whole collection of a selective observer (NEED-07): its
        -- slice is obtained without a VALUE demand, and the controls are demanded and validated
        -- BEFORE any element (`retainedCollectorBuiltin` then reads the cells).
        if b.readsRetainedCollector then
          if let some address := collectionItem.need? then
            if let some slice <- EvalBody.retainedSliceAt? rec address then
              let suffixArgs <- prepareControls metadata.suffixArgs controlItems
              return { preparedInput := { items := [] }, suffixArgs := suffixArgs, slice? := some slice }
        -- The `collection` parameter is a VALUE position, so demand the bound item
        -- through the ONE zero-argument value-demand law before reading its value.
        let collectionItem <- rec.demandSequenceBuiltinCallItemValue collectionItem ctx env
        let collectionValue <-
          match collectionItem.value? with
          | some value => pure value
          | none =>
              match sequenceBuiltinValueDemandError? collectionItem with
              | some err => .error err
              | none => .error Error.badArity
        -- An ARGUMENT VIEW bound as the whole collection (CallReference S2) is no collection
        -- value: `count`/`first`/`last` read its cells (`view?`); every other builtin refuses it
        -- before any control argument is demanded.
        if let .argView a := collectionValue then
          if b.readsArgumentView then
            return { preparedInput := { items := [] }, suffixArgs := [], view? := some a }
          else
            .error (Error.typeMismatch (argumentViewUnsupportedMessage (builtinDisplayName b)))
        -- A PENDING LIST bound as the collection of a lazy stage (issue #204) stays pending: the
        -- controls are demanded and validated, and no candidate is inspected.
        if let some candidates := pendingStageCandidates? b collectionValue then
          let suffixArgs <- prepareControls metadata.suffixArgs controlItems
          return { preparedInput := { items := [] }, suffixArgs := suffixArgs, pending? := some candidates }
        -- The one-level builtin collection view applies AFTER binding, to the
        -- bound collection value only: a lone sequence or exact list value
        -- opens to its immediate items, and any other value is a one-element
        -- collection (`count(7)` is 1). Opening is never recursive — nested
        -- sequence/list elements stay intact as single items.
        -- LAZY COLLECTIONS (issue #204): a builtin that reads POSITIONS (`readsPositions`) gets
        -- the view as stored — a pending list's positions discovered (`first` stops at the
        -- first one), no element read; a STRICT builtin reads every position, in order, here
        -- (`collectionPositions`).
        let collectionValues <- collectionPositions rec.demandNeedRecursive b collectionValue
        let collected : CollectedSequenceBuiltinInput := { items := collectionValues }
        let preparedInput <- prepareSequenceBuiltinInput b metadata collected
        let suffixArgs <- prepareControls metadata.suffixArgs controlItems
        pure {
          preparedInput := preparedInput
          suffixArgs := suffixArgs
        }

    def productApplyBuiltinCountedSequence (rec : EvalRec) (bind : ProductBindOracle) (b : Builtin) (metadata : SequenceBuiltinMetadata) (args : List ResolvedArgumentAlgorithm) (ctx : EvalCtx) (env : ValEnv) : EvalM CountedResult :=
    do
      let bound <- bind b metadata args ctx env
      if let some a := bound.view? then
        return <- rec.evalArgumentViewBuiltin b a
      if let some slice := bound.slice? then
        return <- retainedCollectorBuiltin rec.demandNeedRecursive b metadata bound.suffixArgs slice
      -- The values of positions an eager step needs, read in order (issue #204).
      let readPositions (items : List Result) : EvalM (List Result) :=
        items.mapM (forcePosition rec.demandNeedRecursive)
      -- A PENDING LIST under a lazy stage (issue #204): `take` keeps a quota of its candidates,
      -- `map` gives every candidate a mapped position and `filter` a second verdict; no candidate
      -- is inspected and no callback projected. A callback WITHOUT a cell (the hand-built fixture
      -- seam) has no computation to defer: the pending list is read and the eager loop runs.
      if let some candidates := bound.pending? then
        match b, bound.suffixArgs with
        | .takeBuiltin, _ => do
            let count <-
              expectPreparedSequenceBuiltinWholeNumberSuffixArg b metadata.suffixArgs bound.suffixArgs 0
            return (<- LazyList.takeCandidates count candidates, 1)
        | .mapBuiltin, [.needAlgorithm mapper] =>
            return (<- LazyList.mapCandidates (mapper, none) ctx env candidates, 1)
        | .filterBuiltin, [.needAlgorithm predicate] =>
            return (<- LazyList.filterCandidates (predicate, none) ctx env candidates, 1)
        | .mapBuiltin, _ => do
            let items <- LazyList.values rec.demandNeedRecursive candidates
            if items.isEmpty then return makeCollectionListResult []
            let transformAlg <-
              rec.expectPreparedSequenceBuiltinAlgorithmSuffixArg b metadata.suffixArgs bound.suffixArgs 0
            return <- rec.evalMapCounted (items.map (fun item => (item, 1))) transformAlg ctx env
        | .filterBuiltin, _ => do
            let items <- LazyList.values rec.demandNeedRecursive candidates
            if items.isEmpty then return makeCollectionListResult []
            let predicateAlg <-
              rec.expectPreparedSequenceBuiltinAlgorithmSuffixArg b metadata.suffixArgs bound.suffixArgs 0
            return <- rec.evalFilterCounted 0 (items.map (fun item => (item, 1))) predicateAlg ctx env
        | _, _ => .error (builtinArityError b args.length)
      let withPreparedItems
          (k : List Result -> EvalM CountedResult) : EvalM CountedResult :=
        k bound.preparedInput.items
      let withPreparedNumericItems
          (k : List Int -> EvalM CountedResult) : EvalM CountedResult := do
        k (<- expectPreparedNumericItems b bound.preparedInput)
      let withPreparedSuffixArgs
          (k : List PreparedSequenceBuiltinSuffixArg -> EvalM CountedResult) : EvalM CountedResult :=
        k bound.suffixArgs
        match b with
        -- LAZY `filter` / `map` (issue #204): the result is a stage over the collection's
        -- positions — a pending list of candidates with one deferred verdict each, a list of
        -- deferred mapped items — and building it reads no element and projects no callback.
        -- An EMPTY collection is `[]` at once. A callback WITHOUT a cell (the hand-built fixture
        -- seam) has no computation to defer: its positions are read and the eager loop runs.
        | .filterBuiltin =>
            withPreparedSuffixArgs fun preparedSuffixArgs => do
              if bound.preparedInput.items.isEmpty then return makeCollectionListResult []
              match preparedSuffixArgs with
              | [.needAlgorithm predicate] =>
                  pure (<- LazyList.filterItems (predicate, none) ctx env bound.preparedInput.items, 1)
              | _ => do
                  let predicateAlg <-
                    rec.expectPreparedSequenceBuiltinAlgorithmSuffixArg b metadata.suffixArgs preparedSuffixArgs 0
                  let items <- readPositions bound.preparedInput.items
                  rec.evalFilterCounted 0 (items.map (fun item => (item, 1))) predicateAlg ctx env
        | .mapBuiltin =>
            withPreparedSuffixArgs fun preparedSuffixArgs => do
              if bound.preparedInput.items.isEmpty then return makeCollectionListResult []
              match preparedSuffixArgs with
              | [.needAlgorithm mapper] =>
                  pure (<- LazyList.mapItems (mapper, none) ctx env bound.preparedInput.items, 1)
              | _ => do
                  let transformAlg <-
                    rec.expectPreparedSequenceBuiltinAlgorithmSuffixArg b metadata.suffixArgs preparedSuffixArgs 0
                  let items <- readPositions bound.preparedInput.items
                  rec.evalMapCounted (items.map (fun item => (item, 1))) transformAlg ctx env
        | .orderBuiltin =>
            withPreparedNumericItems fun numbers =>
              evalOrderCounted numbers
        | .orderDescBuiltin =>
            withPreparedNumericItems fun numbers =>
              evalOrderDescCounted numbers
        | .countBuiltin =>
            withPreparedItems fun items =>
              evalCountCounted items
        | .containsBuiltin =>
            withPreparedSuffixArgs fun preparedSuffixArgs => do
              let searched <-
                expectPreparedSequenceBuiltinValueSuffixArg b metadata.suffixArgs preparedSuffixArgs 0
              -- EVALUATOR EQUALITY COMPARES WHOLE VALUES (issue #204): the items, then the
              -- searched value, are materialized before the comparison.
              withPreparedItems fun items => do
                let items <- items.mapM (materializeVia rec.demandNeedRecursive)
                evalContainsCounted items (<- materializeVia rec.demandNeedRecursive searched)
        | .distinctBuiltin =>
            withPreparedItems fun items => do
              evalDistinctCounted (<- items.mapM (materializeVia rec.demandNeedRecursive))
        -- `first` / `last` read exactly the ONE position they select (issue #204).
        | .firstBuiltin =>
            withPreparedItems fun items =>
              match items with
              | first :: rest => do evalFirstCounted ((<- forcePosition rec.demandNeedRecursive first) :: rest)
              | [] => evalFirstCounted []
        | .lastBuiltin =>
            withPreparedItems fun items =>
              match items.getLast? with
              | some last => do evalLastCounted [<- forcePosition rec.demandNeedRecursive last]
              | none => evalLastCounted []
        | .takeBuiltin =>
            withPreparedSuffixArgs fun preparedSuffixArgs => do
              let count <-
                expectPreparedSequenceBuiltinWholeNumberSuffixArg b metadata.suffixArgs preparedSuffixArgs 0
              withPreparedItems fun items =>
                evalTakeCounted items count
        | .skipBuiltin =>
            withPreparedSuffixArgs fun preparedSuffixArgs => do
              let count <-
                expectPreparedSequenceBuiltinWholeNumberSuffixArg b metadata.suffixArgs preparedSuffixArgs 0
              withPreparedItems fun items =>
                evalSkipCounted items count
        | .minBuiltin =>
            withPreparedNumericItems fun numbers =>
              evalMinCounted numbers
        | .maxBuiltin =>
            withPreparedNumericItems fun numbers =>
              evalMaxCounted numbers
        | .sumBuiltin =>
            withPreparedNumericItems fun numbers =>
              evalSumCounted numbers
        | .avgBuiltin =>
            withPreparedNumericItems fun numbers =>
              evalAvgCounted numbers
        | .reduceBuiltin =>
            withPreparedSuffixArgs fun preparedSuffixArgs => do
              -- `initial` is a DEFERRED control: binding retained the supplied computation
              -- undemanded. Its one VALUE demand is the value-slot law's
              -- (`demandSequenceBuiltinCallItemValue`), reported by `reduce`'s own
              -- initial-accumulator rule (`demandedSequenceBuiltinValue`), and the value
              -- occupies ONE accumulator slot at the ordinary value boundary.
              let initial <-
                expectPreparedSequenceBuiltinDeferredSuffixArg b metadata.suffixArgs preparedSuffixArgs 1
              let demandInitial : EvalM CountedResult := do
                let demanded <- rec.demandSequenceBuiltinCallItemValue initial ctx env
                let value <- demandedSequenceBuiltinValue b reduceInitialDescriptor demanded
                pure (value, Result.valueCount value)
              -- AN EMPTY COLLECTION demands the start once and returns its value; the fold
              -- finishes without projecting the reducer.
              if bound.preparedInput.items.isEmpty then return (<- demandInitial)
              let stepAlg <-
                rec.expectPreparedSequenceBuiltinAlgorithmSuffixArg b metadata.suffixArgs preparedSuffixArgs 0
              -- The fold defers the ORIGINAL supplied cell with its written slot. An argument
              -- WITHOUT a cell (the hand-built fixture seam) has no computation to retain: it
              -- is demanded here, once, and its value supplied as produced data.
              let start : NeedSupply.Sourced <-
                match initial.need? with
                | some address => pure (address, initial.source?)
                | none => do pure ((<- readyNeed (<- demandInitial)), none)
              -- The fold iterates the prepared items' derived counted view (ledger E-32).
              rec.evalReduceCounted bound.iterationItems stepAlg start ctx env
        | _ =>
            .error (builtinArityError b args.length)

/-! ## 2. The translations -/

/-- THE FORMER PRECEDENCE: a former record as the former consumer read it. An argument view first, then a
    retained slice, then a pending list; only a record with none of them is read as its prepared input. -/
def ofProduct (r : ProductBoundSequenceBuiltinArguments) : BoundSequenceBuiltinArguments :=
  match r.view?, r.slice?, r.pending? with
  | some a, _, _ => .argumentView a
  | none, some slice, _ => .retainedSlice slice r.suffixArgs
  | none, none, some candidates => .pendingCandidates candidates r.suffixArgs
  | none, none, none => .ordinary r.preparedInput r.suffixArgs

/-- THE FORMER PRODUCER'S RECORDS: the record the former producer built for each alternative. -/
def toProduct : BoundSequenceBuiltinArguments → ProductBoundSequenceBuiltinArguments
  | .ordinary input controls => { preparedInput := input, suffixArgs := controls }
  | .argumentView a => { preparedInput := { items := [] }, suffixArgs := [], view? := some a }
  | .retainedSlice slice controls =>
    { preparedInput := { items := [] }, suffixArgs := controls, slice? := some slice }
  | .pendingCandidates candidates controls =>
    { preparedInput := { items := [] }, suffixArgs := controls, pending? := some candidates }

/-- The precedence reads back every alternative. -/
theorem ofProduct_toProduct (x : BoundSequenceBuiltinArguments) : ofProduct (toProduct x) = x := by
  cases x <;> rfl

theorem toProduct_injective {x y : BoundSequenceBuiltinArguments} (e : toProduct x = toProduct y) : x = y := by
  rw [← ofProduct_toProduct x, e, ofProduct_toProduct]

/-- The derived view of a former record is the current one of its prepared input (an alternative other than
    the ordinary one has none: `toProduct` prepares no item beside it). -/
theorem toProduct_iterationItems (x : BoundSequenceBuiltinArguments) :
    (toProduct x).iterationItems =
      match x with
      | .ordinary input _ => input.iterationItems
      | _ => [] := by
  cases x <;> rfl

/-- When a whole-collection field is set, both parts of the prepared input are at their defaults
    (empty items, no numeric projection), and only a slice or a pending list can carry controls. -/
def WellFormed (r : ProductBoundSequenceBuiltinArguments) : Prop :=
  match r.view?, r.slice?, r.pending? with
  | some _, none, none => r.preparedInput = { items := [] } ∧ r.suffixArgs = []
  | none, some _, none => r.preparedInput = { items := [] }
  | none, none, some _ => r.preparedInput = { items := [] }
  | none, none, none => True
  | _, _, _ => False

/-- The well-formed former records are exactly the records `toProduct` builds. -/
theorem wellFormed_iff (r : ProductBoundSequenceBuiltinArguments) :
    WellFormed r ↔ toProduct (ofProduct r) = r := by
  rcases r with ⟨p, sa, _ | a, _ | slice, _ | cs⟩
  all_goals simp only [WellFormed, ofProduct, toProduct, ProductBoundSequenceBuiltinArguments.mk.injEq,
    reduceCtorEq, and_false, and_true]
  all_goals first
    | exact ⟨fun ⟨h1, h2⟩ => ⟨h1.symm, h2.symm⟩, fun ⟨h1, h2⟩ => ⟨h1.symm, h2.symm⟩⟩
    | exact ⟨Eq.symm, Eq.symm⟩
    | exact ⟨fun _ => trivial, fun _ => trivial⟩
    | trivial

theorem wellFormed_toProduct (x : BoundSequenceBuiltinArguments) : WellFormed (toProduct x) :=
  (wellFormed_iff _).2 (by rw [ofProduct_toProduct])

/-- On the well-formed records the translations are inverse. -/
theorem toProduct_ofProduct {r : ProductBoundSequenceBuiltinArguments} (w : WellFormed r) :
    toProduct (ofProduct r) = r :=
  (wellFormed_iff r).1 w

/-- A CONTRADICTORY former record: all three alternative fields set, beside a prepared item (a one-item
    sequence, which is not canonical) and a control. No producer alternative builds it. -/
def contradictoryRecord : ProductBoundSequenceBuiltinArguments :=
  { preparedInput := { items := [.sequenceValue [.atom 1]] }, suffixArgs := [.wholeNumber 2],
    view? := some 0, slice? := some [1], pending? := some [(2, 3)] }

theorem contradictory_not_wellFormed : ¬ WellFormed contradictoryRecord := nofun

/-- The former consumer read it as its argument view, and so does the precedence. -/
theorem contradictory_ofProduct : ofProduct contradictoryRecord = .argumentView 0 := rfl

/-- The translation forgets what only a contradictory record carries. -/
theorem contradictory_roundTrip : toProduct (ofProduct contradictoryRecord) ≠ contradictoryRecord := by
  intro h
  exact contradictory_not_wellFormed ((wellFormed_iff _).2 h)

/-! ### `EvalM` as a functor

`EvalM` has no global `LawfulMonad` instance. Both representation comparisons use these facts. -/

theorem map_bind' {α β γ : Type} (f : β → γ) (x : EvalM α) (k : α → EvalM β) :
    f <$> (x >>= k) = x >>= fun a => f <$> k a := by
  show (x >>= k) >>= (fun b => pure (f b)) = _
  rw [EvalM.bind_assoc]; rfl

theorem map_pure' {α β : Type} (f : α → β) (a : α) : f <$> (pure a : EvalM α) = pure (f a) := rfl

theorem error_bind' {α β : Type} (e : Error) (k : α → EvalM β) : (EvalM.error e >>= k) = EvalM.error e :=
  EvalM.ext fun s => by rw [EvalM.bind_runState]; rfl

theorem map_error' {α β : Type} (f : α → β) (e : Error) : f <$> (EvalM.error e : EvalM α) = EvalM.error e :=
  error_bind' e _

theorem map_incomplete {α β : Type} (f : α → β) : f <$> (EvalM.incomplete : EvalM α) = EvalM.incomplete := rfl

theorem map_bind_left {α β γ : Type} (f : α → β) (x : EvalM α) (k : β → EvalM γ) :
    ((f <$> x) >>= k) = x >>= fun a => k (f a) := by
  show ((x >>= fun a => pure (f a)) >>= k) = _
  rw [EvalM.bind_assoc]
  simp only [EvalM.pure_bind]

theorem map_map' {α β γ : Type} (f : β → γ) (g : α → β) (x : EvalM α) :
    f <$> (g <$> x) = (fun a => f (g a)) <$> x := by
  show ((x >>= fun a => pure (g a)) >>= fun b => pure (f b)) = x >>= fun a => pure (f (g a))
  rw [EvalM.bind_assoc]
  rfl

theorem id_map' {α : Type} (x : EvalM α) : (fun a => a) <$> x = x :=
  EvalM.ext fun s => by
    show (x >>= fun a => pure a).runState s = _
    rw [EvalM.bind_runState]
    rcases x.runState s with ⟨a | e, s'⟩ <;> rfl

theorem map_normalizeIncomplete {α β : Type} (f : α → β) (m : EvalM α) :
    f <$> m.normalizeIncomplete = (f <$> m).normalizeIncomplete :=
  EvalM.ext fun s => by
    show (m.normalizeIncomplete >>= fun a => pure (f a)).runState s =
      (match (m >>= fun a => pure (f a)).runState s with
       | (.error .fuelExhausted, _) => ((.error .fuelExhausted, {}) : Except Error β × EvalState)
       | r => r)
    rw [EvalM.bind_runState, EvalM.bind_runState]
    show (match (match m.runState s with
            | (.error .fuelExhausted, _) => ((.error .fuelExhausted, {}) : Except Error α × EvalState)
            | r => r) with
          | (.ok a, next) => (pure (f a) : EvalM β).runState next
          | (.error e, next) => (.error e, next)) = _
    rcases m.runState s with ⟨e | a, s'⟩
    · cases e <;> rfl
    · rfl

/-- A mapped computation completes with the image of the underlying answer and the same state. -/
theorem map_runState_ok_inv {α β : Type} {f : α → β} {x : EvalM α} {s s' : EvalState} {r : β}
    (h : (f <$> x).runState s = (.ok r, s')) : ∃ a, x.runState s = (.ok a, s') ∧ r = f a := by
  have e : (f <$> x).runState s = (x >>= fun a => pure (f a)).runState s := rfl
  rw [e, EvalM.bind_runState] at h
  rcases hx : x.runState s with ⟨err | a, t⟩
  · rw [hx] at h; cases h
  · rw [hx] at h; cases h; exact ⟨a, rfl, rfl⟩

theorem map_runState_ok {α β : Type} {f : α → β} {x : EvalM α} {s s' : EvalState} {r : β}
    (h : (f <$> x).runState s = (.ok r, s')) : ∃ a, r = f a := by
  obtain ⟨a, _, ha⟩ := map_runState_ok_inv h
  exact ⟨a, ha⟩

/-- The precedence undoes the former producer's records inside a computation. -/
theorem ofProduct_map_toProduct (x : EvalM BoundSequenceBuiltinArguments) :
    ofProduct <$> (toProduct <$> x) = x := by
  rw [map_map']
  simp only [ofProduct_toProduct]
  exact id_map' x

/-! ## 3. The producer -/

/-- The frozen control helper IS the current one. -/
theorem product_prepareControls_eq (rec : EvalRec) (b : Builtin) (ctx : EvalCtx) (env : ValEnv) :
    ∀ (ds : List SequenceBuiltinSuffixArgDescriptor) (xs : List CallableCallItem),
      productBindSequenceBuiltinArguments.prepareControls rec b ctx env ds xs =
        EvalBody.bindSequenceBuiltinArguments.prepareControls rec b ctx env ds xs
  | [], [] => by
    unfold productBindSequenceBuiltinArguments.prepareControls EvalBody.bindSequenceBuiltinArguments.prepareControls
    rfl
  | [], _ :: _ => by
    unfold productBindSequenceBuiltinArguments.prepareControls EvalBody.bindSequenceBuiltinArguments.prepareControls
    rfl
  | _ :: _, [] => by
    unfold productBindSequenceBuiltinArguments.prepareControls EvalBody.bindSequenceBuiltinArguments.prepareControls
    rfl
  | d :: ds, x :: xs => by
    unfold productBindSequenceBuiltinArguments.prepareControls EvalBody.bindSequenceBuiltinArguments.prepareControls
    rw [product_prepareControls_eq rec b ctx env ds xs]
    rfl

/-- The ordinary alternative: the former record of the prepared input and controls. -/
theorem ordinary_eq (rec : EvalRec) (b : Builtin) (metadata : SequenceBuiltinMetadata) (ctx : EvalCtx)
    (env : ValEnv) (cs : List CallableCallItem) (value : Result) :
    (do
      let collectionValues ← collectionPositions rec.demandNeedRecursive b value
      let preparedInput ← prepareSequenceBuiltinInput b metadata { items := collectionValues }
      let suffixArgs ← EvalBody.bindSequenceBuiltinArguments.prepareControls rec b ctx env metadata.suffixArgs cs
      pure ({ preparedInput := preparedInput, suffixArgs := suffixArgs } : ProductBoundSequenceBuiltinArguments)) =
      toProduct <$> (do
        let collectionValues ← collectionPositions rec.demandNeedRecursive b value
        let preparedInput ← prepareSequenceBuiltinInput b metadata { items := collectionValues }
        let suffixArgs ← EvalBody.bindSequenceBuiltinArguments.prepareControls rec b ctx env metadata.suffixArgs cs
        pure (BoundSequenceBuiltinArguments.ordinary preparedInput suffixArgs)) := by
  simp only [map_bind', map_pure']
  rfl

-- The alternatives after the collection demand: a failed demand, an argument view (bound or refused), a
-- pending list (bound, or read as positions) and the ordinary alternative.
local macro "rest_tac" b:term : tactic => `(tactic| (
  rw [map_bind']
  congr 1
  funext c
  cases c.value? with
  | none =>
    dsimp only
    cases sequenceBuiltinValueDemandError? c <;> exact (map_error' _ _).symm
  | some value =>
    simp only [EvalM.pure_bind]
    cases value <;> simp only [pendingStageCandidates?]
    all_goals first
      | exact ordinary_eq ..
      | (rw [apply_ite (toProduct <$> ·)]
         exact ite_congr rfl (fun _ => rfl) (fun _ => (map_error' _ _).symm))
      | (by_cases hk : Builtin.keepsPendingList $b = true
         · simp only [hk, ↓reduceIte]
           rw [map_bind']
           rfl
         · simp only [hk, ↓reduceIte, Bool.false_eq_true]
           exact ordinary_eq ..)))

/-- THE PRODUCER, for every oracle: the frozen producer is `toProduct` of the current one. Its four
    alternatives are matched in turn: a retained slice, an argument view (bound, or refused before any control
    is demanded), a pending list and the ordinary alternative, each built as the former record of the same
    components. -/
theorem productBind_eq (rec : EvalRec) (b : Builtin) (metadata : SequenceBuiltinMetadata)
    (args : List ResolvedArgumentAlgorithm) (ctx : EvalCtx) (env : ValEnv) :
    productBindSequenceBuiltinArguments rec b metadata args ctx env =
      toProduct <$> EvalBody.bindSequenceBuiltinArguments rec b metadata args ctx env := by
  unfold productBindSequenceBuiltinArguments EvalBody.bindSequenceBuiltinArguments
  simp only [product_prepareControls_eq, error_bind']
  generalize collectSequenceCallableCallItems args = items
  rw [apply_ite (toProduct <$> ·)]
  refine ite_congr rfl (fun _ => (map_error' _ _).symm) (fun _ => ?_)
  cases items with
  | nil => exact (map_error' _ _).symm
  | cons ci cs =>
    dsimp only
    rw [apply_ite (toProduct <$> ·)]
    refine ite_congr rfl (fun _ => ?_) (fun _ => ?_)
    · cases ci.need? with
      | none => dsimp only; rest_tac b
      | some address =>
        dsimp only
        rw [map_bind']
        congr 1
        funext lift
        cases lift with
        | none => dsimp only; rest_tac b
        | some slice => dsimp only; rw [map_bind']; rfl
    · rest_tac b

/-- The precedence of the frozen producer's answer is the current producer's answer, for every oracle. -/
theorem productBind_ofProduct (rec : EvalRec) (b : Builtin) (metadata : SequenceBuiltinMetadata)
    (args : List ResolvedArgumentAlgorithm) (ctx : EvalCtx) (env : ValEnv) :
    ofProduct <$> productBindSequenceBuiltinArguments rec b metadata args ctx env =
      EvalBody.bindSequenceBuiltinArguments rec b metadata args ctx env := by
  rw [productBind_eq]
  exact ofProduct_map_toProduct _

/-- Every record the frozen producer completes with, over every oracle and from every state, is well-formed. -/
theorem productBind_wellFormed (rec : EvalRec) (b : Builtin) (metadata : SequenceBuiltinMetadata)
    (args : List ResolvedArgumentAlgorithm) (ctx : EvalCtx) (env : ValEnv) {s s' : EvalState}
    {r : ProductBoundSequenceBuiltinArguments}
    (h : (productBindSequenceBuiltinArguments rec b metadata args ctx env).runState s = (.ok r, s')) :
    WellFormed r := by
  rw [productBind_eq] at h
  obtain ⟨a, rfl⟩ := map_runState_ok h
  exact wellFormed_toProduct a

/-! ## 4. The consumer -/

/-- THE ORACLE TRANSLATION: a current oracle answers the former binding request with the former record of its
    own answer. -/
def translateBind (rec : EvalRec) : ProductBindOracle :=
  fun b metadata args ctx env => toProduct <$> rec.bindSequenceBuiltinArguments b metadata args ctx env

/-- THE CONSUMER, for EVERY oracle and EVERY former binding answer: when the oracle answers the binding request
    with the precedence of the former answers (`h`), the frozen consumer over those answers IS the sum type's
    consumer as it stood until 2026-12-05 (`HandBuiltCallbackStages.historicalApplyBuiltinCountedSequence`).
    Contradictory records included: the former consumer read an argument view, a retained slice and a pending
    list before anything else, and the precedence keeps exactly what it read. -/
theorem productApply_eq (rec : EvalRec) (bind : ProductBindOracle)
    (h : ∀ b metadata args ctx env,
      rec.bindSequenceBuiltinArguments b metadata args ctx env = ofProduct <$> bind b metadata args ctx env)
    (b : Builtin) (metadata : SequenceBuiltinMetadata) (args : List ResolvedArgumentAlgorithm) (ctx : EvalCtx)
    (env : ValEnv) :
    productApplyBuiltinCountedSequence rec bind b metadata args ctx env =
      HandBuiltCallbackStages.historicalApplyBuiltinCountedSequence rec b metadata args ctx env := by
  unfold productApplyBuiltinCountedSequence HandBuiltCallbackStages.historicalApplyBuiltinCountedSequence
  rw [h, map_bind_left]
  congr 1
  funext r
  rcases r with ⟨p, sa, _ | a, _ | slice, _ | cs⟩
  all_goals simp only [ofProduct, error_bind']
  all_goals rfl

/-- On a translated binding answer, likewise. -/
theorem productApply_translate (rec : EvalRec) (b : Builtin) (metadata : SequenceBuiltinMetadata)
    (args : List ResolvedArgumentAlgorithm) (ctx : EvalCtx) (env : ValEnv) :
    productApplyBuiltinCountedSequence rec (translateBind rec) b metadata args ctx env =
      HandBuiltCallbackStages.historicalApplyBuiltinCountedSequence rec b metadata args ctx env :=
  productApply_eq rec (translateBind rec) (fun _ _ _ _ _ => (ofProduct_map_toProduct _).symm) b metadata args ctx env

/-- The consumer as it stood until the owner decision of 2026-12-08 (option 1), frozen verbatim from `aa0d9b85`
    (`StageControlCheck.uncheckedApplyBuiltinCountedSequence`), on a translated binding answer, wherever the oracle's
    binding answers at this call take no eager fallback of the frozen consumer
    (`HandBuiltCallbackStages.CellCallback`). The current consumer is `productApply_translate_checked`. -/
theorem productApply_translate_current (rec : EvalRec) (b : Builtin) (metadata : SequenceBuiltinMetadata)
    (args : List ResolvedArgumentAlgorithm) (ctx : EvalCtx) (env : ValEnv)
    (h : ∀ s bound s', (rec.bindSequenceBuiltinArguments b metadata args ctx env).runState s = (.ok bound, s') →
      HandBuiltCallbackStages.CellCallback b bound) :
    productApplyBuiltinCountedSequence rec (translateBind rec) b metadata args ctx env =
      StageControlCheck.uncheckedApplyBuiltinCountedSequence rec b metadata args ctx env :=
  (productApply_translate rec b metadata args ctx env).trans
    (HandBuiltCallbackStages.historicalApply_eq_current rec b metadata args ctx env h)

/-- The CURRENT consumer, on a translated binding answer, wherever the oracle's binding answers at this call take no
    eager fallback of the frozen consumer and pass the stage control check (`StageControlCheck.CheckedCallback`). -/
theorem productApply_translate_checked (rec : EvalRec) (b : Builtin) (metadata : SequenceBuiltinMetadata)
    (args : List ResolvedArgumentAlgorithm) (ctx : EvalCtx) (env : ValEnv)
    (h : ∀ s bound s', (rec.bindSequenceBuiltinArguments b metadata args ctx env).runState s = (.ok bound, s') →
      HandBuiltCallbackStages.CellCallback b bound ∧ StageControlCheck.CheckedCallback b metadata bound) :
    productApplyBuiltinCountedSequence rec (translateBind rec) b metadata args ctx env =
      EvalBody.applyBuiltinCountedSequence rec b metadata args ctx env :=
  (productApply_translate rec b metadata args ctx env).trans
    (HandBuiltCallbackStages.historicalApply_eq_checked rec b metadata args ctx env h)

/-! ## 5. The former step

The former oracle answered the binding request with the former record and every other request as now. One
former step runs the frozen producer and consumer, and every other body as it stands over the oracle whose
binding answers are read in the former precedence: no other body asks the binding request
(`EvalRec.bindSequenceBuiltinArguments` has the consumer as its one caller in `KatLang.lean`). -/

/-- A FORMER ORACLE: the binding request answered with the former record (`bind`), every other request as now
    (`other`, whose binding entry no former body reads). -/
structure ProductOracle where
  other : EvalRec
  bind : ProductBindOracle

/-- The oracle a former oracle presents to an unchanged body: its binding answers read in the precedence. -/
def ProductOracle.erased (o : ProductOracle) : EvalRec := fun c =>
  match c with
  | .bindSequenceBuiltinArguments b metadata args ctx env => ofProduct <$> o.bind b metadata args ctx env
  | c => o.other c

/-- ONE FORMER STEP: the frozen producer answers the binding request, the frozen consumer the collection
    request, and every other body runs as it stands (`evalStep`) over the erased oracle. -/
def productStep (o : ProductOracle) : ProductOracle where
  other := fun c =>
    match c with
    | .applyBuiltinCountedSequence b metadata args ctx env =>
      productApplyBuiltinCountedSequence o.erased o.bind b metadata args ctx env
    | c => evalStep o.erased c
  bind := fun b metadata args ctx env => productBindSequenceBuiltinArguments o.erased b metadata args ctx env

/-- The TRANSLATION of a current oracle. -/
def translate (rec : EvalRec) : ProductOracle := ⟨rec, translateBind rec⟩

theorem translate_erased (rec : EvalRec) : (translate rec).erased = rec := by
  funext c
  cases c
  case bindSequenceBuiltinArguments b metadata args ctx env =>
    exact ofProduct_map_toProduct _
  all_goals rfl

/-- THE FORMER STEP IS THE TRANSLATION OF THE SUM TYPE'S STEP, for EVERY former oracle, with no domain
    condition: the frozen consumer over any former answers is the sum type's consumer over their precedence
    (`productApply_eq`), and the frozen producer is `toProduct` of the current one (`productBind_eq`). The sum
    type's step is the one this layer proved (`HandBuiltCallbackStages.historicalEvalStep`). -/
theorem productStep_eq (o : ProductOracle) : productStep o = translate (HandBuiltCallbackStages.historicalEvalStep o.erased) := by
  have other : (productStep o).other = HandBuiltCallbackStages.historicalEvalStep o.erased := by
    funext c
    cases c
    case applyBuiltinCountedSequence b metadata args ctx env =>
      exact productApply_eq o.erased o.bind (fun _ _ _ _ _ => rfl) b metadata args ctx env
    all_goals rfl
  have bind : (productStep o).bind = translateBind (HandBuiltCallbackStages.historicalEvalStep o.erased) := by
    funext b metadata args ctx env
    exact productBind_eq o.erased b metadata args ctx env
  show (⟨(productStep o).other, (productStep o).bind⟩ : ProductOracle) = _
  rw [other, bind]
  rfl

/-- THE FORMER STEP COMMUTES WITH TRANSLATION, for every current oracle. -/
theorem productStep_translate (rec : EvalRec) :
    productStep (translate rec) = translate (HandBuiltCallbackStages.historicalEvalStep rec) := by
  rw [productStep_eq, translate_erased]

/-- The step over the consumer frozen from `aa0d9b85` (`StageControlCheck.uncheckedEvalStep`), over every former
    oracle whose binding answers take no eager fallback of the frozen consumer
    (`HandBuiltCallbackStages.CellCallbacks`). The current step is `productStep_eq_checked`. -/
theorem productStep_eq_current (o : ProductOracle) (h : HandBuiltCallbackStages.CellCallbacks o.erased) :
    productStep o = translate (StageControlCheck.uncheckedEvalStep o.erased) := by
  rw [productStep_eq, HandBuiltCallbackStages.historicalEvalStep_eq_current _ h]

/-- THE CURRENT STEP, over every former oracle whose binding answers take no eager fallback of the frozen consumer
    and pass the stage control check (`StageControlCheck.CheckedCallbacks`). -/
theorem productStep_eq_checked (o : ProductOracle) (h : HandBuiltCallbackStages.CellCallbacks o.erased)
    (hc : StageControlCheck.CheckedCallbacks o.erased) : productStep o = translate (evalStep o.erased) := by
  rw [productStep_eq, HandBuiltCallbackStages.historicalEvalStep_eq_checked _ h hc]

/-- Without that domain the current step is not the former one: a `map` callback without a cell
    (`HandBuiltCallbackStages.Witness`) separates them. -/
theorem productStep_translate_differs (e : Error) :
    productStep (translate (HandBuiltCallbackStages.Witness.oracle e)) ≠
      translate (evalStep (HandBuiltCallbackStages.Witness.oracle e)) := by
  rw [productStep_translate]
  intro h
  exact HandBuiltCallbackStages.Witness.steps_differ e (congrArg ProductOracle.other h)

/-- A former oracle is WELL-FORMED when every record it completes a binding request with is well-formed. -/
def ProductOracle.WellFormed (o : ProductOracle) : Prop :=
  ∀ b metadata args ctx env s r s', (o.bind b metadata args ctx env).runState s = (.ok r, s') →
    BoundCollectionAlternatives.WellFormed r

/-- The well-formed former oracles are exactly those whose binding answers are the former records of their
    precedence. -/
theorem ProductOracle.wellFormed_iff (o : ProductOracle) : o.WellFormed ↔ o.bind = translateBind o.erased := by
  constructor
  · intro h
    funext b metadata args ctx env
    apply EvalM.ext
    intro s
    show _ = (toProduct <$> (ofProduct <$> o.bind b metadata args ctx env)).runState s
    rw [map_map']
    show _ = ((o.bind b metadata args ctx env) >>= fun a => pure (toProduct (ofProduct a))).runState s
    rw [EvalM.bind_runState]
    rcases hr : (o.bind b metadata args ctx env).runState s with ⟨e | r, s'⟩
    · rfl
    · show _ = (Except.ok (toProduct (ofProduct r)), s')
      rw [toProduct_ofProduct (h b metadata args ctx env s r s' hr)]
  · intro h b metadata args ctx env s r s' hr
    rw [h] at hr
    obtain ⟨a, rfl⟩ := map_runState_ok hr
    exact wellFormed_toProduct a

/-- Recovering the entire oracle record also requires agreement at the binding entry of `other`,
    which the former evaluator never consults. -/
theorem translate_erased_iff (o : ProductOracle) :
    translate o.erased = o ↔ o.WellFormed ∧ o.erased = o.other := by
  constructor
  · intro h
    exact ⟨o.wellFormed_iff.mpr (congrArg ProductOracle.bind h).symm, congrArg ProductOracle.other h⟩
  · rintro ⟨hw, ho⟩
    show (⟨o.erased, translateBind o.erased⟩ : ProductOracle) = ⟨o.other, o.bind⟩
    rw [← (o.wellFormed_iff.mp hw), ho]

theorem translate_wellFormed (rec : EvalRec) : (translate rec).WellFormed := by
  intro b metadata args ctx env s r s' hr
  obtain ⟨a, rfl⟩ := map_runState_ok hr
  exact wellFormed_toProduct a

/-- A CONTRADICTORY former oracle: the binding request answered with `contradictoryRecord`, every other request
    failing with `e`. -/
def contradictoryOracle (e : Error) : ProductOracle :=
  ⟨fun _ => EvalM.error e, fun _ _ _ _ _ => pure contradictoryRecord⟩

theorem contradictoryOracle_not_wellFormed (e : Error) : ¬ (contradictoryOracle e).WellFormed := by
  intro h
  exact contradictory_not_wellFormed (h .countBuiltin {} [] { callStack := [] } [] {} contradictoryRecord {} rfl)

/-- Its binding answers are not the former records of their precedence … -/
theorem contradictoryOracle_bind (e : Error) :
    (contradictoryOracle e).bind ≠ translateBind (contradictoryOracle e).erased := by
  intro h
  exact contradictoryOracle_not_wellFormed e (((contradictoryOracle e).wellFormed_iff).2 h)

/-- Its precedence answers every binding request with an argument view, which takes no eager fallback … -/
theorem contradictoryOracle_cellCallbacks (e : Error) :
    HandBuiltCallbackStages.CellCallbacks (contradictoryOracle e).erased := by
  intro b metadata args ctx env s bound s' h
  have h' : ((Except.ok (BoundSequenceBuiltinArguments.argumentView 0), s) :
      Except Error BoundSequenceBuiltinArguments × EvalState) = (.ok bound, s') := h
  injection h' with h1 _
  injection h1 with h1
  subst h1
  trivial

/-- … nor any control the stage control check could refuse … -/
theorem contradictoryOracle_checkedCallbacks (e : Error) :
    StageControlCheck.CheckedCallbacks (contradictoryOracle e).erased := by
  intro b metadata args ctx env s bound s' h
  have h' : ((Except.ok (BoundSequenceBuiltinArguments.argumentView 0), s) :
      Except Error BoundSequenceBuiltinArguments × EvalState) = (.ok bound, s') := h
  injection h' with h1 _
  injection h1 with h1
  subst h1
  intro _ controls hcs
  cases hcs

/-- … and still its former step is the translation of the current step over its precedence. -/
theorem contradictoryOracle_step (e : Error) :
    productStep (contradictoryOracle e) = translate (evalStep (contradictoryOracle e).erased) :=
  productStep_eq_checked _ (contradictoryOracle_cellCallbacks e) (contradictoryOracle_checkedCallbacks e)

/-! ## 6. The former evaluator and its breakpoint replay -/

/-- The former fuel evaluator: the former step iterated, every answer normalized as `evalFuel` normalizes it. -/
def productFuel : Nat → ProductOracle
  | 0 => ⟨fun _ => EvalM.incomplete, fun _ _ _ _ _ => EvalM.incomplete⟩
  | Nat.succ n =>
    ⟨fun c => ((productStep (productFuel n)).other c).normalizeIncomplete,
     fun b metadata args ctx env => ((productStep (productFuel n)).bind b metadata args ctx env).normalizeIncomplete⟩

/-- At EVERY fuel the former evaluator is the translation of the sum type's
    (`HandBuiltCallbackStages.historicalEvalFuel`). -/
theorem productFuel_eq (n : Nat) : productFuel n = translate (HandBuiltCallbackStages.historicalEvalFuel n) := by
  induction n with
  | zero => rfl
  | succ n ih =>
    show (⟨fun c => ((productStep (productFuel n)).other c).normalizeIncomplete,
       fun b metadata args ctx env => ((productStep (productFuel n)).bind b metadata args ctx env).normalizeIncomplete⟩
       : ProductOracle) = ⟨fun c => (HandBuiltCallbackStages.historicalEvalStep
          (HandBuiltCallbackStages.historicalEvalFuel n) c).normalizeIncomplete,
        translateBind (HandBuiltCallbackStages.historicalEvalFuel (n + 1))⟩
    rw [ih, productStep_translate]
    congr 1
    funext b metadata args ctx env
    exact (map_normalizeIncomplete _ _).symm

/-- Every request but the binding one is answered as by the sum type's evaluator; the binding request with the
    former record. -/
theorem productFuel_other (n : Nat) : (productFuel n).other = HandBuiltCallbackStages.historicalEvalFuel n := by
  rw [productFuel_eq]; rfl

theorem productFuel_bind (n : Nat) :
    (productFuel n).bind = translateBind (HandBuiltCallbackStages.historicalEvalFuel n) := by
  rw [productFuel_eq]; rfl

/-- The former BREAKPOINT REPLAY (`BreakpointReplay.openBreakAt`): a request `stop` matches on entry is THE
    incomplete outcome. The state is unchanged by the translation, so the same predicate applies. -/
def productBreakAt (stop : EvalCall → EvalState → Bool) : Nat → ProductOracle
  | 0 => ⟨fun _ => EvalM.incomplete, fun _ _ _ _ _ => EvalM.incomplete⟩
  | Nat.succ n =>
    ⟨fun c => (show EvalM c.Ret from do
        if stop c (← get) then EvalM.incomplete else (productStep (productBreakAt stop n)).other c).normalizeIncomplete,
     fun b metadata args ctx env => (show EvalM ProductBoundSequenceBuiltinArguments from do
        if stop (.bindSequenceBuiltinArguments b metadata args ctx env) (← get) then EvalM.incomplete
        else (productStep (productBreakAt stop n)).bind b metadata args ctx env).normalizeIncomplete⟩

/-- For every predicate and fuel the former breakpoint replay is the translation of the sum type's replay
    (`HandBuiltCallbackStages.historicalOpenBreakAt`). -/
theorem productBreakAt_eq (stop : EvalCall → EvalState → Bool) (n : Nat) :
    productBreakAt stop n = translate (HandBuiltCallbackStages.historicalOpenBreakAt stop n) := by
  induction n with
  | zero => rfl
  | succ n ih =>
    rw [productBreakAt, ih, productStep_translate]
    unfold translate
    congr 1
    funext b metadata args ctx env
    show _ = toProduct <$> (show EvalM BoundSequenceBuiltinArguments from do
        if stop (.bindSequenceBuiltinArguments b metadata args ctx env) (← get) then EvalM.incomplete
        else (HandBuiltCallbackStages.historicalEvalStep (HandBuiltCallbackStages.historicalOpenBreakAt stop n)
          (.bindSequenceBuiltinArguments b metadata args ctx env))).normalizeIncomplete
    rw [map_normalizeIncomplete, map_bind']
    congr 1
    dsimp only
    congr 1
    funext st
    rw [apply_ite (toProduct <$> ·), map_incomplete]
    rfl

/-! ## 7. The contracts

The contracts over the former record are frozen at `b0bf7b1d`. On the records `toProduct` builds,
the former address and canonicality contracts equal the current ones. On EVERY former record they imply
the current contracts of its precedence. The converse holds on well-formed records and fails on
`contradictoryRecord`. The former heap shift commutes with the precedence on EVERY former record under
`HeapInsertion.historicalShiftBound`. The current `HeapInsertion.shiftBound` also shifts a pending list's
candidates (`HeapInsertionPendingCandidates.lean`). -/

section Contracts
open KatLang.AddressInvariant KatLang.HeapAddressValidity KatLang.CanonicalValues KatLang.HeapInsertion

/-- The former address contract (`AddressInvariant.BoundV`). -/
def ProductBoundV (h : Array NeedCell) (b : ProductBoundSequenceBuiltinArguments) : Prop :=
  RLV h b.preparedInput.items ∧ SuffixLV h b.suffixArgs ∧ OptAddr h b.view? ∧
    (∀ slice, b.slice? = some slice → ValidAddresses h slice) ∧
    (∀ candidates, b.pending? = some candidates → CandV h candidates)

theorem ProductBoundV.mono {h h' : Array NeedCell} (g : h.size ≤ h'.size)
    {b : ProductBoundSequenceBuiltinArguments} (v : ProductBoundV h b) : ProductBoundV h' b :=
  ⟨RLV.mono g v.1, SuffixLV.mono g v.2.1, OptAddr.mono g v.2.2.1,
    fun s e => ValidAddresses.mono g (v.2.2.2.1 s e), fun c e => CandV.mono g (v.2.2.2.2 c e)⟩

/-- The former constructor lemma (`BoundV.mk'`). -/
theorem ProductBoundV.mk' {h : Array NeedCell} {p : PreparedSequenceBuiltinInput}
    {sa : List PreparedSequenceBuiltinSuffixArg} {view : Option Nat} {slice? : Option (List Nat)}
    (v1 : RLV h p.items) (v2 : SuffixLV h sa) (v3 : OptAddr h view) (v4 : OptSliceV h slice?) :
    ProductBoundV h { preparedInput := p, suffixArgs := sa, view? := view, slice? := slice? } :=
  ⟨v1, v2, v3, v4, nofun⟩

/-- The former iteration lemma (`BoundV.iteration`). -/
theorem ProductBoundV.iteration {h : Array NeedCell} {b : ProductBoundSequenceBuiltinArguments}
    (v : ProductBoundV h b) : CRLV h b.iterationItems :=
  CRLV.ones v.1

/-- On the records the former producer builds, the former address contract IS the current one. -/
theorem productBoundV_toProduct (h : Array NeedCell) (x : BoundSequenceBuiltinArguments) :
    ProductBoundV h (toProduct x) ↔ BoundV h x := by
  cases x with
  | ordinary input controls =>
    exact ⟨fun v => ⟨v.1, v.2.1⟩, fun v => ⟨v.1, v.2, nofun, nofun,
      nofun⟩⟩
  | argumentView a =>
    exact ⟨fun v => v.2.2.1 a rfl, fun v => ⟨nofun, nofun,
      fun _ e => by (cases e; exact v), nofun, nofun⟩⟩
  | retainedSlice slice controls =>
    exact ⟨fun v => ⟨v.2.2.2.1 slice rfl, v.2.1⟩, fun v => ⟨nofun, v.2,
      nofun, fun _ e => by (cases e; exact v.1), nofun⟩⟩
  | pendingCandidates candidates controls =>
    exact ⟨fun v => ⟨v.2.2.2.2 candidates rfl, v.2.1⟩, fun v => ⟨nofun, v.2,
      nofun, nofun, fun _ e => by (cases e; exact v.1)⟩⟩

/-- On EVERY former record the former address contract gives the current one of its precedence. -/
theorem productBoundV_ofProduct {h : Array NeedCell} {r : ProductBoundSequenceBuiltinArguments}
    (v : ProductBoundV h r) : BoundV h (ofProduct r) := by
  rcases r with ⟨p, sa, _ | a, _ | slice, _ | cs⟩
  all_goals first
    | exact v.2.2.1 _ rfl
    | exact ⟨v.2.2.2.1 _ rfl, v.2.1⟩
    | exact ⟨v.2.2.2.2 _ rfl, v.2.1⟩
    | exact ⟨v.1, v.2.1⟩

/-- On the well-formed records the two contracts agree. -/
theorem productBoundV_iff_of_wellFormed {h : Array NeedCell} {r : ProductBoundSequenceBuiltinArguments}
    (w : WellFormed r) : ProductBoundV h r ↔ BoundV h (ofProduct r) := by
  rw [← productBoundV_toProduct, toProduct_ofProduct w]

/-- The one-cell heap of the counterexamples. -/
def oneCell : Array NeedCell := #[{ suspension := .collector [] }]

/-- Outside them the converse fails: the argument view of `contradictoryRecord` is inside the heap, its retained
    slice (which the former consumer never read) is not. -/
theorem contradictory_boundV :
    BoundV oneCell (ofProduct contradictoryRecord) ∧ ¬ ProductBoundV oneCell contradictoryRecord := by
  refine ⟨(by decide : 0 < oneCell.size), fun v => ?_⟩
  have := v.2.2.2.1 [1] rfl 1 (List.mem_singleton_self _)
  exact absurd this (by decide)

/-- The former canonicality (`CanonicalValues.instCanonicalBound`). -/
def ProductCanon (b : ProductBoundSequenceBuiltinArguments) : Prop :=
  canon b.preparedInput.items ∧ canon b.suffixArgs

/-- The former canonicality of the derived view (`canon_iterationItems`). -/
theorem productCanon_iterationItems (b : ProductBoundSequenceBuiltinArguments) :
    canon b.iterationItems = canon b.preparedInput.items :=
  canon_iterationItems b.preparedInput

/-- On the records the former producer builds, the former canonicality IS the current one. -/
theorem productCanon_toProduct (x : BoundSequenceBuiltinArguments) : ProductCanon (toProduct x) ↔ canon x := by
  cases x with
  | ordinary input controls => exact Iff.rfl
  | argumentView a => exact ⟨fun _ => trivial, fun _ => ⟨nofun, nofun⟩⟩
  | retainedSlice slice controls => exact ⟨fun c => c.2, fun c => ⟨nofun, c⟩⟩
  | pendingCandidates candidates controls => exact ⟨fun c => c.2, fun c => ⟨nofun, c⟩⟩

/-- On EVERY former record the former canonicality gives the current one of its precedence. -/
theorem productCanon_ofProduct {r : ProductBoundSequenceBuiltinArguments} (c : ProductCanon r) :
    canon (ofProduct r) := by
  rcases r with ⟨p, sa, _ | a, _ | slice, _ | cs⟩
  all_goals first
    | exact trivial
    | exact c.2
    | exact c

/-- On the well-formed records the two agree. -/
theorem productCanon_iff_of_wellFormed {r : ProductBoundSequenceBuiltinArguments} (w : WellFormed r) :
    ProductCanon r ↔ canon (ofProduct r) := by
  rw [← productCanon_toProduct, toProduct_ofProduct w]

/-- Outside them the converse fails: `contradictoryRecord` prepares a one-item sequence, which is not canonical
    and which its precedence (an argument view) never reads. -/
theorem contradictory_canon : canon (ofProduct contradictoryRecord) ∧ ¬ ProductCanon contradictoryRecord := by
  refine ⟨trivial, fun c => ?_⟩
  exact canon_seq_length (c.1 _ (List.mem_singleton_self _)) rfl

/-- The former heap shift (`HeapInsertion.shiftBound` at `b0bf7b1d`). -/
def productShiftBound (σ : Site) (b : ProductBoundSequenceBuiltinArguments) : ProductBoundSequenceBuiltinArguments :=
  { b with
    preparedInput := { b.preparedInput with items := b.preparedInput.items.map (shiftResult σ) }
    suffixArgs := b.suffixArgs.map (shiftSuffix σ)
    view? := b.view?.map σ.addr
    slice? := b.slice?.map (fun slice => slice.map σ.addr) }

/-- The former shift of the derived view (`shiftBound_iterationItems`). -/
theorem productShiftBound_iterationItems (σ : Site) (b : ProductBoundSequenceBuiltinArguments) :
    (productShiftBound σ b).iterationItems = b.iterationItems.map (shiftCounted σ) := by
  simp only [productShiftBound, ProductBoundSequenceBuiltinArguments.iterationItems, List.map_map]
  rfl

/-- The sum type's shift as it stood until 2026-12-03 (`HeapInsertion.historicalShiftBound`, frozen
    verbatim) is the former one on EVERY former record, read in the precedence. Like the former update, which
    named no pending field, it keeps a pending list's candidates. The current `HeapInsertion.shiftBound` also
    shifts them: `HeapInsertionPendingCandidates.shiftBound_ofProduct_current`. -/
theorem shiftBound_ofProduct (σ : Site) (r : ProductBoundSequenceBuiltinArguments) :
    historicalShiftBound σ (ofProduct r) = ofProduct (productShiftBound σ r) := by
  rcases r with ⟨p, sa, _ | a, _ | slice, _ | cs⟩ <;> rfl

/-- On the records the former producer builds, the former shift is the sum type's shift as it stood until
    2026-12-03 (`HeapInsertion.historicalShiftBound`); for the current one see
    `HeapInsertionPendingCandidates.toProduct_shiftBound_current`. -/
theorem toProduct_shiftBound (σ : Site) (x : BoundSequenceBuiltinArguments) :
    toProduct (historicalShiftBound σ x) = productShiftBound σ (toProduct x) := by
  cases x <;> rfl

end Contracts

end KatLang.BoundCollectionAlternatives
