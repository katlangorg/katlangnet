import KatLangArityLaws.BoundCollectionAlternatives
import KatLangArityLaws.BreakpointReplay
import KatLangArityLaws.HeapInsertionCalls
import KatLangArityLaws.CanonicalValuesTactic

open KatLang
open KatLang.BoundCollectionAlternatives (ProductBoundSequenceBuiltinArguments ProductBindOracle ProductOracle
  productBindSequenceBuiltinArguments productApplyBuiltinCountedSequence productStep productFuel productBreakAt
  ProductBoundV ProductCanon productShiftBound)

/-!
# The bound collection without a stored iteration list (ledger E-32)

`BoundSequenceBuiltinArguments` stored, beside the prepared input, the counted list a callback builtin
iterates (`iterationItems`). Every producer alternative stored exactly the counted view of the prepared
items: the empty list beside the empty items of an argument view, a retained slice and a pending list, and
`collectionValues.map (·, 1)` beside the items the preparation keeps (`prepare_items`). The list became the
derived accessor `BoundSequenceBuiltinArguments.iterationItems` (frozen as
`ProductBoundSequenceBuiltinArguments.iterationItems`; since ledger E-33 the ordinary alternative's
`PreparedSequenceBuiltinInput.iterationItems`), and the consumer's emptiness checks read the prepared items.

This module keeps the former record, producer and consumer, frozen verbatim from HEAD `8b08b2ca` (§ 1), and
relates them to the definitions that replaced them at that revision. Since ledger E-33 those definitions are
frozen in turn, as the PRODUCT record, producer and consumer of `BoundCollectionAlternatives.lean` (HEAD
`b0bf7b1d`), which relates them to the current sum type. Every statement below is the original statement with
the product layer in the place of the definitions it named: the record (`ProductBoundSequenceBuiltinArguments`),
its producer and consumer, its oracles (`ProductOracle`, the binding request answered with the product record),
its step (`productStep`), fuel evaluator (`productFuel`), breakpoint replay (`productBreakAt`) and contracts
(`ProductBoundV`, `ProductCanon`, `productShiftBound`). § 8 composes them with ledger E-33 into statements over
the current evaluator.

* § 2 ERASURE (`erase`) forgets the stored list; DERIVATION (`withIteration`) restores it as the derived view.
  A former record is `Consistent` when its list is that view. The consistent records are exactly the derived
  ones; `syntheticRecord`, a stored item beside no prepared items, is inconsistent and erases to the erasure of
  a consistent record.
* § 3 THE PRODUCER (`legacyBind_eq`): for EVERY oracle, the frozen producer is the derivation of the product
  one, outcome, error and state alike. Every record it completes with is consistent (`legacyBind_consistent`).
* § 4 THE CONSUMER (`legacyApply_eq`): for EVERY oracle and EVERY product binding answer, the frozen consumer,
  whose binding request is answered with the derived view of that answer (`translateBind`), IS the product
  consumer.
* § 5 THE FORMER STEP is the frozen producer and consumer beside the shared bodies (the product step over the
  erased oracle). It commutes with translation for every product oracle (`legacyStep_translate`). For an
  ARBITRARY former oracle it is the translation of the product step over the erased oracle whenever the
  oracle's binding answers are consistent (`legacyStep_of_consistent`); `syntheticOracle_step` exhibits an
  inconsistent oracle where it is not.
* § 6 THE FORMER EVALUATOR at every fuel (`legacyFuel_eq`) and its breakpoint replay for every predicate
  (`legacyBreakAt_eq`) are the translations of `productFuel` and `productBreakAt`:
  the outcomes, errors and states agree, including when a breakpoint stops a run.
* § 7 THE CONTRACTS: the former address, canonicality and heap-shift contracts are, for EVERY former record,
  the product ones of the erasure together with the stored list's own conjunct or component, and the product
  ones on the derived records. `IterationItemsErasureContracts.lean` checks the former consumer's
  independent contracts and its ordered continuation on arbitrary former binding answers.
* § 8 THE SUM TYPE'S EVALUATOR (ledger E-33): with `productStep_translate`, `productFuel_eq` and
  `productBreakAt_eq`, the former step, fuel evaluator and breakpoint replay are the translations, through the
  product layer, of the sum type's step, fuel evaluator and breakpoint replay as they stood until 2026-12-05
  (`HandBuiltCallbackStages.historicalEvalStep`, `historicalEvalFuel`, `historicalOpenBreakAt`:
  `legacyStep_translate_current`, `legacyFuel_current`, `legacyBreakAt_current`); every request but the binding
  one is answered by that fuel evaluator itself (`legacyFuel_other`), and the former contracts on the translation
  of a current answer are the current ones (the heap shift: the sum type's table as it stood until 2026-12-03,
  `HeapInsertion.historicalShiftBound`, which keeps a pending list's candidates; the current table also shifts
  them, `HeapInsertionPendingCandidates.legacyShiftBound_current_candidates`). The current evaluator builds the
  lazy stage for a `map` or `filter` callback without a cell, where that evaluator took an eager fallback (owner
  decision of 2026-12-05), and it checks the structure of a `map` or `filter` stage's controls when it builds
  the stage (owner decision of 2026-12-08); it has the same step over every oracle whose binding answers take no
  such fallback and pass that check (`BoundCollectionAlternatives.productStep_eq_checked`). The statements keep
  their names and meaning (ledger § Retaining frozen proof layers).

The identification of the former step's unchanged bodies with revision `8b08b2ca` is source evidence: the
change to `KatLang.lean` touches the record, its producer and its consumer only. Concrete runs are in
`IterationItemsErasureGuards.lean`.
-/

namespace KatLang.IterationItemsErasure

/-! ## 1. The former representation, frozen verbatim (HEAD `8b08b2ca`)

The record, its producer and its consumer as they stood before the stored list was removed. The copies
differ from HEAD's text only in their names (a `legacy`/`Legacy` prefix) and in the consumer's binding
request: the former oracle answered `EvalCall.bindSequenceBuiltinArguments` with the former record, so the
frozen consumer receives that answer as an explicit argument (`LegacyBindOracle`) and every other recursive
request, whose result type is unchanged, from the current oracle `rec`. The frozen producer asks no binding
request, so it runs over the current oracle as it stands. -/

structure LegacyBoundSequenceBuiltinArguments where
  preparedInput : PreparedSequenceBuiltinInput
  iterationItems : List CountedResult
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

/-- The former oracle's answer to the binding request: the former record. -/
abbrev LegacyBindOracle :=
  Builtin → SequenceBuiltinMetadata → List ResolvedArgumentAlgorithm → EvalCtx → ValEnv →
    EvalM LegacyBoundSequenceBuiltinArguments

    def legacyBindSequenceBuiltinArguments (rec : EvalRec) (b : Builtin) (metadata : SequenceBuiltinMetadata) (args : List ResolvedArgumentAlgorithm) (ctx : EvalCtx) (env : ValEnv) : EvalM LegacyBoundSequenceBuiltinArguments := do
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
              return { preparedInput := { items := [] }, iterationItems := [], suffixArgs := suffixArgs, slice? := some slice }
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
            return { preparedInput := { items := [] }, iterationItems := [], suffixArgs := [], view? := some a }
          else
            .error (Error.typeMismatch (argumentViewUnsupportedMessage (builtinDisplayName b)))
        -- A PENDING LIST bound as the collection of a lazy stage (issue #204) stays pending: the
        -- controls are demanded and validated, and no candidate is inspected.
        if let some candidates := pendingStageCandidates? b collectionValue then
          let suffixArgs <- prepareControls metadata.suffixArgs controlItems
          return { preparedInput := { items := [] }, iterationItems := [], suffixArgs := suffixArgs, pending? := some candidates }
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
          iterationItems := collectionValues.map (fun value => (value, 1))
          suffixArgs := suffixArgs
        }

    def legacyApplyBuiltinCountedSequence (rec : EvalRec) (bind : LegacyBindOracle) (b : Builtin) (metadata : SequenceBuiltinMetadata) (args : List ResolvedArgumentAlgorithm) (ctx : EvalCtx) (env : ValEnv) : EvalM CountedResult :=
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
              if bound.iterationItems.isEmpty then return makeCollectionListResult []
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
              if bound.iterationItems.isEmpty then return makeCollectionListResult []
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
              if bound.iterationItems.isEmpty then return (<- demandInitial)
              let stepAlg <-
                rec.expectPreparedSequenceBuiltinAlgorithmSuffixArg b metadata.suffixArgs preparedSuffixArgs 0
              -- The fold defers the ORIGINAL supplied cell with its written slot. An argument
              -- WITHOUT a cell (the hand-built fixture seam) has no computation to retain: it
              -- is demanded here, once, and its value supplied as produced data.
              let start : NeedSupply.Sourced <-
                match initial.need? with
                | some address => pure (address, initial.source?)
                | none => do pure ((<- readyNeed (<- demandInitial)), none)
              rec.evalReduceCounted bound.iterationItems stepAlg start ctx env
        | _ =>
            .error (builtinArityError b args.length)

/-! ## 2. Erasure and derivation -/

namespace LegacyBoundSequenceBuiltinArguments

/-- ERASURE forgets the stored list. -/
def erase (r : LegacyBoundSequenceBuiltinArguments) : ProductBoundSequenceBuiltinArguments :=
  { preparedInput := r.preparedInput, suffixArgs := r.suffixArgs, view? := r.view?, slice? := r.slice?,
    pending? := r.pending? }

/-- The former producer's invariant: the stored list IS the counted view of the prepared items. -/
def Consistent (r : LegacyBoundSequenceBuiltinArguments) : Prop :=
  r.iterationItems = r.preparedInput.items.map (fun value => (value, 1))

end LegacyBoundSequenceBuiltinArguments

open LegacyBoundSequenceBuiltinArguments

/-- DERIVATION restores the list as the product record's derived view
    (`ProductBoundSequenceBuiltinArguments.iterationItems`). -/
def withIteration (b : ProductBoundSequenceBuiltinArguments) : LegacyBoundSequenceBuiltinArguments :=
  { preparedInput := b.preparedInput, iterationItems := b.iterationItems, suffixArgs := b.suffixArgs,
    view? := b.view?, slice? := b.slice?, pending? := b.pending? }

/-- Derivation is a right inverse of erasure. -/
theorem erase_withIteration (b : ProductBoundSequenceBuiltinArguments) : (withIteration b).erase = b := by
  cases b; rfl

theorem withIteration_consistent (b : ProductBoundSequenceBuiltinArguments) : (withIteration b).Consistent := rfl

/-- The product accessor of an erased record is the counted view of its prepared items. -/
theorem erase_iterationItems (r : LegacyBoundSequenceBuiltinArguments) :
    r.erase.iterationItems = r.preparedInput.items.map (fun value => (value, 1)) := rfl

/-- The consistent former records are exactly the derived ones. -/
theorem consistent_iff_derived (r : LegacyBoundSequenceBuiltinArguments) :
    r.Consistent ↔ withIteration r.erase = r := by
  constructor
  · intro h
    cases r with
    | mk p it sa v sl pe =>
      simp only [Consistent] at h
      subst h
      rfl
  · intro h
    rw [← h]
    exact withIteration_consistent _

/-- The product accessor reads the former field EXACTLY on the consistent domain. -/
theorem iterationItems_agree_iff_consistent (r : LegacyBoundSequenceBuiltinArguments) :
    r.erase.iterationItems = r.iterationItems ↔ r.Consistent := ⟨Eq.symm, Eq.symm⟩

/-- Erasure is injective on the consistent records. -/
theorem erase_injective_on_consistent {r r' : LegacyBoundSequenceBuiltinArguments}
    (h : r.Consistent) (h' : r'.Consistent) (e : r.erase = r'.erase) : r = r' := by
  rw [← (consistent_iff_derived r).1 h, ← (consistent_iff_derived r').1 h', e]

/-- A SYNTHETIC former record that no producer alternative builds: a stored list beside no prepared
    items. -/
def syntheticRecord : LegacyBoundSequenceBuiltinArguments :=
  { preparedInput := { items := [] }, iterationItems := [(.atom 1, 1)], suffixArgs := [] }

theorem synthetic_inconsistent : ¬ syntheticRecord.Consistent := by
  intro h
  cases h

/-- It erases to the erasure of a consistent record (with an empty list), so erasure forgets the
    information only an inconsistent record carries. -/
theorem synthetic_erase :
    syntheticRecord.erase = (withIteration { preparedInput := { items := [] }, suffixArgs := [] }).erase := rfl

-- The original comparison exposes these laws under their former names.
theorem map_bind' {α β γ : Type} (f : β → γ) (x : EvalM α) (k : α → EvalM β) :
    f <$> (x >>= k) = x >>= fun a => f <$> k a :=
  BoundCollectionAlternatives.map_bind' f x k

theorem map_pure' {α β : Type} (f : α → β) (a : α) : f <$> (pure a : EvalM α) = pure (f a) :=
  BoundCollectionAlternatives.map_pure' f a

theorem error_bind' {α β : Type} (e : Error) (k : α → EvalM β) : (EvalM.error e >>= k) = EvalM.error e :=
  BoundCollectionAlternatives.error_bind' e k

theorem map_error' {α β : Type} (f : α → β) (e : Error) : f <$> (EvalM.error e : EvalM α) = EvalM.error e :=
  BoundCollectionAlternatives.map_error' f e

theorem map_incomplete {α β : Type} (f : α → β) : f <$> (EvalM.incomplete : EvalM α) = EvalM.incomplete :=
  BoundCollectionAlternatives.map_incomplete f

theorem map_bind_left {α β γ : Type} (f : α → β) (x : EvalM α) (k : β → EvalM γ) :
    ((f <$> x) >>= k) = x >>= fun a => k (f a) :=
  BoundCollectionAlternatives.map_bind_left f x k

theorem map_map' {α β γ : Type} (f : β → γ) (g : α → β) (x : EvalM α) :
    f <$> (g <$> x) = (fun a => f (g a)) <$> x :=
  BoundCollectionAlternatives.map_map' f g x

theorem id_map' {α : Type} (x : EvalM α) : (fun a => a) <$> x = x :=
  BoundCollectionAlternatives.id_map' x

theorem map_normalizeIncomplete {α β : Type} (f : α → β) (m : EvalM α) :
    f <$> m.normalizeIncomplete = (f <$> m).normalizeIncomplete :=
  BoundCollectionAlternatives.map_normalizeIncomplete f m

theorem map_runState_ok {α β : Type} {f : α → β} {x : EvalM α} {s s' : EvalState} {r : β}
    (h : (f <$> x).runState s = (.ok r, s')) : ∃ a, r = f a :=
  BoundCollectionAlternatives.map_runState_ok h

/-- Erasure undoes derivation inside a computation. -/
theorem erase_map_withIteration (x : EvalM ProductBoundSequenceBuiltinArguments) :
    erase <$> (withIteration <$> x) = x := by
  rw [map_map']
  simp only [erase_withIteration]
  exact id_map' x

/-! ## 3. The producer -/

/-- The frozen control helper IS the product one. -/
theorem legacy_prepareControls_eq (rec : EvalRec) (b : Builtin) (ctx : EvalCtx) (env : ValEnv) :
    ∀ (ds : List SequenceBuiltinSuffixArgDescriptor) (xs : List CallableCallItem),
      legacyBindSequenceBuiltinArguments.prepareControls rec b ctx env ds xs =
        BoundCollectionAlternatives.productBindSequenceBuiltinArguments.prepareControls rec b ctx env ds xs
  | [], [] => by
    unfold legacyBindSequenceBuiltinArguments.prepareControls BoundCollectionAlternatives.productBindSequenceBuiltinArguments.prepareControls
    rfl
  | [], _ :: _ => by
    unfold legacyBindSequenceBuiltinArguments.prepareControls BoundCollectionAlternatives.productBindSequenceBuiltinArguments.prepareControls
    rfl
  | _ :: _, [] => by
    unfold legacyBindSequenceBuiltinArguments.prepareControls BoundCollectionAlternatives.productBindSequenceBuiltinArguments.prepareControls
    rfl
  | d :: ds, x :: xs => by
    unfold legacyBindSequenceBuiltinArguments.prepareControls BoundCollectionAlternatives.productBindSequenceBuiltinArguments.prepareControls
    rw [legacy_prepareControls_eq rec b ctx env ds xs]
    rfl

/-- The empty policy refuses or passes the collection on unchanged. -/
theorem emptyPolicy_bind {α : Type} (b : Builtin) (metadata : SequenceBuiltinMetadata)
    (collected : CollectedSequenceBuiltinInput) (k k' : CollectedSequenceBuiltinInput → EvalM α)
    (h : k collected = k' collected) :
    (applySequenceBuiltinEmptyPolicy b metadata collected >>= k) =
      (applySequenceBuiltinEmptyPolicy b metadata collected >>= k') := by
  unfold applySequenceBuiltinEmptyPolicy
  split
  · exact h
  · split
    · rw [error_bind', error_bind']
    · exact h
  · split
    · rw [error_bind', error_bind']
    · exact h

/-- A continuation reading the prepared items reads the collected ones. -/
theorem prepare_items_bind {α : Type} (b : Builtin) (metadata : SequenceBuiltinMetadata)
    (collected : CollectedSequenceBuiltinInput) (k : PreparedSequenceBuiltinInput → List Result → EvalM α) :
    (prepareSequenceBuiltinInput b metadata collected >>= fun p => k p p.items) =
      (prepareSequenceBuiltinInput b metadata collected >>= fun p => k p collected.items) := by
  unfold prepareSequenceBuiltinInput
  simp only [EvalM.bind_assoc]
  apply emptyPolicy_bind
  split <;> simp only [EvalM.bind_assoc, EvalM.pure_bind]



/-- The ordinary alternative: the stored list is the counted view of the collected positions, which
    the preparation keeps as its items. -/
theorem ordinary_eq (rec : EvalRec) (b : Builtin) (metadata : SequenceBuiltinMetadata) (ctx : EvalCtx)
    (env : ValEnv) (cs : List CallableCallItem) (value : Result) :
    (do
      let collectionValues ← collectionPositions rec.demandNeedRecursive b value
      let preparedInput ← prepareSequenceBuiltinInput b metadata { items := collectionValues }
      let suffixArgs ← BoundCollectionAlternatives.productBindSequenceBuiltinArguments.prepareControls rec b ctx env metadata.suffixArgs cs
      pure ({ preparedInput := preparedInput,
              iterationItems := List.map (fun value => (value, 1)) collectionValues,
              suffixArgs := suffixArgs } : LegacyBoundSequenceBuiltinArguments)) =
      withIteration <$> (do
        let collectionValues ← collectionPositions rec.demandNeedRecursive b value
        let preparedInput ← prepareSequenceBuiltinInput b metadata { items := collectionValues }
        let suffixArgs ← BoundCollectionAlternatives.productBindSequenceBuiltinArguments.prepareControls rec b ctx env metadata.suffixArgs cs
        pure ({ preparedInput := preparedInput, suffixArgs := suffixArgs } : ProductBoundSequenceBuiltinArguments)) := by
  simp only [map_bind', map_pure']
  congr 1
  funext collectionValues
  let k : PreparedSequenceBuiltinInput → List Result → EvalM LegacyBoundSequenceBuiltinArguments :=
    fun p items =>
      BoundCollectionAlternatives.productBindSequenceBuiltinArguments.prepareControls rec b ctx env metadata.suffixArgs cs >>= fun suffixArgs =>
        pure { preparedInput := p, iterationItems := items.map (fun value => (value, 1)), suffixArgs := suffixArgs }
  exact (prepare_items_bind b metadata { items := collectionValues } k).symm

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
      | (rw [apply_ite (withIteration <$> ·)]
         exact ite_congr rfl (fun _ => rfl) (fun _ => (map_error' _ _).symm))
      | (by_cases hk : Builtin.keepsPendingList $b = true
         · simp only [hk, ↓reduceIte]
           rw [map_bind']
           rfl
         · simp only [hk, ↓reduceIte, Bool.false_eq_true]
           exact ordinary_eq ..)))

/-- THE PRODUCER INVARIANT, for every oracle: the frozen producer is the derivation of the product one.
    Its four alternatives are matched in turn: an argument view, a retained slice and a pending list store
    the empty list beside no prepared items, and the ordinary alternative stores the counted view of the
    collected positions, which the preparation keeps as its items (`prepare_items`). -/
theorem legacyBind_eq (rec : EvalRec) (b : Builtin) (metadata : SequenceBuiltinMetadata)
    (args : List ResolvedArgumentAlgorithm) (ctx : EvalCtx) (env : ValEnv) :
    legacyBindSequenceBuiltinArguments rec b metadata args ctx env =
      withIteration <$> productBindSequenceBuiltinArguments rec b metadata args ctx env := by
  unfold legacyBindSequenceBuiltinArguments productBindSequenceBuiltinArguments
  simp only [legacy_prepareControls_eq, error_bind']
  generalize collectSequenceCallableCallItems args = items
  rw [apply_ite (withIteration <$> ·)]
  refine ite_congr rfl (fun _ => (map_error' _ _).symm) (fun _ => ?_)
  cases items with
  | nil => exact (map_error' _ _).symm
  | cons ci cs =>
    dsimp only
    rw [apply_ite (withIteration <$> ·)]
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

/-- The preparation keeps the collected items: the empty policy refuses or passes them on, and the
    numeric check only adds a numeric view. -/
theorem prepare_items (b : Builtin) (metadata : SequenceBuiltinMetadata) (collected : CollectedSequenceBuiltinInput)
    {s s' : EvalState} {p : PreparedSequenceBuiltinInput}
    (h : (prepareSequenceBuiltinInput b metadata collected).runState s = (.ok p, s')) :
    p.items = collected.items := by
  have e := congrArg (fun m : EvalM (List Result) => m.runState s)
    (prepare_items_bind b metadata collected (fun _ items => (pure items : EvalM (List Result))))
  simp only [EvalM.bind_runState, h] at e
  injection e with e
  injection e

/-- Erasing the frozen producer's answer gives the product producer's answer, for every oracle. -/
theorem legacyBind_erase (rec : EvalRec) (b : Builtin) (metadata : SequenceBuiltinMetadata)
    (args : List ResolvedArgumentAlgorithm) (ctx : EvalCtx) (env : ValEnv) :
    erase <$> legacyBindSequenceBuiltinArguments rec b metadata args ctx env =
      productBindSequenceBuiltinArguments rec b metadata args ctx env := by
  rw [legacyBind_eq]
  exact erase_map_withIteration _

/-- Every record the frozen producer completes with, over every oracle and from every state, is consistent. -/
theorem legacyBind_consistent (rec : EvalRec) (b : Builtin) (metadata : SequenceBuiltinMetadata)
    (args : List ResolvedArgumentAlgorithm) (ctx : EvalCtx) (env : ValEnv) {s s' : EvalState}
    {r : LegacyBoundSequenceBuiltinArguments}
    (h : (legacyBindSequenceBuiltinArguments rec b metadata args ctx env).runState s = (.ok r, s')) :
    r.Consistent := by
  rw [legacyBind_eq] at h
  obtain ⟨a, rfl⟩ := map_runState_ok h
  exact withIteration_consistent a

/-! ## 4. The consumer -/

/-- THE ORACLE TRANSLATION: a product binding answer is answered to the former binding request with its derived
    view. -/
def translateBind (bind : ProductBindOracle) : LegacyBindOracle :=
  fun b metadata args ctx env => withIteration <$> bind b metadata args ctx env

/-- For EVERY oracle and EVERY product binding answer, the frozen consumer under the translation IS the product
    consumer: the same requests in the same order, outcomes, errors and states, for every builtin, every
    alternative and every empty or non-empty collection. -/
theorem legacyApply_eq (rec : EvalRec) (bind : ProductBindOracle) (b : Builtin) (metadata : SequenceBuiltinMetadata)
    (args : List ResolvedArgumentAlgorithm) (ctx : EvalCtx) (env : ValEnv) :
    legacyApplyBuiltinCountedSequence rec (translateBind bind) b metadata args ctx env =
      productApplyBuiltinCountedSequence rec bind b metadata args ctx env := by
  unfold legacyApplyBuiltinCountedSequence productApplyBuiltinCountedSequence translateBind
  rw [map_bind_left]
  congr 1
  funext bound
  obtain ⟨⟨items, numeric?⟩, suffixArgs, view?, slice?, pending?⟩ := bound
  cases items <;> rfl

/-! ## 5. The former step

The former oracle answered the binding request with the former record and every other request as now. One
former step runs the frozen producer and consumer, and every other body as the product step runs it, over the
product oracle whose binding answers are erased: no other body asks the binding request
(`EvalRec.bindSequenceBuiltinArguments` has the consumer as its one caller in `KatLang.lean`). -/

/-- A FORMER ORACLE: the binding request answered with the former record (`bind`), every other request as now
    (`other`, whose binding entry no former body reads). -/
structure LegacyOracle where
  other : EvalRec
  bind : LegacyBindOracle

/-- The product oracle a former oracle presents to an unchanged body: its binding answers erased. -/
def LegacyOracle.erased (o : LegacyOracle) : ProductOracle :=
  ⟨o.other, fun b metadata args ctx env => erase <$> o.bind b metadata args ctx env⟩

/-- ONE FORMER STEP: the frozen producer answers the binding request, the frozen consumer the collection
    request, and every other body runs as the product step runs it over the erased oracle. -/
def legacyStep (o : LegacyOracle) : LegacyOracle where
  other := fun c =>
    match c with
    | .applyBuiltinCountedSequence b metadata args ctx env =>
      legacyApplyBuiltinCountedSequence o.erased.erased o.bind b metadata args ctx env
    | c => (productStep o.erased).other c
  bind := fun b metadata args ctx env => legacyBindSequenceBuiltinArguments o.erased.erased b metadata args ctx env

/-- The TRANSLATION of a product oracle. -/
def translate (o : ProductOracle) : LegacyOracle := ⟨o.other, translateBind o.bind⟩

theorem translate_erased (o : ProductOracle) : (translate o).erased = o := by
  show (⟨o.other, fun b metadata args ctx env => erase <$> (withIteration <$> o.bind b metadata args ctx env)⟩
    : ProductOracle) = o
  congr 1
  funext b metadata args ctx env
  exact erase_map_withIteration _

/-- THE FORMER STEP COMMUTES WITH TRANSLATION, for every product oracle. -/
theorem legacyStep_translate (o : ProductOracle) : legacyStep (translate o) = translate (productStep o) := by
  have h := translate_erased o
  have other : (legacyStep (translate o)).other = (productStep o).other := by
    funext c
    cases c
    case applyBuiltinCountedSequence b metadata args ctx env =>
      show legacyApplyBuiltinCountedSequence (translate o).erased.erased (translate o).bind b metadata args ctx env = _
      rw [h]
      exact legacyApply_eq o.erased o.bind b metadata args ctx env
    all_goals (simp only [legacyStep, h])
  have bind : (legacyStep (translate o)).bind = translateBind (productStep o).bind := by
    funext b metadata args ctx env
    show legacyBindSequenceBuiltinArguments (translate o).erased.erased b metadata args ctx env = _
    rw [h]
    exact legacyBind_eq o.erased b metadata args ctx env
  show (⟨(legacyStep (translate o)).other, (legacyStep (translate o)).bind⟩ : LegacyOracle) = _
  rw [other, bind]
  rfl

/-- A former oracle is CONSISTENT when every record it completes a binding request with is consistent. -/
def LegacyOracle.Consistent (o : LegacyOracle) : Prop :=
  ∀ b metadata args ctx env s r s', (o.bind b metadata args ctx env).runState s = (.ok r, s') → r.Consistent

/-- The consistent former oracles are exactly those whose binding answers are derived from their erasure. -/
theorem LegacyOracle.consistent_iff (o : LegacyOracle) : o.Consistent ↔ o.bind = translateBind o.erased.bind := by
  constructor
  · intro h
    funext b metadata args ctx env
    apply EvalM.ext
    intro s
    show _ = (withIteration <$> (erase <$> o.bind b metadata args ctx env)).runState s
    rw [map_map']
    show _ = ((o.bind b metadata args ctx env) >>= fun a => pure (withIteration (erase a))).runState s
    rw [EvalM.bind_runState]
    rcases hr : (o.bind b metadata args ctx env).runState s with ⟨e | r, s'⟩
    · rfl
    · show _ = (Except.ok (withIteration (erase r)), s')
      rw [(consistent_iff_derived r).1 (h b metadata args ctx env s r s' hr)]
  · intro h b metadata args ctx env s r s' hr
    rw [h] at hr
    obtain ⟨a, rfl⟩ := map_runState_ok hr
    exact withIteration_consistent a

theorem translate_consistent (o : ProductOracle) : (translate o).Consistent := by
  intro b metadata args ctx env s r s' hr
  obtain ⟨a, rfl⟩ := map_runState_ok hr
  exact withIteration_consistent a

/-- A former step reads the effective oracle for recursive calls and the full former binding reply.
    The unused binding entry of either oracle's `other` field may differ. -/
theorem legacyStep_congr {o o' : LegacyOracle} (he : o.erased.erased = o'.erased.erased) (hb : o.bind = o'.bind) :
    legacyStep o = legacyStep o' := by
  simp only [legacyStep, BoundCollectionAlternatives.productStep_eq, BoundCollectionAlternatives.translate, he, hb]

/-- THE DOMAIN for an arbitrary former oracle: on a consistent one, the former step is the translation of the
    product step over the erased oracle, and so is consistent again. -/
theorem legacyStep_of_consistent (o : LegacyOracle) (h : o.Consistent) :
    legacyStep o = translate (productStep o.erased) := by
  rw [legacyStep_congr (o' := translate o.erased)
    (congrArg ProductOracle.erased (translate_erased o.erased).symm) ((o.consistent_iff).1 h),
    legacyStep_translate]

/-- An INCONSISTENT former oracle: the binding request answered with the synthetic record, every other request
    failing with `e`. -/
def syntheticOracle (e : Error) : LegacyOracle := ⟨fun _ => EvalM.error e, fun _ _ _ _ _ => pure syntheticRecord⟩

theorem syntheticOracle_inconsistent (e : Error) : ¬ (syntheticOracle e).Consistent := by
  intro h
  exact synthetic_inconsistent (h .filterBuiltin {} [] { callStack := [] } [] {} syntheticRecord {} rfl)

/-- At `filter`, the frozen consumer finds the stored item and asks for the predicate, which fails; the product
    consumer over the erased oracle finds no prepared item and returns `[]`. -/
theorem syntheticOracle_differs (e : Error) (metadata : SequenceBuiltinMetadata)
    (args : List ResolvedArgumentAlgorithm) (ctx : EvalCtx) (env : ValEnv) :
    (legacyStep (syntheticOracle e)).other (.applyBuiltinCountedSequence .filterBuiltin metadata args ctx env) ≠
      (productStep (syntheticOracle e).erased).other
        (.applyBuiltinCountedSequence .filterBuiltin metadata args ctx env) := by
  intro h
  have h' := congrArg (fun m : EvalM CountedResult => match (m.runState {}).1 with | .ok _ => true | .error _ => false) h
  exact Bool.false_ne_true h'

/-- Unrestricted step correspondence fails on this inconsistent oracle. -/
theorem syntheticOracle_step (e : Error) :
    legacyStep (syntheticOracle e) ≠ translate (productStep (syntheticOracle e).erased) := by
  intro h
  exact syntheticOracle_differs e {} [] { callStack := [] } []
    (congrArg (fun o : LegacyOracle => o.other (.applyBuiltinCountedSequence .filterBuiltin {} [] { callStack := [] } [])) h)

/-! ## 6. The former evaluator and its breakpoint replay -/

/-- The former fuel evaluator: the former step iterated, every answer normalized as `evalFuel` normalizes it. -/
def legacyFuel : Nat → LegacyOracle
  | 0 => ⟨fun _ => EvalM.incomplete, fun _ _ _ _ _ => EvalM.incomplete⟩
  | Nat.succ n =>
    ⟨fun c => ((legacyStep (legacyFuel n)).other c).normalizeIncomplete,
     fun b metadata args ctx env => ((legacyStep (legacyFuel n)).bind b metadata args ctx env).normalizeIncomplete⟩

/-- At EVERY fuel the former evaluator is the translation of the product one. -/
theorem legacyFuel_eq (n : Nat) : legacyFuel n = translate (productFuel n) := by
  induction n with
  | zero => rfl
  | succ n ih =>
    show (⟨fun c => ((legacyStep (legacyFuel n)).other c).normalizeIncomplete,
       fun b metadata args ctx env => ((legacyStep (legacyFuel n)).bind b metadata args ctx env).normalizeIncomplete⟩
       : LegacyOracle) = ⟨fun c => ((productStep (productFuel n)).other c).normalizeIncomplete,
         translateBind (productFuel (n + 1)).bind⟩
    rw [ih, legacyStep_translate]
    congr 1
    funext b metadata args ctx env
    exact (map_normalizeIncomplete _ _).symm

/-- Every request but the binding one is answered as by the sum type's evaluator as it stood until 2026-12-05
    (through the product layer, `productFuel_other`); the binding request with the derived view of its answer's
    product record. -/
theorem legacyFuel_other (n : Nat) : (legacyFuel n).other = HandBuiltCallbackStages.historicalEvalFuel n := by
  rw [legacyFuel_eq]
  exact BoundCollectionAlternatives.productFuel_other n

theorem legacyFuel_bind (n : Nat) :
    (legacyFuel n).bind =
      translateBind (BoundCollectionAlternatives.translateBind (HandBuiltCallbackStages.historicalEvalFuel n)) := by
  rw [legacyFuel_eq]
  show translateBind (productFuel n).bind = _
  rw [BoundCollectionAlternatives.productFuel_bind]

/-- The former BREAKPOINT REPLAY (`BreakpointReplay.openBreakAt`): a request `stop` matches on entry is THE
    incomplete outcome. The state is unchanged by the erasure, so the same predicate applies. -/
def legacyBreakAt (stop : EvalCall → EvalState → Bool) : Nat → LegacyOracle
  | 0 => ⟨fun _ => EvalM.incomplete, fun _ _ _ _ _ => EvalM.incomplete⟩
  | Nat.succ n =>
    ⟨fun c => (show EvalM c.Ret from do
        if stop c (← get) then EvalM.incomplete else (legacyStep (legacyBreakAt stop n)).other c).normalizeIncomplete,
     fun b metadata args ctx env => (show EvalM LegacyBoundSequenceBuiltinArguments from do
        if stop (.bindSequenceBuiltinArguments b metadata args ctx env) (← get) then EvalM.incomplete
        else (legacyStep (legacyBreakAt stop n)).bind b metadata args ctx env).normalizeIncomplete⟩

/-- For every predicate and fuel the former breakpoint replay is the translation of the product replay. -/
theorem legacyBreakAt_eq (stop : EvalCall → EvalState → Bool) (n : Nat) :
    legacyBreakAt stop n = translate (productBreakAt stop n) := by
  induction n with
  | zero => rfl
  | succ n ih =>
    rw [legacyBreakAt, ih, legacyStep_translate]
    unfold translate
    congr 1
    funext b metadata args ctx env
    show _ = withIteration <$> (show EvalM ProductBoundSequenceBuiltinArguments from do
        if stop (.bindSequenceBuiltinArguments b metadata args ctx env) (← get) then EvalM.incomplete
        else (productStep (productBreakAt stop n)).bind b metadata args ctx env).normalizeIncomplete
    rw [map_normalizeIncomplete, map_bind']
    congr 1
    dsimp only
    congr 1
    funext st
    rw [apply_ite (withIteration <$> ·), map_incomplete]
    rfl

/-! ## 7. The contracts

The proof modules stated three contracts over the former record, each with a conjunct or a component for the
stored list. Frozen as they stood at `8b08b2ca`, each is, for EVERY former record, the product contract of the
erasure (`ProductBoundV`, `ProductCanon`, `productShiftBound`: the contracts as they stood at `b0bf7b1d`)
together with that conjunct or component, and the product contract itself on the derived records. -/

section Contracts
open KatLang.AddressInvariant KatLang.HeapAddressValidity KatLang.CanonicalValues KatLang.HeapInsertion

/-- The former address contract (`AddressInvariant.BoundV`). -/
def LegacyBoundV (h : Array NeedCell) (r : LegacyBoundSequenceBuiltinArguments) : Prop :=
  RLV h r.preparedInput.items ∧ CRLV h r.iterationItems ∧ SuffixLV h r.suffixArgs ∧ OptAddr h r.view? ∧
    (∀ slice, r.slice? = some slice → ValidAddresses h slice) ∧
    (∀ candidates, r.pending? = some candidates → CandV h candidates)

theorem legacyBoundV_iff (h : Array NeedCell) (r : LegacyBoundSequenceBuiltinArguments) :
    LegacyBoundV h r ↔ ProductBoundV h r.erase ∧ CRLV h r.iterationItems :=
  ⟨fun v => ⟨⟨v.1, v.2.2.1, v.2.2.2.1, v.2.2.2.2.1, v.2.2.2.2.2⟩, v.2.1⟩,
   fun ⟨v, it⟩ => ⟨v.1, it, v.2.1, v.2.2.1, v.2.2.2.1, v.2.2.2.2⟩⟩

theorem legacyBoundV_withIteration (h : Array NeedCell) (b : ProductBoundSequenceBuiltinArguments) :
    LegacyBoundV h (withIteration b) ↔ ProductBoundV h b := by
  rw [legacyBoundV_iff, erase_withIteration]
  exact ⟨And.left, fun v => ⟨v, BoundCollectionAlternatives.ProductBoundV.iteration v⟩⟩

/-- The former constructor lemma (`BoundV.mk'`), for an ARBITRARY stored list. -/
theorem legacyBoundV_mk {h : Array NeedCell} {p : PreparedSequenceBuiltinInput} {it : List CountedResult}
    {sa : List PreparedSequenceBuiltinSuffixArg} {view : Option Nat} {slice? : Option (List Nat)}
    (v1 : RLV h p.items) (v2 : CRLV h it) (v3 : SuffixLV h sa) (v4 : OptAddr h view) (v5 : OptSliceV h slice?) :
    LegacyBoundV h { preparedInput := p, iterationItems := it, suffixArgs := sa, view? := view, slice? := slice? } :=
  (legacyBoundV_iff h _).2 ⟨BoundCollectionAlternatives.ProductBoundV.mk' v1 v3 v4 v5, v2⟩

/-- The former canonicality (`CanonicalValues.instCanonicalBound`). -/
def LegacyCanon (r : LegacyBoundSequenceBuiltinArguments) : Prop :=
  canon r.preparedInput.items ∧ canon r.iterationItems ∧ canon r.suffixArgs

theorem legacyCanon_iff (r : LegacyBoundSequenceBuiltinArguments) :
    LegacyCanon r ↔ ProductCanon r.erase ∧ canon r.iterationItems :=
  ⟨fun c => ⟨⟨c.1, c.2.2⟩, c.2.1⟩, fun ⟨c, it⟩ => ⟨c.1, it, c.2⟩⟩

theorem legacyCanon_withIteration (b : ProductBoundSequenceBuiltinArguments) :
    LegacyCanon (withIteration b) ↔ ProductCanon b := by
  rw [legacyCanon_iff, erase_withIteration]
  refine ⟨And.left, fun c => ⟨c, ?_⟩⟩
  show canon b.iterationItems
  rw [BoundCollectionAlternatives.productCanon_iterationItems]
  exact c.1

/-- The former heap shift (`HeapInsertion.shiftBound` at `8b08b2ca`). -/
def legacyShiftBound (σ : Site) (r : LegacyBoundSequenceBuiltinArguments) : LegacyBoundSequenceBuiltinArguments :=
  { r with
    preparedInput := { r.preparedInput with items := r.preparedInput.items.map (shiftResult σ) }
    iterationItems := r.iterationItems.map (shiftCounted σ)
    suffixArgs := r.suffixArgs.map (shiftSuffix σ)
    view? := r.view?.map σ.addr
    slice? := r.slice?.map (fun slice => slice.map σ.addr) }

/-- The shift commutes with erasure on EVERY former record. -/
theorem erase_legacyShiftBound (σ : Site) (r : LegacyBoundSequenceBuiltinArguments) :
    (legacyShiftBound σ r).erase = productShiftBound σ r.erase := rfl

/-- On the derived records the former shift is the derivation of the product one. -/
theorem legacyShiftBound_withIteration (σ : Site) (b : ProductBoundSequenceBuiltinArguments) :
    legacyShiftBound σ (withIteration b) = withIteration (productShiftBound σ b) := by
  simp only [legacyShiftBound, withIteration, BoundCollectionAlternatives.productShiftBound_iterationItems]
  rfl

end Contracts

/-! ## 8. The sum type's evaluator (ledger E-33)

Composed with the product layer's correspondence, the statements above relate the former representation to the
sum type's evaluator as it stood until 2026-12-05 (`HandBuiltCallbackStages.lean`): a binding answer reaches the
former consumer as the derived view of its product record (`withIteration ∘ toProduct`). The current evaluator
has the same step over every oracle whose binding answers take no eager fallback and pass the stage control
check of 2026-12-08 (`BoundCollectionAlternatives.productStep_eq_checked`). -/

/-- The former step over the translation of a current oracle is the translation of the sum type's step. -/
theorem legacyStep_translate_current (rec : EvalRec) :
    legacyStep (translate (BoundCollectionAlternatives.translate rec)) =
      translate (BoundCollectionAlternatives.translate (HandBuiltCallbackStages.historicalEvalStep rec)) := by
  rw [legacyStep_translate, BoundCollectionAlternatives.productStep_translate]

/-- At EVERY fuel the former evaluator is the translation of the sum type's fuel evaluator through the product
    layer. -/
theorem legacyFuel_current (n : Nat) :
    legacyFuel n = translate (BoundCollectionAlternatives.translate (HandBuiltCallbackStages.historicalEvalFuel n)) := by
  rw [legacyFuel_eq, BoundCollectionAlternatives.productFuel_eq]

/-- For every predicate and fuel the former breakpoint replay is the translation of the sum type's replay. -/
theorem legacyBreakAt_current (stop : EvalCall → EvalState → Bool) (n : Nat) :
    legacyBreakAt stop n =
      translate (BoundCollectionAlternatives.translate (HandBuiltCallbackStages.historicalOpenBreakAt stop n)) := by
  rw [legacyBreakAt_eq, BoundCollectionAlternatives.productBreakAt_eq]

section ContractsCurrent
open KatLang.AddressInvariant KatLang.CanonicalValues KatLang.HeapInsertion
open KatLang.BoundCollectionAlternatives (toProduct)

/-- On the former record of a current answer the former address contract IS the current one. -/
theorem legacyBoundV_current (h : Array NeedCell) (x : BoundSequenceBuiltinArguments) :
    LegacyBoundV h (withIteration (toProduct x)) ↔ BoundV h x := by
  rw [legacyBoundV_withIteration, BoundCollectionAlternatives.productBoundV_toProduct]

/-- On the former record of a current answer the former canonicality IS the current one. -/
theorem legacyCanon_current (x : BoundSequenceBuiltinArguments) :
    LegacyCanon (withIteration (toProduct x)) ↔ canon x := by
  rw [legacyCanon_withIteration, BoundCollectionAlternatives.productCanon_toProduct]

/-- On the former record of a current answer the former shift IS the sum type's shift as it stood until 2026-12-03
    (`HeapInsertion.historicalShiftBound`, frozen verbatim), which keeps a pending list's candidates; for the
    current table see `HeapInsertionPendingCandidates.legacyShiftBound_current_candidates`. -/
theorem legacyShiftBound_current (σ : Site) (x : BoundSequenceBuiltinArguments) :
    legacyShiftBound σ (withIteration (toProduct x)) = withIteration (toProduct (historicalShiftBound σ x)) := by
  rw [legacyShiftBound_withIteration, BoundCollectionAlternatives.toProduct_shiftBound]

end ContractsCurrent

end KatLang.IterationItemsErasure
