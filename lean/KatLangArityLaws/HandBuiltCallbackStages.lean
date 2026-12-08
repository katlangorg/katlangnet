import KatLangArityLaws.BreakpointReplay
import KatLangArityLaws.StageControlCheck

open KatLang KatLang.EvaluatorCore

/-!
# A callback without a cell builds the lazy stage too: the consumer before it, frozen (ledger E-33, E-18.11)

Until the owner decision of 2026-12-05 (option 2), the consumer `EvalBody.applyBuiltinCountedSequence` built a lazy
`map` or `filter` stage only over ONE supplied callback cell. Every other callback control took an EAGER
FALLBACK: a callback WITHOUT a cell (`PreparedSequenceBuiltinSuffixArg.algorithm`, the hand-built fixture seam)
and any control list the builtin's metadata does not describe. The fallback read the collection's positions (a
pending list discovered and read), returned `[]` when there were none, and otherwise read the callback through
`expectPreparedSequenceBuiltinAlgorithmSuffixArg` and ran the eager loop (`evalMapCounted`, `evalFilterCounted`)
over every item, so a failing later element or callback failed the call that built the stage. C# built its usual
stage. The consumer now reads that control through the metadata-checked accessor `LazyList.callbackCell`. The
accessor supplies the stage's callback cell — the supplied cell, or ONE fresh cell holding a cell-less callback's
algorithm as a written block in the empty context — and the consumer builds the same stage over it
(`mapCandidates`, `filterCandidates`, `mapItems`, `filterItems`): nothing is read or projected until a step runs.

* § 1 THE CONSUMER AS IT STOOD, frozen verbatim from HEAD `ba7a8ffd` (`historicalApplyBuiltinCountedSequence`), and
  the evaluator over it: the step (`historicalEvalStep`: the frozen consumer for the collection request, every
  other body as it stands), the fuel evaluator (`historicalEvalFuel`) and the breakpoint replay
  (`historicalOpenBreakAt`). The frozen E-32 and E-33 layers state their consumer, step, fuel and replay
  equalities over these.
* § 2 WHERE THEY AGREE. Every request but the collection request is answered by the same body
  (`historicalEvalStep_other`). On a binding answer that takes no eager fallback (`CellCallback`: `map` and
  `filter` over a pending list, or over an ordinary collection with items, carry ONE supplied callback cell) the
  `ba7a8ffd` consumer equals the consumer as it stood until the owner decision of 2026-12-08 (option 1), frozen
  verbatim from `aa0d9b85` in `StageControlCheck.lean` (`historicalApply_eq_current`), and over an oracle whose
  every binding answer is such the two steps are equal (`historicalEvalStep_eq_current`). Their names and meaning
  are kept (ledger § Retaining frozen proof layers). The CURRENT consumer also makes the stage control check, so it
  equals the frozen one on the answers whose controls pass that check as well (`StageControlCheck.CheckedCallback`:
  `historicalApply_eq_checked`, `historicalEvalStep_eq_checked`); an empty collection whose answer carries no
  control separates them (`checkWitness_cellCallback`, `checkWitness_consumers_differ`).
* § 3 THE CALLBACK CELL. Under the builtin's own one-callback metadata a supplied cell is the stage's callback
  cell, allocating nothing (`callbackCell_needAlgorithm`), and a callback without a cell is given ONE fresh cell
  retaining its algorithm (`callbackCell_algorithm`). A step takes this resolved control without requesting
  projection or changing state, including for aliases (`directCallback_read`). An original cell keeps the
  historical projection request (`historicalAccessor_on_original_heap`).
* § 4 WHERE THEY DIFFER (`Witness`): a hand-built `map` over one known position, under an oracle that answers its
  binding request and fails every other request. The frozen consumer reads the callback through that request and
  fails; the current one allocates the callback cell, the position's item cell and its mapped cell, and returns
  the stage (`Witness.historical_fails`, `Witness.current_builds`, `Witness.consumers_differ`).

The shared suffix accessor extends the historical one to the new private stageCallback cell role. On every heap
from the former representation it has exactly its former behavior (`historicalAccessor_on_original_heap`).
The historical consumer never creates this role. Identification of the remaining shared bodies with revision
`ba7a8ffd` and closure of the old evaluator over old cell roles are source evidence.
Behavioral runs of the hand-built stages are in `HandBuiltCallbackStagesGuards.lean`.
-/

namespace KatLang.HandBuiltCallbackStages

/-! ## 1. The consumer as it stood, frozen verbatim (HEAD `ba7a8ffd`)

The copy differs from HEAD's text only in its name. -/

    def historicalApplyBuiltinCountedSequence (rec : EvalRec) (b : Builtin) (metadata : SequenceBuiltinMetadata) (args : List ResolvedArgumentAlgorithm) (ctx : EvalCtx) (env : ValEnv) : EvalM CountedResult :=
    do
      -- ONE match over the binding's alternative (ledger E-33): an argument view and a retained
      -- collector are read by their own selective readers, a pending list by its lazy stage, and only
      -- the ordinary alternative has prepared items.
      let bound <- rec.bindSequenceBuiltinArguments b metadata args ctx env
      match bound with
      | .argumentView a => rec.evalArgumentViewBuiltin b a
      | .retainedSlice slice controls => retainedCollectorBuiltin rec.demandNeedRecursive b metadata controls slice
      -- A PENDING LIST under a lazy stage (issue #204): `take` keeps a quota of its candidates,
      -- `map` gives every candidate a mapped position and `filter` a second verdict; no candidate
      -- is inspected and no callback projected. A callback WITHOUT a cell (the hand-built fixture
      -- seam) has no computation to defer: the pending list is read and the eager loop runs.
      | .pendingCandidates candidates controls =>
        match b, controls with
        | .takeBuiltin, _ => do
            let count <-
              expectPreparedSequenceBuiltinWholeNumberSuffixArg b metadata.suffixArgs controls 0
            return (<- LazyList.takeCandidates count candidates, 1)
        | .mapBuiltin, [.needAlgorithm mapper] =>
            return (<- LazyList.mapCandidates (mapper, none) ctx env candidates, 1)
        | .filterBuiltin, [.needAlgorithm predicate] =>
            return (<- LazyList.filterCandidates (predicate, none) ctx env candidates, 1)
        | .mapBuiltin, _ => do
            let items <- LazyList.values rec.demandNeedRecursive candidates
            if items.isEmpty then return makeCollectionListResult []
            let transformAlg <-
              rec.expectPreparedSequenceBuiltinAlgorithmSuffixArg b metadata.suffixArgs controls 0
            return <- rec.evalMapCounted (items.map (fun item => (item, 1))) transformAlg ctx env
        | .filterBuiltin, _ => do
            let items <- LazyList.values rec.demandNeedRecursive candidates
            if items.isEmpty then return makeCollectionListResult []
            let predicateAlg <-
              rec.expectPreparedSequenceBuiltinAlgorithmSuffixArg b metadata.suffixArgs controls 0
            return <- rec.evalFilterCounted 0 (items.map (fun item => (item, 1))) predicateAlg ctx env
        | _, _ => .error (builtinArityError b args.length)
      | .ordinary input controls => do
        -- The values of positions an eager step needs, read in order (issue #204).
        let readPositions (items : List Result) : EvalM (List Result) :=
          items.mapM (forcePosition rec.demandNeedRecursive)
        let withPreparedItems
            (k : List Result -> EvalM CountedResult) : EvalM CountedResult :=
          k input.items
        let withPreparedNumericItems
            (k : List Int -> EvalM CountedResult) : EvalM CountedResult := do
          k (<- expectPreparedNumericItems b input)
        let withPreparedSuffixArgs
            (k : List PreparedSequenceBuiltinSuffixArg -> EvalM CountedResult) : EvalM CountedResult :=
          k controls
        match b with
        -- LAZY `filter` / `map` (issue #204): the result is a stage over the collection's
        -- positions — a pending list of candidates with one deferred verdict each, a list of
        -- deferred mapped items — and building it reads no element and projects no callback.
        -- An EMPTY collection is `[]` at once. A callback WITHOUT a cell (the hand-built fixture
        -- seam) has no computation to defer: its positions are read and the eager loop runs.
        | .filterBuiltin =>
            withPreparedSuffixArgs fun preparedSuffixArgs => do
              if input.items.isEmpty then return makeCollectionListResult []
              match preparedSuffixArgs with
              | [.needAlgorithm predicate] =>
                  pure (<- LazyList.filterItems (predicate, none) ctx env input.items, 1)
              | _ => do
                  let predicateAlg <-
                    rec.expectPreparedSequenceBuiltinAlgorithmSuffixArg b metadata.suffixArgs preparedSuffixArgs 0
                  let items <- readPositions input.items
                  rec.evalFilterCounted 0 (items.map (fun item => (item, 1))) predicateAlg ctx env
        | .mapBuiltin =>
            withPreparedSuffixArgs fun preparedSuffixArgs => do
              if input.items.isEmpty then return makeCollectionListResult []
              match preparedSuffixArgs with
              | [.needAlgorithm mapper] =>
                  pure (<- LazyList.mapItems (mapper, none) ctx env input.items, 1)
              | _ => do
                  let transformAlg <-
                    rec.expectPreparedSequenceBuiltinAlgorithmSuffixArg b metadata.suffixArgs preparedSuffixArgs 0
                  let items <- readPositions input.items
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
              if input.items.isEmpty then return (<- demandInitial)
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
              rec.evalReduceCounted input.iterationItems stepAlg start ctx env
        | _ =>
            .error (builtinArityError b args.length)

/-- THE HISTORICAL STEP: the frozen consumer answers the collection request; every other body runs as it stands. -/
def historicalEvalStep (rec : EvalRec) : EvalRec := fun c =>
  match c with
  | .applyBuiltinCountedSequence b metadata args ctx env =>
    historicalApplyBuiltinCountedSequence rec b metadata args ctx env
  | c => evalStep rec c

/-- The historical fuel evaluator: the historical step iterated, every answer normalized as `evalFuel` normalizes
    it. -/
def historicalEvalFuel : Nat → EvalRec
  | 0 => fun _ => EvalM.incomplete
  | Nat.succ n => fun c => (historicalEvalStep (historicalEvalFuel n) c).normalizeIncomplete

/-- The historical breakpoint replay: `BreakpointReplay.openBreakAt` over the historical step. -/
def historicalOpenBreakAt (stop : EvalCall → EvalState → Bool) : Nat → EvalRec
  | 0 => fun _ => EvalM.incomplete
  | Nat.succ fuel => fun call =>
      (show EvalM call.Ret from do
        if stop call (← get) then EvalM.incomplete
        else historicalEvalStep (historicalOpenBreakAt stop fuel) call).normalizeIncomplete

/-! ## 2. Where the historical and the current evaluator agree -/

/-- Every request but the collection request is answered by the same body. -/
theorem historicalEvalStep_other (rec : EvalRec) (c : EvalCall)
    (h : ∀ b metadata args ctx env, c ≠ .applyBuiltinCountedSequence b metadata args ctx env) :
    historicalEvalStep rec c = evalStep rec c := by
  cases c
  case applyBuiltinCountedSequence b metadata args ctx env => exact absurd rfl (h b metadata args ctx env)
  all_goals rfl

/-- A binding answer on which the frozen consumer takes no eager fallback: `map` and `filter` over a pending list,
    or over an ordinary collection with items, carry ONE supplied callback cell. Every other answer qualifies. -/
def CellCallback (b : Builtin) : BoundSequenceBuiltinArguments → Prop
  | .ordinary input controls =>
    (b = .mapBuiltin ∨ b = .filterBuiltin) → input.items ≠ [] → ∃ a, controls = [.needAlgorithm a]
  | .pendingCandidates _ controls => (b = .mapBuiltin ∨ b = .filterBuiltin) → ∃ a, controls = [.needAlgorithm a]
  | _ => True

/-- An oracle whose every binding answer qualifies. -/
def CellCallbacks (rec : EvalRec) : Prop :=
  ∀ b metadata args ctx env s bound s',
    (rec.bindSequenceBuiltinArguments b metadata args ctx env).runState s = (.ok bound, s') → CellCallback b bound

/-- **THE CONSUMERS AGREE** on every binding answer that takes no eager fallback: the same requests in the same
    order, the same outcomes, errors and states. The consumer this names is the one that stood until the owner
    decision of 2026-12-08 (option 1), frozen verbatim from `aa0d9b85`
    (`StageControlCheck.uncheckedApplyBuiltinCountedSequence`); the current one is `historicalApply_eq_checked`. -/
theorem historicalApply_eq_current (rec : EvalRec) (b : Builtin) (metadata : SequenceBuiltinMetadata)
    (args : List ResolvedArgumentAlgorithm) (ctx : EvalCtx) (env : ValEnv)
    (h : ∀ s bound s', (rec.bindSequenceBuiltinArguments b metadata args ctx env).runState s = (.ok bound, s') →
      CellCallback b bound) :
    historicalApplyBuiltinCountedSequence rec b metadata args ctx env =
      StageControlCheck.uncheckedApplyBuiltinCountedSequence rec b metadata args ctx env := by
  apply EvalM.ext
  intro s
  unfold historicalApplyBuiltinCountedSequence StageControlCheck.uncheckedApplyBuiltinCountedSequence
  rw [EvalM.bind_runState, EvalM.bind_runState]
  rcases hb : (rec.bindSequenceBuiltinArguments b metadata args ctx env).runState s with ⟨e | bound, s'⟩
  · rfl
  · have hc := h s bound s' hb
    cases bound with
    | argumentView a => rfl
    | retainedSlice slice controls => rfl
    | pendingCandidates cs controls =>
      cases b
      case mapBuiltin =>
        obtain ⟨a, rfl⟩ := hc (.inl rfl)
        first | rfl | simp [StageControlCheck.uncheckedStageCallback, EvalM.pure_bind]
      case filterBuiltin =>
        obtain ⟨a, rfl⟩ := hc (.inr rfl)
        first | rfl | simp [StageControlCheck.uncheckedStageCallback, EvalM.pure_bind]
      all_goals rfl
    | ordinary input controls =>
      rcases input with ⟨items, numeric⟩
      cases b
      case mapBuiltin =>
        cases items with
        | nil => rfl
        | cons x xs =>
          obtain ⟨a, rfl⟩ := hc (.inl rfl) (List.cons_ne_nil x xs)
          first | rfl | simp [StageControlCheck.uncheckedStageCallback, EvalM.pure_bind]
      case filterBuiltin =>
        cases items with
        | nil => rfl
        | cons x xs =>
          obtain ⟨a, rfl⟩ := hc (.inr rfl) (List.cons_ne_nil x xs)
          first | rfl | simp [StageControlCheck.uncheckedStageCallback, EvalM.pure_bind]
      all_goals rfl

/-- **THE STEPS AGREE** over an oracle whose every binding answer takes no eager fallback. The step this names is
    the one over the consumer frozen from `aa0d9b85` (`StageControlCheck.uncheckedEvalStep`); the current one is
    `historicalEvalStep_eq_checked`. -/
theorem historicalEvalStep_eq_current (rec : EvalRec) (h : CellCallbacks rec) :
    historicalEvalStep rec = StageControlCheck.uncheckedEvalStep rec := by
  funext c
  cases c
  case applyBuiltinCountedSequence b metadata args ctx env =>
    exact historicalApply_eq_current rec b metadata args ctx env (h b metadata args ctx env)
  all_goals rfl

/-- **THE CURRENT CONSUMER** is the frozen one on every binding answer that takes no eager fallback and whose `map`
    or `filter` controls pass the stage control check (`StageControlCheck.CheckedCallback`). -/
theorem historicalApply_eq_checked (rec : EvalRec) (b : Builtin) (metadata : SequenceBuiltinMetadata)
    (args : List ResolvedArgumentAlgorithm) (ctx : EvalCtx) (env : ValEnv)
    (h : ∀ s bound s', (rec.bindSequenceBuiltinArguments b metadata args ctx env).runState s = (.ok bound, s') →
      CellCallback b bound ∧ StageControlCheck.CheckedCallback b metadata bound) :
    historicalApplyBuiltinCountedSequence rec b metadata args ctx env =
      EvalBody.applyBuiltinCountedSequence rec b metadata args ctx env :=
  (historicalApply_eq_current rec b metadata args ctx env fun s bound s' hb => (h s bound s' hb).1).trans
    (StageControlCheck.uncheckedApply_eq_current rec b metadata args ctx env fun s bound s' hb => (h s bound s' hb).2)

/-- **THE CURRENT STEP** is the frozen one over an oracle whose every binding answer takes no eager fallback and
    passes the stage control check. -/
theorem historicalEvalStep_eq_checked (rec : EvalRec) (h : CellCallbacks rec)
    (hc : StageControlCheck.CheckedCallbacks rec) : historicalEvalStep rec = evalStep rec :=
  (historicalEvalStep_eq_current rec h).trans (StageControlCheck.uncheckedEvalStep_eq_current rec hc)

/-- The stage control check's witness answer (an EMPTY collection, no control) takes no eager fallback … -/
theorem checkWitness_cellCallback : CellCallback .mapBuiltin StageControlCheck.Witness.bound :=
  fun _ hne => absurd rfl hne

/-- … yet the frozen consumer returns `[]` on it and the current one refuses it: without the check's domain the
    frozen and the current consumer differ on a `CellCallback` answer. -/
theorem checkWitness_consumers_differ (e : Error) :
    historicalApplyBuiltinCountedSequence (StageControlCheck.Witness.oracle e) .mapBuiltin
        StageControlCheck.Witness.mapMetadata [] EvalCtx.empty [] ≠
      EvalBody.applyBuiltinCountedSequence (StageControlCheck.Witness.oracle e) .mapBuiltin
        StageControlCheck.Witness.mapMetadata [] EvalCtx.empty [] := by
  rw [historicalApply_eq_current _ _ _ _ _ _ fun s bound s' h => by
    have h' : ((Except.ok StageControlCheck.Witness.bound, s) : Except Error BoundSequenceBuiltinArguments × EvalState) =
        (.ok bound, s') := h
    injection h' with h1 _
    injection h1 with h1
    subst h1
    exact checkWitness_cellCallback]
  exact StageControlCheck.Witness.consumers_differ e

/-! ## 3. The callback cell -/

/-- Under the builtin's own one-callback metadata, a supplied cell is the stage's callback cell: nothing is
    allocated, read or projected. -/
theorem callbackCell_needAlgorithm (b : Builtin) (d : SequenceBuiltinSuffixArgDescriptor) (hd : d.kind = .algorithm)
    (a : Nat) : LazyList.callbackCell b [d] [.needAlgorithm a] 0 = pure a := by
  obtain ⟨name, kind, deferred⟩ := d
  change kind = .algorithm at hd
  subst hd
  rfl

/-- … and a callback without a cell is given ONE fresh cell holding its algorithm as a written block in the empty
    context: allocating it evaluates and projects nothing. -/
theorem callbackCell_algorithm (b : Builtin) (d : SequenceBuiltinSuffixArgDescriptor) (hd : d.kind = .algorithm)
    (alg : Algorithm) :
    LazyList.callbackCell b [d] [.algorithm alg] 0 = allocateNeedAs .stageCallback (.expression (.algorithmExpr alg) EvalCtx.empty []) := by
  obtain ⟨name, kind, deferred⟩ := d
  change kind = .algorithm at hd
  subst hd
  rfl

/-- `map` and `filter` declare one callback control. -/
theorem mapMetadata_callback : (sequenceBuiltinMetadata? .mapBuiltin).map (·.suffixArgs.map (·.kind)) = some [.algorithm] := rfl
theorem filterMetadata_callback : (sequenceBuiltinMetadata? .filterBuiltin).map (·.suffixArgs.map (·.kind)) = some [.algorithm] := rfl

/-- Frozen suffix accessor from ba7a8ffd. Original cells always go through the projection request. -/
def historicalAccessor (rec : EvalRec) (b : Builtin) (ds : List SequenceBuiltinSuffixArgDescriptor)
    (args : List PreparedSequenceBuiltinSuffixArg) (index : Nat) : EvalM Algorithm :=
  expectPreparedSequenceBuiltinSuffixArgAt b ds args index .algorithm fun descriptor arg =>
    match arg with
    | .needAlgorithm address => do
        projectInvokingSlot (invokingSlotRole b) (← rec.projectNeedCallable address)
    | .algorithm algorithm => projectInvokingSlot (invokingSlotRole b) (some algorithm)
    | _ => internalSequenceBuiltinSuffixArgMetadataError b
        s!"prepared suffix argument {index + 1} ({descriptor.name}) did not match metadata kind {sequenceBuiltinSuffixArgKindDesc .algorithm}"

/-- The shared accessor conservatively extends the frozen one on the old heap domain. The extra heap
    inspection can only choose a new branch for a control with the new role. -/
theorem historicalAccessor_on_original_heap (rec : EvalRec) (b : Builtin) (ds : List SequenceBuiltinSuffixArgDescriptor)
    (args : List PreparedSequenceBuiltinSuffixArg) (index : Nat) (s : EvalState)
    (original : ∀ (a : Nat) (c : NeedCell), s.needs[a]? = some c → c.invocation ≠ .stageCallback) :
    (EvalBody.expectPreparedSequenceBuiltinAlgorithmSuffixArg rec b ds args index).runState s =
      (historicalAccessor rec b ds args index).runState s := by
  have h (a : Nat) : s.needs[a]?.bind LazyList.directCallback? = none := by
    cases hc : s.needs[a]? with
    | none => rfl
    | some c =>
      change LazyList.directCallback? c = none
      unfold LazyList.directCallback?
      split <;> simp [original a c hc]
  unfold EvalBody.expectPreparedSequenceBuiltinAlgorithmSuffixArg historicalAccessor expectPreparedSequenceBuiltinSuffixArgAt
  by_cases hn : (ds.length != args.length) = true
  · rw [ite_eq_left hn, ite_eq_left hn]
  rw [ite_eq_right hn, ite_eq_right hn]
  cases ds.drop index with
  | nil => cases args.drop index <;> rfl
  | cons d _ =>
    cases args.drop index with
    | nil => rfl
    | cons arg _ =>
      by_cases hk : d.kind = .algorithm
      · simp only [hk, ↓reduceIte]
        cases arg <;> try rfl
        case needAlgorithm a =>
          change ((match s.needs[a]?.bind LazyList.directCallback? with
            | some alg => pure (some alg)
            | none => rec.projectNeedCallable a) >>= projectInvokingSlot (invokingSlotRole b)).runState s = _
          rw [h a] <;> rfl
      · simp only [hk, ↓reduceIte]

/-- At the first or any later step, the adapter's direct control delivers its original algorithm,
    including an alias. No projection request occurs and the state stays at the invocation site. -/
theorem directCallback_read (rec : EvalRec) (b : Builtin) (a : Nat) (alg : Algorithm) (s : EvalState)
    (hc : s.needs[a]?.bind LazyList.directCallback? = some alg) :
    (EvalBody.expectPreparedSequenceBuiltinAlgorithmSuffixArg rec b [{name := "callback"}] [.needAlgorithm a] 0).runState s =
      (.ok alg, s) := by
  change ((match s.needs[a]?.bind LazyList.directCallback? with
    | some held => pure (some held)
    | none => rec.projectNeedCallable a) >>= projectInvokingSlot (invokingSlotRole b)).runState s = _
  rw [hc] <;> rfl

/-! ## 4. Where they differ: a callback without a cell -/

namespace Witness

/-- The hand-built callback `x => x`. -/
def identity : Algorithm := alg ["x"] [] [] [.param "x"]

/-- `map`'s own metadata. -/
def mapMetadata : SequenceBuiltinMetadata := (sequenceBuiltinMetadata? .mapBuiltin).getD {}

/-- The binding answer: one known position `1` and the callback without a cell. -/
def bound : BoundSequenceBuiltinArguments := .ordinary { items := [.atom 1] } [.algorithm identity]

/-- An oracle that answers the binding request with `bound` and fails every other request with `e`. -/
def oracle (e : Error) : EvalRec := fun c =>
  match c with
  | .bindSequenceBuiltinArguments .. => (pure bound : EvalM BoundSequenceBuiltinArguments)
  | _ => EvalM.error e

/-- The frozen consumer reads the callback through its request, and fails with that request's error. -/
theorem historical_fails (e : Error) :
    ((historicalApplyBuiltinCountedSequence (oracle e) .mapBuiltin mapMetadata [] EvalCtx.empty []).runState {}).1 =
      .error e := rfl

/-- The current consumer builds the stage: the callback cell 0, the position's item cell 1 and its mapped cell 2. -/
theorem current_builds (e : Error) :
    ((EvalBody.applyBuiltinCountedSequence (oracle e) .mapBuiltin mapMetadata [] EvalCtx.empty []).runState {}).1 =
      .ok (.listValue [.deferred 2], 1) := rfl

theorem consumers_differ (e : Error) :
    historicalApplyBuiltinCountedSequence (oracle e) .mapBuiltin mapMetadata [] EvalCtx.empty [] ≠
      EvalBody.applyBuiltinCountedSequence (oracle e) .mapBuiltin mapMetadata [] EvalCtx.empty [] := by
  intro h
  have h1 := historical_fails e
  rw [h, current_builds e] at h1
  exact nomatch h1

/-- The oracle's binding answer takes the eager fallback, … -/
theorem not_cellCallback : ¬ CellCallback .mapBuiltin bound := by
  intro h
  obtain ⟨a, ha⟩ := h (.inl rfl) (List.cons_ne_nil _ _)
  exact nomatch ha

/-- … so the steps differ. -/
theorem steps_differ (e : Error) : historicalEvalStep (oracle e) ≠ evalStep (oracle e) := by
  intro h
  exact consumers_differ e
    (congrArg (fun r : EvalRec => r (.applyBuiltinCountedSequence .mapBuiltin mapMetadata [] EvalCtx.empty [])) h)

end Witness

end KatLang.HandBuiltCallbackStages
