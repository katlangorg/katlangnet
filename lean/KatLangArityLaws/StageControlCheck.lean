import KatLangArityLaws.BreakpointReplay

open KatLang KatLang.EvaluatorCore

/-!
# The stage control check: the consumer before it, frozen (ledger E-33)

Until the owner decision of 2026-12-08 (option 1), the consumer `EvalBody.applyBuiltinCountedSequence` refused a
`map` or `filter` control list its metadata does not describe only where it read the stage's callback cell through the
metadata-checked accessor `LazyList.callbackCell`, and two of its stage constructions never did. Over an EMPTY ordinary
collection it returned `[]` before reading any control. The stage adapter `LazyList.stageCallback` transferred ONE
supplied cell (`[.needAlgorithm a]`) under ANY metadata, including metadata that declares no callback slot. Once the
callback slot and control count matched, the accessor ignored the kinds of further controls. C# ran the accessor
only at the first step, when a position was demanded. Both engines now make the STAGE CONTROL CHECK
(`LazyList.checkStageCallback`, C# `CheckStageControls`) when they build the stage. An empty ordinary Lean collection
makes the check before returning. Other Lean constructions make it in `LazyList.stageCallback` before obtaining the
callback cell. A control list the metadata does not describe is refused with the internal metadata error, over an
empty collection too and for a stage that is never read, before any position is read, cell allocated or request made.

* § 1 THE CONSUMER AS IT STOOD, frozen verbatim from HEAD `aa0d9b85`: the adapter (`uncheckedStageCallback`), the
  consumer over it (`uncheckedApplyBuiltinCountedSequence`) and the step over that (`uncheckedEvalStep`: the frozen
  consumer for the collection request, every other body as it stands). The E-33 statements restated by this change
  name these.
* § 2 THE CHECK. It passes exactly the controls `StageControls` describes — as many as the descriptors, the first
  descriptor the callback slot, its control a supplied cell or a resolved algorithm, and every further control of
  its declared kind — and then is `pure ()`
  (`check_ok`). The check and the stage adapter refuse every other control list with the same error
  (`check_refused`). The check reads, allocates and requests nothing (`check_stateless`). On controls it passes, the frozen adapter is the current
  one (`stageCallback_unchecked`).
* § 3 WHERE THEY AGREE. Every request but the collection request is answered by the same body
  (`uncheckedEvalStep_other`). On every binding answer whose `map` or `filter` controls pass the check
  (`CheckedCallback`) the two consumers are equal (`uncheckedApply_eq_current`), and over an oracle whose every binding
  answer does, the two steps are (`uncheckedEvalStep_eq_current`).
* § 4 THE REFUSAL. On every other binding answer the current consumer's outcome is the check's error in the state the
  binding answer left, for every oracle (`current_refuses`): nothing is read, allocated or requested after binding.
* § 5 WHERE THEY DIFFER (`Witness`): `map` over an EMPTY collection whose binding answer carries no control. The
  frozen consumer returns `[]`, the current one refuses (`Witness.consumers_differ`, `Witness.steps_differ`). A
  supplied cell under metadata that declares no callback slot is transferred by the frozen adapter and refused by the
  current one (`Witness.adapters_differ`).

The identification of the shared bodies with revision `aa0d9b85` is source evidence. Behavioral runs, with the
diagnostics' exact texts, are in `StageControlCheckGuards.lean`.
-/

namespace KatLang.StageControlCheck

/-! ## 1. The consumer as it stood, frozen verbatim (HEAD `aa0d9b85`)

The adapter differs from HEAD's text only in its name and in qualifying `LazyList.callbackCell`; the consumer, only in
its name and in naming the frozen adapter. -/

/-- All four stage constructors use this adapter. A supplied cell transfers directly, including
    for an abstract binder answer with arbitrary metadata. Other controls use the metadata check. -/
def uncheckedStageCallback (b : Builtin) (metadata : SequenceBuiltinMetadata) :
    List PreparedSequenceBuiltinSuffixArg → EvalM Nat
  | [.needAlgorithm address] => pure address
  | controls => LazyList.callbackCell b metadata.suffixArgs controls 0

    def uncheckedApplyBuiltinCountedSequence (rec : EvalRec) (b : Builtin) (metadata : SequenceBuiltinMetadata) (args : List ResolvedArgumentAlgorithm) (ctx : EvalCtx) (env : ValEnv) : EvalM CountedResult :=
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
      -- seam) is given one (`LazyList.callbackCell`), and the same stage is built over it.
      | .pendingCandidates candidates controls =>
        match b with
        | .takeBuiltin => do
            let count <-
              expectPreparedSequenceBuiltinWholeNumberSuffixArg b metadata.suffixArgs controls 0
            return (<- LazyList.takeCandidates count candidates, 1)
        | .mapBuiltin => do
            let mapper <- uncheckedStageCallback b metadata controls
            return (<- LazyList.mapCandidates (mapper, none) ctx env candidates, 1)
        | .filterBuiltin => do
            let predicate <- uncheckedStageCallback b metadata controls
            return (<- LazyList.filterCandidates (predicate, none) ctx env candidates, 1)
        | _ => .error (builtinArityError b args.length)
      | .ordinary input controls => do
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
        -- An EMPTY collection is `[]` at once, allocating nothing. A callback WITHOUT a cell (the
        -- hand-built fixture seam) is given one (`LazyList.callbackCell`), and the same stage is
        -- built over it.
        | .filterBuiltin =>
            withPreparedSuffixArgs fun preparedSuffixArgs => do
              if input.items.isEmpty then return makeCollectionListResult []
              let predicate <- uncheckedStageCallback b metadata preparedSuffixArgs
              pure (<- LazyList.filterItems (predicate, none) ctx env input.items, 1)
        | .mapBuiltin =>
            withPreparedSuffixArgs fun preparedSuffixArgs => do
              if input.items.isEmpty then return makeCollectionListResult []
              let mapper <- uncheckedStageCallback b metadata preparedSuffixArgs
              pure (<- LazyList.mapItems (mapper, none) ctx env input.items, 1)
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

/-- THE STEP OVER IT: the frozen consumer answers the collection request; every other body runs as it stands. -/
def uncheckedEvalStep (rec : EvalRec) : EvalRec := fun c =>
  match c with
  | .applyBuiltinCountedSequence b metadata args ctx env =>
    uncheckedApplyBuiltinCountedSequence rec b metadata args ctx env
  | c => evalStep rec c

/-! ## 2. The check -/

/-- A CALLBACK CONTROL: a supplied cell, or a resolved algorithm without one. -/
def isCallbackControl : PreparedSequenceBuiltinSuffixArg → Bool
  | .needAlgorithm _ => true
  | .algorithm _ => true
  | _ => false

/-- **THE CONTROLS THE CHECK PASSES**: as many controls as descriptors, the first descriptor the callback slot
    (`.algorithm`) with a callback control, and every further control of its declared kind. -/
def StageControls (descriptors : List SequenceBuiltinSuffixArgDescriptor)
    (controls : List PreparedSequenceBuiltinSuffixArg) : Prop :=
  descriptors.length = controls.length ∧
    ∃ d ds c cs, descriptors = d :: ds ∧ controls = c :: cs ∧ d.kind = .algorithm ∧
      isCallbackControl c = true ∧ LazyList.stageControlMismatch? ds cs 1 = none

/-- The builtins' own `map` and `filter` metadata with ONE supplied cell passes the check, as does any metadata whose
    suffix is exactly one callback slot. -/
theorem stageControls_one {d : SequenceBuiltinSuffixArgDescriptor} (hd : d.kind = .algorithm)
    (c : PreparedSequenceBuiltinSuffixArg) (hc : isCallbackControl c = true) : StageControls [d] [c] :=
  ⟨rfl, d, [], c, [], rfl, rfl, hd, hc, rfl⟩

/-- **THE CHECK PASSES** the controls `StageControls` describes, as `pure ()`: no state is read or changed. -/
theorem check_ok (b : Builtin) (metadata : SequenceBuiltinMetadata) (controls : List PreparedSequenceBuiltinSuffixArg)
    (h : StageControls metadata.suffixArgs controls) : LazyList.checkStageCallback b metadata controls = pure () := by
  obtain ⟨hlen, d, ds, c, cs, hd, rfl, hk, hcb, htail⟩ := h
  unfold LazyList.checkStageCallback expectPreparedSequenceBuiltinSuffixArgAt
  rw [hd] at hlen ⊢
  rw [ite_eq_right (by simp [hlen])]
  dsimp only [List.drop]
  rw [ite_eq_left hk]
  cases c with
  | needAlgorithm _ | algorithm _ => simp only [List.tail_cons, htail]
  | value _ | wholeNumber _ | deferred _ => cases hcb

/-- **THE CHECK REFUSES** every other control list. The stage adapter returns the same error. -/
theorem check_refused (b : Builtin) (metadata : SequenceBuiltinMetadata)
    (controls : List PreparedSequenceBuiltinSuffixArg) (h : ¬ StageControls metadata.suffixArgs controls) :
    ∃ e, LazyList.checkStageCallback b metadata controls = EvalM.error e ∧
      LazyList.stageCallback b metadata controls = EvalM.error e := by
  suffices ∃ e, LazyList.checkStageCallback b metadata controls = EvalM.error e by
    obtain ⟨e, he⟩ := this
    exact ⟨e, he, by rw [LazyList.stageCallback, he]; rfl⟩
  unfold LazyList.checkStageCallback expectPreparedSequenceBuiltinSuffixArgAt
  generalize metadata.suffixArgs = ds at h ⊢
  by_cases hlen : (ds.length != controls.length) = true
  · rw [ite_eq_left hlen]
    exact ⟨_, rfl⟩
  · rw [ite_eq_right hlen]
    have hlen' : ds.length = controls.length := by simpa using hlen
    cases ds with
    | nil =>
      cases controls with
      | nil => exact ⟨_, rfl⟩
      | cons c cs => simp at hlen'
    | cons d ds' =>
      cases controls with
      | nil => simp at hlen'
      | cons c cs =>
        dsimp only [List.drop]
        by_cases hk : d.kind = .algorithm
        · rw [ite_eq_left hk]
          cases c with
          | needAlgorithm a | algorithm a =>
            cases ht : LazyList.stageControlMismatch? ds' cs 1 with
            | none => exact absurd ⟨hlen', d, ds', _, cs, rfl, rfl, hk, rfl, ht⟩ h
            | some message => exact ⟨_, by simp only [List.tail_cons, ht]; rfl⟩
          | value _ => exact ⟨_, rfl⟩
          | wholeNumber _ => exact ⟨_, rfl⟩
          | deferred _ => exact ⟨_, rfl⟩
        · rw [ite_eq_right hk]
          exact ⟨_, rfl⟩

/-- The check reads and changes no state: its outcome is the same from every state, which it leaves as it is. -/
theorem check_stateless (b : Builtin) (metadata : SequenceBuiltinMetadata)
    (controls : List PreparedSequenceBuiltinSuffixArg) :
    ∃ o, ∀ s, (LazyList.checkStageCallback b metadata controls).runState s = (o, s) := by
  by_cases h : StageControls metadata.suffixArgs controls
  · exact ⟨.ok (), fun s => by rw [check_ok b metadata controls h]; rfl⟩
  · obtain ⟨e, he, _⟩ := check_refused b metadata controls h
    exact ⟨.error e, fun s => by rw [he]; rfl⟩

/-- Under one callback slot, a supplied cell is the stage's callback cell: nothing is allocated, read or projected. -/
theorem callbackCell_one (b : Builtin) (d : SequenceBuiltinSuffixArgDescriptor) (hd : d.kind = .algorithm)
    (a : Nat) : LazyList.callbackCell b [d] [.needAlgorithm a] 0 = pure a := by
  obtain ⟨name, kind, deferred⟩ := d
  change kind = .algorithm at hd
  subst hd
  rfl

/-- … so the current adapter transfers a supplied cell wherever the metadata's suffix is that one slot. -/
theorem stageCallback_needAlgorithm (b : Builtin) (metadata : SequenceBuiltinMetadata)
    (d : SequenceBuiltinSuffixArgDescriptor) (hmd : metadata.suffixArgs = [d]) (hd : d.kind = .algorithm) (a : Nat) :
    LazyList.stageCallback b metadata [.needAlgorithm a] = pure a := by
  unfold LazyList.stageCallback
  have hshape : StageControls metadata.suffixArgs [.needAlgorithm a] := by
    rw [hmd]
    exact stageControls_one hd _ rfl
  rw [check_ok b metadata _ hshape, EvalM.pure_bind]
  rw [hmd]
  exact callbackCell_one b d hd a

/-- On controls the check passes, the frozen adapter is the current one. -/
theorem stageCallback_unchecked (b : Builtin) (metadata : SequenceBuiltinMetadata)
    (controls : List PreparedSequenceBuiltinSuffixArg) (h : StageControls metadata.suffixArgs controls) :
    uncheckedStageCallback b metadata controls = LazyList.stageCallback b metadata controls := by
  rw [LazyList.stageCallback, check_ok b metadata controls h, EvalM.pure_bind]
  obtain ⟨hlen, d, ds, c, cs, hd, rfl, hk, hcb, _⟩ := h
  cases c with
  | needAlgorithm a =>
    cases cs with
    | nil =>
      have hds : ds = [] := by
        rw [hd] at hlen
        simpa using hlen
      subst hds
      rw [hd, callbackCell_one b d hk a]
      rfl
    | cons c' cs' => rfl
  | algorithm alg => rfl
  | value _ => cases hcb
  | wholeNumber _ => cases hcb
  | deferred _ => cases hcb

/-! ## 3. Where the frozen and the current consumer agree -/

/-- The controls of a binding answer that builds a stage: an ordinary collection's or a pending list's. -/
def stageControls? : BoundSequenceBuiltinArguments → Option (List PreparedSequenceBuiltinSuffixArg)
  | .ordinary _ controls => some controls
  | .pendingCandidates _ controls => some controls
  | _ => none

/-- A binding answer whose `map` or `filter` controls pass the check. Every other answer qualifies. -/
def CheckedCallback (b : Builtin) (metadata : SequenceBuiltinMetadata) (bound : BoundSequenceBuiltinArguments) : Prop :=
  (b = .mapBuiltin ∨ b = .filterBuiltin) → ∀ controls, stageControls? bound = some controls →
    StageControls metadata.suffixArgs controls

/-- An oracle whose every binding answer qualifies. -/
def CheckedCallbacks (rec : EvalRec) : Prop :=
  ∀ b metadata args ctx env s bound s',
    (rec.bindSequenceBuiltinArguments b metadata args ctx env).runState s = (.ok bound, s') →
      CheckedCallback b metadata bound

/-- Every request but the collection request is answered by the same body. -/
theorem uncheckedEvalStep_other (rec : EvalRec) (c : EvalCall)
    (h : ∀ b metadata args ctx env, c ≠ .applyBuiltinCountedSequence b metadata args ctx env) :
    uncheckedEvalStep rec c = evalStep rec c := by
  cases c
  case applyBuiltinCountedSequence b metadata args ctx env => exact absurd rfl (h b metadata args ctx env)
  all_goals rfl

/-- **THE CONSUMERS AGREE** on every binding answer whose `map` or `filter` controls pass the check: the same requests
    in the same order, the same outcomes, errors and states. -/
theorem uncheckedApply_eq_current (rec : EvalRec) (b : Builtin) (metadata : SequenceBuiltinMetadata)
    (args : List ResolvedArgumentAlgorithm) (ctx : EvalCtx) (env : ValEnv)
    (h : ∀ s bound s', (rec.bindSequenceBuiltinArguments b metadata args ctx env).runState s = (.ok bound, s') →
      CheckedCallback b metadata bound) :
    uncheckedApplyBuiltinCountedSequence rec b metadata args ctx env =
      EvalBody.applyBuiltinCountedSequence rec b metadata args ctx env := by
  apply EvalM.ext
  intro s
  unfold uncheckedApplyBuiltinCountedSequence EvalBody.applyBuiltinCountedSequence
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
        simp only [stageCallback_unchecked .mapBuiltin metadata controls (hc (.inl rfl) controls rfl)]
      case filterBuiltin =>
        simp only [stageCallback_unchecked .filterBuiltin metadata controls (hc (.inr rfl) controls rfl)]
      all_goals rfl
    | ordinary input controls =>
      rcases input with ⟨items, numeric⟩
      cases b
      case mapBuiltin =>
        have hs := hc (.inl rfl) controls rfl
        cases items with
        | nil => simp only [check_ok .mapBuiltin metadata controls hs, EvalM.pure_bind]; rfl
        | cons x xs => simp only [stageCallback_unchecked .mapBuiltin metadata controls hs]; rfl
      case filterBuiltin =>
        have hs := hc (.inr rfl) controls rfl
        cases items with
        | nil => simp only [check_ok .filterBuiltin metadata controls hs, EvalM.pure_bind]; rfl
        | cons x xs => simp only [stageCallback_unchecked .filterBuiltin metadata controls hs]; rfl
      all_goals rfl

/-- **THE STEPS AGREE** over an oracle whose every binding answer passes the check. -/
theorem uncheckedEvalStep_eq_current (rec : EvalRec) (h : CheckedCallbacks rec) : uncheckedEvalStep rec = evalStep rec := by
  funext c
  cases c
  case applyBuiltinCountedSequence b metadata args ctx env =>
    exact uncheckedApply_eq_current rec b metadata args ctx env (h b metadata args ctx env)
  all_goals rfl

/-! ## 4. The refusal -/

/-- **THE CURRENT CONSUMER REFUSES AT CONSTRUCTION** every `map` or `filter` binding answer whose controls the check
    refuses, for every oracle: its outcome is the check's error, in the state the binding answer left. No position is
    read, no cell allocated and no request made after binding, over an empty collection too. -/
theorem current_refuses (rec : EvalRec) (b : Builtin) (metadata : SequenceBuiltinMetadata)
    (args : List ResolvedArgumentAlgorithm) (ctx : EvalCtx) (env : ValEnv) {s s' : EvalState}
    {bound : BoundSequenceBuiltinArguments} {controls : List PreparedSequenceBuiltinSuffixArg}
    (hbind : (rec.bindSequenceBuiltinArguments b metadata args ctx env).runState s = (.ok bound, s'))
    (hb : b = .mapBuiltin ∨ b = .filterBuiltin) (hcs : stageControls? bound = some controls)
    (hmal : ¬ StageControls metadata.suffixArgs controls) :
    ∃ e, LazyList.checkStageCallback b metadata controls = EvalM.error e ∧
      (EvalBody.applyBuiltinCountedSequence rec b metadata args ctx env).runState s = (.error e, s') := by
  obtain ⟨e, hce, hsc⟩ := check_refused b metadata controls hmal
  refine ⟨e, hce, ?_⟩
  unfold EvalBody.applyBuiltinCountedSequence
  rw [EvalM.bind_runState, hbind]
  cases bound with
  | argumentView _ => cases hcs
  | retainedSlice _ _ => cases hcs
  | pendingCandidates cs controls' =>
    cases hcs
    rcases hb with rfl | rfl
    · simp only [hsc]; rfl
    · simp only [hsc]; rfl
  | ordinary input controls' =>
    cases hcs
    rcases input with ⟨items, numeric⟩
    rcases hb with rfl | rfl
    · cases items with
      | nil => simp only [hce]; rfl
      | cons x xs => simp only [hsc]; rfl
    · cases items with
      | nil => simp only [hce]; rfl
      | cons x xs => simp only [hsc]; rfl

/-! ## 5. Where they differ -/

namespace Witness

/-- `map`'s own metadata: ONE callback slot. -/
def mapMetadata : SequenceBuiltinMetadata := (sequenceBuiltinMetadata? .mapBuiltin).getD {}

/-- The binding answer: an EMPTY ordinary collection, and no control. -/
def bound : BoundSequenceBuiltinArguments := .ordinary { items := [] } []

/-- An oracle that answers the binding request with `bound` and fails every other request with `e`. -/
def oracle (e : Error) : EvalRec := fun c =>
  match c with
  | .bindSequenceBuiltinArguments .. => (pure bound : EvalM BoundSequenceBuiltinArguments)
  | _ => EvalM.error e

/-- The answer's controls fail the check: `map` declares one control and the answer carries none. -/
theorem not_checked : ¬ CheckedCallback .mapBuiltin mapMetadata bound := by
  intro h
  obtain ⟨hlen, _⟩ := h (.inl rfl) [] rfl
  cases hlen

/-- The frozen consumer returns `[]` before reading any control, … -/
theorem unchecked_empty (e : Error) :
    ((uncheckedApplyBuiltinCountedSequence (oracle e) .mapBuiltin mapMetadata [] EvalCtx.empty []).runState {}).1 =
      .ok (makeCollectionListResult []) := rfl

/-- … the current one refuses: the internal metadata error, `mismatched suffix arguments`. -/
theorem current_fails (e : Error) :
    ∃ e', ((EvalBody.applyBuiltinCountedSequence (oracle e) .mapBuiltin mapMetadata [] EvalCtx.empty []).runState
      {}).1 = .error e' := ⟨_, rfl⟩

theorem consumers_differ (e : Error) :
    uncheckedApplyBuiltinCountedSequence (oracle e) .mapBuiltin mapMetadata [] EvalCtx.empty [] ≠
      EvalBody.applyBuiltinCountedSequence (oracle e) .mapBuiltin mapMetadata [] EvalCtx.empty [] := by
  intro h
  have h1 := unchecked_empty e
  obtain ⟨e', h2⟩ := current_fails e
  rw [h] at h1
  rw [h1] at h2
  exact nomatch h2

theorem steps_differ (e : Error) : uncheckedEvalStep (oracle e) ≠ evalStep (oracle e) := by
  intro h
  exact consumers_differ e
    (congrArg (fun r : EvalRec => r (.applyBuiltinCountedSequence .mapBuiltin mapMetadata [] EvalCtx.empty [])) h)

/-- Metadata that declares NO callback slot. -/
def noSlot : SequenceBuiltinMetadata := { suffixArgs := [] }

/-- The frozen adapter transfers a supplied cell under it; the current one refuses it, allocating nothing. -/
theorem adapters_differ :
    uncheckedStageCallback .mapBuiltin noSlot [.needAlgorithm 0] = pure 0 ∧
      ∃ e, LazyList.stageCallback .mapBuiltin noSlot [.needAlgorithm 0] = EvalM.error e :=
  ⟨rfl, _, rfl⟩

end Witness

end KatLang.StageControlCheck
