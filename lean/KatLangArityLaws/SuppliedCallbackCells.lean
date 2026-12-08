import KatLangArityLaws.BreakpointReplay
import KatLangArityLaws.HandBuiltCallbackStages
import KatLangArityLaws.PublicRunBridge

open KatLang KatLang.EvaluatorCore

/-!
# Supplied callback cells survive binding: the frozen consumer's step, replay and fuel forms (ledger E-33)

`HandBuiltCallbackStages.lean` freezes the collection consumer as it stood at `ba7a8ffd`, with its step, fuel evaluator
and breakpoint replay, and proves it equal to the current consumer on every binding answer that takes no eager
fallback (`CellCallback`). This module proves that the BINDER itself gives only such answers on the requests the
evaluator issues, and derives the step, replay and fuel forms of the agreement with the quantifiers they support.

* § 1 `OkPost m Q`: every SUCCESS of `m`, from EVERY entry state, satisfies `Q`. It is closed under `pure`, errors,
  `>>=`, normalization and the incomplete outcome.
* § 2–3 THE BINDER'S CONTROLS (`bind_controlsFrom`). For every oracle, builtin, metadata, argument list and context,
  from every entry state, a successful binding answer that carries controls carries ONE control per descriptor and
  control argument, in order: a callback descriptor's control is its argument's `LazyList.callbackSlot`, read without
  a request (`prepareItem_callback`), and every other descriptor's control is no callback. So a supplied callback cell
  SURVIVES binding as that same cell (`bind_suppliedCell`), and the cell-less fallback control `.algorithm` arises
  only from a control argument WITHOUT a cell (`bind_algorithm_cellless`, `bind_no_algorithm`).
* § 4 THE PROVED DOMAIN (`suppliedCallback`): a `map` or `filter` request whose metadata declares one callback and whose
  control arguments all supply cells; every other builtin's request. The builtins' own metadata meets the metadata
  half (`suppliedCallback_own`). On the domain every success of the binder is a `CellCallback` answer
  (`cellCallback_of_controlsFrom`, `bind_cellCallback`) whose controls pass the stage control check
  (`StageControlCheck.CheckedCallback`: `checkedCallback_of_controlsFrom`, `bind_checkedCallback`).
* § 5 THE ORACLES (`BinderControls`): every step over every oracle, every fuel iterate and every breakpoint replay,
  current and historical, and production answer the binding request with the binder's controls.
* § 6 THE CONSUMERS AND THE STEPS AGREE on the domain over every such oracle, from every entry state
  (`historicalApply_eq_current_of_binder`, `historicalEvalStep_eq_on`).
* § 7 The frozen consumer is an evaluator dialogue (`historicalApply_sequential`), so the historical step is monotone
  (`historicalEvalStep_monotone`) and its replay approximates its fuel evaluator (`historicalOpenBreakAt_approx`).
* § 8 THE REPLAY AND FUEL FORMS. `handBuiltStop` stops at a collection request outside the domain. With it, or with any
  breakpoint that also stops there, the historical replay IS the current one at every fuel, for every call and from
  every entry state (`replay_eq`, `replay_eq_of`). So at every fuel `n`, call `c` and entry state `s` where that replay
  COMPLETES, the historical and the current fuel evaluator give the same outcome and final state (`fuel_agree`,
  `fuel_agree_of`), at `n` and at every larger fuel (`fuel_agree_from`); in relational form, for every derivation
  that avoids the stop points (`fuel_agree_of_avoiding`). For the observed public run,
  `openRunStops expr handBuiltStop = some false` gives the same frozen and current run at `initialFuel`
  (`publicRun_agree`).
* § 8 also proves closure of the source request domain (`evalStep_congr_source`, `source_avoiding`). The two fuel
  evaluators agree at EVERY fuel, including exhaustion, from every entry state on that domain (`sourceFuel_agree`).
  Every public root enters the domain (`sourceRoot_agree`). For every received program and root-row facts the public
  runs over the two fuel evaluators are the same computation (`publicRun_fuel_agree`), as are the public replays over
  any shared breakpoint (`source_replay_agree`, `publicRun_replay_agree`).
* § 8 REACHABILITY. Every request that a source request reaches lies in the domain, at every fuel (exhaustion
  included) and from every entry state (`source_entries`). So does every request of every public run
  (`public_run_entries`; `public_entries` for the observed roots). This includes a request issued at the fuel cutoff,
  because each entered body's dialogue asks only requests in the domain. Each `map` or `filter` request of the sequence
  consumer or the binder among them declares one callback and supplies a cell for every control argument
  (`source_mapFilter_entry`). So `handBuiltStop` changes no source run (`handReplay_eq_fuel`), and the observation's
  premise holds for every program it accepts (`openRunStops_handBuilt`, `publicRun_agree_of_root`).
* § 8 PRODUCTION. No equation of production evaluators is claimed: the repository has no frozen one. The production
  bridge relates current production to the frozen FUEL evaluator (`source_production_iff`). The current public run
  `runResultM` completes with an answer exactly when the frozen fuel public run completes with it at some fuel
  (`runResultM_iff_historical`, `runResultM_incomplete_iff_historical`).
* § 9 FORGED CONTROLS, kept apart (`Forged`). `HandBuiltCallbackStages.Witness`'s oracle does not bind with the binder
  (`Forged.witness_not_binderControls`). A control argument without a cell leaves the domain, and the binder itself
  carries it as `.algorithm` (`Forged.handBuilt_outside`, `Forged.handBuilt_dispatch_outside`,
  `Forged.bind_handBuilt`). Forged two-callback metadata with every cell supplied gives a binder-shaped answer outside
  the domain on which the consumers differ (`Forged.consumers_differ`).
* § 10 measures the cells built over a supplied empty pending list (`EmptyPending`) and checks callback demand.

The comparison is with the frozen fuel evaluator. The repository has no frozen historical production evaluator.
E-18.11 records the separate heap-insertion proof for the ordinary collection consumer.
Behavioral runs are in `SuppliedCallbackCellsGuards.lean`.
-/

namespace KatLang.SuppliedCallbackCells

open HandBuiltCallbackStages BreakpointReplay

/-! ## 1. Successes from every entry state -/

/-- Every SUCCESS of `m`, from EVERY entry state, satisfies `Q`. -/
def OkPost {α : Type} (m : EvalM α) (Q : α → Prop) : Prop :=
  ∀ s a s', m.runState s = (.ok a, s') → Q a

theorem OkPost.pure {α : Type} {Q : α → Prop} {a : α} (h : Q a) : OkPost (Pure.pure a : EvalM α) Q := by
  intro s a' s' hr
  change ((Except.ok a, s) : Except Error α × EvalState) = (.ok a', s') at hr
  cases hr
  exact h

theorem OkPost.error {α : Type} {Q : α → Prop} (e : Error) : OkPost (EvalM.error e : EvalM α) Q := by
  intro s a s' hr
  change ((Except.error e, s) : Except Error α × EvalState) = (.ok a, s') at hr
  cases hr

theorem OkPost.bind {α β : Type} {m : EvalM α} {k : α → EvalM β} {R : α → Prop} {Q : β → Prop}
    (hm : OkPost m R) (hk : ∀ a, R a → OkPost (k a) Q) : OkPost (m >>= k) Q := by
  intro s b s'' hr
  rw [EvalM.bind_runState] at hr
  revert hr
  rcases hms : m.runState s with ⟨_ | a, s'⟩
  · intro hr
    cases hr
  · intro hr
    exact hk a (hm s a s' hms) s' b s'' hr

theorem OkPost.error_bind {α β : Type} {Q : β → Prop} (e : Error) (k : α → EvalM β) :
    OkPost (EvalM.error e >>= k) Q :=
  OkPost.bind (R := fun _ => False) (OkPost.error e) (fun _ h => h.elim)

theorem OkPost.any {α : Type} (m : EvalM α) : OkPost m (fun _ => True) := fun _ _ _ _ => trivial

theorem OkPost.weaken {α : Type} {m : EvalM α} {Q Q' : α → Prop} (h : OkPost m Q) (hq : ∀ a, Q a → Q' a) :
    OkPost m Q' :=
  fun s a s' hr => hq a (h s a s' hr)

theorem OkPost.normalizeIncomplete {α : Type} {m : EvalM α} {Q : α → Prop} (h : OkPost m Q) :
    OkPost m.normalizeIncomplete Q := by
  intro s a s' hr
  by_cases hc : (m.runState s).1 = .error .fuelExhausted
  · rw [normalize_of_incomplete m s hc] at hr
    cases hr
  · rw [normalize_of_complete m s hc] at hr
    exact h s a s' hr

theorem OkPost.incomplete {α : Type} {Q : α → Prop} : OkPost (EvalM.incomplete : EvalM α) Q := by
  intro s a s' hr
  cases hr

/-! ## 2. The controls binding prepares -/

/-- The call item binding wraps an argument in (`collectSequenceCallableCallItems`). -/
def callItem (arg : ResolvedArgumentAlgorithm) : CallableCallItem :=
  { algorithm? := some arg.algorithm, source? := arg.source?, need? := arg.need? }

theorem collectSequenceCallableCallItems_eq (args : List ResolvedArgumentAlgorithm) :
    collectSequenceCallableCallItems args = args.map callItem := rfl

/-- A prepared control that is no callback: a demanded value, a whole number or a deferred call item. -/
def ValueControl : PreparedSequenceBuiltinSuffixArg → Prop
  | .value _ | .wholeNumber _ | .deferred _ => True
  | _ => False

/-- The control binding prepares under one descriptor for one argument: a CALLBACK descriptor's control is the
    argument's `LazyList.callbackSlot` (its supplied cell, or the algorithm of an argument without a cell), and every
    other descriptor's control is no callback. -/
def ControlFrom (d : SequenceBuiltinSuffixArgDescriptor) (arg : ResolvedArgumentAlgorithm)
    (c : PreparedSequenceBuiltinSuffixArg) : Prop :=
  match d.kind with
  | .algorithm => c = LazyList.callbackSlot arg
  | _ => ValueControl c

/-- The controls binding prepares: one per descriptor and argument, in order. -/
def PreparedFrom : List SequenceBuiltinSuffixArgDescriptor → List ResolvedArgumentAlgorithm →
    List PreparedSequenceBuiltinSuffixArg → Prop
  | [], [], [] => True
  | d :: ds, arg :: args, c :: cs => ControlFrom d arg c ∧ PreparedFrom ds args cs
  | _, _, _ => False

/-- The controls a binding alternative carries: every alternative but an argument view carries the controls binding
    prepared for the descriptors `ds` and the control arguments `args`. -/
def ControlsFrom (ds : List SequenceBuiltinSuffixArgDescriptor) (args : List ResolvedArgumentAlgorithm) :
    BoundSequenceBuiltinArguments → Prop
  | .ordinary _ cs | .retainedSlice _ cs | .pendingCandidates _ cs => PreparedFrom ds args cs
  | .argumentView _ => True

/-- A callback descriptor prepares the argument's `callbackSlot`: nothing is read. -/
theorem prepareItem_callback (b : Builtin) (d : SequenceBuiltinSuffixArgDescriptor) (hd : d.kind = .algorithm)
    (arg : ResolvedArgumentAlgorithm) :
    prepareSequenceBuiltinSuffixArgItem b d (callItem arg) = pure (LazyList.callbackSlot arg) := by
  obtain ⟨name, kind, deferred⟩ := d
  change kind = .algorithm at hd
  subst hd
  cases h : arg.need? <;> simp only [prepareSequenceBuiltinSuffixArgItem, callItem, LazyList.callbackSlot, h]

/-- Every other descriptor prepares no callback, whatever its item. -/
theorem prepareItem_value (b : Builtin) (d : SequenceBuiltinSuffixArgDescriptor) (hd : d.kind ≠ .algorithm)
    (item : CallableCallItem) : OkPost (prepareSequenceBuiltinSuffixArgItem b d item) ValueControl := by
  obtain ⟨name, kind, deferred⟩ := d
  cases kind with
  | algorithm => exact absurd rfl hd
  | value =>
    unfold prepareSequenceBuiltinSuffixArgItem
    dsimp only
    split
    · exact OkPost.pure trivial
    · exact OkPost.bind (OkPost.any _) (fun _ _ => OkPost.pure trivial)
  | wholeNumber =>
    unfold prepareSequenceBuiltinSuffixArgItem
    dsimp only
    repeat' (first | exact OkPost.pure trivial | exact OkPost.error _ | split)

/-- THE BINDER'S CONTROLS: for every oracle and every descriptor list, each success prepares one control per
    descriptor and argument, a callback descriptor's control being its argument's `callbackSlot`. -/
theorem prepareControls_okPost (rec : EvalRec) (b : Builtin) (ctx : EvalCtx) (env : ValEnv) :
    ∀ (ds : List SequenceBuiltinSuffixArgDescriptor) (args : List ResolvedArgumentAlgorithm),
      OkPost (EvalBody.bindSequenceBuiltinArguments.prepareControls rec b ctx env ds (args.map callItem))
        (PreparedFrom ds args)
  | [], [] => by
    unfold EvalBody.bindSequenceBuiltinArguments.prepareControls
    exact OkPost.pure trivial
  | [], _ :: _ => by
    unfold EvalBody.bindSequenceBuiltinArguments.prepareControls
    exact OkPost.error _
  | _ :: _, [] => by
    unfold EvalBody.bindSequenceBuiltinArguments.prepareControls
    exact OkPost.error _
  | d :: ds, arg :: args => by
    have ih := prepareControls_okPost rec b ctx env ds args
    rw [List.map_cons]
    unfold EvalBody.bindSequenceBuiltinArguments.prepareControls
    obtain ⟨name, kind, deferred⟩ := d
    cases kind with
    | algorithm =>
      dsimp only
      rw [EvalM.pure_bind, prepareItem_callback b _ rfl arg, EvalM.pure_bind]
      exact OkPost.bind ih (fun cs hcs => OkPost.pure ⟨rfl, hcs⟩)
    | value =>
      dsimp only
      split
      all_goals
        refine OkPost.bind (OkPost.any _) (fun item _ => ?_)
        exact OkPost.bind (prepareItem_value b _ (by intro h; cases h) item)
          (fun c hc => OkPost.bind ih (fun cs hcs => OkPost.pure ⟨hc, hcs⟩))
    | wholeNumber =>
      dsimp only
      split
      all_goals
        refine OkPost.bind (OkPost.any _) (fun item _ => ?_)
        exact OkPost.bind (prepareItem_value b _ (by intro h; cases h) item)
          (fun c hc => OkPost.bind ih (fun cs hcs => OkPost.pure ⟨hc, hcs⟩))

/-- **THE BINDING'S CONTROLS, EXACTLY**, for every oracle, builtin, metadata, argument list and context, from every
    entry state: every successful binding answer other than an argument view carries one control per descriptor of
    `metadata`, in order, for the control arguments (`args.tail`). A callback descriptor's control is its argument's
    `LazyList.callbackSlot`: a supplied cell is carried as that same cell (`.needAlgorithm`), and only an argument
    WITHOUT a cell is carried as its algorithm (`.algorithm`). Every other descriptor's control is no callback. -/
theorem bind_controlsFrom (rec : EvalRec) (b : Builtin) (metadata : SequenceBuiltinMetadata)
    (args : List ResolvedArgumentAlgorithm) (ctx : EvalCtx) (env : ValEnv) :
    OkPost (EvalBody.bindSequenceBuiltinArguments rec b metadata args ctx env)
      (ControlsFrom metadata.suffixArgs args.tail) := by
  unfold EvalBody.bindSequenceBuiltinArguments
  rw [collectSequenceCallableCallItems_eq]
  cases args with
  | nil =>
    dsimp only
    repeat' (first | exact OkPost.error _ | exact OkPost.error_bind _ _ | split)
  | cons arg rest =>
    have hpc := prepareControls_okPost rec b ctx env metadata.suffixArgs rest
    simp only [List.map_cons, List.tail_cons]
    repeat' (first
      | exact OkPost.error _
      | exact OkPost.error_bind _ _
      | exact OkPost.bind hpc (fun cs hcs => OkPost.pure hcs)
      | exact OkPost.pure trivial
      | (refine OkPost.bind (OkPost.any _) (fun _ _ => ?_))
      | split
      | (dsimp only; done))

/-! ## 3. Supplied cells survive binding -/

/-- The controls a binding alternative carries (`none` for an argument view, which carries none). -/
def controls? : BoundSequenceBuiltinArguments → Option (List PreparedSequenceBuiltinSuffixArg)
  | .ordinary _ cs | .retainedSlice _ cs | .pendingCandidates _ cs => some cs
  | .argumentView _ => none

theorem controlsFrom_controls {ds : List SequenceBuiltinSuffixArgDescriptor} {args : List ResolvedArgumentAlgorithm}
    {bound : BoundSequenceBuiltinArguments} (h : ControlsFrom ds args bound) :
    ∀ cs, controls? bound = some cs → PreparedFrom ds args cs := by
  intro cs hc
  cases bound <;> simp only [controls?, Option.some.injEq, reduceCtorEq] at hc <;> subst hc <;> exact h

/-- A callback descriptor's control for an argument WITH a cell is that same cell. -/
theorem controlFrom_cell {d : SequenceBuiltinSuffixArgDescriptor} {arg : ResolvedArgumentAlgorithm}
    {c : PreparedSequenceBuiltinSuffixArg} (h : ControlFrom d arg c) (hd : d.kind = .algorithm) {a : Nat}
    (ha : arg.need? = some a) : c = .needAlgorithm a := by
  unfold ControlFrom at h
  rw [hd] at h
  rw [h]
  unfold LazyList.callbackSlot
  rw [ha]

/-- A `.algorithm` control is prepared ONLY for an argument WITHOUT a cell under a callback descriptor, and it
    carries that argument's algorithm. -/
theorem controlFrom_algorithm {d : SequenceBuiltinSuffixArgDescriptor} {arg : ResolvedArgumentAlgorithm}
    {alg : Algorithm} (h : ControlFrom d arg (.algorithm alg)) :
    d.kind = .algorithm ∧ arg.need? = none ∧ arg.algorithm = alg := by
  unfold ControlFrom at h
  cases hk : d.kind <;> rw [hk] at h
  · refine ⟨rfl, ?_⟩
    unfold LazyList.callbackSlot at h
    cases hn : arg.need? <;> rw [hn] at h
    · cases h
      exact ⟨rfl, rfl⟩
    · cases h
  all_goals exact h.elim

/-- **SUPPLIED CELLS SURVIVE**, position by position: at every callback descriptor whose argument has a cell, the
    prepared control is THAT cell. -/
theorem PreparedFrom.cell : ∀ {ds : List SequenceBuiltinSuffixArgDescriptor} {args : List ResolvedArgumentAlgorithm}
    {cs : List PreparedSequenceBuiltinSuffixArg}, PreparedFrom ds args cs →
    ∀ (i : Nat) (d : SequenceBuiltinSuffixArgDescriptor) (arg : ResolvedArgumentAlgorithm) (a : Nat),
      ds[i]? = some d → d.kind = .algorithm → args[i]? = some arg → arg.need? = some a →
      cs[i]? = some (.needAlgorithm a)
  | [], _, _, _, i, _, _, _, hd, _, _, _ => by simp at hd
  | _ :: _, [], cs, h, _, _, _, _, _, _, _, _ => by cases cs <;> exact False.elim h
  | _ :: _, _ :: _, [], h, _, _, _, _, _, _, _, _ => False.elim h
  | d :: ds, arg :: args, c :: cs, ⟨hc, h⟩, i, d', arg', a, hd, hk, harg, hn => by
    cases i with
    | zero =>
      simp only [List.getElem?_cons_zero, Option.some.injEq] at hd harg ⊢
      subst hd
      subst harg
      exact controlFrom_cell hc hk hn
    | succ i =>
      simp only [List.getElem?_cons_succ] at hd harg ⊢
      exact PreparedFrom.cell h i d' arg' a hd hk harg hn

/-- **NO CELL-LESS FALLBACK CONTROL** but from a cell-less argument: a `.algorithm` control at a position is prepared
    only under a callback descriptor for an argument WITHOUT a cell, and carries its algorithm. -/
theorem PreparedFrom.algorithm : ∀ {ds : List SequenceBuiltinSuffixArgDescriptor}
    {args : List ResolvedArgumentAlgorithm} {cs : List PreparedSequenceBuiltinSuffixArg}, PreparedFrom ds args cs →
    ∀ (i : Nat) (alg : Algorithm), cs[i]? = some (.algorithm alg) →
      ∃ d arg, ds[i]? = some d ∧ d.kind = .algorithm ∧ args[i]? = some arg ∧ arg.need? = none ∧ arg.algorithm = alg
  | [], [], [], _, i, _, hc => by simp at hc
  | [], [], _ :: _, h, _, _, _ => False.elim h
  | [], _ :: _, cs, h, _, _, _ => by cases cs <;> exact False.elim h
  | _ :: _, [], cs, h, _, _, _ => by cases cs <;> exact False.elim h
  | _ :: _, _ :: _, [], h, _, _, _ => False.elim h
  | d :: ds, arg :: args, c :: cs, ⟨hc, h⟩, i, alg, hi => by
    cases i with
    | zero =>
      simp only [List.getElem?_cons_zero, Option.some.injEq] at hi
      subst hi
      obtain ⟨hk, hn, ha⟩ := controlFrom_algorithm hc
      exact ⟨d, arg, rfl, hk, rfl, hn, ha⟩
    | succ i =>
      simp only [List.getElem?_cons_succ] at hi ⊢
      exact PreparedFrom.algorithm h i alg hi

/-- **THE BINDER KEEPS EVERY SUPPLIED CALLBACK CELL**, for every oracle, builtin, metadata, argument list and context,
    from every entry state: in every successful binding answer that carries controls, the control at a callback
    descriptor whose control argument (`args.tail`) has a cell is THAT cell. -/
theorem bind_suppliedCell (rec : EvalRec) (b : Builtin) (metadata : SequenceBuiltinMetadata)
    (args : List ResolvedArgumentAlgorithm) (ctx : EvalCtx) (env : ValEnv) :
    OkPost (EvalBody.bindSequenceBuiltinArguments rec b metadata args ctx env) fun bound =>
      ∀ cs, controls? bound = some cs →
        ∀ (i : Nat) (d : SequenceBuiltinSuffixArgDescriptor) (arg : ResolvedArgumentAlgorithm) (a : Nat),
          metadata.suffixArgs[i]? = some d → d.kind = .algorithm → args.tail[i]? = some arg →
          arg.need? = some a → cs[i]? = some (.needAlgorithm a) :=
  (bind_controlsFrom rec b metadata args ctx env).weaken fun _ h cs hc =>
    PreparedFrom.cell (controlsFrom_controls h cs hc)

/-- **… AND REACHES THE CELL-LESS FALLBACK ONLY FROM A CELL-LESS ARGUMENT**: a `.algorithm` control in a successful
    binding answer stands at a callback descriptor whose control argument has NO cell, and carries its algorithm. -/
theorem bind_algorithm_cellless (rec : EvalRec) (b : Builtin) (metadata : SequenceBuiltinMetadata)
    (args : List ResolvedArgumentAlgorithm) (ctx : EvalCtx) (env : ValEnv) :
    OkPost (EvalBody.bindSequenceBuiltinArguments rec b metadata args ctx env) fun bound =>
      ∀ cs, controls? bound = some cs → ∀ (i : Nat) (alg : Algorithm), cs[i]? = some (.algorithm alg) →
        ∃ (d : SequenceBuiltinSuffixArgDescriptor) (arg : ResolvedArgumentAlgorithm), metadata.suffixArgs[i]? = some d ∧
          d.kind = .algorithm ∧ args.tail[i]? = some arg ∧ arg.need? = none ∧ arg.algorithm = alg :=
  (bind_controlsFrom rec b metadata args ctx env).weaken fun _ h cs hc =>
    PreparedFrom.algorithm (controlsFrom_controls h cs hc)

/-- When every control argument has a cell, no successful binding answer carries a `.algorithm` control. -/
theorem bind_no_algorithm (rec : EvalRec) (b : Builtin) (metadata : SequenceBuiltinMetadata)
    (args : List ResolvedArgumentAlgorithm) (ctx : EvalCtx) (env : ValEnv)
    (hcells : ∀ arg ∈ args.tail, arg.need?.isSome = true) :
    OkPost (EvalBody.bindSequenceBuiltinArguments rec b metadata args ctx env) fun bound =>
      ∀ cs, controls? bound = some cs → ∀ alg, PreparedSequenceBuiltinSuffixArg.algorithm alg ∉ cs :=
  (bind_algorithm_cellless rec b metadata args ctx env).weaken fun _ h cs hc alg hmem => by
    obtain ⟨i, hi, hci⟩ := List.getElem_of_mem hmem
    obtain ⟨_, arg, _, _, harg, hn, _⟩ := h cs hc i alg (by rw [List.getElem?_eq_getElem hi, hci])
    have := hcells arg (List.mem_of_getElem? harg)
    rw [hn] at this
    cases this

/-! ## 4. The proved domain, and `CellCallback` -/

/-- **THE PROVED DOMAIN** of one collection request: a `map` or `filter` request whose metadata declares ONE callback
    as its entire suffix and whose every control argument supplies a cell; every other builtin's request.
    The closure proof for source entries is in § 8. -/
def suppliedCallback (b : Builtin) (metadata : SequenceBuiltinMetadata) (args : List ResolvedArgumentAlgorithm) : Bool :=
  match b with
  | .mapBuiltin | .filterBuiltin =>
    decide (metadata.suffixArgs.map (·.kind) = [.algorithm]) && args.tail.all (fun arg => arg.need?.isSome)
  | _ => true

/-- `map`'s and `filter`'s own metadata satisfy the metadata half of the domain, so a request with the builtin's own
    metadata is in the domain exactly when its control arguments supply cells. -/
theorem suppliedCallback_own (b : Builtin) (metadata : SequenceBuiltinMetadata)
    (hm : sequenceBuiltinMetadata? b = some metadata) (args : List ResolvedArgumentAlgorithm)
    (hcells : ∀ arg ∈ args.tail, arg.need?.isSome = true) : suppliedCallback b metadata args = true := by
  have hall : args.tail.all (fun arg => arg.need?.isSome) = true := List.all_eq_true.mpr hcells
  cases b <;> simp only [suppliedCallback]
  case mapBuiltin =>
    have h := mapMetadata_callback
    rw [hm] at h
    simp only [Option.map_some, Option.some.injEq] at h
    simp [h, hall]
  case filterBuiltin =>
    have h := filterMetadata_callback
    rw [hm] at h
    simp only [Option.map_some, Option.some.injEq] at h
    simp [h, hall]

/-- One descriptor list declaring ONE callback. -/
theorem oneCallback {ds : List SequenceBuiltinSuffixArgDescriptor} (h : ds.map (·.kind) = [.algorithm]) :
    ∃ d, ds = [d] ∧ d.kind = .algorithm := by
  cases ds with
  | nil => simp at h
  | cons d rest =>
    cases rest with
    | nil =>
      simp only [List.map_cons, List.map_nil, List.cons.injEq, and_true] at h
      exact ⟨d, rfl, h⟩
    | cons _ _ => simp at h

/-- Under one callback descriptor the prepared controls are ONE control for ONE argument. -/
theorem PreparedFrom.single {d : SequenceBuiltinSuffixArgDescriptor} :
    ∀ {args : List ResolvedArgumentAlgorithm} {cs : List PreparedSequenceBuiltinSuffixArg},
      PreparedFrom [d] args cs → ∃ arg c, args = [arg] ∧ cs = [c] ∧ ControlFrom d arg c
  | [arg], [c], ⟨hc, _⟩ => ⟨arg, c, rfl, rfl, hc⟩
  | [], cs, h => by cases cs <;> exact False.elim h
  | _ :: _, [], h => False.elim h
  | _ :: _ :: _, [_], ⟨_, h⟩ => False.elim h
  | [_], _ :: _ :: _, ⟨_, h⟩ => False.elim h
  | _ :: _ :: _, _ :: _ :: _, ⟨_, h⟩ => False.elim h

/-- **IN THE DOMAIN THE BINDER'S CONTROLS TAKE NO EAGER FALLBACK**: a binding answer carrying the controls binding
    prepares (`ControlsFrom`) for a request in the domain is a `CellCallback` answer: a `map` or `filter` answer over a
    pending list, or over an ordinary collection, carries ONE supplied callback cell. -/
theorem cellCallback_of_controlsFrom {b : Builtin} {metadata : SequenceBuiltinMetadata}
    {args : List ResolvedArgumentAlgorithm} {bound : BoundSequenceBuiltinArguments}
    (hd : suppliedCallback b metadata args = true) (hc : ControlsFrom metadata.suffixArgs args.tail bound) :
    CellCallback b bound := by
  have key : (b = .mapBuiltin ∨ b = .filterBuiltin) → ∀ cs, PreparedFrom metadata.suffixArgs args.tail cs →
      ∃ a, cs = [.needAlgorithm a] := by
    intro hb cs hp
    have hd' : decide (metadata.suffixArgs.map (·.kind) = [.algorithm]) = true ∧
        args.tail.all (fun arg => arg.need?.isSome) = true := by
      rcases hb with rfl | rfl <;> simpa [suppliedCallback] using hd
    obtain ⟨d, hds, hk⟩ := oneCallback (of_decide_eq_true hd'.1)
    rw [hds] at hp
    obtain ⟨arg, c, htail, rfl, hcf⟩ := PreparedFrom.single hp
    have hcell : arg.need?.isSome = true :=
      List.all_eq_true.mp hd'.2 arg (by rw [htail]; exact List.mem_singleton_self arg)
    obtain ⟨a, ha⟩ := Option.isSome_iff_exists.mp hcell
    exact ⟨a, by rw [controlFrom_cell hcf hk ha]⟩
  cases bound with
  | ordinary input cs => exact fun hb _ => key hb cs hc
  | pendingCandidates cands cs => exact fun hb => key hb cs hc
  | retainedSlice _ _ => trivial
  | argumentView _ => trivial

/-- The binder's every success on a request in the domain is a `CellCallback` answer, for every oracle and from every
    entry state. -/
theorem bind_cellCallback (rec : EvalRec) (b : Builtin) (metadata : SequenceBuiltinMetadata)
    (args : List ResolvedArgumentAlgorithm) (ctx : EvalCtx) (env : ValEnv) (hd : suppliedCallback b metadata args = true) :
    OkPost (EvalBody.bindSequenceBuiltinArguments rec b metadata args ctx env) (CellCallback b) :=
  (bind_controlsFrom rec b metadata args ctx env).weaken fun _ h => cellCallback_of_controlsFrom hd h

/-- **IN THE DOMAIN THE BINDER'S CONTROLS PASS THE STAGE CONTROL CHECK** (owner decision 2026-12-08, option 1): under
    the domain's one callback slot a `map` or `filter` answer carries ONE supplied cell, which the check passes. -/
theorem checkedCallback_of_controlsFrom {b : Builtin} {metadata : SequenceBuiltinMetadata}
    {args : List ResolvedArgumentAlgorithm} {bound : BoundSequenceBuiltinArguments}
    (hd : suppliedCallback b metadata args = true) (hc : ControlsFrom metadata.suffixArgs args.tail bound) :
    StageControlCheck.CheckedCallback b metadata bound := by
  have key : (b = .mapBuiltin ∨ b = .filterBuiltin) → ∀ cs, PreparedFrom metadata.suffixArgs args.tail cs →
      StageControlCheck.StageControls metadata.suffixArgs cs := by
    intro hb cs hp
    have hd' : decide (metadata.suffixArgs.map (·.kind) = [.algorithm]) = true ∧
        args.tail.all (fun arg => arg.need?.isSome) = true := by
      rcases hb with rfl | rfl <;> simpa [suppliedCallback] using hd
    obtain ⟨d, hds, hk⟩ := oneCallback (of_decide_eq_true hd'.1)
    rw [hds] at hp ⊢
    obtain ⟨arg, c, htail, rfl, hcf⟩ := PreparedFrom.single hp
    have hcell : arg.need?.isSome = true :=
      List.all_eq_true.mp hd'.2 arg (by rw [htail]; exact List.mem_singleton_self arg)
    obtain ⟨a, ha⟩ := Option.isSome_iff_exists.mp hcell
    rw [controlFrom_cell hcf hk ha]
    exact StageControlCheck.stageControls_one hk _ rfl
  intro hb controls hcs
  cases bound with
  | ordinary input cs =>
    obtain rfl : cs = controls := Option.some.inj hcs
    exact key hb _ hc
  | pendingCandidates cands cs =>
    obtain rfl : cs = controls := Option.some.inj hcs
    exact key hb _ hc
  | retainedSlice _ _ => cases hcs
  | argumentView _ => cases hcs

/-- The binder's every success on a request in the domain passes the stage control check, for every oracle and from
    every entry state. -/
theorem bind_checkedCallback (rec : EvalRec) (b : Builtin) (metadata : SequenceBuiltinMetadata)
    (args : List ResolvedArgumentAlgorithm) (ctx : EvalCtx) (env : ValEnv) (hd : suppliedCallback b metadata args = true) :
    OkPost (EvalBody.bindSequenceBuiltinArguments rec b metadata args ctx env)
      (StageControlCheck.CheckedCallback b metadata) :=
  (bind_controlsFrom rec b metadata args ctx env).weaken fun _ h => checkedCallback_of_controlsFrom hd h

/-! ## 5. Oracles whose binding answers are the binder's -/

/-- An oracle whose every binding answer, from every entry state, carries the controls binding prepares. -/
def BinderControls (rec : EvalRec) : Prop :=
  ∀ b metadata args ctx env,
    OkPost (rec.bindSequenceBuiltinArguments b metadata args ctx env) (ControlsFrom metadata.suffixArgs args.tail)

/-- Every evaluator step answers the binding request with the binder, over EVERY oracle. -/
theorem binderControls_evalStep (rec : EvalRec) : BinderControls (evalStep rec) :=
  fun b metadata args ctx env => bind_controlsFrom rec b metadata args ctx env

theorem binderControls_historicalEvalStep (rec : EvalRec) : BinderControls (historicalEvalStep rec) :=
  fun b metadata args ctx env => bind_controlsFrom rec b metadata args ctx env

theorem binderControls_evalFuel : ∀ n, BinderControls (evalFuel n)
  | 0 => fun _ _ _ _ _ => OkPost.incomplete
  | Nat.succ n => fun b metadata args ctx env =>
    OkPost.normalizeIncomplete (binderControls_evalStep (evalFuel n) b metadata args ctx env)

theorem binderControls_historicalEvalFuel : ∀ n, BinderControls (historicalEvalFuel n)
  | 0 => fun _ _ _ _ _ => OkPost.incomplete
  | Nat.succ n => fun b metadata args ctx env =>
    OkPost.normalizeIncomplete (binderControls_historicalEvalStep (historicalEvalFuel n) b metadata args ctx env)

theorem binderControls_openBreakAt (stop : EvalCall → EvalState → Bool) : ∀ n, BinderControls (openBreakAt stop n)
  | 0 => fun _ _ _ _ _ => OkPost.incomplete
  | Nat.succ n => fun b metadata args ctx env s bound s' hr => by
    change (openBreakAt stop (n + 1) (.bindSequenceBuiltinArguments b metadata args ctx env)).runState s =
      (.ok bound, s') at hr
    rw [openBreakAt_succ_runState] at hr
    split at hr
    · cases hr
    · exact OkPost.normalizeIncomplete (binderControls_evalStep (openBreakAt stop n) b metadata args ctx env)
        s bound s' hr

/-- One level of the historical replay, as `openBreakAt_succ_runState` states the current one. -/
theorem historicalOpenBreakAt_succ_runState (stop : EvalCall → EvalState → Bool) (n : Nat) (c : EvalCall)
    (s : EvalState) :
    (historicalOpenBreakAt stop (n + 1) c).runState s =
      if stop c s then ((.error .fuelExhausted, {}) : Except Error c.Ret × EvalState)
      else ((historicalEvalStep (historicalOpenBreakAt stop n) c).normalizeIncomplete).runState s := by
  show (EvalM.normalizeIncomplete ((get : EvalM EvalState) >>= fun st =>
      if stop c st = true then (EvalM.incomplete : EvalM c.Ret)
      else historicalEvalStep (historicalOpenBreakAt stop n) c)).runState s = _
  rw [normalizeIncomplete_runState, EvalM.bind_runState, get_runState]
  cases h : stop c s with
  | true => dsimp only; rw [h]; rfl
  | false => dsimp only; rw [h]; rfl

theorem binderControls_historicalOpenBreakAt (stop : EvalCall → EvalState → Bool) :
    ∀ n, BinderControls (historicalOpenBreakAt stop n)
  | 0 => fun _ _ _ _ _ => OkPost.incomplete
  | Nat.succ n => fun b metadata args ctx env s bound s' hr => by
    change (historicalOpenBreakAt stop (n + 1) (.bindSequenceBuiltinArguments b metadata args ctx env)).runState s =
      (.ok bound, s') at hr
    rw [historicalOpenBreakAt_succ_runState] at hr
    split at hr
    · cases hr
    · exact OkPost.normalizeIncomplete
        (binderControls_historicalEvalStep (historicalOpenBreakAt stop n) b metadata args ctx env) s bound s' hr

/-- Production's every completed binding answer is a fuel iterate's (`production_completes_iff`), so production too
    answers the binding request with the binder. -/
theorem binderControls_evalUnbounded : BinderControls evalUnbounded := by
  intro b metadata args ctx env s bound s' hr
  change (evalUnbounded (.bindSequenceBuiltinArguments b metadata args ctx env)).runState s = (.ok bound, s') at hr
  have hc : ProductionCompletes (evalUnbounded (.bindSequenceBuiltinArguments b metadata args ctx env)) s := by
    unfold ProductionCompletes
    rw [hr]
    intro h
    cases h
  obtain ⟨m, hm, _⟩ := (production_completes_iff _ s _).1 ⟨rfl, hc⟩
  exact binderControls_evalFuel m b metadata args ctx env s bound s' (hm.trans hr)

/-! ## 6. The consumers and the steps agree on the domain -/

/-- **THE CONSUMERS AGREE ON THE DOMAIN** over every oracle whose answer to this binding request carries the controls
    binding prepares: the same requests in the same order, the same outcomes, errors and states, from every entry
    state. -/
theorem historicalApply_eq_current_of_binder (rec : EvalRec) (b : Builtin) (metadata : SequenceBuiltinMetadata)
    (args : List ResolvedArgumentAlgorithm) (ctx : EvalCtx) (env : ValEnv)
    (hbind : OkPost (rec.bindSequenceBuiltinArguments b metadata args ctx env)
      (ControlsFrom metadata.suffixArgs args.tail))
    (hd : suppliedCallback b metadata args = true) :
    historicalApplyBuiltinCountedSequence rec b metadata args ctx env =
      EvalBody.applyBuiltinCountedSequence rec b metadata args ctx env :=
  historicalApply_eq_checked rec b metadata args ctx env fun s bound s' hb =>
    ⟨cellCallback_of_controlsFrom hd (hbind s bound s' hb), checkedCallback_of_controlsFrom hd (hbind s bound s' hb)⟩

/-- The proved domain of a request: every request but a collection request outside `suppliedCallback`. -/
def suppliedCallbackCall : EvalCall → Bool
  | .applyBuiltinCountedSequence b metadata args _ _ => suppliedCallback b metadata args
  | _ => true

/-- **THE STEPS AGREE ON THE DOMAIN** over every oracle that answers binding requests with the binder's controls. -/
theorem historicalEvalStep_eq_on (rec : EvalRec) (hrec : BinderControls rec) (c : EvalCall)
    (hc : suppliedCallbackCall c = true) : historicalEvalStep rec c = evalStep rec c := by
  cases c
  case applyBuiltinCountedSequence b metadata args ctx env =>
    exact historicalApply_eq_current_of_binder rec b metadata args ctx env (hrec b metadata args ctx env) hc
  all_goals rfl

/-! ## 7. The historical step is an evaluator dialogue -/

section
open EvaluatorDialogue

set_option maxHeartbeats 4000000 in
/-- The frozen consumer asks for its recursive answers sequentially. -/
noncomputable def historicalApply_sequential (b : Builtin) (metadata : SequenceBuiltinMetadata)
    (args : List ResolvedArgumentAlgorithm) (ctx : EvalCtx) (env : ValEnv) :
    Sequential (fun r => historicalApplyBuiltinCountedSequence r b metadata args ctx env) := by
  unfold historicalApplyBuiltinCountedSequence
  dialogue

set_option maxHeartbeats 4000000 in
noncomputable def historicalEvalStep_sequential (c : EvalCall) : Sequential (fun r => historicalEvalStep r c) := by
  cases c
  case applyBuiltinCountedSequence b metadata args ctx env => exact historicalApply_sequential b metadata args ctx env
  all_goals exact evalStep_sequential _

end

open Lean.Order in
/-- **The historical step is monotone** in its oracle, as `evalStep_monotone` states the current one. -/
theorem historicalEvalStep_monotone : monotone historicalEvalStep :=
  fun _ _ h c => (historicalEvalStep_sequential c).monotone _ _ h

open Lean.Order in
/-- The historical replay approximates the historical fuel evaluator at the same fuel. -/
theorem historicalOpenBreakAt_approx (stop : EvalCall → EvalState → Bool) :
    ∀ n, historicalOpenBreakAt stop n ⊑ historicalEvalFuel n
  | 0 => fun _ _ => .inl rfl
  | Nat.succ n => fun c s => by
    have ih := historicalOpenBreakAt_approx stop n
    unfold EvalM.IsIncompleteAt
    rw [historicalOpenBreakAt_succ_runState]
    cases h : stop c s with
    | true => exact .inl rfl
    | false =>
      simp only [Bool.false_eq_true, ite_false]
      exact normalize_mono (historicalEvalStep_monotone _ _ ih c) s

theorem historicalOpenBreakAt_eq_of_completes (stop : EvalCall → EvalState → Bool) (n : Nat) (c : EvalCall)
    (s : EvalState) (hc : Completes (historicalOpenBreakAt stop n c) s) :
    (historicalOpenBreakAt stop n c).runState s = (historicalEvalFuel n c).runState s := by
  rcases historicalOpenBreakAt_approx stop n c s with hi | he
  · exact absurd hi hc
  · exact he

open Lean.Order in
/-- One more unit of fuel never loses a completed replay answer. -/
theorem openBreakAt_mono_succ (stop : EvalCall → EvalState → Bool) : ∀ n, openBreakAt stop n ⊑ openBreakAt stop (n + 1)
  | 0 => fun _ _ => .inl rfl
  | Nat.succ n => fun c s => by
    have ih := openBreakAt_mono_succ stop n
    unfold EvalM.IsIncompleteAt
    rw [openBreakAt_succ_runState, openBreakAt_succ_runState]
    cases h : stop c s with
    | true => exact .inl rfl
    | false =>
      simp only [Bool.false_eq_true, ite_false]
      exact normalize_mono (evalStep_monotone _ _ ih c) s

open Lean.Order in
theorem openBreakAt_mono (stop : EvalCall → EvalState → Bool) {n m : Nat} (h : n ≤ m) :
    openBreakAt stop n ⊑ openBreakAt stop m := by
  induction h with
  | refl => exact PartialOrder.rel_refl
  | step _ ih => exact PartialOrder.rel_trans ih (openBreakAt_mono_succ stop _)

/-! ## 8. Replay and fuel agreement -/

/-- THE BREAKPOINT OF THE DOMAIN: a collection request outside it, from every state. -/
def handBuiltStop (c : EvalCall) (_ : EvalState) : Bool := !suppliedCallbackCall c

/-- **THE REPLAYS ARE EQUAL** for every breakpoint that fires at every collection request outside the domain: at
    EVERY fuel, for every call and from every entry state, the historical replay IS the current one. -/
theorem replay_eq_of (stop : EvalCall → EvalState → Bool)
    (hstop : ∀ c s, suppliedCallbackCall c = false → stop c s = true) :
    ∀ n, historicalOpenBreakAt stop n = openBreakAt stop n
  | 0 => rfl
  | Nat.succ n => by
    have ih := replay_eq_of stop hstop n
    funext c
    apply EvalM.ext
    intro s
    rw [historicalOpenBreakAt_succ_runState, openBreakAt_succ_runState, ih]
    cases h : stop c s with
    | true => rfl
    | false =>
      have hd : suppliedCallbackCall c = true := by
        cases hdc : suppliedCallbackCall c with
        | true => rfl
        | false => exact absurd (hstop c s hdc) (by rw [h]; decide)
      simp only [Bool.false_eq_true, ite_false]
      rw [historicalEvalStep_eq_on _ (binderControls_openBreakAt stop n) c hd]

theorem handBuiltStop_fires (c : EvalCall) (s : EvalState) (h : suppliedCallbackCall c = false) :
    handBuiltStop c s = true := by
  simp [handBuiltStop, h]

theorem replay_eq : ∀ n, historicalOpenBreakAt handBuiltStop n = openBreakAt handBuiltStop n :=
  replay_eq_of handBuiltStop handBuiltStop_fires

/-- **FUEL AGREEMENT ON THE DOMAIN**, for every breakpoint that fires at every collection request outside it: at every
    fuel `n`, for every call `c` and from every entry state `s` at which the replay COMPLETES — the run from `s` at
    fuel `n` enters no request the breakpoint stops — the historical and the current fuel evaluator give the same
    outcome and the same final state. -/
theorem fuel_agree_of (stop : EvalCall → EvalState → Bool)
    (hstop : ∀ c s, suppliedCallbackCall c = false → stop c s = true) (n : Nat) (c : EvalCall) (s : EvalState)
    (hc : Completes (openBreakAt stop n c) s) :
    (historicalEvalFuel n c).runState s = (evalFuel n c).runState s := by
  have hh : Completes (historicalOpenBreakAt stop n c) s := by rw [replay_eq_of stop hstop]; exact hc
  rw [← historicalOpenBreakAt_eq_of_completes stop n c s hh, replay_eq_of stop hstop,
    openBreakAt_eq_of_completes stop n c s hc]

theorem fuel_agree (n : Nat) (c : EvalCall) (s : EvalState) (hc : Completes (openBreakAt handBuiltStop n c) s) :
    (historicalEvalFuel n c).runState s = (evalFuel n c).runState s :=
  fuel_agree_of handBuiltStop handBuiltStop_fires n c s hc

/-- … and at EVERY larger fuel both give the answer of fuel `n`. -/
theorem fuel_agree_from (n : Nat) (c : EvalCall) (s : EvalState) (hc : Completes (openBreakAt handBuiltStop n c) s)
    (m : Nat) (hm : n ≤ m) :
    (historicalEvalFuel m c).runState s = (evalFuel n c).runState s ∧
      (evalFuel m c).runState s = (evalFuel n c).runState s := by
  have hcm : Completes (openBreakAt handBuiltStop m c) s ∧
      (openBreakAt handBuiltStop m c).runState s = (openBreakAt handBuiltStop n c).runState s := by
    rcases openBreakAt_mono handBuiltStop hm c s with hi | he
    · exact absurd hi hc
    · refine ⟨fun hi => hc ?_, he.symm⟩
      unfold EvalM.IsIncompleteAt at hi ⊢
      rw [he]
      exact hi
  have h1 := fuel_agree m c s hcm.1
  have h2 := openBreakAt_eq_of_completes handBuiltStop m c s hcm.1
  have h3 := openBreakAt_eq_of_completes handBuiltStop n c s hc
  refine ⟨?_, ?_⟩
  · rw [h1, ← h2, hcm.2, h3]
  · rw [← h2, hcm.2, h3]

/-- In relational form: an ordinary derivation that never enters a collection request outside the domain derives
    the answer of both fuel evaluators at its height. -/
theorem fuel_agree_of_avoiding {n : Nat} {c : EvalCall} {s : EvalState} {r : Except Error c.Ret × EvalState}
    (h : AvoidingDerives handBuiltStop n c s r) :
    (historicalEvalFuel n c).runState s = r ∧ (evalFuel n c).runState s = r := by
  obtain ⟨hr, hc⟩ := (avoidingDerives_iff handBuiltStop n c s r).1 h
  have he := openBreakAt_eq_of_completes handBuiltStop n c s hc
  exact ⟨by rw [fuel_agree n c s hc, ← he, hr], by rw [← he, hr]⟩

/-- The plain public run of a root: where the replay of the run does not stop, the frozen and the current run give the
    same outcome and final state. -/
theorem openNameRun_agree (n : Nat) (root : Algorithm) (s : EvalState)
    (h : ((openNameRun (openBreakAt handBuiltStop n) root).runState s).1.isIncomplete = false) :
    (openNameRun (historicalEvalFuel n) root).runState s = (openNameRun (evalFuel n) root).runState s := by
  cases hv : checkProgramAdmission (.algorithmExpr root) with
  | error v => rw [openNameRun_runState_error _ root s v hv, openNameRun_runState_error _ root s v hv]
  | ok u =>
    cases u
    have hc : Completes (openBreakAt handBuiltStop n (openRunCall root)) s := by
      intro hi
      rw [openNameRun_runState_ok _ root s hv, EvalM.bind_runState] at h
      unfold EvalM.IsIncompleteAt at hi
      rw [hi] at h
      cases h
    rw [openNameRun_runState_ok _ root s hv, openNameRun_runState_ok _ root s hv, EvalM.bind_runState,
      EvalM.bind_runState, fuel_agree n (openRunCall root) s hc]

/-- **THE OBSERVED PUBLIC RUN**: a program whose replay with the domain's breakpoint does not stop
    (`openRunStops expr handBuiltStop = some false`) has a root whose frozen and current public runs at the observation's
    fuel give the same outcome and final state. -/
theorem publicRun_agree (expr : Expr) (h : openRunStops expr handBuiltStop = some false) :
    ∃ root, openRunRoot? expr = some root ∧
      (openNameRun (historicalEvalFuel initialFuel) root).runState EvalState.empty =
        (openNameRun (evalFuel initialFuel) root).runState EvalState.empty := by
  cases hr : openRunRoot? expr with
  | none => simp [openRunStops, hr] at h
  | some root =>
    have hrs : openRunStops expr handBuiltStop = some (openReplayStops root handBuiltStop) := by
      simp [openRunStops, hr]
    rw [hrs] at h
    injection h with h
    exact ⟨root, rfl, openNameRun_agree initialFuel root EvalState.empty h⟩

/-! ### Closure of source-supplied requests

Changing oracle answers outside `callbackSupplyDomain` leaves every production step inside it unchanged.
The dispatcher forwards its own metadata and the binder receives the same arguments as the consumer.
The three sites that build supplies for a builtin map cell addresses to arguments with `need? = some address`.
The induction over fuel therefore covers exhaustion as well as terminating successes and errors. -/

/-- The source supply at the three internal collection entries. The dispatcher takes a cell
    for every control argument. The sequence consumer and binder also require the callback
    metadata used by the frozen consumer. Public roots enter through other requests. -/
def callbackSupplyDomain : EvalCall → Bool
  | .applyBuiltinCounted _ args _ _ => args.tail.all (fun arg => arg.need?.isSome)
  | .applyBuiltinCountedSequence b metadata args _ _ | .bindSequenceBuiltinArguments b metadata args _ _ =>
    args.tail.all (fun arg => arg.need?.isSome) && suppliedCallback b metadata args
  | _ => true

private theorem callbackSupplyDomain_supplied {c : EvalCall} (hc : callbackSupplyDomain c = true) : suppliedCallbackCall c = true := by
  cases c <;> first | rfl | exact (Bool.and_eq_true_iff.mp hc).2

/-- Suppress requests outside the source domain. -/
private def restrictCalls (rec : EvalRec) : EvalRec := fun c =>
  if callbackSupplyDomain c then rec c else EvalM.incomplete

private theorem restrict_counted_map {α : Type} (rec : EvalRec) (b : Builtin)
    (xs : List α) (arg : α → ResolvedArgumentAlgorithm) (hcell : ∀ x, (arg x).need?.isSome = true)
    (ctx : EvalCtx) (env : ValEnv) :
    (restrictCalls rec).applyBuiltinCounted b (xs.map arg) ctx env = rec.applyBuiltinCounted b (xs.map arg) ctx env := by
  change (if callbackSupplyDomain (.applyBuiltinCounted b (xs.map arg) ctx env) then _ else _) = _
  apply ite_eq_left
  apply List.all_eq_true.mpr
  intro a ha
  obtain ⟨x, _, rfl⟩ := List.mem_map.mp (List.mem_of_mem_tail ha)
  exact hcell x

-- These local loops carry the entire oracle through their recursion. Induct on the
-- production loop argument to compare their recursive continuations.
private theorem rowsRestrict (rec : EvalRec) :
    EvalBody.evalOutputRowsPreparedCore.collect (restrictCalls rec) =
      EvalBody.evalOutputRowsPreparedCore.collect rec := by
  funext ctx env rows acc emitted
  induction rows generalizing acc emitted <;> unfold EvalBody.evalOutputRowsPreparedCore.collect <;>
    first | rfl | (simp only [*]; rfl)

private theorem slotsRestrict (rec : EvalRec) :
    EvalBody.evalExplicitSequenceValueRowSlots.collect (restrictCalls rec) =
      EvalBody.evalExplicitSequenceValueRowSlots.collect rec := by
  funext ctx env rows acc
  induction rows generalizing acc <;> unfold EvalBody.evalExplicitSequenceValueRowSlots.collect <;>
    first | rfl | (simp only [*]; rfl)

private theorem listRestrict (rec : EvalRec) :
    EvalBody.evalListLiteralCounted.collect (restrictCalls rec) =
      EvalBody.evalListLiteralCounted.collect rec := by
  funext ctx env elements acc
  induction elements generalizing acc <;> unfold EvalBody.evalListLiteralCounted.collect <;>
    first | rfl | (simp only [*]; rfl)

private theorem sequenceRestrict (rec : EvalRec) :
    EvalBody.evalSequenceConstructCounted.loop (restrictCalls rec) =
      EvalBody.evalSequenceConstructCounted.loop rec := by
  funext ctx env leaves items
  induction leaves generalizing items <;> unfold EvalBody.evalSequenceConstructCounted.loop <;>
    first | rfl | (simp only [*]; rfl)

private theorem controlRestrict (rec : EvalRec) :
    EvalBody.bindSequenceBuiltinArguments.prepareControls (restrictCalls rec) =
      EvalBody.bindSequenceBuiltinArguments.prepareControls rec := by
  funext b ctx env ds items
  induction ds generalizing items <;> cases items <;> unfold EvalBody.bindSequenceBuiltinArguments.prepareControls <;>
    first | rfl | (simp only [*]; rfl)

private theorem filterRestrict (rec : EvalRec) :
    EvalBody.evalFilterCounted.filterLoop (restrictCalls rec) =
      EvalBody.evalFilterCounted.filterLoop rec := by
  funext predicate ctx env index items
  induction items generalizing index <;> unfold EvalBody.evalFilterCounted.filterLoop <;>
    first | rfl | (simp only [*]; rfl)

private theorem mapRestrict (rec : EvalRec) :
    EvalBody.evalMapCounted.mapLoop (restrictCalls rec) =
      EvalBody.evalMapCounted.mapLoop rec := by
  funext mapper ctx env items
  induction items <;> unfold EvalBody.evalMapCounted.mapLoop <;>
    first | rfl | (simp only [*]; rfl)

private theorem repeatRestrict (rec : EvalRec) :
    EvalBody.applyBuiltinCounted.repeatLoop (restrictCalls rec) =
      EvalBody.applyBuiltinCounted.repeatLoop rec := by
  funext ctx env step name remaining cells
  induction remaining generalizing cells <;> unfold EvalBody.applyBuiltinCounted.repeatLoop <;>
    first | rfl | (simp only [*]; rfl)

private theorem sliceRestrict (rec : EvalRec) :
    EvalBody.retainedCellSlice? (restrictCalls rec) =
      EvalBody.retainedCellSlice? rec := by
  funext fuel address
  induction fuel generalizing address <;> unfold EvalBody.retainedCellSlice? <;>
    first | rfl | (simp only [*]; rfl)

set_option maxHeartbeats 4000000 in
private theorem evalStep_restrict (rec : EvalRec) (c : EvalCall) (hc : callbackSupplyDomain c = true) :
    evalStep (restrictCalls rec) c = evalStep rec c := by
  cases c
  case evalSuppliedCallCounted origin callee cells ctx env name =>
    cases callee <;> first | rfl | skip
    simp only [evalStep, EvalBody.evalSuppliedCallCounted, EvalRec.applyBuiltinCountedResolved]
    apply restrict_counted_map
    intro x
    cases x
    rfl
  case runNeedStepSlots step ctx env cells name =>
    cases step <;> first | rfl | skip
    simp only [evalStep, EvalBody.runNeedStepSlots, EvalBody.runNeedStepWith, EvalRec.applyBuiltinCountedResolved]
    rw [restrict_counted_map _ _ _ _ (by intro x; cases x; rfl)]
  case runNeedWhileRound step ctx env cells name =>
    cases step <;> first | rfl | skip
    simp only [evalStep, EvalBody.runNeedWhileRound, EvalBody.runNeedStepWith, EvalRec.applyBuiltinCountedResolved]
    rw [restrict_counted_map _ _ _ _ (by intro x; cases x; rfl)]
  case evalResolvedCallbackCallCounted callee args ctx env name =>
    cases callee <;> first | rfl | skip
    simp only [evalStep, EvalBody.evalResolvedCallbackCallCounted]
    simp only [restrict_counted_map rec _ _ (fun address : Nat =>
      { algorithm := Algorithm.ofExpr (.emptySequence 0), need? := some address }) (fun _ => rfl)]
  case applyBuiltinCounted b args ctx env =>
    cases hm : sequenceBuiltinMetadata? b with
    | some metadata =>
      have hd := suppliedCallback_own b metadata hm args (List.all_eq_true.mp hc)
      have hs : callbackSupplyDomain (.applyBuiltinCountedSequence b metadata args ctx env) = true :=
        Bool.and_eq_true_iff.mpr ⟨hc, hd⟩
      simp only [evalStep, EvalBody.applyBuiltinCounted, hm, EvalRec.applyBuiltinCountedSequence, restrictCalls, hs, ite_true]
    | none => simp only [evalStep, EvalBody.applyBuiltinCounted, hm, repeatRestrict]; rfl
  case applyBuiltinCountedSequence b metadata args ctx env =>
    have hb : (restrictCalls rec).bindSequenceBuiltinArguments b metadata args ctx env =
        rec.bindSequenceBuiltinArguments b metadata args ctx env := ite_eq_left hc
    simp only [evalStep, EvalBody.applyBuiltinCountedSequence, hb]
    rfl
  case evalOutputRowsPreparedCore => simp only [evalStep, EvalBody.evalOutputRowsPreparedCore, rowsRestrict]
  case evalExplicitSequenceValueRowSlots => simp only [evalStep, EvalBody.evalExplicitSequenceValueRowSlots, slotsRestrict]
  case evalListLiteralCounted => simp only [evalStep, EvalBody.evalListLiteralCounted, listRestrict]
  case evalSequenceConstructCounted => simp only [evalStep, EvalBody.evalSequenceConstructCounted, sequenceRestrict]
  case evalMapCounted => simp only [evalStep, EvalBody.evalMapCounted, mapRestrict]
  case evalFilterCounted => simp only [evalStep, EvalBody.evalFilterCounted, filterRestrict]
  case bindSequenceBuiltinArguments =>
    simp only [evalStep, EvalBody.bindSequenceBuiltinArguments, controlRestrict, EvalBody.retainedSliceAt?, sliceRestrict]
    rfl
  case evalSupplySpread =>
    simp only [evalStep, EvalBody.evalSupplySpread, EvalBody.transparentCollectorSlice?, EvalBody.writtenCollectorSlice?,
      EvalBody.retainedSliceAt?, sliceRestrict]
    rfl
  case evalCounted =>
    simp only [evalStep, EvalBody.evalCounted, EvalBody.writtenCollectorSlice?,
      EvalBody.retainedSliceAt?, sliceRestrict]
    rfl
  all_goals rfl

/-- Only the answers on the source domain can affect a step from that domain. -/
theorem evalStep_congr_source {r r' : EvalRec} (h : ∀ c, callbackSupplyDomain c = true → r c = r' c)
    (c : EvalCall) (hc : callbackSupplyDomain c = true) : evalStep r c = evalStep r' c := by
  have he : restrictCalls r = restrictCalls r' := by
    funext q
    unfold restrictCalls
    split
    next hq => exact h q hq
    next => rfl
  rw [← evalStep_restrict r c hc, he, evalStep_restrict r' c hc]

/-- Every fuel, including zero and exhaustion, from every entry state. -/
theorem sourceFuel_agree : ∀ n c, callbackSupplyDomain c = true → historicalEvalFuel n c = evalFuel n c
  | 0, _, _ => rfl
  | Nat.succ n, c, hc => by
    change (historicalEvalStep (historicalEvalFuel n) c).normalizeIncomplete =
      (evalStep (evalFuel n) c).normalizeIncomplete
    rw [historicalEvalStep_eq_on _ (binderControls_historicalEvalFuel n) c (callbackSupplyDomain_supplied hc),
      evalStep_congr_source (sourceFuel_agree n) c hc]

/-- Stopping on any collection entry with an out-of-domain supply preserves the *entire* fuel
    answer. In particular every completed derivation from a source entry avoids those requests. -/
theorem sourceReplay_eq_fuel : ∀ n c, callbackSupplyDomain c = true →
    openBreakAt (fun q _ => !callbackSupplyDomain q) n c = evalFuel n c
  | 0, _, _ => rfl
  | Nat.succ n, c, hc => by
    apply EvalM.ext
    intro s
    rw [openBreakAt_succ_runState, evalStep_congr_source (sourceReplay_eq_fuel n) c hc]
    simp only [hc, Bool.not_true, Bool.false_eq_true, ite_false]
    rfl

/-- A completed run from a source entry has a derivation in which every binder receives
    cell-supplied controls. Together with `bind_no_algorithm` this excludes the fallback. -/
theorem source_avoiding (n : Nat) (c : EvalCall) (hc : callbackSupplyDomain c = true) (s : EvalState)
    (completed : Completes (evalFuel n c) s) :
    AvoidingDerives (fun q _ => !callbackSupplyDomain q) n c s ((evalFuel n c).runState s) := by
  apply (avoidingDerives_iff ..).2
  rw [sourceReplay_eq_fuel n c hc]
  exact ⟨rfl, completed⟩

/-- Public fuel runs agree at every fuel from every state, including admission errors. -/
theorem sourceRoot_agree (n : Nat) (root : Algorithm) (s : EvalState) :
    (openNameRun (historicalEvalFuel n) root).runState s = (openNameRun (evalFuel n) root).runState s := by
  cases hv : checkProgramAdmission (.algorithmExpr root) with
  | error v => rw [openNameRun_runState_error _ root s v hv, openNameRun_runState_error _ root s v hv]
  | ok u =>
    cases u
    rw [openNameRun_runState_ok _ root s hv, openNameRun_runState_ok _ root s hv,
      sourceFuel_agree n (openRunCall root) rfl]

/-- The public run (`PublicRunBridge.runResultWith`, `runResultM` over an evaluator answer) asks its answer only at
    its root request, `evalRunValue` or the earlier rows' `evalAlgOutputCountedCore`, both in the source domain: two
    answers that agree on the domain give the same public run, for every program and root-row facts. -/
theorem publicRun_congr {r r' : EvalRec} (h : ∀ c, callbackSupplyDomain c = true → r c = r' c) (program : Expr)
    (rows : RootRowInputs) :
    PublicRunBridge.runResultWith r program rows = PublicRunBridge.runResultWith r' program rows := by
  have hv : ∀ e ctx env, r.evalRunValue e ctx env = r'.evalRunValue e ctx env := fun _ _ _ => h _ rfl
  have ha : ∀ a ctx env, r.evalAlgOutputCountedCore a ctx env = r'.evalAlgOutputCountedCore a ctx env :=
    fun _ _ _ => h _ rfl
  simp only [PublicRunBridge.runResultWith, hv, ha]

/-- **EVERY PUBLIC RUN AGREES**: for every received program and root-row facts, at every fuel, the public run over
    the frozen fuel evaluator IS the public run over the current one. This includes refusals before the root
    request, roots with a missing input, and exhaustion, from every entry state. -/
theorem publicRun_fuel_agree (n : Nat) (program : Expr) (rows : RootRowInputs) :
    PublicRunBridge.runResultWith (historicalEvalFuel n) program rows =
      PublicRunBridge.runResultWith (evalFuel n) program rows :=
  publicRun_congr (sourceFuel_agree n) program rows

/-- Source replays agree at every fuel for any shared breakpoint. -/
theorem source_replay_agree (stop : EvalCall → EvalState → Bool) :
    ∀ n c, callbackSupplyDomain c = true → historicalOpenBreakAt stop n c = openBreakAt stop n c
  | 0, _, _ => rfl
  | Nat.succ n, c, hc => by
    apply EvalM.ext
    intro s
    rw [historicalOpenBreakAt_succ_runState, openBreakAt_succ_runState]
    cases hs : stop c s with
    | true => rfl
    | false =>
      simp only [Bool.false_eq_true, ite_false]
      rw [historicalEvalStep_eq_on _ (binderControls_historicalOpenBreakAt stop n) c (callbackSupplyDomain_supplied hc),
        evalStep_congr_source (source_replay_agree stop n) c hc]

/-- Every public replay agrees at every fuel, for every program, root-row facts, and shared breakpoint. -/
theorem publicRun_replay_agree (stop : EvalCall → EvalState → Bool) (n : Nat) (program : Expr) (rows : RootRowInputs) :
    PublicRunBridge.runResultWith (historicalOpenBreakAt stop n) program rows =
      PublicRunBridge.runResultWith (openBreakAt stop n) program rows :=
  publicRun_congr (source_replay_agree stop n) program rows

/-! ### Every request a source request reaches lies in the source domain

`evalStep_congr_source` is a congruence of answers. Read on the ordered request tree of a body
(`EvaluatorDialogue.body`) it also bounds the requests: along every path its answers choose, the tree of a
source request asks only source requests. The first request outside the domain would end the tree's run with the
state its answer carries, so two oracles that agree on the domain and carry different states outside it would give
different runs, which `evalStep_congr_source` excludes. Every positive-fuel entry recorded by `history` is therefore
a source request, including in an exhausted run. Each entered body's dialogue covers its requests at fuel zero too. -/

section Reach
open EvaluatorDialogue

/-- Along the path the answers of `rec` choose, every request the tree asks satisfies `P`. An incomplete answer ends
    the path. (`HeapInsertionCellsBorn.Asks` is the same predicate over entry states.) -/
def AsksWithin (P : EvalCall → Bool) (rec : EvalRec) {α : Type} : Dialogue α → Prop
  | .done _ => True
  | .ask c s k => P c = true ∧
      (((rec c).runState s).1.isIncomplete = false → AsksWithin P rec (k ((rec c).runState s)))

/-- `rec` on the source domain; elsewhere THE incomplete outcome, carrying the state `mark`. -/
def markOutside (mark : EvalState) (rec : EvalRec) : EvalRec := fun c =>
  if callbackSupplyDomain c then rec c else ⟨fun _ => (.error .fuelExhausted, mark)⟩

theorem markOutside_inside (mark : EvalState) (rec : EvalRec) {c : EvalCall} (hc : callbackSupplyDomain c = true) :
    markOutside mark rec c = rec c := by
  simp only [markOutside, hc, ite_true]

theorem markOutside_outside (mark : EvalState) (rec : EvalRec) {c : EvalCall} (hc : callbackSupplyDomain c = false)
    (s : EvalState) : (markOutside mark rec c).runState s = (.error .fuelExhausted, mark) := by
  simp only [markOutside, hc, Bool.false_eq_true, ite_false]

/-- A tree whose runs over two differently marked oracles agree asks only requests of the domain along the path the
    answers of `rec` choose: the first request outside it would end each run with its own mark. -/
theorem asksWithin_of_marks (rec : EvalRec) {m₀ m₁ : EvalState} (hm : m₀ ≠ m₁) {α : Type} (d : Dialogue α)
    (h : d.run (markOutside m₀ rec) = d.run (markOutside m₁ rec)) : AsksWithin callbackSupplyDomain rec d := by
  induction d with
  | done => trivial
  | ask c s k ih =>
    cases hc : callbackSupplyDomain c with
    | false =>
      exfalso
      simp only [Dialogue.run, markOutside_outside _ _ hc] at h
      exact hm (congrArg Prod.snd h)
    | true =>
      refine ⟨hc, fun hinc => ih _ ?_⟩
      simp only [Dialogue.run, markOutside_inside _ _ hc, hinc, Bool.false_eq_true, ite_false] at h
      exact h

/-- Two different states: their tick counters differ. -/
theorem tick_marks_differ : ({ tickCounter := 0 } : EvalState) ≠ { tickCounter := 1 } :=
  fun h => Nat.zero_ne_one (congrArg EvalState.tickCounter h)

/-- **THE REQUEST TREE OF A SOURCE REQUEST ASKS ONLY SOURCE REQUESTS**, along every path its answers choose: for every
    oracle and from every entry state. -/
theorem body_asksWithin (rec : EvalRec) {c : EvalCall} (hc : callbackSupplyDomain c = true) (s : EvalState) :
    AsksWithin callbackSupplyDomain rec (body c s) := by
  apply asksWithin_of_marks rec tick_marks_differ
  rw [body_run, body_run, evalStep_congr_source (r := markOutside _ rec) (r' := markOutside _ rec)
    (fun q hq => by simp only [markOutside, hq, ite_true]) c hc]

/-- The walk of a tree that asks only requests of `P`, over children whose answers are those of `rec` and whose
    histories from requests of `P` enter only requests of `P`, enters only requests of `P`. -/
theorem walk_entries_within (P : EvalCall → Bool) (rec : EvalRec) (child : (c : EvalCall) → EvalState → History c.Ret)
    (hans : ∀ c s, (child c s).answer = (rec c).runState s)
    (hchild : ∀ c s, P c = true → ∀ e ∈ (child c s).entries, P e.call = true) {α : Type} (d : Dialogue α)
    (hd : AsksWithin P rec d) : ∀ e ∈ (d.walk child).entries, P e.call = true := by
  induction d with
  | done => intro e he; simp [Dialogue.walk] at he
  | ask c s k ih =>
    obtain ⟨hc, hk⟩ := hd
    intro e he
    simp only [Dialogue.walk, History.continueWith] at he
    split at he
    · exact hchild c s hc e he
    · rename_i hinc
      rcases List.mem_append.mp he with he | he
      · exact hchild c s hc e he
      · rw [hans] at hinc he
        exact ih _ (hk (Bool.eq_false_iff.mpr hinc)) e he

/-- **EVERY REQUEST A SOURCE REQUEST REACHES LIES IN THE SOURCE DOMAIN**, at every fuel (exhaustion included) and from
    every entry state: every entry of the ordered history of the ordinary run (`history`) is a request of
    `callbackSupplyDomain`. -/
theorem source_entries : ∀ (n : Nat) (c : EvalCall) (s : EvalState), callbackSupplyDomain c = true →
    ∀ e ∈ (history (fun _ _ => false) n c s).entries, callbackSupplyDomain e.call = true
  | 0, _, _, _, e, he => by simp [history] at he
  | Nat.succ n, c, s, hc, e, he => by
    simp only [history, Bool.false_eq_true, ite_false, History.enter] at he
    rcases List.mem_cons.mp he with rfl | he
    · exact hc
    · exact walk_entries_within callbackSupplyDomain (evalFuel n) (history (fun _ _ => false) n)
        (ordinary_history_answer n) (source_entries n) (body c s) (body_asksWithin _ hc s) e he

/-- … so each is a request of `suppliedCallbackCall`, and `handBuiltStop` fires at none of them. -/
theorem source_entries_supplied (n : Nat) (c : EvalCall) (s : EvalState) (hc : callbackSupplyDomain c = true) :
    ∀ e ∈ (history (fun _ _ => false) n c s).entries, suppliedCallbackCall e.call = true :=
  fun e he => callbackSupplyDomain_supplied (source_entries n c s hc e he)

/-- **IN PARTICULAR, every `map` and `filter` request a source request reaches** as a sequence-consumer or binder
    request declares ONE callback as its entire suffix and supplies a cell for every control argument. -/
theorem source_mapFilter_entry (n : Nat) (c : EvalCall) (s : EvalState) (hc : callbackSupplyDomain c = true)
    (e : Entry) (he : e ∈ (history (fun _ _ => false) n c s).entries) {b : Builtin}
    (hb : b = .mapBuiltin ∨ b = .filterBuiltin) {metadata : SequenceBuiltinMetadata}
    {args : List ResolvedArgumentAlgorithm} {ctx : EvalCtx} {env : ValEnv}
    (hcall : e.call = .applyBuiltinCountedSequence b metadata args ctx env ∨
      e.call = .bindSequenceBuiltinArguments b metadata args ctx env) :
    metadata.suffixArgs.map (·.kind) = [.algorithm] ∧ ∀ arg ∈ args.tail, arg.need?.isSome = true := by
  have h := source_entries n c s hc e he
  have hs : suppliedCallback b metadata args = true := by
    rcases hcall with hcall | hcall <;> rw [hcall] at h <;> exact (Bool.and_eq_true_iff.mp h).2
  rcases hb with rfl | rfl <;>
    · simp only [suppliedCallback, Bool.and_eq_true, decide_eq_true_eq, List.all_eq_true] at hs
      exact hs

/-- The dispatcher's builtin requests a source request reaches supply a cell for every control argument. -/
theorem source_dispatch_entry (n : Nat) (c : EvalCall) (s : EvalState) (hc : callbackSupplyDomain c = true)
    (e : Entry) (he : e ∈ (history (fun _ _ => false) n c s).entries) {b : Builtin}
    {args : List ResolvedArgumentAlgorithm} {ctx : EvalCtx} {env : ValEnv}
    (hcall : e.call = .applyBuiltinCounted b args ctx env) : ∀ arg ∈ args.tail, arg.need?.isSome = true := by
  have h := source_entries n c s hc e he
  rw [hcall] at h
  exact List.all_eq_true.mp h

/-- **EVERY REQUEST THE PUBLIC RUN OF A ROOT REACHES** lies in the source domain, at every fuel and from every entry
    state (`ordinaryEntries`: the ordered entries of the public run; none when admission refuses the root). -/
theorem public_entries (n : Nat) (root : Algorithm) (s : EvalState) :
    ∀ e ∈ ordinaryEntries n root s, callbackSupplyDomain e.call = true := by
  unfold ordinaryEntries
  split
  · exact source_entries n (openRunCall root) s rfl
  · intro e he; simp at he

/-- **EVERY REQUEST OF EVERY PUBLIC RUN** lies in the source domain: for every received program, root-row facts and
    entry state, the public run does not depend on the evaluator answer, or it is ONE root request of the source
    domain followed by a fixed continuation (`PublicRunBridge.runResultWith_oneCall`), and every request that root
    reaches lies in the domain at every fuel. Each entered body's issued requests qualify too, including requests at
    the fuel cutoff. A root outside the domain would end the run with the state a marked answer carries, against
    `publicRun_congr`. -/
theorem public_run_entries (program : Expr) (rows : RootRowInputs) (s : EvalState) :
    (∀ rec rec' : EvalRec, (PublicRunBridge.runResultWith rec program rows).runState s =
      (PublicRunBridge.runResultWith rec' program rows).runState s) ∨
    ∃ (c : EvalCall) (k : c.Ret → EvalM Result) (t : EvalState), callbackSupplyDomain c = true ∧
      (∀ rec, (PublicRunBridge.runResultWith rec program rows).runState s = (rec c >>= k).runState t) ∧
      ∀ n, ∀ e ∈ (history (fun _ _ => false) n c t).entries,
        callbackSupplyDomain e.call = true ∧
          AsksWithin callbackSupplyDomain (evalFuel (e.fuel - 1)) (body e.call e.state) := by
  rcases PublicRunBridge.runResultWith_oneCall program rows s with hind | ⟨c, k, t, hcall⟩
  · exact .inl hind
  · have hc : callbackSupplyDomain c = true := by
      cases hc : callbackSupplyDomain c with
      | true => rfl
      | false =>
        exfalso
        have h := (hcall (markOutside { tickCounter := 0 } evalUnbounded)).symm.trans
          ((congrArg (fun m => m.runState s) (publicRun_congr (r := markOutside { tickCounter := 0 } evalUnbounded)
            (r' := markOutside { tickCounter := 1 } evalUnbounded)
            (fun q hq => by simp only [markOutside, hq, ite_true]) program rows)).trans
            (hcall (markOutside { tickCounter := 1 } evalUnbounded)))
        rw [EvalM.bind_runState, EvalM.bind_runState, markOutside_outside _ _ hc, markOutside_outside _ _ hc] at h
        exact tick_marks_differ (congrArg Prod.snd h)
    refine .inr ⟨c, k, t, hc, hcall, fun n e he => ?_⟩
    have hd := source_entries n c t hc e he
    exact ⟨hd, body_asksWithin _ hd e.state⟩

end Reach

/-! ### The replay premise, discharged -/

/-- `handBuiltStop` fires only outside the source domain. -/
theorem handBuiltStop_outside (c : EvalCall) (s : EvalState) (h : handBuiltStop c s = true) :
    callbackSupplyDomain c = false := by
  cases hc : callbackSupplyDomain c with
  | false => rfl
  | true =>
    have := callbackSupplyDomain_supplied hc
    simp [handBuiltStop, this] at h

/-- **A BREAKPOINT THAT FIRES ONLY OUTSIDE THE SOURCE DOMAIN** changes no run from it: its replay IS the fuel evaluator
    at every fuel, exhaustion included. -/
theorem replay_eq_fuel_of_outside (stop : EvalCall → EvalState → Bool)
    (hstop : ∀ c s, stop c s = true → callbackSupplyDomain c = false) :
    ∀ n c, callbackSupplyDomain c = true → openBreakAt stop n c = evalFuel n c
  | 0, _, _ => rfl
  | Nat.succ n, c, hc => by
    apply EvalM.ext
    intro s
    have hs : stop c s = false := by
      cases h : stop c s with
      | false => rfl
      | true => rw [hstop c s h] at hc; cases hc
    rw [openBreakAt_succ_runState, hs, evalStep_congr_source (replay_eq_fuel_of_outside stop hstop n) c hc]
    rfl

/-- The replay with the domain's breakpoint IS the fuel evaluator on every source request. -/
theorem handReplay_eq_fuel : ∀ n c, callbackSupplyDomain c = true → openBreakAt handBuiltStop n c = evalFuel n c :=
  replay_eq_fuel_of_outside handBuiltStop handBuiltStop_outside

/-- The replayed public run of every root IS its plain public run, at every fuel. -/
theorem publicReplay_eq (n : Nat) (root : Algorithm) :
    openNameRun (openBreakAt handBuiltStop n) root = openNameRun (evalFuel n) root := by
  unfold openNameRun
  rw [handReplay_eq_fuel n (openRunCall root) rfl]

/-- **THE OBSERVATION'S PREMISE HOLDS ON ITS WHOLE DOMAIN**: `openRunStops expr handBuiltStop` is `some false` for every
    program `openRunRoot?` accepts and `none` for every other, so `publicRun_agree` needs no per-program premise. -/
theorem openRunStops_handBuilt (expr : Expr) :
    openRunStops expr handBuiltStop = (openRunRoot? expr).map fun _ => false := by
  cases hr : openRunRoot? expr with
  | none => simp [openRunStops, hr]
  | some root =>
    have hrs : openRunStops expr handBuiltStop = some (openReplayStops root handBuiltStop) := by
      simp [openRunStops, hr]
    rw [hrs]
    show some (openReplayStops root handBuiltStop) = some false
    unfold openReplayStops
    rw [publicReplay_eq, openRunRoot?_completes expr root hr]

/-- The observed public run of every program the observation accepts: its replay does not stop, and the frozen and
    current public runs at the observation's fuel give the same outcome and final state. -/
theorem publicRun_agree_of_root (expr : Expr) (root : Algorithm) (hr : openRunRoot? expr = some root) :
    openRunStops expr handBuiltStop = some false ∧
      (openNameRun (historicalEvalFuel initialFuel) root).runState EvalState.empty =
        (openNameRun (evalFuel initialFuel) root).runState EvalState.empty :=
  ⟨by rw [openRunStops_handBuilt, hr]; rfl, sourceRoot_agree initialFuel root EvalState.empty⟩

/-! ### Production: what follows, and what does not

`sourceFuel_agree`, `sourceRoot_agree` and `publicRun_fuel_agree` equate the two FUEL evaluators. The repository has
no frozen production evaluator, so no equation between production evaluators is claimed. The production bridge
(`production_completes_iff`) relates the CURRENT production evaluator `evalUnbounded` to the frozen FUEL evaluator:
their completed answers are the same, and where current production does not complete, no fuel of the frozen
evaluator completes. No termination is claimed, and the fuel that completes a run depends on the request and the entry
state. -/

/-- **CURRENT PRODUCTION AND THE FROZEN FUEL EVALUATOR**, from every source request and entry state: production
    completes with `r` exactly when the frozen fuel evaluator completes with `r` at some fuel. -/
theorem source_production_iff (c : EvalCall) (hc : callbackSupplyDomain c = true) (s : EvalState)
    (r : Except Error c.Ret × EvalState) :
    ((evalUnbounded c).runState s = r ∧ ProductionCompletes (evalUnbounded c) s) ↔
      ∃ m, (historicalEvalFuel m c).runState s = r ∧ Completes (historicalEvalFuel m c) s := by
  rw [production_completes_iff]
  constructor <;> rintro ⟨m, hm⟩ <;> refine ⟨m, ?_⟩
  · rwa [sourceFuel_agree m c hc]
  · rwa [← sourceFuel_agree m c hc]

/-- Where current production completes, the frozen fuel evaluator gives its outcome and final state at every large
    enough fuel. -/
theorem source_production_eventually (c : EvalCall) (hc : callbackSupplyDomain c = true) (s : EvalState)
    (hp : ProductionCompletes (evalUnbounded c) s) :
    ∃ n, ∀ m ≥ n, (historicalEvalFuel m c).runState s = (evalUnbounded c).runState s := by
  obtain ⟨n, hn⟩ := evalFuel_eventually c s hp
  exact ⟨n, fun m hm => by rw [sourceFuel_agree m c hc]; exact hn m hm⟩

/-- Where current production does not complete, no fuel of the frozen evaluator completes. -/
theorem source_production_incomplete (c : EvalCall) (hc : callbackSupplyDomain c = true) (s : EvalState)
    (hp : ¬ ProductionCompletes (evalUnbounded c) s) (m : Nat) : ¬ Completes (historicalEvalFuel m c) s :=
  fun hm => hp ((source_production_iff c hc s _).2 ⟨m, rfl, hm⟩).2

/-- **THE PUBLIC RUN** `runResultM`, for every received program, root-row facts and entry state: the current public
    run completes with `r` (outcome AND final state) exactly when the public run over the frozen fuel evaluator
    completes with `r` at some fuel (`PublicRunBridge.public_bridge`, `publicRun_fuel_agree`). -/
theorem runResultM_iff_historical (program : Expr) (rows : RootRowInputs) (s : EvalState)
    (r : Except Error Result × EvalState) :
    ((runResultM program rows).runState s = r ∧ ¬ PublicRunBridge.Incomplete r.1) ↔
      ∃ n, (PublicRunBridge.runResultWith (historicalEvalFuel n) program rows).runState s = r ∧
        ¬ PublicRunBridge.Incomplete r.1 := by
  rw [PublicRunBridge.public_bridge]
  simp only [publicRun_fuel_agree]

/-- … and its outcome is incomplete exactly when the frozen fuel public run is incomplete at every fuel. In the kernel
    this is not divergence (`PublicRunBridge`, module header). -/
theorem runResultM_incomplete_iff_historical (program : Expr) (rows : RootRowInputs) (s : EvalState) :
    PublicRunBridge.Incomplete ((runResultM program rows).runState s).1 ↔
      ∀ n, PublicRunBridge.Incomplete
        ((PublicRunBridge.runResultWith (historicalEvalFuel n) program rows).runState s).1 := by
  rw [PublicRunBridge.public_incomplete_iff]
  simp only [publicRun_fuel_agree]

/-! ## 9. Forged controls, kept apart

The domain is not a restriction of convenience. Each witness below leaves it in ONE way. -/

namespace Forged

/-- `Witness.oracle`'s binding answer is not the binder's: its control list is longer than the request's control
    arguments. -/
theorem witness_not_binderControls (e : Error) : ¬ BinderControls (Witness.oracle e) := by
  intro h
  exact h .mapBuiltin Witness.mapMetadata [] EvalCtx.empty [] {} Witness.bound {} rfl

/-- A cell-less control argument (the fixture seam) leaves the domain … -/
theorem handBuilt_outside (coll : ResolvedArgumentAlgorithm) (f : Algorithm) :
    suppliedCallback .mapBuiltin Witness.mapMetadata [coll, { need? := none, algorithm := f }] = false := rfl

/-- … and so does the dispatcher's request that carries it: no source request reaches one (`source_entries`). -/
theorem handBuilt_dispatch_outside (b : Builtin) (coll : ResolvedArgumentAlgorithm) (f : Algorithm) (ctx : EvalCtx)
    (env : ValEnv) :
    callbackSupplyDomain (.applyBuiltinCounted b [coll, { need? := none, algorithm := f }] ctx env) = false := rfl

/-- … and THE BINDER ITSELF carries it as the cell-less fallback control: under one callback descriptor every
    success of the binder, over every oracle and from every entry state, carries `[.algorithm f]`. -/
theorem bind_handBuilt (rec : EvalRec) (b : Builtin) (metadata : SequenceBuiltinMetadata)
    (d : SequenceBuiltinSuffixArgDescriptor) (hds : metadata.suffixArgs = [d]) (hk : d.kind = .algorithm)
    (coll : ResolvedArgumentAlgorithm) (f : Algorithm) (ctx : EvalCtx) (env : ValEnv) :
    OkPost (EvalBody.bindSequenceBuiltinArguments rec b metadata [coll, { need? := none, algorithm := f }] ctx env)
      fun bound => ∀ cs, controls? bound = some cs → cs = [.algorithm f] :=
  (bind_controlsFrom rec b metadata _ ctx env).weaken fun _ h cs hc => by
    have hp := controlsFrom_controls h cs hc
    rw [hds] at hp
    obtain ⟨arg, c, harg, rfl, hcf⟩ := PreparedFrom.single hp
    cases harg
    unfold ControlFrom at hcf
    rw [hk] at hcf
    rw [hcf]
    rfl

/-- Forged metadata: `map` under TWO callback descriptors. -/
def twoCallbacks : SequenceBuiltinMetadata := { suffixArgs := [{ name := "f" }, { name := "g" }] }

/-- The collection and two control arguments, ALL with cells. -/
def cellArgs : List ResolvedArgumentAlgorithm :=
  [{ need? := some 0, algorithm := Witness.identity }, { need? := some 1, algorithm := Witness.identity },
    { need? := some 2, algorithm := Witness.identity }]

/-- The binder's answer for them: one known position, the two supplied cells as they are. -/
def bound : BoundSequenceBuiltinArguments := .ordinary { items := [.atom 1] } [.needAlgorithm 1, .needAlgorithm 2]

/-- Every supplied cell survives (the controls ARE the binder's for these arguments), … -/
theorem bound_binderShaped : ControlsFrom twoCallbacks.suffixArgs cellArgs.tail bound := ⟨rfl, rfl, trivial⟩

/-- … but the metadata leaves the domain, … -/
theorem twoCallbacks_outside : suppliedCallback .mapBuiltin twoCallbacks cellArgs = false := rfl

/-- … the answer takes the eager fallback, … -/
theorem not_cellCallback : ¬ CellCallback .mapBuiltin bound := by
  intro h
  obtain ⟨a, ha⟩ := h (.inl rfl) (List.cons_ne_nil _ _)
  exact nomatch ha

/-- An oracle that answers the binding request with `bound` and fails every other request with `e`. -/
def oracle (e : Error) : EvalRec := fun c =>
  match c with
  | .bindSequenceBuiltinArguments .. => (pure bound : EvalM BoundSequenceBuiltinArguments)
  | _ => EvalM.error e

theorem historical_fails (e : Error) :
    ((historicalApplyBuiltinCountedSequence (oracle e) .mapBuiltin twoCallbacks cellArgs EvalCtx.empty []).runState
      {}).1 = .error e := rfl

/-- The current consumer builds the stage over the FIRST callback cell. -/
theorem current_builds (e : Error) :
    ((EvalBody.applyBuiltinCountedSequence (oracle e) .mapBuiltin twoCallbacks cellArgs EvalCtx.empty []).runState
      {}).1 = .ok (.listValue [.deferred 1], 1) := rfl

/-- … and the consumers differ. -/
theorem consumers_differ (e : Error) :
    historicalApplyBuiltinCountedSequence (oracle e) .mapBuiltin twoCallbacks cellArgs EvalCtx.empty [] ≠
      EvalBody.applyBuiltinCountedSequence (oracle e) .mapBuiltin twoCallbacks cellArgs EvalCtx.empty [] := by
  intro h
  have h1 := historical_fails e
  rw [h, current_builds e] at h1
  exact nomatch h1

end Forged

/-! ## 10. Boundary control: an empty pending stage

These inputs supply a pending list with zero candidates. An ordinary empty collection returns `[]` before stage
construction. A filter over ordinary nonempty input returns one candidate per position. Pending map and filter
preserve the number of candidates, as does a positive take (a non-positive take returns `[]`). Thus an empty
pending input differs from a stage with candidates whose verdicts all reject. Over every oracle and from every
entry state, after the binding answer, under metadata whose suffix is the one callback slot (the builtins' own):

* the outcome is the empty pending list, whatever the route;
* the stage ALLOCATES: `map` over a supplied cell nothing, `filter` over a supplied cell its Ready source; a
  callback WITHOUT a cell adds its stage callback cell, suspended and unprojected. Nothing reachable from the
  outcome names these cells: they are heap and resource observations only;
* NO REQUEST follows the binding answer — the run is the same for every oracle — so no callback is demanded or
  projected on any route.

The frozen consumer agrees over a supplied cell (`historical_map_supplied`, `historical_filter_supplied`), and over a
callback without a cell returns `[]`, allocating nothing (`historical_handBuilt`). -/

namespace EmptyPending

def mapMetadata : SequenceBuiltinMetadata := (sequenceBuiltinMetadata? .mapBuiltin).getD {}
def filterMetadata : SequenceBuiltinMetadata := (sequenceBuiltinMetadata? .filterBuiltin).getD {}

/-- The stage callback cell `LazyList.callbackCell` gives a callback without a cell. -/
def callbackCellOf (alg : Algorithm) : NeedCell :=
  { suspension := .expression (.algorithmExpr alg) EvalCtx.empty [], invocation := .stageCallback }

/-- The Ready source cell `filterCandidates` allocates for its candidates. -/
def sourceCell : NeedCell := { suspension := .ready (.pendingList [], 1) }

theorem callbackCell_unused (alg : Algorithm) :
    (callbackCellOf alg).state = .suspended ∧ (callbackCellOf alg).callable = .unprojected := ⟨rfl, rfl⟩

theorem map_supplied (rec : EvalRec) (metadata : SequenceBuiltinMetadata) (d : SequenceBuiltinSuffixArgDescriptor)
    (hmd : metadata.suffixArgs = [d]) (hd : d.kind = .algorithm) (args : List ResolvedArgumentAlgorithm)
    (ctx : EvalCtx) (env : ValEnv) {s₀ s₁ : EvalState} {a : Nat}
    (hbind : (rec.bindSequenceBuiltinArguments .mapBuiltin metadata args ctx env).runState s₀ =
      (.ok (.pendingCandidates [] [.needAlgorithm a]), s₁)) :
    (EvalBody.applyBuiltinCountedSequence rec .mapBuiltin metadata args ctx env).runState s₀ =
      (.ok (.pendingList [], 1), s₁) := by
  show (rec.bindSequenceBuiltinArguments .mapBuiltin metadata args ctx env >>= _).runState s₀ = _
  rw [EvalM.bind_runState, hbind]
  simp only [StageControlCheck.stageCallback_needAlgorithm .mapBuiltin metadata d hmd hd a]
  rfl

theorem map_handBuilt (rec : EvalRec) (args : List ResolvedArgumentAlgorithm) (ctx : EvalCtx) (env : ValEnv)
    {s₀ s₁ : EvalState} {alg : Algorithm}
    (hbind : (rec.bindSequenceBuiltinArguments .mapBuiltin mapMetadata args ctx env).runState s₀ =
      (.ok (.pendingCandidates [] [.algorithm alg]), s₁)) :
    (EvalBody.applyBuiltinCountedSequence rec .mapBuiltin mapMetadata args ctx env).runState s₀ =
      (.ok (.pendingList [], 1), { s₁ with needs := s₁.needs.push (callbackCellOf alg) }) := by
  show (rec.bindSequenceBuiltinArguments .mapBuiltin mapMetadata args ctx env >>= _).runState s₀ = _
  rw [EvalM.bind_runState, hbind]
  rfl

theorem filter_supplied (rec : EvalRec) (metadata : SequenceBuiltinMetadata) (d : SequenceBuiltinSuffixArgDescriptor)
    (hmd : metadata.suffixArgs = [d]) (hd : d.kind = .algorithm) (args : List ResolvedArgumentAlgorithm)
    (ctx : EvalCtx) (env : ValEnv) {s₀ s₁ : EvalState} {a : Nat}
    (hbind : (rec.bindSequenceBuiltinArguments .filterBuiltin metadata args ctx env).runState s₀ =
      (.ok (.pendingCandidates [] [.needAlgorithm a]), s₁)) :
    (EvalBody.applyBuiltinCountedSequence rec .filterBuiltin metadata args ctx env).runState s₀ =
      (.ok (.pendingList [], 1), { s₁ with needs := s₁.needs.push sourceCell }) := by
  show (rec.bindSequenceBuiltinArguments .filterBuiltin metadata args ctx env >>= _).runState s₀ = _
  rw [EvalM.bind_runState, hbind]
  simp only [StageControlCheck.stageCallback_needAlgorithm .filterBuiltin metadata d hmd hd a]
  rfl

theorem filter_handBuilt (rec : EvalRec) (args : List ResolvedArgumentAlgorithm) (ctx : EvalCtx) (env : ValEnv)
    {s₀ s₁ : EvalState} {alg : Algorithm}
    (hbind : (rec.bindSequenceBuiltinArguments .filterBuiltin filterMetadata args ctx env).runState s₀ =
      (.ok (.pendingCandidates [] [.algorithm alg]), s₁)) :
    (EvalBody.applyBuiltinCountedSequence rec .filterBuiltin filterMetadata args ctx env).runState s₀ =
      (.ok (.pendingList [], 1), { s₁ with needs := (s₁.needs.push (callbackCellOf alg)).push sourceCell }) := by
  show (rec.bindSequenceBuiltinArguments .filterBuiltin filterMetadata args ctx env >>= _).runState s₀ = _
  rw [EvalM.bind_runState, hbind]
  rfl

/-- The frozen consumer over a supplied cell, under any metadata: the current consumer's outcome and state under one
    callback slot (`map_supplied`). -/
theorem historical_map_supplied (rec : EvalRec) (metadata : SequenceBuiltinMetadata)
    (args : List ResolvedArgumentAlgorithm) (ctx : EvalCtx) (env : ValEnv) {s₀ s₁ : EvalState} {a : Nat}
    (hbind : (rec.bindSequenceBuiltinArguments .mapBuiltin metadata args ctx env).runState s₀ =
      (.ok (.pendingCandidates [] [.needAlgorithm a]), s₁)) :
    (historicalApplyBuiltinCountedSequence rec .mapBuiltin metadata args ctx env).runState s₀ =
      (.ok (.pendingList [], 1), s₁) := by
  unfold historicalApplyBuiltinCountedSequence
  rw [EvalM.bind_runState, hbind]
  rfl

/-- … and `filter_supplied`'s. -/
theorem historical_filter_supplied (rec : EvalRec) (metadata : SequenceBuiltinMetadata)
    (args : List ResolvedArgumentAlgorithm) (ctx : EvalCtx) (env : ValEnv) {s₀ s₁ : EvalState} {a : Nat}
    (hbind : (rec.bindSequenceBuiltinArguments .filterBuiltin metadata args ctx env).runState s₀ =
      (.ok (.pendingCandidates [] [.needAlgorithm a]), s₁)) :
    (historicalApplyBuiltinCountedSequence rec .filterBuiltin metadata args ctx env).runState s₀ =
      (.ok (.pendingList [], 1), { s₁ with needs := s₁.needs.push sourceCell }) := by
  unfold historicalApplyBuiltinCountedSequence
  rw [EvalM.bind_runState, hbind]
  rfl

/-- The frozen consumer over a callback without a cell: the empty pending list's values, none, are `[]` at once. -/
theorem historical_handBuilt (rec : EvalRec) (b : Builtin) (hb : b = .mapBuiltin ∨ b = .filterBuiltin)
    (metadata : SequenceBuiltinMetadata) (args : List ResolvedArgumentAlgorithm) (ctx : EvalCtx) (env : ValEnv)
    {s₀ s₁ : EvalState} {alg : Algorithm}
    (hbind : (rec.bindSequenceBuiltinArguments b metadata args ctx env).runState s₀ =
      (.ok (.pendingCandidates [] [.algorithm alg]), s₁)) :
    (historicalApplyBuiltinCountedSequence rec b metadata args ctx env).runState s₀ =
      (.ok (makeCollectionListResult []), s₁) := by
  unfold historicalApplyBuiltinCountedSequence
  rw [EvalM.bind_runState, hbind]
  rcases hb with rfl | rfl <;> rfl

end EmptyPending

/-! ## Axiom footprints -/

/-- info: 'KatLang.SuppliedCallbackCells.bind_controlsFrom' depends on axioms: [propext, Quot.sound] -/
#guard_msgs (whitespace := lax) in #print axioms bind_controlsFrom

/-- info: 'KatLang.SuppliedCallbackCells.replay_eq' depends on axioms: [propext, Classical.choice, Quot.sound] -/
#guard_msgs (whitespace := lax) in #print axioms replay_eq

/-- info: 'KatLang.SuppliedCallbackCells.fuel_agree_from' depends on axioms: [propext, Classical.choice, Quot.sound] -/
#guard_msgs (whitespace := lax) in #print axioms fuel_agree_from

/-- info: 'KatLang.SuppliedCallbackCells.sourceFuel_agree' depends on axioms: [propext, Classical.choice, Quot.sound] -/
#guard_msgs (whitespace := lax) in #print axioms sourceFuel_agree

/-- info: 'KatLang.SuppliedCallbackCells.source_entries' depends on axioms: [propext, Classical.choice, Quot.sound] -/
#guard_msgs (whitespace := lax) in #print axioms source_entries

/-- info: 'KatLang.SuppliedCallbackCells.source_mapFilter_entry' depends on axioms: [propext, Classical.choice, Quot.sound] -/
#guard_msgs (whitespace := lax) in #print axioms source_mapFilter_entry

/-- info: 'KatLang.SuppliedCallbackCells.openRunStops_handBuilt' depends on axioms: [propext, Classical.choice, Quot.sound] -/
#guard_msgs (whitespace := lax) in #print axioms openRunStops_handBuilt

/-- info: 'KatLang.SuppliedCallbackCells.public_run_entries' depends on axioms: [propext, Classical.choice, Quot.sound] -/
#guard_msgs (whitespace := lax) in #print axioms public_run_entries

/-- info: 'KatLang.SuppliedCallbackCells.publicRun_fuel_agree' depends on axioms: [propext, Classical.choice, Quot.sound] -/
#guard_msgs (whitespace := lax) in #print axioms publicRun_fuel_agree

/-- info: 'KatLang.SuppliedCallbackCells.publicRun_replay_agree' depends on axioms: [propext, Classical.choice, Quot.sound] -/
#guard_msgs (whitespace := lax) in #print axioms publicRun_replay_agree

/-- info: 'KatLang.SuppliedCallbackCells.runResultM_iff_historical' depends on axioms: [propext, Classical.choice, Quot.sound] -/
#guard_msgs (whitespace := lax) in #print axioms runResultM_iff_historical

end KatLang.SuppliedCallbackCells
