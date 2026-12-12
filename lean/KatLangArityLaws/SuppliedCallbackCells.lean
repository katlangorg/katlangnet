import KatLangArityLaws.BreakpointReplay
import KatLangArityLaws.PublicRunBridge
import KatLangArityLaws.StageControlCheck

open KatLang KatLang.EvaluatorCore

/-!
# Supplied callback cells survive binding (ledger E-33)

The binder carries each supplied callback as its own cell, and every `map` or `filter` request the evaluator issues
from a source request declares one callback.

* § 1 `OkPost m Q`: every SUCCESS of `m`, from EVERY entry state, satisfies `Q`. It is closed under `pure`, errors,
  `>>=`, normalization and the incomplete outcome.
* § 2–3 THE BINDER'S CONTROLS (`bind_controlsFrom`). For every oracle, builtin, metadata, argument list and context,
  from every entry state, a successful binding answer that carries controls carries ONE control per descriptor and
  control argument, in order: a callback descriptor's control is its argument's `LazyList.callbackSlot`, read without
  a request (`prepareItem_callback`), and every other descriptor's control is no callback. So a supplied callback cell
  SURVIVES binding as that same cell (`bind_suppliedCell`).
* § 4 THE DOMAIN (`suppliedCallback`): a `map` or `filter` request whose metadata declares one callback; every other
  builtin's request. The builtins' own metadata meets it (`suppliedCallback_own`). On the domain the binder's controls
  pass the stage control check (`StageControlCheck.CheckedCallback`: `checkedCallback_of_controlsFrom`,
  `bind_checkedCallback`).
* § 5 THE ORACLES (`BinderControls`): every step over every oracle, every fuel iterate, every breakpoint replay and
  production answer the binding request with the binder's controls.
* § 6 One more unit of fuel never loses a completed replay answer (`openBreakAt_mono`).
* § 7 THE SOURCE DOMAIN (`callbackSupplyDomain`) is closed under the evaluator's requests (`evalStep_congr_source`).
  Every request that a source request reaches lies in the domain, at every fuel (exhaustion
  included) and from every entry state (`source_entries`). So does every request of every public run
  (`public_run_entries`; `public_entries` for the observed roots). This includes a request issued at the fuel cutoff,
  because each entered body's dialogue asks only requests in the domain. Each `map` or `filter` request of the sequence
  consumer or the binder among them declares one callback
  (`source_mapFilter_entry`). So `handBuiltStop`, the breakpoint at a collection request outside the domain, changes no
  source run (`handReplay_eq_fuel`), and the observation never stops there on a program it accepts
  (`openRunStops_handBuilt`).
* § 8 FORGED CONTROLS, kept apart (`Forged`). Forged two-callback metadata with every cell supplied gives a
  binder-shaped answer outside the domain. The consumer builds its stage over the first callback cell
  (`Forged.current_builds`).
* § 9 measures the cells built over a supplied empty pending list (`EmptyPending`) and checks callback demand.

E-18.11 records the separate heap-insertion proof for the ordinary collection consumer.
Behavioral runs are in `SuppliedCallbackCellsGuards.lean`.
-/

namespace KatLang.SuppliedCallbackCells

open BreakpointReplay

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
  { need := arg.need, source? := arg.source? }

theorem collectSequenceCallableCallItems_eq (args : List ResolvedArgumentAlgorithm) :
    collectSequenceCallableCallItems args = args.map callItem := rfl

/-- A prepared control that is no callback: a demanded value, a whole number or a deferred call item. -/
def ValueControl : PreparedSequenceBuiltinSuffixArg → Prop
  | .value _ | .wholeNumber _ | .deferred _ => True
  | _ => False

/-- The control binding prepares under one descriptor for one argument: a CALLBACK descriptor's control is the
    argument's `LazyList.callbackSlot` (its supplied cell), and every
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
  rfl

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
    `LazyList.callbackSlot`: the supplied cell is carried as that same cell (`.needAlgorithm`). Every other
    descriptor's control is no callback. -/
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

/-- A callback descriptor's control is the argument's own cell. -/
theorem controlFrom_cell {d : SequenceBuiltinSuffixArgDescriptor} {arg : ResolvedArgumentAlgorithm}
    {c : PreparedSequenceBuiltinSuffixArg} (h : ControlFrom d arg c) (hd : d.kind = .algorithm) {a : Nat}
    (ha : arg.need = a) : c = .needAlgorithm a := by
  unfold ControlFrom at h
  rw [hd] at h
  rw [h, ← ha]
  rfl

/-- **SUPPLIED CELLS SURVIVE**, position by position: at every callback descriptor the
    prepared control is its argument's cell. -/
theorem PreparedFrom.cell : ∀ {ds : List SequenceBuiltinSuffixArgDescriptor} {args : List ResolvedArgumentAlgorithm}
    {cs : List PreparedSequenceBuiltinSuffixArg}, PreparedFrom ds args cs →
    ∀ (i : Nat) (d : SequenceBuiltinSuffixArgDescriptor) (arg : ResolvedArgumentAlgorithm) (a : Nat),
      ds[i]? = some d → d.kind = .algorithm → args[i]? = some arg → arg.need = a →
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

/-- **THE BINDER KEEPS EVERY SUPPLIED CALLBACK CELL**, for every oracle, builtin, metadata, argument list and context,
    from every entry state: in every successful binding answer that carries controls, the control at a callback
    descriptor is the cell of its control argument (`args.tail`). -/
theorem bind_suppliedCell (rec : EvalRec) (b : Builtin) (metadata : SequenceBuiltinMetadata)
    (args : List ResolvedArgumentAlgorithm) (ctx : EvalCtx) (env : ValEnv) :
    OkPost (EvalBody.bindSequenceBuiltinArguments rec b metadata args ctx env) fun bound =>
      ∀ cs, controls? bound = some cs →
        ∀ (i : Nat) (d : SequenceBuiltinSuffixArgDescriptor) (arg : ResolvedArgumentAlgorithm) (a : Nat),
          metadata.suffixArgs[i]? = some d → d.kind = .algorithm → args.tail[i]? = some arg →
          arg.need = a → cs[i]? = some (.needAlgorithm a) :=
  (bind_controlsFrom rec b metadata args ctx env).weaken fun _ h cs hc =>
    PreparedFrom.cell (controlsFrom_controls h cs hc)

/-! ## 4. The domain -/

/-- **THE DOMAIN** of one collection request: a `map` or `filter` request whose metadata declares ONE callback
    as its entire suffix; every other builtin's request. The closure proof for source entries is in § 7. -/
def suppliedCallback (b : Builtin) (metadata : SequenceBuiltinMetadata) : Bool :=
  match b with
  | .mapBuiltin | .filterBuiltin => decide (metadata.suffixArgs.map (·.kind) = [.algorithm])
  | _ => true

/-- `map`'s own metadata declares ONE callback and nothing else. -/
theorem mapMetadata_callback :
    (sequenceBuiltinMetadata? .mapBuiltin).map (fun m => m.suffixArgs.map (·.kind)) = some [.algorithm] := rfl

/-- `filter`'s own metadata declares ONE callback and nothing else. -/
theorem filterMetadata_callback :
    (sequenceBuiltinMetadata? .filterBuiltin).map (fun m => m.suffixArgs.map (·.kind)) = some [.algorithm] := rfl

/-- `map`'s and `filter`'s own metadata satisfy the domain. -/
theorem suppliedCallback_own (b : Builtin) (metadata : SequenceBuiltinMetadata)
    (hm : sequenceBuiltinMetadata? b = some metadata) : suppliedCallback b metadata = true := by
  cases b <;> simp only [suppliedCallback]
  case mapBuiltin =>
    have h := mapMetadata_callback
    rw [hm] at h
    simp only [Option.map_some, Option.some.injEq] at h
    simp [h]
  case filterBuiltin =>
    have h := filterMetadata_callback
    rw [hm] at h
    simp only [Option.map_some, Option.some.injEq] at h
    simp [h]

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

/-- **IN THE DOMAIN THE BINDER'S CONTROLS PASS THE STAGE CONTROL CHECK** (owner decision 2026-12-08, option 1): under
    the domain's one callback slot a `map` or `filter` answer carries ONE supplied cell, which the check passes. -/
theorem checkedCallback_of_controlsFrom {b : Builtin} {metadata : SequenceBuiltinMetadata}
    {args : List ResolvedArgumentAlgorithm} {bound : BoundSequenceBuiltinArguments}
    (hd : suppliedCallback b metadata = true) (hc : ControlsFrom metadata.suffixArgs args.tail bound) :
    StageControlCheck.CheckedCallback b metadata bound := by
  have key : (b = .mapBuiltin ∨ b = .filterBuiltin) → ∀ cs, PreparedFrom metadata.suffixArgs args.tail cs →
      StageControlCheck.StageControls metadata.suffixArgs cs := by
    intro hb cs hp
    have hd' : decide (metadata.suffixArgs.map (·.kind) = [.algorithm]) = true := by
      rcases hb with rfl | rfl <;> exact hd
    obtain ⟨d, hds, hk⟩ := oneCallback (of_decide_eq_true hd')
    rw [hds] at hp ⊢
    obtain ⟨arg, c, _, rfl, hcf⟩ := PreparedFrom.single hp
    rw [controlFrom_cell hcf hk rfl]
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
    (args : List ResolvedArgumentAlgorithm) (ctx : EvalCtx) (env : ValEnv) (hd : suppliedCallback b metadata = true) :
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

theorem binderControls_evalFuel : ∀ n, BinderControls (evalFuel n)
  | 0 => fun _ _ _ _ _ => OkPost.incomplete
  | Nat.succ n => fun b metadata args ctx env =>
    OkPost.normalizeIncomplete (binderControls_evalStep (evalFuel n) b metadata args ctx env)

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

/-! ## 6. A completed replay answer and more fuel -/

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

/-! ## 7. The source domain -/

/-- The domain's condition on one request: every request but a collection request outside `suppliedCallback`. -/
def suppliedCallbackCall : EvalCall → Bool
  | .applyBuiltinCountedSequence b metadata _ _ _ => suppliedCallback b metadata
  | _ => true

/-- THE BREAKPOINT OF THE DOMAIN: a collection request outside it, from every state. -/
def handBuiltStop (c : EvalCall) (_ : EvalState) : Bool := !suppliedCallbackCall c

/-! ### Closure of source requests

Changing oracle answers outside `callbackSupplyDomain` leaves every production step inside it unchanged.
The dispatcher forwards its own metadata and the binder receives the same metadata as the consumer.
The induction over fuel therefore covers exhaustion as well as terminating successes and errors. -/

/-- The source domain: the sequence consumer's and the binder's requests carry the callback metadata of the
    builtins' own. Public roots enter through other requests. -/
def callbackSupplyDomain : EvalCall → Bool
  | .applyBuiltinCountedSequence b metadata _ _ _ | .bindSequenceBuiltinArguments b metadata _ _ _ =>
    suppliedCallback b metadata
  | _ => true

private theorem callbackSupplyDomain_supplied {c : EvalCall} (hc : callbackSupplyDomain c = true) : suppliedCallbackCall c = true := by
  cases c <;> first | rfl | exact hc

/-- Suppress requests outside the source domain. -/
private def restrictCalls (rec : EvalRec) : EvalRec := fun c =>
  if callbackSupplyDomain c then rec c else EvalM.incomplete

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
  case applyBuiltinCounted b args ctx env =>
    cases hm : sequenceBuiltinMetadata? b with
    | some metadata =>
      have hs : callbackSupplyDomain (.applyBuiltinCountedSequence b metadata args ctx env) = true :=
        suppliedCallback_own b metadata hm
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

/-- Stopping on any collection entry outside the domain preserves the *entire* fuel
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

/-- A completed run from a source entry has a derivation that enters no request outside the domain. -/
theorem source_avoiding (n : Nat) (c : EvalCall) (hc : callbackSupplyDomain c = true) (s : EvalState)
    (completed : Completes (evalFuel n c) s) :
    AvoidingDerives (fun q _ => !callbackSupplyDomain q) n c s ((evalFuel n c).runState s) := by
  apply (avoidingDerives_iff ..).2
  rw [sourceReplay_eq_fuel n c hc]
  exact ⟨rfl, completed⟩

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
    request declares ONE callback as its entire suffix. -/
theorem source_mapFilter_entry (n : Nat) (c : EvalCall) (s : EvalState) (hc : callbackSupplyDomain c = true)
    (e : Entry) (he : e ∈ (history (fun _ _ => false) n c s).entries) {b : Builtin}
    (hb : b = .mapBuiltin ∨ b = .filterBuiltin) {metadata : SequenceBuiltinMetadata}
    {args : List ResolvedArgumentAlgorithm} {ctx : EvalCtx} {env : ValEnv}
    (hcall : e.call = .applyBuiltinCountedSequence b metadata args ctx env ∨
      e.call = .bindSequenceBuiltinArguments b metadata args ctx env) :
    metadata.suffixArgs.map (·.kind) = [.algorithm] := by
  have h := source_entries n c s hc e he
  have hs : suppliedCallback b metadata = true := by
    rcases hcall with hcall | hcall <;> rw [hcall] at h <;> exact h
  rcases hb with rfl | rfl <;> exact of_decide_eq_true hs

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

/-! ### The domain's breakpoint never stops a source run -/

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

/-- **THE OBSERVATION NEVER STOPS AT THE DOMAIN'S BREAKPOINT**: `openRunStops expr handBuiltStop` is `some false` for
    every program `openRunRoot?` accepts and `none` for every other. -/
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

/-! ## 8. Forged controls, kept apart

The witness below leaves the domain through its metadata alone. -/

namespace Forged

/-- Forged metadata: `map` under TWO callback descriptors. -/
def twoCallbacks : SequenceBuiltinMetadata := { suffixArgs := [{ name := "f" }, { name := "g" }] }

/-- The collection and two control arguments. -/
def cellArgs : List ResolvedArgumentAlgorithm := [{ need := 0 }, { need := 1 }, { need := 2 }]

/-- The binder's answer for them: one known position, the two supplied cells as they are. -/
def bound : BoundSequenceBuiltinArguments := .ordinary { items := [.atom 1] } [.needAlgorithm 1, .needAlgorithm 2]

/-- Every supplied cell survives (the controls ARE the binder's for these arguments), … -/
theorem bound_binderShaped : ControlsFrom twoCallbacks.suffixArgs cellArgs.tail bound := ⟨rfl, rfl, trivial⟩

/-- … but the metadata leaves the domain. -/
theorem twoCallbacks_outside : suppliedCallback .mapBuiltin twoCallbacks = false := rfl

/-- An oracle that answers the binding request with `bound` and fails every other request with `e`. -/
def oracle (e : Error) : EvalRec := fun c =>
  match c with
  | .bindSequenceBuiltinArguments .. => (pure bound : EvalM BoundSequenceBuiltinArguments)
  | _ => EvalM.error e

/-- The consumer builds the stage over the FIRST callback cell. -/
theorem current_builds (e : Error) :
    ((EvalBody.applyBuiltinCountedSequence (oracle e) .mapBuiltin twoCallbacks cellArgs EvalCtx.empty []).runState
      {}).1 = .ok (.listValue [.deferred 1], 1) := rfl

end Forged

/-! ## 9. Boundary control: an empty pending stage

These inputs supply a pending list with zero candidates. An ordinary empty collection returns `[]` before stage
construction. A filter over ordinary nonempty input returns one candidate per position. Pending map and filter
preserve the number of candidates, as does a positive take (a non-positive take returns `[]`). Thus an empty
pending input differs from a stage with candidates whose verdicts all reject. Over every oracle and from every
entry state, after the binding answer, under metadata whose suffix is the one callback slot (the builtins' own):

* the outcome is the empty pending list;
* `map` allocates nothing and `filter` its Ready source. Nothing reachable from the
  outcome names that cell: it is a heap and resource observation only;
* NO REQUEST follows the binding answer — the run is the same for every oracle — so no callback is demanded or
  projected. -/

namespace EmptyPending

def mapMetadata : SequenceBuiltinMetadata := (sequenceBuiltinMetadata? .mapBuiltin).getD {}
def filterMetadata : SequenceBuiltinMetadata := (sequenceBuiltinMetadata? .filterBuiltin).getD {}

/-- The Ready source cell `filterCandidates` allocates for its candidates. -/
def sourceCell : NeedCell := { suspension := .ready (.pendingList [], 1) }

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

end EmptyPending

/-! ## Axiom footprints -/

/-- info: 'KatLang.SuppliedCallbackCells.bind_controlsFrom' depends on axioms: [propext, Quot.sound] -/
#guard_msgs (whitespace := lax) in #print axioms bind_controlsFrom

/-- info: 'KatLang.SuppliedCallbackCells.source_entries' depends on axioms: [propext, Classical.choice, Quot.sound] -/
#guard_msgs (whitespace := lax) in #print axioms source_entries

/-- info: 'KatLang.SuppliedCallbackCells.source_mapFilter_entry' depends on axioms: [propext, Classical.choice, Quot.sound] -/
#guard_msgs (whitespace := lax) in #print axioms source_mapFilter_entry

/-- info: 'KatLang.SuppliedCallbackCells.openRunStops_handBuilt' depends on axioms: [propext, Classical.choice, Quot.sound] -/
#guard_msgs (whitespace := lax) in #print axioms openRunStops_handBuilt

/-- info: 'KatLang.SuppliedCallbackCells.public_run_entries' depends on axioms: [propext, Classical.choice, Quot.sound] -/
#guard_msgs (whitespace := lax) in #print axioms public_run_entries

end KatLang.SuppliedCallbackCells
