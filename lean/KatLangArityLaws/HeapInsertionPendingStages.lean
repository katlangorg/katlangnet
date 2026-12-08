import KatLangArityLaws.HeapInsertionPrivatePaths
import KatLangArityLaws.HandBuiltCallbackStages

open KatLang KatLang.CallPlan KatLang.EvaluatorCore

/-!
# The consumer's pending exits under the heap insertion (ledger E-18.11, E-33)

`HeapInsertionPendingCandidates.lean` proves the per-body insertion equation for the binder's pending exit: on the
shifted call the plan side binds the current shift of production's pending binding. The consumer
`EvalBody.applyBuiltinCountedSequence` then reads that binding, and its lazy stages ALLOCATE: `take` a limit, a source
and per candidate an offset and a verdict cell, `map` one position cell per candidate, `filter` a source and per
candidate an offset and a verdict cell. This module proves the allocation law that relates those allocations to
`HeapInsertion.embed`, and with it the consumer's pending exits.

* § 1 THE ALLOCATION LAW. When the production heap reaches the insertion base and the plan cell lies below it, the
  embedding of a push is the plan-side push of the shifted cell (`embed_push`; the pushed cell is never the plan cell,
  `embedCell_pushed`), and the plan side's allocation of the shifted suspension from the embedding returns the
  SHIFTED address of production's fresh cell and ends in the embedding of production's state (`allocateNeedAs_inserted`;
  the plan-side heap size is the shifted production size, `embed_size`).
* § 2 `Allocates ι f mp mo`: from every production state whose heap reaches the base, `mp` from the embedding answers
  `mo`'s outcome mapped by `f` and ends in the embedding of its state, and the heap does not shrink. It is closed under
  `pure`, errors, stateless reads, `>>=` (the plan side continues on the IMAGE of production's value) and
  `List.mapM`, and allocations satisfy it with `f = Site.addr`.
* § 3 THE THREE STAGES over a pending list (`takeCandidates_inserted`, `mapCandidates_inserted`,
  `filterCandidates_inserted`): on the shifted candidates, with the shifted callback cell, context and values, each
  stage is production's with its value shifted by `shiftResult`. Every address a stage writes into a fresh cell — a
  candidate's cells, the callback cell, an earlier fresh cell — is the plan side's image of production's.
* § 4 THE CONTROLS. `take`'s COUNT CONTROL reads the same count from shifted controls, outcome and error alike
  (`expectWholeNumber_shift`), and touches no state (`expectWholeNumber_stateless`). The CALLBACK CELL of a `map` or
  `filter` stage (`stageCallback`: check the controls, then transfer a supplied callback cell or allocate ONE fresh
  cell for a callback without one) is read from the shifted controls as production's: a supplied cell's address shifted, the fresh
  cell allocated at the shifted address, a refusal with the same error and nothing allocated
  (`callbackCell_inserted`, `stageCallback_inserted`). The STAGE CONTROL CHECK
  (`LazyList.checkStageCallback`) is the same check on the shifted controls (`checkStageCallback_shift`).
* § 5 THE EXITS. Every exit of the consumer at a pending binding is proved (`PendingExit`, `pendingExit_total`):
  `take` with every control list, `map` and `filter` with every control list, every other builtin's arity refusal.
  Until 2026-12-05 `map` and `filter` whose controls were not one callback cell took an EAGER FALLBACK, which this
  module did not cover; they now build the same stage over the cell `stageCallback` supplies
  (`HandBuiltCallbackStages.lean`). The arms are restated as run equations from the binder's answer
  (`take_pending_run`; `map_pending_run` and `filter_pending_run` for one callback cell under one callback slot,
  `mapStage_pending_run` and
  `filterStage_pending_run` for every control list; `other_pending_run`; each closed by unfolding the model, so a
  change of its arm breaks them). `pendingStep_inserted`: for EVERY pair of recursive answers, when production's
  binder request answers a pending binding and the plan side's request on the shifted call answers its current
  shift, the plan side's consumer step is production's with its value shifted by `shiftCounted` and its final state
  embedded. For `take` that covers its three control outcomes: a refused count, a non-positive count, a positive
  count; for `map` and `filter` a supplied cell, a callback without a cell and a refused control list.
  `pendingStep_after_bind_inserted` unfolds one more evaluator step so the binder itself runs on both sides. Its two
  answers follow from `bind_pending_inserted`.
* § 6 THE DISCHARGED FRAGMENT. `BodyInsertedAt Q P base count plan c S` is `PlanAlgorithmBridge.BodyInserted`'s
  obligation at ONE call `c` on the production states that `S` selects; with every state selected the fragments at the
  calls of `Q` ARE `BodyInserted` (`bodyInserted_iff_at`), and fragments at one call combine
  (`BodyInsertedAt.union`). `consumer_pending_bodyInsertedAt` discharges the fragment at
  `applyBuiltinCountedSequence b metadata args ctx env` on `PendingExitAt` — the states where its binder request
  answers a pending binding on a proved exit, which is every state where it answers a pending binding
  (`pendingExitAt_iff`) — given that `Q` holds the binder request and `P` implies `Frame` at the insertion. Its
  recursive premises are exactly `BodyInserted`'s; the binder's answer comes from them
  (`HeapInsertionPendingCandidates.simulates_forward`).
* § 7 WHAT EACH EXIT ALLOCATES, for every recursive answer: a stage only APPENDS cells (`Appends`), `take`
  `2 + 2n` for a positive count and none otherwise (`takeCandidates_appends`), `map` `n` (`mapCandidates_appends`),
  `filter` `1 + 2n` (`filterCandidates_appends`); at the step, a refused count fails with nothing allocated
  (`take_count_refused`), a non-positive count is `[]` at count one with nothing allocated (`take_count_nonpositive`),
  and the step appends exactly the stage's cells (`take_count_appends`, `map_step_appends`, `filter_step_appends`,
  over a supplied cell under one callback slot). A supplied cell adds nothing there (`stageCallback_cell_appends`).
  A callback without a cell adds its ONE cell under the builtin's own metadata (`stageCallback_handBuilt_appends`;
  `map` `1 + n`, `mapHandBuilt_step_appends`; `filter` `2 + 2n`, `filterHandBuilt_step_appends`), and a control list
  the metadata does not describe fails with nothing allocated (`stageCallback_refused`).

`HeapInsertionPendingStagesGuards.lean` runs the production consumer on both sides of one inserted cell.

NOT proved here (ledger E-18.11): the consumer after the binder's failure or after its three other alternatives, which
`HeapInsertionConsumerExits.lean` proves on every exit with this module's allocation law
(`HeapInsertionConsumerExits.consumer_bodyInsertedAt`), and the preservation on production runs of an invariant `P`
that implies `Frame` (`HeapInsertionInvariant.lean` states it as `Framed base plan` and reduces its preservation to
that of `Unrecorded plan`). The binder itself has a theorem for every exit on its probe-stable domain
(`HeapInsertionBinderExits.bind_bodyInsertedAt`). This module changes
neither the historical table nor the evaluator.
-/

namespace KatLang.HeapInsertionPendingStages

open KatLang.HeapInsertion
open KatLang.HeapInsertionPrivatePaths (embedNeeds_push)
open KatLang.PlanAlgorithmBridge (Simulates BodyInserted)
open KatLang.PlanConservativity (Keeps)
open KatLang.HeapInsertionPendingCandidates (simulates_forward bind_pending_inserted ProbeMisses CoversControlDemands)

/-! ## 1. The allocation law -/

/-- A pushed production cell is never the plan cell: the plan cell lies below the insertion and the push is at or
    above it. Its plan-side cell is its shift. -/
theorem embedCell_pushed (ι : Insertion) (s : EvalState) (c : NeedCell) (hb : ι.base ≤ s.needs.size)
    (hplan : ι.plan < ι.base) : embedCell ι s.needs.size c = shiftCell ι.site c := by
  unfold embedCell
  exact ite_eq_right (by omega)

/-- The plan-side heap is the production heap and the inserted cells: its size is the shifted production size. -/
theorem embed_size (ι : Insertion) (s : EvalState) (hb : ι.base ≤ s.needs.size) :
    (embed ι s).needs.size = ι.site.addr s.needs.size := by
  show (embedNeeds ι s.needs).size = _
  rw [embedNeeds_size ι s.needs hb, ι.site.addr_ge hb]
  rfl

/-- **Pushing at or above the insertion.** When the production heap reaches the insertion base and the plan cell
    lies below it, the embedding of production's push is the plan-side push of the shifted cell. -/
theorem embed_push (ι : Insertion) (s : EvalState) (c : NeedCell) (hb : ι.base ≤ s.needs.size)
    (hplan : ι.plan < ι.base) :
    embed ι { s with needs := s.needs.push c } = { embed ι s with needs := (embed ι s).needs.push (shiftCell ι.site c) } := by
  have h := embedNeeds_push ι s.needs c hb
  rw [embedCell_pushed ι s c hb hplan] at h
  show { embed ι s with needs := embedNeeds ι (s.needs.push c) } = _
  rw [h]
  rfl

/-- **THE ALLOCATION LAW.** Under the same two conditions the plan side's allocation of the shifted suspension, from
    the plan-side state, returns the shifted address of production's fresh cell and ends in the embedding of
    production's state after its allocation. -/
theorem allocateNeedAs_inserted (ι : Insertion) (role : NeedInvocationRole) (susp : NeedSuspension) (s : EvalState)
    (hb : ι.base ≤ s.needs.size) (hplan : ι.plan < ι.base) :
    (allocateNeedAs role (shiftSuspension ι.site susp)).runState (embed ι s) =
      (.ok (ι.site.addr s.needs.size),
        embed ι { s with needs := s.needs.push { suspension := susp, invocation := role } }) := by
  rw [embed_push ι s _ hb hplan, ← embed_size ι s hb]
  rfl

/-! ## 2. Allocating computations under the insertion -/

/-- **`mp` is `mo` under the insertion `ι`, its value mapped by `f`.** From every production state whose heap reaches the
    insertion base, the plan-side run from the embedding answers production's outcome mapped by `f` and ends in the
    embedding of production's final state; production's heap does not shrink. -/
def Allocates {α β : Type} (ι : Insertion) (f : α → β) (mp : EvalM β) (mo : EvalM α) : Prop :=
  ∀ s, ι.base ≤ s.needs.size →
    mp.runState (embed ι s) = (Except.map f (mo.runState s).1, embed ι (mo.runState s).2) ∧
      s.needs.size ≤ (mo.runState s).2.needs.size

theorem allocates_pure {α β : Type} (ι : Insertion) (f : α → β) (a : α) :
    Allocates ι f (pure (f a)) (pure a) :=
  fun _ _ => ⟨rfl, Nat.le_refl _⟩

theorem allocates_error {α β : Type} (ι : Insertion) (f : α → β) (e : Error) :
    Allocates ι f (EvalM.error e) (EvalM.error e) :=
  fun _ _ => ⟨rfl, Nat.le_refl _⟩

/-- A computation that reads and writes no state, run on both sides. -/
theorem allocates_stateless {α : Type} (ι : Insertion) (m : EvalM α) (h : ∃ o, ∀ s, m.runState s = (o, s)) :
    Allocates ι id m m := by
  obtain ⟨o, ho⟩ := h
  intro s _
  rw [ho, ho]
  cases o <;> exact ⟨rfl, Nat.le_refl _⟩

/-- **Sequencing.** The plan side's continuation runs on the image of production's value. -/
theorem allocates_bind {α β γ δ : Type} {ι : Insertion} {f : α → β} {g : γ → δ} {mp : EvalM β} {mo : EvalM α}
    {kp : β → EvalM δ} {ko : α → EvalM γ} (h : Allocates ι f mp mo) (hk : ∀ a, Allocates ι g (kp (f a)) (ko a)) :
    Allocates ι g (mp >>= kp) (mo >>= ko) := by
  intro s hb
  obtain ⟨hrun, hgrow⟩ := h s hb
  rw [EvalM.bind_runState, EvalM.bind_runState, hrun]
  rcases hmo : mo.runState s with ⟨_ | a, t⟩
  · rw [hmo] at hgrow
    exact ⟨rfl, hgrow⟩
  · rw [hmo] at hgrow
    obtain ⟨hrun', hgrow'⟩ := hk a t (Nat.le_trans hb hgrow)
    exact ⟨hrun', Nat.le_trans hgrow hgrow'⟩

/-- **An allocation**, from the allocation law: the plan side allocates the shifted suspension at the shifted
    address. -/
theorem allocates_allocateAs (ι : Insertion) (hplan : ι.plan < ι.base) (role : NeedInvocationRole)
    (susp : NeedSuspension) :
    Allocates ι ι.site.addr (allocateNeedAs role (shiftSuspension ι.site susp)) (allocateNeedAs role susp) := by
  intro s hb
  refine ⟨allocateNeedAs_inserted ι role susp s hb hplan, ?_⟩
  show s.needs.size ≤ (s.needs.push _).size
  rw [Array.size_push]
  exact Nat.le_succ _

theorem allocates_allocateNeed (ι : Insertion) (hplan : ι.plan < ι.base) (susp : NeedSuspension) :
    Allocates ι ι.site.addr (allocateNeed (shiftSuspension ι.site susp)) (allocateNeed susp) :=
  allocates_allocateAs ι hplan .supplied susp

theorem allocates_readyNeed (ι : Insertion) (hplan : ι.plan < ι.base) (v : CountedResult) :
    Allocates ι ι.site.addr (readyNeed (shiftCounted ι.site v)) (readyNeed v) :=
  allocates_allocateAs ι hplan .supplied (.ready v)

/-- **A loop of allocating steps** (`List.mapM`'s accumulator loop): the plan side runs each step on the image of
    production's element and collects the images of production's values. -/
theorem allocates_mapM_loop {α β γ δ : Type} (ι : Insertion) {f : γ → δ} (h : α → β) (gp : β → EvalM δ)
    (go : α → EvalM γ) (hstep : ∀ x, Allocates ι f (gp (h x)) (go x)) :
    ∀ (xs : List α) (acc : List γ),
      Allocates ι (List.map f) (List.mapM.loop gp (xs.map h) (acc.map f)) (List.mapM.loop go xs acc)
  | [], acc => by
    show Allocates ι (List.map f) (pure (acc.map f).reverse) (pure acc.reverse)
    rw [← List.map_reverse]
    exact allocates_pure ι _ _
  | x :: xs, acc => by
    show Allocates ι (List.map f) (gp (h x) >>= fun b => List.mapM.loop gp (xs.map h) (b :: acc.map f))
      (go x >>= fun b => List.mapM.loop go xs (b :: acc))
    exact allocates_bind (hstep x) fun b => allocates_mapM_loop ι h gp go hstep xs (b :: acc)

theorem allocates_mapM {α β γ δ : Type} (ι : Insertion) {f : γ → δ} (h : α → β) (gp : β → EvalM δ)
    (go : α → EvalM γ) (hstep : ∀ x, Allocates ι f (gp (h x)) (go x)) (xs : List α) :
    Allocates ι (List.map f) ((xs.map h).mapM gp) (xs.mapM go) :=
  allocates_mapM_loop ι h gp go hstep xs []

/-! ## 3. The three lazy stages over a pending list -/

/-- The candidate map of `shiftCandidates`, as a function. -/
def shiftPair (σ : Site) (c : Nat × Nat) : Nat × Nat := (σ.addr c.1, σ.addr c.2)

theorem shiftCandidates_eq_map (σ : Site) (cs : List (Nat × Nat)) : shiftCandidates σ cs = cs.map (shiftPair σ) :=
  rfl

/-- The numbered candidates of a shifted list are the numbered candidates, each candidate shifted. -/
theorem zipIdx_shiftCandidates (σ : Site) (cs : List (Nat × Nat)) :
    (shiftCandidates σ cs).zipIdx = cs.zipIdx.map (Prod.map (shiftPair σ) id) := by
  rw [shiftCandidates_eq_map, List.zipIdx_map]

/-- **`take` over a pending list.** A non-positive count allocates nothing on either side; a positive count allocates
    the limit and source cells and, per candidate, its offset cell and its `takenBuiltin` verdict cell. On the plan side
    every one of them is the shifted cell at the shifted address, and the result is the shifted pending list. -/
theorem takeCandidates_inserted (ι : Insertion) (hplan : ι.plan < ι.base) (count : Int) (cs : List (Nat × Nat)) :
    Allocates ι (shiftResult ι.site) (LazyList.takeCandidates count (shiftCandidates ι.site cs))
      (LazyList.takeCandidates count cs) := by
  unfold LazyList.takeCandidates
  by_cases hc : count ≤ 0
  · simp only [hc, ↓reduceIte]
    exact allocates_pure ι (shiftResult ι.site) (.listValue [])
  · simp only [hc, ↓reduceIte]
    refine allocates_bind (allocates_readyNeed ι hplan (.atom count, 1)) fun limit => ?_
    refine allocates_bind (allocates_readyNeed ι hplan (.pendingList cs, 1)) fun source => ?_
    refine allocates_bind (f := List.map (shiftPair ι.site)) ?_
      fun taken => allocates_pure ι (shiftResult ι.site) (.pendingList taken)
    rw [zipIdx_shiftCandidates]
    refine allocates_mapM ι (Prod.map (shiftPair ι.site) id) _ _ (fun e => ?_) cs.zipIdx
    refine allocates_bind (allocates_readyNeed ι hplan (.atom (Int.ofNat e.2), 1)) fun before => ?_
    refine allocates_bind (allocates_allocateNeed ι hplan (.applied (.builtin .takenBuiltin)
      [(limit, none), (e.1.2, none), (source, none), (before, none)] EvalCtx.empty [] "take")) fun verdict => ?_
    exact allocates_pure ι (shiftPair ι.site) (e.1.1, verdict)

/-- **`map` over a pending list, with the mapper's cell.** Per candidate ONE `mappedBuiltin` position cell over the
    candidate's position cell and the mapper cell; the verdict cell is kept. -/
theorem mapCandidates_inserted (ι : Insertion) (hplan : ι.plan < ι.base) (mapper : Nat) (ctx : EvalCtx) (env : ValEnv)
    (cs : List (Nat × Nat)) :
    Allocates ι (shiftResult ι.site)
      (LazyList.mapCandidates (ι.site.addr mapper, none) (shiftCtx ι.site ctx) (shiftValEnv ι.site env)
        (shiftCandidates ι.site cs))
      (LazyList.mapCandidates (mapper, none) ctx env cs) := by
  unfold LazyList.mapCandidates
  refine allocates_bind (f := List.map (shiftPair ι.site)) ?_
    fun mapped => allocates_pure ι (shiftResult ι.site) (.pendingList mapped)
  refine allocates_mapM ι (shiftPair ι.site) _ _ (fun c => ?_) cs
  refine allocates_bind (allocates_allocateNeed ι hplan (.applied (.builtin .mappedBuiltin)
    [(c.1, none), (mapper, none)] ctx env "map transform")) fun position => ?_
  exact allocates_pure ι (shiftPair ι.site) (position, c.2)

/-- **`filter` over a pending list, with the predicate's cell.** One source cell holding the pending list, then per
    candidate its offset cell and its `keptBuiltin` verdict cell over the predicate cell, the candidate's two cells,
    the source and the offset; the position cell is kept. -/
theorem filterCandidates_inserted (ι : Insertion) (hplan : ι.plan < ι.base) (predicate : Nat) (ctx : EvalCtx)
    (env : ValEnv) (cs : List (Nat × Nat)) :
    Allocates ι (shiftResult ι.site)
      (LazyList.filterCandidates (ι.site.addr predicate, none) (shiftCtx ι.site ctx) (shiftValEnv ι.site env)
        (shiftCandidates ι.site cs))
      (LazyList.filterCandidates (predicate, none) ctx env cs) := by
  unfold LazyList.filterCandidates
  refine allocates_bind (allocates_readyNeed ι hplan (.pendingList cs, 1)) fun source => ?_
  refine allocates_bind (f := List.map (shiftPair ι.site)) ?_
    fun filtered => allocates_pure ι (shiftResult ι.site) (.pendingList filtered)
  rw [zipIdx_shiftCandidates]
  refine allocates_mapM ι (Prod.map (shiftPair ι.site) id) _ _ (fun e => ?_) cs.zipIdx
  refine allocates_bind (allocates_readyNeed ι hplan (.atom (Int.ofNat e.2), 1)) fun before => ?_
  refine allocates_bind (allocates_allocateNeed ι hplan (.applied (.builtin .keptBuiltin)
    [(predicate, none), (e.1.1, none), (e.1.2, none), (source, none), (before, none)] ctx env "filter predicate"))
    fun verdict => ?_
  exact allocates_pure ι (shiftPair ι.site) (e.1.1, verdict)

/-! ## 4. The controls: `take`'s count, the stages' callback cell -/

/-- `take`'s count read from the shifted controls is the same read, outcome and error alike: a shift keeps a
    whole-number control and the kind of every other control, and the refusal renders no control. -/
theorem expectWholeNumber_shift (σ : Site) (b : Builtin) (ds : List SequenceBuiltinSuffixArgDescriptor)
    (args : List PreparedSequenceBuiltinSuffixArg) (index : Nat) :
    expectPreparedSequenceBuiltinWholeNumberSuffixArg b ds (args.map (shiftSuffix σ)) index =
      expectPreparedSequenceBuiltinWholeNumberSuffixArg b ds args index := by
  unfold expectPreparedSequenceBuiltinWholeNumberSuffixArg expectPreparedSequenceBuiltinSuffixArgAt
  rw [List.length_map, ← List.map_drop]
  cases List.drop index ds with
  | nil => cases List.drop index args <;> rfl
  | cons d ds' =>
    cases List.drop index args with
    | nil => rfl
    | cons a as => cases a <;> rfl

theorem stageControlMismatch_shift (σ : Site) (ds : List SequenceBuiltinSuffixArgDescriptor)
    (cs : List PreparedSequenceBuiltinSuffixArg) (index : Nat) :
    LazyList.stageControlMismatch? ds (cs.map (shiftSuffix σ)) index =
      LazyList.stageControlMismatch? ds cs index := by
  induction ds generalizing cs index with
  | nil => cases cs <;> rfl
  | cons d ds ih =>
    cases cs with
    | nil => rfl
    | cons c cs =>
      obtain ⟨name, kind, deferred⟩ := d
      cases kind <;> cases deferred <;> cases c <;>
        simp only [List.map_cons, shiftSuffix, LazyList.stageControlMismatch?, ih]

/-- **The stage control check under the insertion** (owner decision 2026-12-08): it reads the descriptors and the
    controls' count and kinds, which the shift keeps, and its refusals render no control, so on the shifted controls it
    is the same check, outcome and error alike. -/
theorem checkStageCallback_shift (σ : Site) (b : Builtin) (metadata : SequenceBuiltinMetadata)
    (controls : List PreparedSequenceBuiltinSuffixArg) :
    LazyList.checkStageCallback b metadata (controls.map (shiftSuffix σ)) =
      LazyList.checkStageCallback b metadata controls := by
  unfold LazyList.checkStageCallback expectPreparedSequenceBuiltinSuffixArgAt
  rw [List.length_map, ← List.map_drop]
  cases controls with
  | nil => rfl
  | cons c cs =>
    cases metadata.suffixArgs with
    | nil => rfl
    | cons d ds =>
      cases c <;> simp only [List.drop, List.map_cons, List.tail_cons, shiftSuffix, stageControlMismatch_shift]

/-- The count read touches no state. -/
theorem expectWholeNumber_stateless (b : Builtin) (ds : List SequenceBuiltinSuffixArgDescriptor)
    (args : List PreparedSequenceBuiltinSuffixArg) (index : Nat) :
    ∃ o, ∀ s, (expectPreparedSequenceBuiltinWholeNumberSuffixArg b ds args index).runState s = (o, s) := by
  unfold expectPreparedSequenceBuiltinWholeNumberSuffixArg expectPreparedSequenceBuiltinSuffixArgAt
  repeat' split
  all_goals first
    | exact ⟨_, fun _ => rfl⟩
    | (dsimp only; split <;> exact ⟨_, fun _ => rfl⟩)

/-- The cell a callback without a cell is given holds no address: the shift keeps its suspension. -/
theorem shiftSuspension_handBuilt (σ : Site) (alg : Algorithm) :
    shiftSuspension σ (.expression (.algorithmExpr alg) EvalCtx.empty []) =
      .expression (.algorithmExpr alg) EvalCtx.empty [] :=
  rfl

/-- Shifting a cell preserves the algorithm held for invocation. A retargeted plan cell's callee
    field is independent of this read. -/
theorem directCallback_embedCell (ι : Insertion) (i : Nat) (c : NeedCell) :
    LazyList.directCallback? (embedCell ι i c) = LazyList.directCallback? c := by
  unfold embedCell
  split <;> cases hs : c.suspension <;> simp only [LazyList.directCallback?, shiftCell, hs, shiftSuspension]
  all_goals rename_i source caller values
  all_goals cases source <;> rfl

/-- At the shifted address a pipeline step sees exactly the original resolved callback, or the
    same absence of a private callback on an ordinary supplied cell. -/
theorem directCallback_inserted (ι : Insertion) (s : EvalState) (hb : ι.base ≤ s.needs.size) (a : Nat) :
    (embed ι s).needs[ι.site.addr a]?.bind LazyList.directCallback? = s.needs[a]?.bind LazyList.directCallback? := by
  change (embedNeeds ι s.needs)[ι.site.addr a]?.bind _ = _
  rw [embedNeeds_shifted ι _ hb]
  cases s.needs[a]? with
  | none => rfl
  | some c => exact directCallback_embedCell ι a c

/-- **The callback cell under the insertion.** Read from the shifted controls, `LazyList.callbackCell` returns a
    supplied cell's address shifted, allocates a callback without a cell its cell at the shifted address, and refuses
    exactly what production refuses, with the same error and nothing allocated: its checks read the descriptors and the
    controls' count and kinds, which the shift keeps, and its refusals render no control. -/
theorem callbackCell_inserted (ι : Insertion) (hplan : ι.plan < ι.base) (b : Builtin)
    (ds : List SequenceBuiltinSuffixArgDescriptor) (controls : List PreparedSequenceBuiltinSuffixArg) (index : Nat) :
    Allocates ι ι.site.addr (LazyList.callbackCell b ds (controls.map (shiftSuffix ι.site)) index)
      (LazyList.callbackCell b ds controls index) := by
  unfold LazyList.callbackCell expectPreparedSequenceBuiltinSuffixArgAt
  rw [List.length_map, ← List.map_drop]
  by_cases hlen : (ds.length != controls.length) = true
  · rw [ite_eq_left hlen, ite_eq_left hlen]
    exact allocates_error ι _ _
  · rw [ite_eq_right hlen, ite_eq_right hlen]
    cases List.drop index ds with
    | nil => cases List.drop index controls <;> exact allocates_error ι _ _
    | cons d ds' =>
      cases List.drop index controls with
      | nil => exact allocates_error ι _ _
      | cons a as =>
        dsimp only [List.map]
        by_cases hk : d.kind = .algorithm
        · rw [ite_eq_left hk, ite_eq_left hk]
          cases a with
          | needAlgorithm address => exact allocates_pure ι ι.site.addr address
          | algorithm alg =>
            have h := allocates_allocateAs ι hplan .stageCallback (.expression (.algorithmExpr alg) EvalCtx.empty [])
            rw [shiftSuspension_handBuilt] at h
            exact h
          | value _ => exact allocates_error ι _ _
          | wholeNumber _ => exact allocates_error ι _ _
          | deferred _ => exact allocates_error ι _ _
        · rw [ite_eq_right hk, ite_eq_right hk]
          exact allocates_error ι _ _

theorem oneCallback_or (controls : List PreparedSequenceBuiltinSuffixArg) :
    (∃ a, controls = [.needAlgorithm a]) ∨ ∀ a, controls ≠ [.needAlgorithm a] := by
  rcases controls with _ | ⟨x, _ | ⟨y, rest⟩⟩
  · exact .inr fun _ h => nomatch h
  · cases x with
    | needAlgorithm a => exact .inl ⟨a, rfl⟩
    | algorithm _ => exact .inr fun _ h => nomatch h
    | value _ => exact .inr fun _ h => nomatch h
    | wholeNumber _ => exact .inr fun _ h => nomatch h
    | deferred _ => exact .inr fun _ h => nomatch h
  · exact .inr fun _ h => nomatch h

/-- The shift keeps a control list that is not one callback cell such a list. -/
theorem shift_not_oneCallback (σ : Site) {controls : List PreparedSequenceBuiltinSuffixArg}
    (h : ∀ a, controls ≠ [.needAlgorithm a]) : ∀ a, controls.map (shiftSuffix σ) ≠ [.needAlgorithm a] := by
  intro a heq
  rcases controls with _ | ⟨x, _ | ⟨y, rest⟩⟩
  · exact nomatch heq
  · cases x with
    | needAlgorithm a' => exact h a' rfl
    | algorithm _ => simp [shiftSuffix] at heq
    | value _ => simp [shiftSuffix] at heq
    | wholeNumber _ => simp [shiftSuffix] at heq
    | deferred _ => simp [shiftSuffix] at heq
  · simp at heq

/-- A pending stage checks its controls before obtaining its callback cell. -/
abbrev stageCallback := LazyList.stageCallback

/-- **The stage's callback cell under the insertion**: for EVERY control list, read from the shifted controls, it is
    production's, shifted. -/
theorem stageCallback_inserted (ι : Insertion) (hplan : ι.plan < ι.base) (b : Builtin)
    (metadata : SequenceBuiltinMetadata) (controls : List PreparedSequenceBuiltinSuffixArg) :
    Allocates ι ι.site.addr (stageCallback b metadata (controls.map (shiftSuffix ι.site)))
      (stageCallback b metadata controls) := by
  unfold stageCallback LazyList.stageCallback
  rw [checkStageCallback_shift]
  exact allocates_bind (allocates_stateless ι _ (StageControlCheck.check_stateless b metadata controls))
    fun _ => callbackCell_inserted ι hplan b metadata.suffixArgs controls 0

/-! ## 5. The consumer's exits at a pending binding -/

/-- **The exits** at a pending binding, every one proved: `take` with EVERY control list, `map` and `filter` with EVERY
    control list (one supplied callback cell, a callback without a cell, a refused control list), and every other
    builtin (the arity refusal). -/
inductive PendingExit : Builtin → List PreparedSequenceBuiltinSuffixArg → Prop
  | take (controls : List PreparedSequenceBuiltinSuffixArg) : PendingExit .takeBuiltin controls
  | map (controls : List PreparedSequenceBuiltinSuffixArg) : PendingExit .mapBuiltin controls
  | filter (controls : List PreparedSequenceBuiltinSuffixArg) : PendingExit .filterBuiltin controls
  | other (b : Builtin) (controls : List PreparedSequenceBuiltinSuffixArg) :
      b ≠ .takeBuiltin → b ≠ .mapBuiltin → b ≠ .filterBuiltin → PendingExit b controls

/-- **Every pending exit is proved.** -/
theorem pendingExit_total (b : Builtin) (controls : List PreparedSequenceBuiltinSuffixArg) : PendingExit b controls := by
  cases b
  case takeBuiltin => exact .take controls
  case mapBuiltin => exact .map controls
  case filterBuiltin => exact .filter controls
  all_goals exact .other _ controls nofun nofun nofun

/-- The `take` exit, for every recursive answer: after the binder's pending answer, the count control is read, then
    the stage is built. -/
theorem take_pending_run (rec : EvalRec) (metadata : SequenceBuiltinMetadata) (args : List ResolvedArgumentAlgorithm)
    (ctx : EvalCtx) (env : ValEnv) {s₀ s₁ : EvalState} {cs : List (Nat × Nat)}
    {controls : List PreparedSequenceBuiltinSuffixArg}
    (hbind : (rec.bindSequenceBuiltinArguments .takeBuiltin metadata args ctx env).runState s₀ =
      (.ok (.pendingCandidates cs controls), s₁)) :
    (evalStep rec (.applyBuiltinCountedSequence .takeBuiltin metadata args ctx env)).runState s₀ =
      ((expectPreparedSequenceBuiltinWholeNumberSuffixArg .takeBuiltin metadata.suffixArgs controls 0 >>= fun count =>
          LazyList.takeCandidates count cs >>= fun r => pure (r, 1)) : EvalM CountedResult).runState s₁ := by
  show (rec.bindSequenceBuiltinArguments .takeBuiltin metadata args ctx env >>= _).runState s₀ = _
  rw [EvalM.bind_runState, hbind] <;> rfl

/-- The lazy `map` exit, with one callback cell under one callback slot (the builtin's own metadata; any other
    metadata is the stage control check's refusal, `stageCallback_refused`). -/
theorem map_pending_run (rec : EvalRec) (metadata : SequenceBuiltinMetadata) (d : SequenceBuiltinSuffixArgDescriptor)
    (hmd : metadata.suffixArgs = [d]) (hd : d.kind = .algorithm) (args : List ResolvedArgumentAlgorithm)
    (ctx : EvalCtx) (env : ValEnv) {s₀ s₁ : EvalState} {cs : List (Nat × Nat)} {mapper : Nat}
    (hbind : (rec.bindSequenceBuiltinArguments .mapBuiltin metadata args ctx env).runState s₀ =
      (.ok (.pendingCandidates cs [.needAlgorithm mapper]), s₁)) :
    (evalStep rec (.applyBuiltinCountedSequence .mapBuiltin metadata args ctx env)).runState s₀ =
      ((LazyList.mapCandidates (mapper, none) ctx env cs >>= fun r => pure (r, 1)) : EvalM CountedResult).runState s₁ := by
  show (rec.bindSequenceBuiltinArguments .mapBuiltin metadata args ctx env >>= _).runState s₀ = _
  rw [EvalM.bind_runState, hbind]
  simp [StageControlCheck.stageCallback_needAlgorithm .mapBuiltin metadata d hmd hd mapper, EvalM.pure_bind]

/-- The lazy `filter` exit, with one callback cell under one callback slot. -/
theorem filter_pending_run (rec : EvalRec) (metadata : SequenceBuiltinMetadata) (d : SequenceBuiltinSuffixArgDescriptor)
    (hmd : metadata.suffixArgs = [d]) (hd : d.kind = .algorithm) (args : List ResolvedArgumentAlgorithm)
    (ctx : EvalCtx) (env : ValEnv) {s₀ s₁ : EvalState} {cs : List (Nat × Nat)} {predicate : Nat}
    (hbind : (rec.bindSequenceBuiltinArguments .filterBuiltin metadata args ctx env).runState s₀ =
      (.ok (.pendingCandidates cs [.needAlgorithm predicate]), s₁)) :
    (evalStep rec (.applyBuiltinCountedSequence .filterBuiltin metadata args ctx env)).runState s₀ =
      ((LazyList.filterCandidates (predicate, none) ctx env cs >>= fun r => pure (r, 1)) :
        EvalM CountedResult).runState s₁ := by
  show (rec.bindSequenceBuiltinArguments .filterBuiltin metadata args ctx env >>= _).runState s₀ = _
  rw [EvalM.bind_runState, hbind]
  simp [StageControlCheck.stageCallback_needAlgorithm .filterBuiltin metadata d hmd hd predicate, EvalM.pure_bind]

/-- The `map` exit with EVERY control list: the stage's callback cell (`stageCallback`), then the stage. -/
theorem mapStage_pending_run (rec : EvalRec) (metadata : SequenceBuiltinMetadata)
    (args : List ResolvedArgumentAlgorithm) (ctx : EvalCtx) (env : ValEnv) {s₀ s₁ : EvalState}
    {cs : List (Nat × Nat)} {controls : List PreparedSequenceBuiltinSuffixArg}
    (hbind : (rec.bindSequenceBuiltinArguments .mapBuiltin metadata args ctx env).runState s₀ =
      (.ok (.pendingCandidates cs controls), s₁)) :
    (evalStep rec (.applyBuiltinCountedSequence .mapBuiltin metadata args ctx env)).runState s₀ =
      ((stageCallback .mapBuiltin metadata controls >>= fun mapper =>
          LazyList.mapCandidates (mapper, none) ctx env cs >>= fun r => pure (r, 1)) : EvalM CountedResult).runState s₁ := by
  show (rec.bindSequenceBuiltinArguments .mapBuiltin metadata args ctx env >>= _).runState s₀ = _
  rw [EvalM.bind_runState, hbind] <;> rfl

/-- The `filter` exit with EVERY control list: the stage's callback cell (`stageCallback`), then the stage. -/
theorem filterStage_pending_run (rec : EvalRec) (metadata : SequenceBuiltinMetadata)
    (args : List ResolvedArgumentAlgorithm) (ctx : EvalCtx) (env : ValEnv) {s₀ s₁ : EvalState}
    {cs : List (Nat × Nat)} {controls : List PreparedSequenceBuiltinSuffixArg}
    (hbind : (rec.bindSequenceBuiltinArguments .filterBuiltin metadata args ctx env).runState s₀ =
      (.ok (.pendingCandidates cs controls), s₁)) :
    (evalStep rec (.applyBuiltinCountedSequence .filterBuiltin metadata args ctx env)).runState s₀ =
      ((stageCallback .filterBuiltin metadata controls >>= fun predicate =>
          LazyList.filterCandidates (predicate, none) ctx env cs >>= fun r => pure (r, 1)) :
        EvalM CountedResult).runState s₁ := by
  show (rec.bindSequenceBuiltinArguments .filterBuiltin metadata args ctx env >>= _).runState s₀ = _
  rw [EvalM.bind_runState, hbind] <;> rfl

/-- Every other builtin refuses a pending binding with the arity error, allocating nothing. -/
theorem other_pending_run (rec : EvalRec) (b : Builtin) (metadata : SequenceBuiltinMetadata)
    (args : List ResolvedArgumentAlgorithm) (ctx : EvalCtx) (env : ValEnv) {s₀ s₁ : EvalState}
    {cs : List (Nat × Nat)} {controls : List PreparedSequenceBuiltinSuffixArg}
    (ht : b ≠ .takeBuiltin) (hm : b ≠ .mapBuiltin) (hf : b ≠ .filterBuiltin)
    (hbind : (rec.bindSequenceBuiltinArguments b metadata args ctx env).runState s₀ =
      (.ok (.pendingCandidates cs controls), s₁)) :
    (evalStep rec (.applyBuiltinCountedSequence b metadata args ctx env)).runState s₀ =
      (.error (builtinArityError b args.length), s₁) := by
  show (rec.bindSequenceBuiltinArguments b metadata args ctx env >>= _).runState s₀ = _
  rw [EvalM.bind_runState, hbind]
  cases b
  case takeBuiltin => exact absurd rfl ht
  case mapBuiltin => exact absurd rfl hm
  case filterBuiltin => exact absurd rfl hf
  all_goals rfl

/-- The consumer of `take` after a pending answer: the count control, then the stage at count one. -/
theorem take_exit_allocates (ι : Insertion) (hplan : ι.plan < ι.base) (metadata : SequenceBuiltinMetadata)
    (cs : List (Nat × Nat)) (controls : List PreparedSequenceBuiltinSuffixArg) :
    Allocates ι (shiftCounted ι.site)
      ((expectPreparedSequenceBuiltinWholeNumberSuffixArg .takeBuiltin metadata.suffixArgs controls 0 >>= fun count =>
          LazyList.takeCandidates count (shiftCandidates ι.site cs) >>= fun r => pure (r, 1)) : EvalM CountedResult)
      ((expectPreparedSequenceBuiltinWholeNumberSuffixArg .takeBuiltin metadata.suffixArgs controls 0 >>= fun count =>
          LazyList.takeCandidates count cs >>= fun r => pure (r, 1)) : EvalM CountedResult) :=
  allocates_bind (allocates_stateless ι _ (expectWholeNumber_stateless _ _ _ _)) fun count =>
    allocates_bind (takeCandidates_inserted ι hplan count cs) fun r => allocates_pure ι (shiftCounted ι.site) (r, 1)

/-- **THE CONSUMER'S PENDING EXITS UNDER THE INSERTION.** For every pair of recursive answers: when production's
    binder request answers a pending binding from `s₀` (ending in `s₁`, whose heap reaches the insertion base) on a
    proved exit — every exit is one (`pendingExit_total`) — and the plan side's request on the shifted call answers its
    current shift from the embedding, ending in the embedding of `s₁`, then the plan side's consumer step on the
    shifted call is production's step with its value shifted and its final state embedded. That covers `take`'s three
    control outcomes (a refused count, a non-positive count that allocates nothing, a positive count), lazy `map` and
    `filter` over a supplied callback cell, over the cell a callback without one is given, and their refused control
    lists, and the arity refusal. -/
theorem pendingStep_inserted (ι : Insertion) (hplan : ι.plan < ι.base) (recp reco : EvalRec) (b : Builtin)
    (metadata : SequenceBuiltinMetadata) (args : List ResolvedArgumentAlgorithm) (ctx : EvalCtx) (env : ValEnv)
    {s₀ s₁ : EvalState} {cs : List (Nat × Nat)} {controls : List PreparedSequenceBuiltinSuffixArg}
    (hb : ι.base ≤ s₁.needs.size)
    (hbind : (reco (.bindSequenceBuiltinArguments b metadata args ctx env)).runState s₀ =
      (.ok (.pendingCandidates cs controls), s₁))
    (hbindp : (recp (shiftCall ι.site (.bindSequenceBuiltinArguments b metadata args ctx env))).runState (embed ι s₀) =
      (.ok (shiftBound ι.site (.pendingCandidates cs controls)), embed ι s₁))
    (hexit : PendingExit b controls) :
    (evalStep recp (shiftCall ι.site (.applyBuiltinCountedSequence b metadata args ctx env))).runState (embed ι s₀) =
      (Except.map (shiftCounted ι.site)
          ((evalStep reco (.applyBuiltinCountedSequence b metadata args ctx env)).runState s₀).1,
        embed ι ((evalStep reco (.applyBuiltinCountedSequence b metadata args ctx env)).runState s₀).2) := by
  cases hexit with
  | take _ =>
    refine (take_pending_run recp metadata (args.map (shiftArgument ι.site)) (shiftCtx ι.site ctx)
      (shiftValEnv ι.site env) hbindp).trans ?_
    rw [take_pending_run reco metadata args ctx env hbind, expectWholeNumber_shift]
    exact (take_exit_allocates ι hplan metadata cs controls s₁ hb).1
  | map _ =>
    refine (mapStage_pending_run recp metadata (args.map (shiftArgument ι.site)) (shiftCtx ι.site ctx)
      (shiftValEnv ι.site env) hbindp).trans ?_
    rw [mapStage_pending_run reco metadata args ctx env hbind]
    exact (allocates_bind (stageCallback_inserted ι hplan .mapBuiltin metadata controls) fun m =>
      allocates_bind (mapCandidates_inserted ι hplan m ctx env cs) fun r =>
        allocates_pure ι (shiftCounted ι.site) (r, 1)) s₁ hb |>.1
  | filter _ =>
    refine (filterStage_pending_run recp metadata (args.map (shiftArgument ι.site)) (shiftCtx ι.site ctx)
      (shiftValEnv ι.site env) hbindp).trans ?_
    rw [filterStage_pending_run reco metadata args ctx env hbind]
    exact (allocates_bind (stageCallback_inserted ι hplan .filterBuiltin metadata controls) fun p =>
      allocates_bind (filterCandidates_inserted ι hplan p ctx env cs) fun r =>
        allocates_pure ι (shiftCounted ι.site) (r, 1)) s₁ hb |>.1
  | other _ _ ht hm hf =>
    refine (other_pending_run recp b metadata (args.map (shiftArgument ι.site)) (shiftCtx ι.site ctx)
      (shiftValEnv ι.site env) ht hm hf hbindp).trans ?_
    rw [other_pending_run reco b metadata args ctx env ht hm hf hbind, List.length_map]
    rfl

/-- Run both the consumer body and the binder body. The successful pending binder theorem supplies the two
    related bindings from the probe, demand and control preparation premises. Only the binder's own recursive
    requests need simulation and preservation. The allocation conditions apply when the binder returns. -/
theorem pendingStep_after_bind_inserted (ι : Insertion) (Q : EvalCall → Prop) (P : EvalState → Prop)
    (recp reco : EvalRec) (hkeep : ∀ c, Q c → Keeps P (reco c))
    (hrec : ∀ c, Q c → Simulates P (embed ι) (fun o₁ o₂ => o₂ = Except.map (shiftRet ι.site c) o₁)
      (recp (shiftCall ι.site c)) (reco c))
    (b : Builtin) (metadata : SequenceBuiltinMetadata) (args : List ResolvedArgumentAlgorithm)
    (ctx : EvalCtx) (env : ValEnv) {collectionItem : CallableCallItem} {controlItems : List CallableCallItem}
    (hQ : Q (.demandSequenceBuiltinCallItemValue collectionItem ctx env))
    (hQc : CoversControlDemands (fun x => Q (.demandSequenceBuiltinCallItemValue x ctx env))
      metadata.suffixArgs controlItems)
    (hitems : collectSequenceCallableCallItems args = collectionItem :: controlItems)
    (harity : controlItems.length = metadata.suffixArgs.length)
    {s₀ s₁ s₂ s₃ : EvalState} {item : CallableCallItem} {value : Result}
    {cs : List (Nat × Nat)} {controls : List PreparedSequenceBuiltinSuffixArg}
    (hP : P s₁) (hprobe : ProbeMisses reco b collectionItem s₀ s₁)
    (hprobep : ProbeMisses recp b (shiftItem ι.site collectionItem) (embed ι s₀) (embed ι s₁))
    (hdemand : (reco.demandSequenceBuiltinCallItemValue collectionItem ctx env).runState s₁ = (.ok item, s₂))
    (hvalue : item.value? = some value) (hpending : pendingStageCandidates? b value = some cs)
    (hcontrols : (EvalBody.bindSequenceBuiltinArguments.prepareControls reco b ctx env metadata.suffixArgs
        controlItems).runState s₂ = (.ok controls, s₃))
    (hsize : ι.base ≤ s₃.needs.size) (hplan : ι.plan < ι.base) (hexit : PendingExit b controls) :
    let c := EvalCall.applyBuiltinCountedSequence b metadata args ctx env
    (evalStep (evalStep recp) (shiftCall ι.site c)).runState (embed ι s₀) =
      (Except.map (shiftCounted ι.site) ((evalStep (evalStep reco) c).runState s₀).1,
        embed ι ((evalStep (evalStep reco) c).runState s₀).2) := by
  obtain ⟨hb, hbp⟩ := bind_pending_inserted ι Q P recp reco hkeep hrec b metadata args ctx env hQ hQc
    hitems harity hP hprobe hprobep hdemand hvalue hpending hcontrols
  exact pendingStep_inserted ι hplan (evalStep recp) (evalStep reco) b metadata args ctx env hsize hb hbp hexit

/-! ## 6. The discharged fragment of `BodyInserted` -/

/-- **`PlanAlgorithmBridge.BodyInserted` at ONE call `c`, on the production states `S` selects.** For every insertion
    of `count` cells at `base` with plan cell `plan` and every pair of recursive answers with `BodySimulates`' premises
    over `Q`, the plan-side step on the shifted call simulates production's step from the states of `P` that `S`
    selects (`S` may read production's recursive answers). -/
def BodyInsertedAt (Q : EvalCall → Prop) (P : EvalState → Prop) (base count plan : Nat) (c : EvalCall)
    (S : EvalRec → EvalState → Prop) : Prop :=
  ∀ ι : Insertion, ι.base = base → ι.cells.length = count → ι.plan = plan →
    ∀ recp reco : EvalRec, (∀ c, Q c → Keeps P (reco c)) →
      (∀ c, Q c → Simulates P (embed ι) (fun o₁ o₂ => o₂ = Except.map (shiftRet ι.site c) o₁)
        (recp (shiftCall ι.site c)) (reco c)) →
      Simulates (fun s => P s ∧ S reco s) (embed ι) (fun o₁ o₂ => o₂ = Except.map (shiftRet ι.site c) o₁)
        (evalStep recp (shiftCall ι.site c)) (evalStep reco c)

/-- With every state selected, the fragments at the calls of the domain ARE `BodyInserted`. -/
theorem bodyInserted_iff_at (Q : EvalCall → Prop) (P : EvalState → Prop) (base count plan : Nat) :
    BodyInserted Q P base count plan ↔ ∀ c, Q c → BodyInsertedAt Q P base count plan c (fun _ _ => True) := by
  constructor
  · intro h c hq ι hb hc hp recp reco hkeep hrec s hs
    exact h ι hb hc hp recp reco hkeep hrec c hq s hs.1
  · intro h ι hb hc hp recp reco hkeep hrec c hq s hs
    exact h c hq ι hb hc hp recp reco hkeep hrec s ⟨hs, trivial⟩

/-- Fragments at one call combine over the union of their selections. -/
theorem BodyInsertedAt.union {Q : EvalCall → Prop} {P : EvalState → Prop} {base count plan : Nat} {c : EvalCall}
    {S₁ S₂ : EvalRec → EvalState → Prop} (h₁ : BodyInsertedAt Q P base count plan c S₁)
    (h₂ : BodyInsertedAt Q P base count plan c S₂) :
    BodyInsertedAt Q P base count plan c (fun r s => S₁ r s ∨ S₂ r s) := by
  intro ι hb hc hp recp reco hkeep hrec s ⟨hP, hS⟩
  rcases hS with hS | hS
  · exact h₁ ι hb hc hp recp reco hkeep hrec s ⟨hP, hS⟩
  · exact h₂ ι hb hc hp recp reco hkeep hrec s ⟨hP, hS⟩

/-- The production states at which the consumer's binder request answers a pending binding on a proved exit. -/
def PendingExitAt (b : Builtin) (metadata : SequenceBuiltinMetadata) (args : List ResolvedArgumentAlgorithm)
    (ctx : EvalCtx) (env : ValEnv) (reco : EvalRec) (s : EvalState) : Prop :=
  ∃ cs controls s₁, (reco (.bindSequenceBuiltinArguments b metadata args ctx env)).runState s =
    (.ok (.pendingCandidates cs controls), s₁) ∧ PendingExit b controls

/-- The production states at which the consumer's binder request answers a pending binding. -/
def PendingAt (b : Builtin) (metadata : SequenceBuiltinMetadata) (args : List ResolvedArgumentAlgorithm)
    (ctx : EvalCtx) (env : ValEnv) (reco : EvalRec) (s : EvalState) : Prop :=
  ∃ cs controls s₁, (reco (.bindSequenceBuiltinArguments b metadata args ctx env)).runState s =
    (.ok (.pendingCandidates cs controls), s₁)

/-- Every state at which the binder answers a pending binding is on a proved exit. -/
theorem pendingExitAt_iff (b : Builtin) (metadata : SequenceBuiltinMetadata) (args : List ResolvedArgumentAlgorithm)
    (ctx : EvalCtx) (env : ValEnv) (reco : EvalRec) (s : EvalState) :
    PendingExitAt b metadata args ctx env reco s ↔ PendingAt b metadata args ctx env reco s :=
  ⟨fun ⟨cs, controls, s₁, h, _⟩ => ⟨cs, controls, s₁, h⟩,
   fun ⟨cs, controls, s₁, h⟩ => ⟨cs, controls, s₁, h, pendingExit_total b controls⟩⟩

theorem except_map_fuel_iff {α β : Type} (f : α → β) (o : Except Error α) :
    Except.map f o = .error .fuelExhausted ↔ o = .error .fuelExhausted := by
  cases o <;> simp [Except.map]

/-- **THE DISCHARGED FRAGMENT.** `BodyInserted`'s obligation at the consumer call
    `applyBuiltinCountedSequence b metadata args ctx env`, on the states where its binder request answers a pending
    binding on a proved exit (`PendingExitAt`), whenever the call domain holds the binder request and the invariant
    implies the insertion frame. -/
theorem consumer_pending_bodyInsertedAt (Q : EvalCall → Prop) (P : EvalState → Prop) (base count plan : Nat)
    (b : Builtin) (metadata : SequenceBuiltinMetadata) (args : List ResolvedArgumentAlgorithm) (ctx : EvalCtx)
    (env : ValEnv) (hQ : Q (.bindSequenceBuiltinArguments b metadata args ctx env))
    (hframe : ∀ s, P s → Frame base plan s) :
    BodyInsertedAt Q P base count plan (.applyBuiltinCountedSequence b metadata args ctx env)
      (PendingExitAt b metadata args ctx env) := by
  intro ι hb hc hp recp reco hkeep hrec s ⟨hP, cs, controls, s₁, hbind, hexit⟩
  obtain ⟨hP₁, hbindp⟩ := simulates_forward (hrec _ hQ) (hkeep _ hQ) hP hbind
  obtain ⟨hplan, hsize, -⟩ := hframe s₁ hP₁
  rw [← hb, ← hp] at hplan
  rw [← hb] at hsize
  have heq := pendingStep_inserted ι hplan recp reco b metadata args ctx env hsize hbind hbindp hexit
  rw [heq]
  exact ⟨except_map_fuel_iff _ _, fun _ => ⟨rfl, rfl⟩⟩

/-! ## 7. What each exit allocates -/

/-- `m` completes from every state and only APPENDS exactly `k` cells: no other component and no existing cell
    changes. -/
def Appends {α : Type} (k : Nat) (m : EvalM α) : Prop :=
  ∀ s, ∃ v cells, cells.size = k ∧ m.runState s = (.ok v, { s with needs := s.needs ++ cells })

theorem appends_pure {α : Type} (a : α) : Appends 0 (pure a : EvalM α) := by
  intro s
  refine ⟨a, #[], rfl, ?_⟩
  rw [Array.append_empty]
  rfl

theorem appends_bind {α β : Type} {j k : Nat} {m : EvalM α} {f : α → EvalM β} (h : Appends j m)
    (hk : ∀ a, Appends k (f a)) : Appends (j + k) (m >>= f) := by
  intro s
  obtain ⟨a, c₁, hc₁, hm⟩ := h s
  obtain ⟨v, c₂, hc₂, hf⟩ := hk a { s with needs := s.needs ++ c₁ }
  refine ⟨v, c₁ ++ c₂, by rw [Array.size_append, hc₁, hc₂], ?_⟩
  rw [EvalM.bind_runState, hm]
  dsimp only
  rw [hf, Array.append_assoc]

theorem appends_allocateAs (role : NeedInvocationRole) (susp : NeedSuspension) : Appends 1 (allocateNeedAs role susp) := by
  intro s
  let cell : NeedCell := { suspension := susp, invocation := role }
  refine ⟨s.needs.size, #[cell], rfl, ?_⟩
  change ((Except.ok s.needs.size : Except Error Nat), { s with needs := s.needs.push cell }) = _
  rw [Array.push_eq_append]

theorem appends_allocateNeed (susp : NeedSuspension) : Appends 1 (allocateNeed susp) :=
  appends_allocateAs .supplied susp

theorem appends_mapM_loop {α γ : Type} {j : Nat} (go : α → EvalM γ) (hstep : ∀ x, Appends j (go x)) :
    ∀ (xs : List α) (acc : List γ), Appends (xs.length * j) (List.mapM.loop go xs acc)
  | [], acc => by
    rw [List.length_nil, Nat.zero_mul]
    exact appends_pure acc.reverse
  | x :: xs, acc => by
    have h := appends_bind (hstep x) fun b => appends_mapM_loop go hstep xs (b :: acc)
    rw [List.length_cons, Nat.succ_mul, Nat.add_comm]
    exact h

theorem appends_mapM {α γ : Type} {j : Nat} (go : α → EvalM γ) (hstep : ∀ x, Appends j (go x)) (xs : List α) :
    Appends (xs.length * j) (xs.mapM go) :=
  appends_mapM_loop go hstep xs []

theorem appends_congr {α : Type} {j k : Nat} {m : EvalM α} (h : Appends j m) (e : j = k) : Appends k m :=
  e ▸ h

/-- **`take` with a positive count appends `2 + 2n` cells** for `n` candidates (limit, source, then offset and verdict
    per candidate); a non-positive count appends none. -/
theorem takeCandidates_appends (count : Int) (cs : List (Nat × Nat)) :
    Appends (if count ≤ 0 then 0 else 2 + 2 * cs.length) (LazyList.takeCandidates count cs) := by
  unfold LazyList.takeCandidates
  by_cases hc : count ≤ 0
  · simp only [hc, ↓reduceIte]
    exact appends_pure _
  · simp only [hc, ↓reduceIte]
    refine appends_congr (j := 1 + (1 + (cs.zipIdx.length * (1 + (1 + 0)) + 0))) ?_
      (by rw [List.length_zipIdx]; omega)
    refine appends_bind (appends_allocateNeed _) fun limit => ?_
    refine appends_bind (appends_allocateNeed _) fun source => ?_
    refine appends_bind (appends_mapM _ (fun e => ?_) cs.zipIdx) fun taken => appends_pure (Result.pendingList taken)
    refine appends_bind (appends_allocateNeed _) fun before => ?_
    exact appends_bind (appends_allocateNeed _) fun verdict => appends_pure (e.1.1, verdict)

/-- **Lazy `map` appends `n` cells**, one position per candidate. -/
theorem mapCandidates_appends (mapper : Nat × Option Expr) (ctx : EvalCtx) (env : ValEnv) (cs : List (Nat × Nat)) :
    Appends cs.length (LazyList.mapCandidates mapper ctx env cs) := by
  unfold LazyList.mapCandidates
  refine appends_congr (appends_bind (appends_mapM _ (fun c => appends_bind (appends_allocateNeed _)
    fun position => appends_pure (position, c.2)) cs) fun mapped => appends_pure (Result.pendingList mapped)) ?_
  omega

/-- **Lazy `filter` appends `1 + 2n` cells**: the source, then offset and verdict per candidate. -/
theorem filterCandidates_appends (predicate : Nat × Option Expr) (ctx : EvalCtx) (env : ValEnv)
    (cs : List (Nat × Nat)) :
    Appends (1 + 2 * cs.length) (LazyList.filterCandidates predicate ctx env cs) := by
  unfold LazyList.filterCandidates
  refine appends_congr (j := 1 + (cs.zipIdx.length * (1 + (1 + 0)) + 0)) ?_ (by rw [List.length_zipIdx]; omega)
  refine appends_bind (appends_allocateNeed _) fun source => ?_
  refine appends_bind (appends_mapM _ (fun e => ?_) cs.zipIdx) fun filtered => appends_pure (Result.pendingList filtered)
  refine appends_bind (appends_allocateNeed _) fun before => ?_
  exact appends_bind (appends_allocateNeed _) fun verdict => appends_pure (e.1.1, verdict)

/-- **`take`'s count control at the consumer step.** A refused count read fails the step with its error and allocates
    nothing (the state the binder left). -/
theorem take_count_refused (rec : EvalRec) (metadata : SequenceBuiltinMetadata) (args : List ResolvedArgumentAlgorithm)
    (ctx : EvalCtx) (env : ValEnv) {s₀ s₁ : EvalState} {cs : List (Nat × Nat)}
    {controls : List PreparedSequenceBuiltinSuffixArg} {e : Error}
    (hbind : (rec.bindSequenceBuiltinArguments .takeBuiltin metadata args ctx env).runState s₀ =
      (.ok (.pendingCandidates cs controls), s₁))
    (hcount : (expectPreparedSequenceBuiltinWholeNumberSuffixArg .takeBuiltin metadata.suffixArgs controls 0).runState s₁ =
      (.error e, s₁)) :
    (evalStep rec (.applyBuiltinCountedSequence .takeBuiltin metadata args ctx env)).runState s₀ = (.error e, s₁) := by
  rw [take_pending_run rec metadata args ctx env hbind, EvalM.bind_runState, hcount]

/-- A count read `count` makes the step append exactly the cells the stage appends: none for a non-positive count,
    `2 + 2n` for a positive one; the value is the stage's at count one. -/
theorem take_count_appends (rec : EvalRec) (metadata : SequenceBuiltinMetadata) (args : List ResolvedArgumentAlgorithm)
    (ctx : EvalCtx) (env : ValEnv) {s₀ s₁ : EvalState} {cs : List (Nat × Nat)}
    {controls : List PreparedSequenceBuiltinSuffixArg} {count : Int}
    (hbind : (rec.bindSequenceBuiltinArguments .takeBuiltin metadata args ctx env).runState s₀ =
      (.ok (.pendingCandidates cs controls), s₁))
    (hcount : (expectPreparedSequenceBuiltinWholeNumberSuffixArg .takeBuiltin metadata.suffixArgs controls 0).runState s₁ =
      (.ok count, s₁)) :
    ∃ v cells, cells.size = (if count ≤ 0 then 0 else 2 + 2 * cs.length) ∧
      (evalStep rec (.applyBuiltinCountedSequence .takeBuiltin metadata args ctx env)).runState s₀ =
        (.ok (v, 1), { s₁ with needs := s₁.needs ++ cells }) := by
  obtain ⟨v, cells, hsize, hrun⟩ := takeCandidates_appends count cs s₁
  refine ⟨v, cells, hsize, ?_⟩
  rw [take_pending_run rec metadata args ctx env hbind, EvalM.bind_runState, hcount]
  dsimp only
  rw [EvalM.bind_runState, hrun]
  rfl

/-- A non-positive count: the empty list at count one, nothing allocated. -/
theorem take_count_nonpositive (rec : EvalRec) (metadata : SequenceBuiltinMetadata)
    (args : List ResolvedArgumentAlgorithm) (ctx : EvalCtx) (env : ValEnv) {s₀ s₁ : EvalState}
    {cs : List (Nat × Nat)} {controls : List PreparedSequenceBuiltinSuffixArg} {count : Int}
    (hbind : (rec.bindSequenceBuiltinArguments .takeBuiltin metadata args ctx env).runState s₀ =
      (.ok (.pendingCandidates cs controls), s₁))
    (hcount : (expectPreparedSequenceBuiltinWholeNumberSuffixArg .takeBuiltin metadata.suffixArgs controls 0).runState s₁ =
      (.ok count, s₁)) (hc : count ≤ 0) :
    (evalStep rec (.applyBuiltinCountedSequence .takeBuiltin metadata args ctx env)).runState s₀ =
      (.ok (.listValue [], 1), s₁) := by
  rw [take_pending_run rec metadata args ctx env hbind, EvalM.bind_runState, hcount]
  dsimp only
  unfold LazyList.takeCandidates
  simp only [hc, ↓reduceIte]
  rfl

/-- The lazy `map` step appends `n` cells. -/
theorem map_step_appends (rec : EvalRec) (metadata : SequenceBuiltinMetadata) (d : SequenceBuiltinSuffixArgDescriptor)
    (hmd : metadata.suffixArgs = [d]) (hd : d.kind = .algorithm) (args : List ResolvedArgumentAlgorithm)
    (ctx : EvalCtx) (env : ValEnv) {s₀ s₁ : EvalState} {cs : List (Nat × Nat)} {mapper : Nat}
    (hbind : (rec.bindSequenceBuiltinArguments .mapBuiltin metadata args ctx env).runState s₀ =
      (.ok (.pendingCandidates cs [.needAlgorithm mapper]), s₁)) :
    ∃ v cells, cells.size = cs.length ∧
      (evalStep rec (.applyBuiltinCountedSequence .mapBuiltin metadata args ctx env)).runState s₀ =
        (.ok (v, 1), { s₁ with needs := s₁.needs ++ cells }) := by
  obtain ⟨v, cells, hsize, hrun⟩ := mapCandidates_appends (mapper, none) ctx env cs s₁
  refine ⟨v, cells, hsize, ?_⟩
  rw [map_pending_run rec metadata d hmd hd args ctx env hbind, EvalM.bind_runState, hrun]
  rfl

/-- The lazy `filter` step appends `1 + 2n` cells. -/
theorem filter_step_appends (rec : EvalRec) (metadata : SequenceBuiltinMetadata)
    (d : SequenceBuiltinSuffixArgDescriptor) (hmd : metadata.suffixArgs = [d]) (hd : d.kind = .algorithm)
    (args : List ResolvedArgumentAlgorithm) (ctx : EvalCtx) (env : ValEnv) {s₀ s₁ : EvalState}
    {cs : List (Nat × Nat)} {predicate : Nat}
    (hbind : (rec.bindSequenceBuiltinArguments .filterBuiltin metadata args ctx env).runState s₀ =
      (.ok (.pendingCandidates cs [.needAlgorithm predicate]), s₁)) :
    ∃ v cells, cells.size = 1 + 2 * cs.length ∧
      (evalStep rec (.applyBuiltinCountedSequence .filterBuiltin metadata args ctx env)).runState s₀ =
        (.ok (v, 1), { s₁ with needs := s₁.needs ++ cells }) := by
  obtain ⟨v, cells, hsize, hrun⟩ := filterCandidates_appends (predicate, none) ctx env cs s₁
  refine ⟨v, cells, hsize, ?_⟩
  rw [filter_pending_run rec metadata d hmd hd args ctx env hbind, EvalM.bind_runState, hrun]
  rfl

/-- Under one callback slot, a supplied callback cell is the stage's callback cell, appending nothing. -/
theorem stageCallback_cell_appends (b : Builtin) (metadata : SequenceBuiltinMetadata)
    (d : SequenceBuiltinSuffixArgDescriptor) (hmd : metadata.suffixArgs = [d]) (hd : d.kind = .algorithm) (a : Nat) :
    Appends 0 (stageCallback b metadata [.needAlgorithm a]) := by
  show Appends 0 (LazyList.stageCallback b metadata [.needAlgorithm a])
  rw [StageControlCheck.stageCallback_needAlgorithm b metadata d hmd hd a]
  exact appends_pure a

/-- Under the builtin's own one-callback metadata, a callback without a cell appends its ONE cell. -/
theorem stageCallback_handBuilt_appends (b : Builtin) (metadata : SequenceBuiltinMetadata)
    (d : SequenceBuiltinSuffixArgDescriptor) (hmd : metadata.suffixArgs = [d]) (hd : d.kind = .algorithm)
    (alg : Algorithm) : Appends 1 (stageCallback b metadata [.algorithm alg]) := by
  show Appends 1 (LazyList.stageCallback b metadata [.algorithm alg])
  have hshape : StageControlCheck.StageControls metadata.suffixArgs [.algorithm alg] := by
    rw [hmd]
    exact StageControlCheck.stageControls_one hd _ rfl
  rw [LazyList.stageCallback, StageControlCheck.check_ok b metadata _ hshape, EvalM.pure_bind]
  rw [hmd, HandBuiltCallbackStages.callbackCell_algorithm b d hd alg]
  exact appends_allocateAs .stageCallback _

/-- A control list the metadata does not describe as one callback fails, with nothing allocated: here, a control
    list longer than the metadata's (the accessor's count check). -/
theorem stageCallback_refused (b : Builtin) (metadata : SequenceBuiltinMetadata)
    (controls : List PreparedSequenceBuiltinSuffixArg)
    (hlen : metadata.suffixArgs.length ≠ controls.length) (s : EvalState) :
    ∃ e, (stageCallback b metadata controls).runState s = (.error e, s) := by
  have href : ¬ StageControlCheck.StageControls metadata.suffixArgs controls := fun h => hlen h.1
  obtain ⟨e, _, he⟩ := StageControlCheck.check_refused b metadata controls href
  rw [show stageCallback b metadata controls = EvalM.error e from he]
  exact ⟨_, rfl⟩

/-- Under the builtin's own one-callback metadata, the `map` step over a callback without a cell appends `1 + n`
    cells: the callback's cell, then one position per candidate. -/
theorem mapHandBuilt_step_appends (rec : EvalRec) (metadata : SequenceBuiltinMetadata)
    (d : SequenceBuiltinSuffixArgDescriptor) (hmd : metadata.suffixArgs = [d]) (hd : d.kind = .algorithm)
    (args : List ResolvedArgumentAlgorithm) (ctx : EvalCtx) (env : ValEnv) {s₀ s₁ : EvalState}
    {cs : List (Nat × Nat)} {alg : Algorithm}
    (hbind : (rec.bindSequenceBuiltinArguments .mapBuiltin metadata args ctx env).runState s₀ =
      (.ok (.pendingCandidates cs [.algorithm alg]), s₁)) :
    ∃ v cells, cells.size = 1 + cs.length ∧
      (evalStep rec (.applyBuiltinCountedSequence .mapBuiltin metadata args ctx env)).runState s₀ =
        (.ok v, { s₁ with needs := s₁.needs ++ cells }) := by
  have h := appends_bind (stageCallback_handBuilt_appends .mapBuiltin metadata d hmd hd alg) fun mapper =>
    appends_bind (mapCandidates_appends (mapper, none) ctx env cs) fun r => appends_pure ((r, 1) : CountedResult)
  obtain ⟨v, cells, hsize, hrun⟩ := h s₁
  refine ⟨v, cells, by rw [hsize]; omega, ?_⟩
  rw [mapStage_pending_run rec metadata args ctx env hbind]
  exact hrun

/-- Under the builtin's own one-callback metadata, the `filter` step over a callback without a cell appends `2 + 2n`
    cells: the callback's cell, the source, then an offset and a verdict per candidate. -/
theorem filterHandBuilt_step_appends (rec : EvalRec) (metadata : SequenceBuiltinMetadata)
    (d : SequenceBuiltinSuffixArgDescriptor) (hmd : metadata.suffixArgs = [d]) (hd : d.kind = .algorithm)
    (args : List ResolvedArgumentAlgorithm) (ctx : EvalCtx) (env : ValEnv) {s₀ s₁ : EvalState}
    {cs : List (Nat × Nat)} {alg : Algorithm}
    (hbind : (rec.bindSequenceBuiltinArguments .filterBuiltin metadata args ctx env).runState s₀ =
      (.ok (.pendingCandidates cs [.algorithm alg]), s₁)) :
    ∃ v cells, cells.size = 2 + 2 * cs.length ∧
      (evalStep rec (.applyBuiltinCountedSequence .filterBuiltin metadata args ctx env)).runState s₀ =
        (.ok v, { s₁ with needs := s₁.needs ++ cells }) := by
  have h := appends_bind (stageCallback_handBuilt_appends .filterBuiltin metadata d hmd hd alg) fun predicate =>
    appends_bind (filterCandidates_appends (predicate, none) ctx env cs) fun r => appends_pure ((r, 1) : CountedResult)
  obtain ⟨v, cells, hsize, hrun⟩ := h s₁
  refine ⟨v, cells, by rw [hsize]; omega, ?_⟩
  rw [filterStage_pending_run rec metadata args ctx env hbind]
  exact hrun

end KatLang.HeapInsertionPendingStages
