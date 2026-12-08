import KatLangArityLaws.HeapInsertionBinderExits
import KatLangArityLaws.RepeatedNameLaws

open KatLang KatLang.CallPlan KatLang.EvaluatorCore

/-!
# The consumer's exits under the heap insertion (ledger E-18.11, E-33)

`HeapInsertionPendingStages.lean` proves the consumer `EvalBody.applyBuiltinCountedSequence` after a PENDING binding
(`consumer_pending_bodyInsertedAt`), and `HeapInsertionBinderExits.lean` proves the binder on every exit
(`bind_bodyInsertedAt`). This module proves the consumer on EVERY exit, in `BodyInserted`'s own relation, with
completion agreeing in both directions: after the binder's failure (an incomplete binder run included) and after each
of the four alternatives of its answer.

* § 1 THE KIT. `SimOn.bindTo` sequences a head that keeps `P` with a tail that only has to simulate: the end of a body
  asks no preservation (`AnyState`). `simOn_of_allocates` turns `HeapInsertionPendingStages.Allocates` into a
  simulation from the states whose heap reaches the insertion base.
* § 2 THE ITEMS' CELLS. The ordinary alternative's lazy stages over known positions reuse the allocation law:
  `LazyList.itemCell` (a deferred item's own cell, a fresh Ready cell for a value; `itemCell_inserted`),
  `LazyList.mapItems` (`mapItems_inserted`) and `LazyList.filterItems` (`filterItems_inserted`).
* § 3 VALUES. The shift is injective (`shiftResult_injective`), so value equality (`beq_shift`) and `dedupList`
  (`dedupList_map_shift`) commute with it, and so do `makeCollectionListResult` and `takePrefix`.
* § 4 THE MATERIALIZATION that `contains` and `distinct` make (`sim_materializeVia`). A concrete value is itself. A
  lazy one allocates its source, its EMPTY path and its application at the shifted addresses (`matAlloc_embed`, from
  `HeapInsertionPrivatePaths.matAlloc_inserted`) and demands the application, a request of the domain. The fresh
  path record holds an empty visiting list, so its embedding equals the ordinary embedding. The materializer's own body,
  whose nested paths do hold addresses, is `HeapInsertionPrivatePathsBody`'s, over `embedPaths`.
* § 5 THE CONTROLS the ordinary arms read: a value control (`sim_expectValue`), a deferred control
  (`sim_expectDeferred`), a whole-number count (`sim_expectWholeNumber`), `reduce`'s initial value
  (`sim_demandedValue`).
* § 6 RESULTS THAT HOLD NO ADDRESS: the numeric builtins (`FixedOutcome`, `fixed_numeric`).
* § 7 THE EXITS. `ConsumerCalls`: the consumer's requests besides its binder request. `ConsumerAdmissible`: `P`
  survives the consumer's own allocations that a request follows, namely the three cells of a top-level
  materialization (`contains`, `distinct`) and the Ready start of a `reduce` whose initial control has no cell. Every
  `PlanConservativity.PushClosed` `P` is admissible (`consumerAdmissible_of_pushClosed`). `sim_slice`: the retained
  slice. **THE CONSUMER ON EVERY EXIT** (`sim_consumer`): from the states of `D` where the binder request simulates
  into `P`, the plan side's consumer on the shifted call is production's with its value shifted:
  - the binder's failure (`failure_run`), an incomplete run included;
  - `argumentView`: the argument-view builtin, requested at the shifted plan cell;
  - `retainedSlice`: `count`, `first`, `last` and `take` over the shifted slice, and every other builtin's refusal;
  - `pendingCandidates`: the established `pendingStep_inserted` covers the lazy stages and the arity refusal;
  - `ordinary`, every arm: lazy `filter` and `map` (an empty collection allocates nothing once the stage control check
    passes, the same check on the shifted controls, `sim_checkStage`; the callback cell comes from
    `LazyList.stageCallback`, a callback without a cell included, by `HeapInsertionPendingStages.stageCallback_inserted`),
    `order`, `orderDesc`, `min`, `max`, `sum`, `avg`, `count`, `contains`, `distinct`, `first`, `last`, `take`,
    `skip`, `reduce` (an empty collection, an initial control with a cell, one without), and every other builtin's
    arity refusal.
* § 8 THE FRAGMENTS AND THEIR COMPOSITION. `consumer_bodyInsertedAt`: `BodyInserted`'s obligation at EVERY call
  `applyBuiltinCountedSequence b metadata args ctx env`, on EVERY state of `P`. It applies `consumer_pending_bodyInsertedAt`
  to pending bindings and `sim_consumer_nonpending` to the remaining exits. `collection_bodyInsertedAt`: both calls, the
  binder's fragment on its fuel-stable states beside the consumer's. `consumer_after_bind`: one more evaluator step.
  The consumer's binder request is answered by the binder BODY (`HeapInsertionBinderExits.sim_body`) and its other
  requests by the bodies they reach. Those bodies must simulate and preserve `P` on production runs. Where the probe is
  fuel-stable, the two steps simulate on every exit of both bodies.

THE PREMISES of the consumer's fragment: the binder request and `ConsumerCalls` lie in the call domain, `P` implies
`Frame` at the insertion, and `ConsumerAdmissible P`.

The production runs for pending bindings live in `HeapInsertionPendingStagesGuards.lean`.
`HeapInsertionConsumerExitsGuards.lean` uses the same insertion check for binder failure and the ordinary,
argument-view and retained-slice alternatives.

`HeapInsertionConsumerBodies.lean` proves the bodies `hbodies` asks for: the argument-view request and its cells, cell
VALUE demands (including the materialized application) and `reduce`'s initial demand, step callback and fold
(`answers_bodies`, `consumer_after_bodies`). The `.Algorithm` route's execution remains a premise there.
`HeapInsertionAlgorithmExecution.lean` proves it for other cells from the answer, receiver and origin premises and
discharges it for a demanded plan cell (`consumer_after_bodies_demanded`). The open
obligations in E-18.11 include the preservation of the invariant `P` on production runs. `HeapInsertionInvariant.lean` states
`P` as `Framed base plan`, proves `Frame`, `ConsumerAdmissible` and `CellInputsBlind` for it
(`collection_bodyInsertedAt_framed` is this module's fragment at that invariant), proves that the consumer's and the
binder's bodies keep it whenever their recursive answers do, and reduces its preservation on production runs to that
of `Unrecorded plan`. The shift tables, the frozen layers and the evaluator are unchanged.
-/

namespace KatLang.HeapInsertionConsumerExits

open KatLang.HeapInsertion
open KatLang.PlanAlgorithmBridge (Simulates KeepsOn)
open KatLang.PlanConservativity (Keeps PushClosed)
open KatLang.HeapInsertionPendingStages (Allocates BodyInsertedAt allocates_pure allocates_bind allocates_readyNeed
  allocates_allocateNeed allocates_mapM shiftPair stageCallback_inserted checkStageCallback_shift expectWholeNumber_shift
  expectWholeNumber_stateless
  PendingAt pendingExitAt_iff pendingExit_total pendingStep_inserted consumer_pending_bodyInsertedAt
  except_map_fuel_iff embed_size)
open KatLang.HeapInsertionBinderExits (SimOn Sim Answers sim_pure sim_error sim_pure_eq
  sim_forcePosition sim_demandItem sim_mapM_loop sim_stateless simOn_pure simOn_error answers_of)
open KatLang.RecursiveMapWholeRead (matAlloc materializeVia_lazy_run)

/-! ## 1. The kit -/

/-- **Sequencing into a weaker goal.** The head simulates from `D` and keeps `P`; the tail simulates from `P` and ends
    in `G`, which `P` implies (production's failure ends where the head left it). -/
theorem SimOn.bindTo {α β γ δ : Type} {D P G : EvalState → Prop} {ι : Insertion} {f : α → β} {g : γ → δ}
    {mp : EvalM β} {mo : EvalM α} {kp : β → EvalM δ} {ko : α → EvalM γ} (hPG : ∀ s, P s → G s)
    (h : SimOn D P ι f mp mo) (hk : ∀ a, SimOn P G ι g (kp (f a)) (ko a)) :
    SimOn D G ι g (mp >>= kp) (mo >>= ko) :=
  h.bindAfter hPG (fun a => (hk a).mono (fun _ hs => hs.1))

theorem SimOn.weaken {α β : Type} {D P G : EvalState → Prop} {ι : Insertion} {f : α → β} {mp : EvalM β}
    {mo : EvalM α} (h : SimOn D P ι f mp mo) (hPG : ∀ s, P s → G s) : SimOn D G ι f mp mo :=
  ⟨h.1, fun s hs hne => hPG _ (h.2 s hs hne)⟩

/-- The goal that asks nothing of the final state: the end of a body. -/
abbrev AnyState : EvalState → Prop := fun _ => True

/-- An allocating computation simulates from the states whose heap reaches the insertion base. -/
theorem simOn_of_allocates {α β : Type} {D G : EvalState → Prop} {ι : Insertion} {f : α → β} {mp : EvalM β}
    {mo : EvalM α} (h : Allocates ι f mp mo) (hb : ∀ s, D s → ι.base ≤ s.needs.size) (hk : KeepsOn D G mo) :
    SimOn D G ι f mp mo := by
  refine ⟨fun s hs => ?_, hk⟩
  obtain ⟨hrun, -⟩ := h s (hb s hs)
  rw [hrun]
  exact ⟨except_map_fuel_iff _ _, fun _ => ⟨rfl, rfl⟩⟩

/-- A stateless computation run on both sides, its outcome fixed by the value map. -/
theorem simOn_fixed {α : Type} {D G : EvalState → Prop} (ι : Insertion) (f : α → α) (m : EvalM α)
    (o : Except Error α) (hm : ∀ s, m.runState s = (o, s)) (hfix : Except.map f o = o) (hDG : ∀ s, D s → G s) :
    SimOn D G ι f m m := by
  refine ⟨fun s _ => ?_, fun s hs _ => by rw [hm]; exact hDG s hs⟩
  rw [hm, hm]
  exact ⟨Iff.rfl, fun _ => ⟨hfix.symm, rfl⟩⟩

theorem simOn_pure_eq {α β : Type} {D G : EvalState → Prop} (hDG : ∀ s, D s → G s) (ι : Insertion) {f : α → β}
    {a : α} {b : β} (h : b = f a) : SimOn D G ι f (pure b) (pure a) := by
  subst h; exact simOn_pure hDG ι f a

theorem allocates_pure_eq {α β : Type} (ι : Insertion) {f : α → β} {a : α} {b : β} (h : b = f a) :
    Allocates ι f (pure b) (pure a) := by
  subst h; exact allocates_pure ι f a

/-! ## 2. The items' cells: lazy `map` and `filter` over known positions -/

section Items

variable (ι : Insertion) (hplan : ι.plan < ι.base)
include hplan

/-- **The cell a stage reads an item through**: a deferred item's own cell, shifted; a value's fresh Ready cell,
    allocated at the shifted address. -/
theorem itemCell_inserted (v : Result) :
    Allocates ι ι.site.addr (LazyList.itemCell (shiftResult ι.site v)) (LazyList.itemCell v) := by
  have hready : ∀ w : Result, Allocates ι ι.site.addr
      (readyNeed (shiftResult ι.site w, Result.valueCount (shiftResult ι.site w))) (readyNeed (w, Result.valueCount w)) := by
    intro w
    rw [valueCount_shift]
    exact allocates_readyNeed ι hplan (w, Result.valueCount w)
  cases v with
  | deferred c => exact allocates_pure ι ι.site.addr c
  | atom n => exact hready (.atom n)
  | str x => exact hready (.str x)
  | bool x => exact hready (.bool x)
  | sequenceValue rs => exact hready (.sequenceValue rs)
  | listValue rs => exact hready (.listValue rs)
  | callRef a => exact hready (.callRef a)
  | argView a => exact hready (.argView a)
  | pendingList cs => exact hready (.pendingList cs)

/-- **Lazy `map` over known positions**: per item its cell, then ONE `mappedBuiltin` position over it and the mapper
    cell. -/
theorem mapItems_inserted (mapper : Nat) (ctx : EvalCtx) (env : ValEnv) (items : List Result) :
    Allocates ι (shiftResult ι.site)
      (LazyList.mapItems (ι.site.addr mapper, none) (shiftCtx ι.site ctx) (shiftValEnv ι.site env)
        (items.map (shiftResult ι.site)))
      (LazyList.mapItems (mapper, none) ctx env items) := by
  unfold LazyList.mapItems LazyList.mappedCell
  refine allocates_bind (f := List.map (shiftResult ι.site)) ?_
    fun mapped => allocates_pure_eq ι (by rw [shiftResult, shiftResults_eq_map])
  refine allocates_mapM ι (shiftResult ι.site) _ _ (fun item => ?_) items
  refine allocates_bind (itemCell_inserted ι hplan item) fun c => ?_
  refine allocates_bind (allocates_allocateNeed ι hplan (.applied (.builtin .mappedBuiltin)
    [(c, none), (mapper, none)] ctx env "map transform")) fun p => ?_
  exact allocates_pure ι (shiftResult ι.site) (.deferred p)

/-- **Lazy `filter` over known positions**: one source cell, then per item its cell, its marker and its `keptBuiltin`
    verdict cell. -/
theorem filterItems_inserted (predicate : Nat) (ctx : EvalCtx) (env : ValEnv) (items : List Result) :
    Allocates ι (shiftResult ι.site)
      (LazyList.filterItems (ι.site.addr predicate, none) (shiftCtx ι.site ctx) (shiftValEnv ι.site env)
        (items.map (shiftResult ι.site)))
      (LazyList.filterItems (predicate, none) ctx env items) := by
  unfold LazyList.filterItems
  refine allocates_bind (allocates_readyNeed ι hplan (.pendingList [], 1)) fun source => ?_
  refine allocates_bind (f := List.map (shiftPair ι.site)) ?_
    fun filtered => allocates_pure ι (shiftResult ι.site) (.pendingList filtered)
  rw [List.zipIdx_map]
  refine allocates_mapM ι (Prod.map (shiftResult ι.site) id) _ _ (fun e => ?_) items.zipIdx
  refine allocates_bind (itemCell_inserted ι hplan e.1) fun cell => ?_
  refine allocates_bind (allocates_readyNeed ι hplan (.atom (Int.ofNat e.2), 1)) fun marker => ?_
  refine allocates_bind (allocates_allocateNeed ι hplan (.applied (.builtin .keptBuiltin)
    [(predicate, none), (cell, none), (marker, none), (source, none), (marker, none)] ctx env "filter predicate"))
    fun verdict => ?_
  exact allocates_pure ι (shiftPair ι.site) (cell, verdict)

end Items

/-! ## 3. Values the ordinary arms compute -/

theorem map_injective {α β : Type} {f : α → β} (hf : ∀ a b, f a = f b → a = b) :
    ∀ xs ys : List α, xs.map f = ys.map f → xs = ys
  | [], [], _ => rfl
  | [], _ :: _, h => nomatch h
  | _ :: _, [], h => nomatch h
  | x :: xs, y :: ys, h => by
    simp only [List.map_cons, List.cons.injEq] at h
    rw [hf x y h.1, map_injective hf xs ys h.2]

mutual
  /-- **The shift is injective**: `Site.addr` is, at every address a value names. -/
  theorem shiftResult_injective (σ : Site) : ∀ a b : Result, shiftResult σ a = shiftResult σ b → a = b
    | .atom x, b, h => by cases b <;> simp_all [shiftResult]
    | .str x, b, h => by cases b <;> simp_all [shiftResult]
    | .bool x, b, h => by cases b <;> simp_all [shiftResult]
    | .callRef x, b, h => by
        cases b <;> simp only [shiftResult, Result.callRef.injEq, reduceCtorEq] at h
        exact congrArg _ (σ.addr_injective h)
    | .argView x, b, h => by
        cases b <;> simp only [shiftResult, Result.argView.injEq, reduceCtorEq] at h
        exact congrArg _ (σ.addr_injective h)
    | .deferred x, b, h => by
        cases b <;> simp only [shiftResult, Result.deferred.injEq, reduceCtorEq] at h
        exact congrArg _ (σ.addr_injective h)
    | .pendingList xs, b, h => by
        cases b with
        | pendingList ys =>
          simp only [shiftResult, Result.pendingList.injEq, shiftCandidates] at h
          exact congrArg _ (map_injective (fun p q hpq => by
            simp only [Prod.mk.injEq] at hpq
            exact Prod.ext (σ.addr_injective hpq.1) (σ.addr_injective hpq.2)) xs ys h)
        | _ => simp [shiftResult] at h
    | .sequenceValue xs, b, h => by
        cases b with
        | sequenceValue ys =>
          rw [shiftResults_injective σ xs ys (by simpa only [shiftResult, Result.sequenceValue.injEq] using h)]
        | _ => simp [shiftResult] at h
    | .listValue xs, b, h => by
        cases b with
        | listValue ys =>
          rw [shiftResults_injective σ xs ys (by simpa only [shiftResult, Result.listValue.injEq] using h)]
        | _ => simp [shiftResult] at h

  theorem shiftResults_injective (σ : Site) : ∀ a b : List Result, shiftResults σ a = shiftResults σ b → a = b
    | [], [], _ => rfl
    | [], _ :: _, h => by simp [shiftResults] at h
    | _ :: _, [], h => by simp [shiftResults] at h
    | x :: xs, y :: ys, h => by
        simp only [shiftResults, List.cons.injEq] at h
        rw [shiftResult_injective σ x y h.1, shiftResults_injective σ xs ys h.2]
end

/-- Value equality is unchanged by the shift. -/
theorem beq_shift (σ : Site) (a b : Result) : (shiftResult σ a == shiftResult σ b) = (a == b) := by
  apply Bool.eq_iff_iff.2
  rw [beq_iff_eq, beq_iff_eq]
  exact ⟨shiftResult_injective σ a b, fun h => h ▸ rfl⟩

theorem elem_map_shift (σ : Site) (x : Result) (seen : List Result) :
    (seen.map (shiftResult σ)).elem (shiftResult σ x) = seen.elem x := by
  induction seen with
  | nil => rfl
  | cons y ys ih =>
    simp only [List.map_cons, List.elem_cons, ih]
    rw [beq_shift]

theorem dedupGo_map_shift (σ : Site) :
    ∀ (xs seen : List Result), dedupList.go (seen.map (shiftResult σ)) (xs.map (shiftResult σ)) =
      (dedupList.go seen xs).map (shiftResult σ)
  | [], _ => rfl
  | x :: xs, seen => by
    simp only [List.map_cons, dedupList.go, elem_map_shift]
    cases seen.elem x
    · simp only [Bool.false_eq_true, ↓reduceIte, List.map_cons]
      rw [← dedupGo_map_shift σ xs (x :: seen)]
      rfl
    · simp only [↓reduceIte]
      exact dedupGo_map_shift σ xs seen

/-- `distinct` keeps the same first occurrences of the shifted items. -/
theorem dedupList_map_shift (σ : Site) (xs : List Result) :
    dedupList (xs.map (shiftResult σ)) = (dedupList xs).map (shiftResult σ) :=
  dedupGo_map_shift σ xs []

theorem makeCollectionListResult_shift (σ : Site) (xs : List Result) :
    makeCollectionListResult (xs.map (shiftResult σ)) = shiftCounted σ (makeCollectionListResult xs) := by
  simp only [makeCollectionListResult, shiftCounted, shiftResult, shiftResults_eq_map]

theorem takePrefix_map {α β : Type} (f : α → β) (xs : List α) (count : Int) :
    takePrefix (xs.map f) count = (takePrefix xs count).map f := by
  unfold takePrefix
  by_cases h : count ≤ 0
  · simp only [h, ↓reduceIte, List.map_nil]
  · simp only [h, ↓reduceIte, List.map_take]

/-! ## 4. The materialization `contains` and `distinct` make -/

/-- **`P` survives the consumer's own allocations that a request follows**: the three cells of a top-level
    materialization of a lazy value (source, empty path, application), and the Ready start of a `reduce` whose initial
    control has no cell. -/
structure ConsumerAdmissible (P : EvalState → Prop) : Prop where
  materialize : ∀ s v, P s → v.isLazy = true → P (matAlloc s v [])
  ready : ∀ s (c : CountedResult), P s → P { s with needs := s.needs.push { suspension := .ready c } }

theorem consumerAdmissible_of_pushClosed {P : EvalState → Prop} (h : PushClosed P) : ConsumerAdmissible P where
  materialize _ _ hs _ := h.1 _ _ (h.1 _ _ (h.1 _ _ hs))
  ready s _ hs := h.1 s _ hs

/-- The allocated path holds an empty visiting list. Its singleton path record therefore gives the same embedding
    of the three fresh cells as ordinary `embed`. -/
theorem matAlloc_embed (ι : Insertion) (hplan : ι.plan < ι.base) (s : EvalState) (hs : ι.base ≤ s.needs.size)
    (v : Result) :
    matAlloc (embed ι s) (shiftResult ι.site v) [] = embed ι (matAlloc s v []) := by
  have h := KatLang.HeapInsertionPrivatePaths.matAlloc_inserted ι [] s v [] hs hplan (fun _ h => nomatch h)
  rw [KatLang.HeapInsertionPrivatePaths.embedPaths_nil] at h
  rw [show ([] : List Nat).map ι.site.addr = [] from rfl] at h
  rw [h, KatLang.HeapInsertionPrivatePaths.embedPaths_eq_embed_of_unmoved]
  · exact KatLang.HeapInsertionPrivatePaths.pathCells_matAlloc v [] (fun _ h => nomatch h)
  · intro r hr x hx
    simp only [List.nil_append, List.mem_singleton] at hr
    subst hr
    exact nomatch hx

theorem embed_addr_two (ι : Insertion) (s : EvalState) (hs : ι.base ≤ s.needs.size) :
    (embed ι s).needs.size + 2 = ι.site.addr (s.needs.size + 2) := by
  rw [embed_size ι s hs, ι.site.addr_ge (i := s.needs.size) hs,
    ι.site.addr_ge (i := s.needs.size + 2) (Nat.le_trans hs (Nat.le_add_right _ _))]
  omega

section Materialize

variable {Q : EvalCall → Prop} {P : EvalState → Prop} (ι : Insertion) {recp reco : EvalRec}
  (hans : Answers Q P ι recp reco) (hd : ∀ a, Q (.demandNeedRecursive a)) (hplan : ι.plan < ι.base)
  (hb : ∀ s, P s → ι.base ≤ s.needs.size) (hadm : ConsumerAdmissible P)
include hans hd hplan hb hadm

/-- **The top-level materialization** of `contains` and `distinct`: a concrete value is itself on both sides; a lazy
    one allocates its source, its empty path and its application at the shifted addresses and demands the
    application, a request of the domain. -/
theorem sim_materializeVia (v : Result) :
    Sim P ι (shiftResult ι.site) (materializeVia recp.demandNeedRecursive (shiftResult ι.site v))
      (materializeVia reco.demandNeedRecursive v) := by
  cases hl : v.isLazy
  · rw [KatLang.LazyCollections.materializeVia_concrete _ _ _ hl,
      KatLang.LazyCollections.materializeVia_concrete _ _ _
        (by rw [KatLang.HeapInsertionPrivatePaths.isLazy_shift]; exact hl)]
    exact sim_pure ι _ v
  · have hl' : (shiftResult ι.site v).isLazy = true := by
      rw [KatLang.HeapInsertionPrivatePaths.isLazy_shift]; exact hl
    refine ⟨fun s hs => ?_, fun s hs hne => ?_⟩
    · rw [materializeVia_lazy_run _ _ _ s hl, materializeVia_lazy_run _ _ _ (embed ι s) hl',
        matAlloc_embed ι hplan s (hb s hs) v, embed_addr_two ι s (hb s hs)]
      exact ((hans _ (hd (s.needs.size + 2))).map (kp := Prod.fst) (ko := Prod.fst) (g := shiftResult ι.site)
        (fun _ => rfl)).1 _ (hadm.materialize s v hs hl)
    · rw [materializeVia_lazy_run _ _ _ s hl] at hne ⊢
      exact ((hans _ (hd (s.needs.size + 2))).map (kp := Prod.fst) (ko := Prod.fst) (g := shiftResult ι.site)
        (fun _ => rfl)).2 _ (hadm.materialize s v hs hl) hne

/-- Every item materialized, in order. -/
theorem sim_materializeItems (items : List Result) :
    Sim P ι (List.map (shiftResult ι.site))
      ((items.map (shiftResult ι.site)).mapM (fun value => materializeVia recp.demandNeedRecursive value))
      (items.mapM (fun value => materializeVia reco.demandNeedRecursive value)) :=
  sim_mapM_loop ι (shiftResult ι.site) (fun value => materializeVia recp.demandNeedRecursive value)
    (fun value => materializeVia reco.demandNeedRecursive value)
    (fun x => sim_materializeVia ι hans hd hplan hb hadm x) items []

end Materialize

/-! ## 5. The controls the ordinary arms read -/

section Controls

variable {P : EvalState → Prop} (ι : Insertion)

/-- `contains`'s searched value, read from the shifted controls: the shifted value, or the same refusal. -/
theorem sim_expectValue (b : Builtin) (ds : List SequenceBuiltinSuffixArgDescriptor)
    (args : List PreparedSequenceBuiltinSuffixArg) (index : Nat) :
    Sim P ι (shiftResult ι.site)
      (expectPreparedSequenceBuiltinValueSuffixArg b ds (args.map (shiftSuffix ι.site)) index)
      (expectPreparedSequenceBuiltinValueSuffixArg b ds args index) := by
  unfold expectPreparedSequenceBuiltinValueSuffixArg expectPreparedSequenceBuiltinSuffixArgAt
  rw [List.length_map, ← List.map_drop]
  by_cases hlen : (ds.length != args.length) = true
  · rw [ite_eq_left hlen, ite_eq_left hlen]
    exact sim_error ι _ _
  · rw [ite_eq_right hlen, ite_eq_right hlen]
    cases List.drop index ds with
    | nil => cases List.drop index args <;> exact sim_error ι _ _
    | cons d ds' =>
      cases List.drop index args with
      | nil => exact sim_error ι _ _
      | cons a as =>
        dsimp only [List.map]
        by_cases hk : d.kind = .value
        · rw [ite_eq_left hk, ite_eq_left hk]
          cases a with
          | value v => exact sim_pure ι _ v
          | algorithm _ => exact sim_error ι _ _
          | needAlgorithm _ => exact sim_error ι _ _
          | wholeNumber _ => exact sim_error ι _ _
          | deferred _ => exact sim_error ι _ _
        · rw [ite_eq_right hk, ite_eq_right hk]
          exact sim_error ι _ _

/-- `reduce`'s deferred initial control, read from the shifted controls: the shifted call item, or the same
    refusal. -/
theorem sim_expectDeferred (b : Builtin) (ds : List SequenceBuiltinSuffixArgDescriptor)
    (args : List PreparedSequenceBuiltinSuffixArg) (index : Nat) :
    Sim P ι (shiftItem ι.site)
      (expectPreparedSequenceBuiltinDeferredSuffixArg b ds (args.map (shiftSuffix ι.site)) index)
      (expectPreparedSequenceBuiltinDeferredSuffixArg b ds args index) := by
  unfold expectPreparedSequenceBuiltinDeferredSuffixArg expectPreparedSequenceBuiltinSuffixArgAt
  rw [List.length_map, ← List.map_drop]
  by_cases hlen : (ds.length != args.length) = true
  · rw [ite_eq_left hlen, ite_eq_left hlen]
    exact sim_error ι _ _
  · rw [ite_eq_right hlen, ite_eq_right hlen]
    cases List.drop index ds with
    | nil => cases List.drop index args <;> exact sim_error ι _ _
    | cons d ds' =>
      cases List.drop index args with
      | nil => exact sim_error ι _ _
      | cons a as =>
        dsimp only [List.map]
        by_cases hk : d.kind = .value
        · rw [ite_eq_left hk, ite_eq_left hk]
          cases a with
          | deferred item => exact sim_pure ι _ item
          | algorithm _ => exact sim_error ι _ _
          | needAlgorithm _ => exact sim_error ι _ _
          | wholeNumber _ => exact sim_error ι _ _
          | value _ => exact sim_error ι _ _
        · rw [ite_eq_right hk, ite_eq_right hk]
          exact sim_error ι _ _

/-- `take`'s and `skip`'s count, read from the shifted controls: the same read, touching no state. -/
theorem sim_expectWholeNumber (b : Builtin) (ds : List SequenceBuiltinSuffixArgDescriptor)
    (args : List PreparedSequenceBuiltinSuffixArg) (index : Nat) :
    Sim P ι id (expectPreparedSequenceBuiltinWholeNumberSuffixArg b ds (args.map (shiftSuffix ι.site)) index)
      (expectPreparedSequenceBuiltinWholeNumberSuffixArg b ds args index) := by
  rw [expectWholeNumber_shift]
  exact KatLang.HeapInsertionBinderExits.sim_stateFree ι (expectWholeNumber_stateless b ds args index)

/-- The stage control check an empty `map` or `filter` makes (owner decision 2026-12-08), on the shifted controls: the
    same check, touching no state. -/
theorem sim_checkStage (b : Builtin) (metadata : SequenceBuiltinMetadata) (controls : List PreparedSequenceBuiltinSuffixArg) :
    Sim P ι id (LazyList.checkStageCallback b metadata (controls.map (shiftSuffix ι.site)))
      (LazyList.checkStageCallback b metadata controls) := by
  rw [checkStageCallback_shift]
  exact KatLang.HeapInsertionBinderExits.sim_stateFree ι (StageControlCheck.check_stateless b metadata controls)

/-- `reduce`'s initial VALUE from its demanded call item: the shifted value, or the same report. -/
theorem sim_demandedValue (b : Builtin) (d : SequenceBuiltinSuffixArgDescriptor) (item : CallableCallItem) :
    Sim P ι (shiftResult ι.site) (demandedSequenceBuiltinValue b d (shiftItem ι.site item))
      (demandedSequenceBuiltinValue b d item) := by
  rw [KatLang.HeapInsertionPendingCandidates.demandedSequenceBuiltinValue_shift]
  refine sim_stateless ι (shiftResult ι.site) _ ?_
  unfold demandedSequenceBuiltinValue
  cases item.value? with
  | some v => exact ⟨_, fun _ => rfl⟩
  | none =>
    dsimp only
    cases sequenceBuiltinValueDemandErrorWith? (match b with
        | .reduceBuiltin => reduceInitialRejection
        | _ => fun _ err => err) item with
    | some err => exact ⟨_, fun _ => rfl⟩
    | none => exact ⟨_, fun _ => rfl⟩

end Controls

/-! ## 6. Results that hold no address -/

/-- A stateless computation whose outcome holds no address. -/
def FixedOutcome (σ : Site) (m : EvalM CountedResult) : Prop :=
  ∃ o, (∀ s, m.runState s = (o, s)) ∧ Except.map (shiftCounted σ) o = o

theorem fixed_pure (σ : Site) {v : CountedResult} (h : shiftCounted σ v = v) : FixedOutcome σ (pure v) :=
  ⟨.ok v, fun _ => rfl, by rw [Except.map, h]⟩

theorem fixed_error (σ : Site) (e : Error) : FixedOutcome σ (EvalM.error e) :=
  ⟨.error e, fun _ => rfl, rfl⟩

theorem simOn_of_fixed {D G : EvalState → Prop} (ι : Insertion) {m : EvalM CountedResult}
    (h : FixedOutcome ι.site m) (hDG : ∀ s, D s → G s) : SimOn D G ι (shiftCounted ι.site) m m := by
  obtain ⟨o, hm, hfix⟩ := h
  exact simOn_fixed ι _ m o hm hfix hDG

theorem shiftResults_atoms (σ : Site) (xs : List Int) : shiftResults σ (xs.map Result.atom) = xs.map Result.atom := by
  rw [shiftResults_eq_map, List.map_map]
  rfl

theorem minLoop_run (xs : List Int) (m : Int) : ∃ k, ∀ s, (evalMinCounted.minLoop xs m).runState s = (.ok k, s) := by
  induction xs generalizing m with
  | nil => exact ⟨m, fun _ => rfl⟩
  | cons n rest ih => exact ih _

theorem maxLoop_run (xs : List Int) (m : Int) : ∃ k, ∀ s, (evalMaxCounted.maxLoop xs m).runState s = (.ok k, s) := by
  induction xs generalizing m with
  | nil => exact ⟨m, fun _ => rfl⟩
  | cons n rest ih => exact ih _

/-- The numeric builtins read the prepared numbers, which the shift keeps, and return numbers. -/
theorem fixed_numeric (σ : Site) (b : Builtin) (input : PreparedSequenceBuiltinInput)
    (k : List Int → EvalM CountedResult) (hk : ∀ ns, FixedOutcome σ (k ns)) :
    FixedOutcome σ (expectPreparedNumericItems b input >>= k) := by
  unfold expectPreparedNumericItems
  cases input.numericItems? with
  | some ns =>
    obtain ⟨o, hm, hfix⟩ := hk ns
    exact ⟨o, fun s => by rw [EvalM.bind_runState]; exact hm s, hfix⟩
  | none => exact ⟨_, fun _ => rfl, rfl⟩

theorem fixed_order (σ : Site) (ns : List Int) : FixedOutcome σ (evalOrderCounted ns) :=
  fixed_pure σ (by simp only [makeCollectionListResult, shiftCounted, shiftResult, shiftResults_atoms])

theorem fixed_orderDesc (σ : Site) (ns : List Int) : FixedOutcome σ (evalOrderDescCounted ns) :=
  fixed_pure σ (by simp only [makeCollectionListResult, shiftCounted, shiftResult, shiftResults_atoms])

theorem fixed_min (σ : Site) (ns : List Int) : FixedOutcome σ (evalMinCounted ns) := by
  unfold evalMinCounted
  cases ns with
  | nil => exact fixed_error σ _
  | cons first rest =>
    obtain ⟨k, hk⟩ := minLoop_run rest first
    exact ⟨.ok (.atom k, 1), fun s => by simp only [EvalM.bind_runState, hk]; rfl, rfl⟩

theorem fixed_max (σ : Site) (ns : List Int) : FixedOutcome σ (evalMaxCounted ns) := by
  unfold evalMaxCounted
  cases ns with
  | nil => exact fixed_error σ _
  | cons first rest =>
    obtain ⟨k, hk⟩ := maxLoop_run rest first
    exact ⟨.ok (.atom k, 1), fun s => by simp only [EvalM.bind_runState, hk]; rfl, rfl⟩

theorem fixed_sum (σ : Site) (ns : List Int) : FixedOutcome σ (evalSumCounted ns) := fixed_pure σ rfl

theorem fixed_avg (σ : Site) (ns : List Int) : FixedOutcome σ (evalAvgCounted ns) := by
  unfold evalAvgCounted
  cases ns with
  | nil => exact fixed_error σ _
  | cons _ _ => exact fixed_pure σ rfl

/-! ## 7. The consumer's exits -/

/-- The requests the consumer `applyBuiltinCountedSequence b metadata args ctx env` makes besides its binder request:
    the argument-view builtin for a bound view, a cell's VALUE demand (a retained collector's cells, `first`'s and
    `last`'s position, the application of the materialization `contains` and `distinct` make), and `reduce`'s initial
    demand, step callback and fold. -/
def ConsumerCalls (Q : EvalCall → Prop) (b : Builtin) (metadata : SequenceBuiltinMetadata) (ctx : EvalCtx)
    (env : ValEnv) : Prop :=
  (∀ a, Q (.evalArgumentViewBuiltin b a)) ∧ (∀ a, Q (.demandNeedRecursive a)) ∧
    (b = .reduceBuiltin →
      (∀ item, Q (.demandSequenceBuiltinCallItemValue item ctx env)) ∧
      (∀ controls, Q (.expectPreparedSequenceBuiltinAlgorithmSuffixArg b metadata.suffixArgs controls 0)) ∧
      ∀ collection stepAlg start, Q (.evalReduceCounted collection stepAlg start ctx env))

section Exits

variable {Q : EvalCall → Prop} {P : EvalState → Prop} (ι : Insertion) {recp reco : EvalRec}
  (hans : Answers Q P ι recp reco) (hd : ∀ a, Q (.demandNeedRecursive a))
include hans hd

/-- **The retained slice**: `take` demands the prefix its validated count keeps, `count` reads the slice's length,
    `first` and `last` demand one cell, and every other builtin refuses the slice. -/
theorem sim_slice (b : Builtin) (metadata : SequenceBuiltinMetadata) (controls : List PreparedSequenceBuiltinSuffixArg)
    (slice : List Nat) :
    SimOn P AnyState ι (shiftCounted ι.site)
      (retainedCollectorBuiltin recp.demandNeedRecursive b metadata (controls.map (shiftSuffix ι.site))
        (slice.map ι.site.addr))
      (retainedCollectorBuiltin reco.demandNeedRecursive b metadata controls slice) := by
  have hcell : ∀ a, Sim P ι (shiftResult ι.site)
      ((fun cell => Prod.fst <$> recp.demandNeedRecursive cell) (ι.site.addr a))
      ((fun cell => Prod.fst <$> reco.demandNeedRecursive cell) a) := fun a =>
    (hans _ (hd a)).map (kp := Prod.fst) (ko := Prod.fst) (g := shiftResult ι.site) (fun _ => rfl)
  have hview : ∀ b',
      SimOn P AnyState ι (shiftCounted ι.site)
        (argumentViewBuiltin (pure (retainedSourced (slice.map ι.site.addr)))
          (fun cell => Prod.fst <$> recp.demandNeedRecursive cell) b')
        (argumentViewBuiltin (pure (retainedSourced slice)) (fun cell => Prod.fst <$> reco.demandNeedRecursive cell)
          b') := by
    intro b'
    unfold argumentViewBuiltin
    simp only [EvalM.pure_bind]
    cases b'
    case countBuiltin =>
      exact simOn_pure_eq (fun _ _ => trivial) ι (by simp only [retainedSourced, List.length_map]; rfl)
    case firstBuiltin =>
      cases slice with
      | nil => exact simOn_error (fun _ _ => trivial) ι _ _
      | cons x rest =>
        exact SimOn.bindTo (fun _ _ => trivial) (hcell x)
          (fun v => simOn_pure_eq (fun _ _ => trivial) ι (by rw [valueCount_shift]; rfl))
    case lastBuiltin =>
      have hl : (retainedSourced (slice.map ι.site.addr)).getLast? =
          (slice.getLast?).map (fun c => (ι.site.addr c, none)) := by
        simp only [retainedSourced, List.map_map, List.getLast?_map]
        rfl
      rw [hl]
      have hl' : (retainedSourced slice).getLast? = (slice.getLast?).map (fun c => (c, none)) := by
        simp only [retainedSourced, List.getLast?_map]
      rw [hl']
      cases slice.getLast? with
      | none => exact simOn_error (fun _ _ => trivial) ι _ _
      | some x =>
        exact SimOn.bindTo (fun _ _ => trivial) (hcell x)
          (fun v => simOn_pure_eq (fun _ _ => trivial) ι
            (by simp only [List.getLast_singleton]; rw [valueCount_shift]; rfl))
    all_goals exact simOn_error (fun _ _ => trivial) ι _ _
  unfold retainedCollectorBuiltin
  cases b
  case takeBuiltin =>
    refine SimOn.bindTo (fun _ _ => trivial) (sim_expectWholeNumber ι _ _ controls 0) (fun count => ?_)
    dsimp only [id]
    rw [takePrefix_map]
    unfold NeedDemand.materialize
    refine SimOn.bindTo (fun _ _ => trivial)
      (sim_mapM_loop ι ι.site.addr (fun a => Prod.fst <$> recp.demandNeedRecursive a)
        (fun a => Prod.fst <$> reco.demandNeedRecursive a) hcell (takePrefix slice count) [])
      (fun values => simOn_pure_eq (fun _ _ => trivial) ι (makeCollectionListResult_shift ι.site values))
  all_goals exact hview _

end Exits

section Consumer

variable {Q : EvalCall → Prop} {P : EvalState → Prop} (ι : Insertion) {recp reco : EvalRec}

/-- Consumer exits complementary to the established pending fragment, including binder errors and fuel exhaustion. -/
private theorem sim_consumer_nonpending (hans : Answers Q P ι recp reco) (b : Builtin) (metadata : SequenceBuiltinMetadata)
    (args : List ResolvedArgumentAlgorithm) (ctx : EvalCtx) (env : ValEnv) (hcalls : ConsumerCalls Q b metadata ctx env)
    (hplan : ι.plan < ι.base) (hb : ∀ s, P s → ι.base ≤ s.needs.size) (hadm : ConsumerAdmissible P)
    {D : EvalState → Prop}
    (hbind : SimOn D P ι (shiftBound ι.site)
      (recp.bindSequenceBuiltinArguments b metadata (args.map (shiftArgument ι.site)) (shiftCtx ι.site ctx)
        (shiftValEnv ι.site env))
      (reco.bindSequenceBuiltinArguments b metadata args ctx env)) :
    SimOn (fun s => D s ∧ ¬ PendingAt b metadata args ctx env reco s) AnyState ι (shiftCounted ι.site)
      (EvalBody.applyBuiltinCountedSequence recp b metadata (args.map (shiftArgument ι.site)) (shiftCtx ι.site ctx)
        (shiftValEnv ι.site env))
      (EvalBody.applyBuiltinCountedSequence reco b metadata args ctx env) := by
  obtain ⟨hview, hd, hreduce⟩ := hcalls
  have htop : ∀ s, P s → AnyState s := fun _ _ => trivial
  unfold EvalBody.applyBuiltinCountedSequence
  refine SimOn.bindAfter htop (hbind.mono (fun _ hs => hs.1)) (fun r => ?_)
  cases r with
  | argumentView a => exact (SimOn.weaken (hans _ (hview a)) htop).mono (fun _ hs => hs.1)
  | retainedSlice slice controls => exact (sim_slice ι hans hd b metadata controls slice).mono (fun _ hs => hs.1)
  | pendingCandidates cs controls =>
    refine ⟨?_, fun _ _ _ => trivial⟩
    rintro t ⟨_, s, ⟨_, hother⟩, hr⟩
    exact (hother ⟨cs, controls, t, hr⟩).elim
  | ordinary input controls =>
    refine SimOn.mono (D := P) ?_ (fun _ hs => hs.1)
    simp only [shiftBound]
    cases b
    case filterBuiltin =>
      dsimp only
      by_cases he : input.items.isEmpty = true
      · have he' : (input.items.map (shiftResult ι.site)).isEmpty = true := by rw [List.isEmpty_map]; exact he
        rw [ite_eq_left he', ite_eq_left he]
        exact SimOn.bindTo htop (sim_checkStage ι .filterBuiltin metadata controls)
          (fun _ => simOn_pure_eq htop ι rfl)
      · have he' : ¬ (input.items.map (shiftResult ι.site)).isEmpty = true := by rw [List.isEmpty_map]; exact he
        rw [ite_eq_right he', ite_eq_right he]
        exact simOn_of_allocates (allocates_bind (stageCallback_inserted ι hplan .filterBuiltin metadata controls)
          fun p => allocates_bind (filterItems_inserted ι hplan p ctx env input.items)
            fun r => allocates_pure ι (shiftCounted ι.site) (r, 1)) hb (fun _ _ _ => trivial)
    case mapBuiltin =>
      dsimp only
      by_cases he : input.items.isEmpty = true
      · have he' : (input.items.map (shiftResult ι.site)).isEmpty = true := by rw [List.isEmpty_map]; exact he
        rw [ite_eq_left he', ite_eq_left he]
        exact SimOn.bindTo htop (sim_checkStage ι .mapBuiltin metadata controls)
          (fun _ => simOn_pure_eq htop ι rfl)
      · have he' : ¬ (input.items.map (shiftResult ι.site)).isEmpty = true := by rw [List.isEmpty_map]; exact he
        rw [ite_eq_right he', ite_eq_right he]
        exact simOn_of_allocates (allocates_bind (stageCallback_inserted ι hplan .mapBuiltin metadata controls)
          fun m => allocates_bind (mapItems_inserted ι hplan m ctx env input.items)
            fun r => allocates_pure ι (shiftCounted ι.site) (r, 1)) hb (fun _ _ _ => trivial)
    case orderBuiltin => exact simOn_of_fixed ι (fixed_numeric _ _ input _ (fixed_order _)) htop
    case orderDescBuiltin => exact simOn_of_fixed ι (fixed_numeric _ _ input _ (fixed_orderDesc _)) htop
    case minBuiltin => exact simOn_of_fixed ι (fixed_numeric _ _ input _ (fixed_min _)) htop
    case maxBuiltin => exact simOn_of_fixed ι (fixed_numeric _ _ input _ (fixed_max _)) htop
    case sumBuiltin => exact simOn_of_fixed ι (fixed_numeric _ _ input _ (fixed_sum _)) htop
    case avgBuiltin => exact simOn_of_fixed ι (fixed_numeric _ _ input _ (fixed_avg _)) htop
    case countBuiltin => exact simOn_pure_eq htop ι (by rw [List.length_map]; rfl)
    case containsBuiltin =>
      dsimp only
      refine SimOn.bindTo htop (sim_expectValue ι _ _ controls 0) (fun searched => ?_)
      refine SimOn.bindTo htop (sim_materializeItems ι hans hd hplan hb hadm input.items) (fun items => ?_)
      refine SimOn.bindTo htop (sim_materializeVia ι hans hd hplan hb hadm searched) (fun x => ?_)
      exact simOn_pure_eq htop ι (by simp only [List.any_map, Function.comp_def, beq_shift]; rfl)
    case distinctBuiltin =>
      dsimp only
      refine SimOn.bindTo htop (sim_materializeItems ι hans hd hplan hb hadm input.items) (fun items => ?_)
      exact simOn_pure_eq htop ι (by rw [dedupList_map_shift, makeCollectionListResult_shift])
    case firstBuiltin =>
      dsimp only
      cases input.items with
      | nil => exact simOn_error htop ι _ _
      | cons x rest =>
        exact SimOn.bindTo htop (sim_forcePosition ι hans hd x)
          (fun v => simOn_pure_eq htop ι (by rw [valueCount_shift]; rfl))
    case lastBuiltin =>
      dsimp only
      rw [List.getLast?_map]
      cases input.items.getLast? with
      | none => exact simOn_error htop ι _ _
      | some x =>
        exact SimOn.bindTo htop (sim_forcePosition ι hans hd x)
          (fun v => simOn_pure_eq htop ι (by simp only [List.getLast_singleton]; rw [valueCount_shift]; rfl))
    case takeBuiltin =>
      dsimp only
      refine SimOn.bindTo htop (sim_expectWholeNumber ι _ _ controls 0) (fun count => ?_)
      dsimp only [id]
      exact simOn_pure_eq htop ι (by rw [takePrefix_map, makeCollectionListResult_shift])
    case skipBuiltin =>
      dsimp only
      refine SimOn.bindTo htop (sim_expectWholeNumber ι _ _ controls 0) (fun count => ?_)
      dsimp only [id]
      refine simOn_pure_eq htop ι ?_
      by_cases hc : count ≤ 0
      · simp only [hc, ↓reduceIte]
        exact makeCollectionListResult_shift ι.site _
      · simp only [hc, ↓reduceIte, ← List.map_drop]
        exact makeCollectionListResult_shift ι.site _
    case reduceBuiltin =>
      dsimp only
      obtain ⟨hitem, hstep, hfold⟩ := hreduce rfl
      have hinit : ∀ initial, Sim P ι (shiftCounted ι.site)
          (recp.demandSequenceBuiltinCallItemValue (shiftItem ι.site initial) (shiftCtx ι.site ctx)
              (shiftValEnv ι.site env) >>= fun demanded =>
            demandedSequenceBuiltinValue .reduceBuiltin reduceInitialDescriptor demanded >>= fun value =>
              pure (value, value.valueCount))
          (reco.demandSequenceBuiltinCallItemValue initial ctx env >>= fun demanded =>
            demandedSequenceBuiltinValue .reduceBuiltin reduceInitialDescriptor demanded >>= fun value =>
              pure (value, value.valueCount)) := fun initial =>
        (sim_demandItem ι hans initial ctx env (hitem initial)).bind (fun demanded =>
          (sim_demandedValue ι _ _ demanded).bind (fun value => sim_pure_eq ι (by rw [valueCount_shift]; rfl)))
      refine SimOn.bindTo htop (sim_expectDeferred ι _ _ controls 1) (fun initial => ?_)
      by_cases he : input.items.isEmpty = true
      · have he' : (input.items.map (shiftResult ι.site)).isEmpty = true := by rw [List.isEmpty_map]; exact he
        rw [ite_eq_left he', ite_eq_left he]
        exact SimOn.weaken (hinit initial) htop
      · have he' : ¬ (input.items.map (shiftResult ι.site)).isEmpty = true := by rw [List.isEmpty_map]; exact he
        rw [ite_eq_right he', ite_eq_right he]
        refine SimOn.bindTo htop (hans _ (hstep controls)) (fun stepAlg => ?_)
        dsimp only [shiftRet]
        have hn : (shiftItem ι.site initial).need? = initial.need?.map ι.site.addr := rfl
        have hsrc : (shiftItem ι.site initial).source? = initial.source? := rfl
        rw [hn, hsrc, shiftedInput_iterationItems]
        cases initial.need? with
        | some address =>
          simp only [Option.map_some, EvalM.pure_bind]
          exact SimOn.weaken (hans _ (hfold input.iterationItems stepAlg (address, initial.source?))) htop
        | none =>
          simp only [Option.map_none, EvalM.pure_bind]
          refine SimOn.bindTo htop (hinit initial) (fun v => ?_)
          refine SimOn.bindTo htop (simOn_of_allocates (allocates_readyNeed ι hplan v) hb
            (fun s hs _ => hadm.ready s v hs)) (fun c => ?_)
          exact SimOn.weaken (hans _ (hfold input.iterationItems stepAlg (c, none))) htop
    all_goals
      dsimp only
      rw [List.length_map]
      exact simOn_error htop ι _ _

/-- **THE CONSUMER ON EVERY EXIT.** From the states of `D` where the binder request simulates into `P`, the plan
    side's consumer on the shifted call is production's with its value shifted, completion agreeing in both
    directions: the binder's failure, and every arm of every alternative of its answer. -/
theorem sim_consumer (hans : Answers Q P ι recp reco) (b : Builtin) (metadata : SequenceBuiltinMetadata)
    (args : List ResolvedArgumentAlgorithm) (ctx : EvalCtx) (env : ValEnv) (hcalls : ConsumerCalls Q b metadata ctx env)
    (hplan : ι.plan < ι.base) (hb : ∀ s, P s → ι.base ≤ s.needs.size) (hadm : ConsumerAdmissible P)
    {D : EvalState → Prop}
    (hbind : SimOn D P ι (shiftBound ι.site)
      (recp.bindSequenceBuiltinArguments b metadata (args.map (shiftArgument ι.site)) (shiftCtx ι.site ctx)
        (shiftValEnv ι.site env))
      (reco.bindSequenceBuiltinArguments b metadata args ctx env)) :
    SimOn D AnyState ι (shiftCounted ι.site)
      (EvalBody.applyBuiltinCountedSequence recp b metadata (args.map (shiftArgument ι.site)) (shiftCtx ι.site ctx)
        (shiftValEnv ι.site env))
      (EvalBody.applyBuiltinCountedSequence reco b metadata args ctx env) := by
  refine ⟨fun s hs => ?_, fun _ _ _ => trivial⟩
  by_cases hp : PendingAt b metadata args ctx env reco s
  · obtain ⟨cs, controls, t, ho⟩ := hp
    change (reco.bindSequenceBuiltinArguments b metadata args ctx env).runState s = _ at ho
    have hne : ((reco.bindSequenceBuiltinArguments b metadata args ctx env).runState s).1 ≠
        .error .fuelExhausted := by rw [ho]; nofun
    have ht := hbind.2 s hs hne
    obtain ⟨hr, hstate⟩ := (hbind.1 s hs).2 hne
    rw [ho] at ht hr hstate
    have heq := pendingStep_inserted ι hplan recp reco b metadata args ctx env (hb t ht) ho
      (Prod.ext hr hstate) (pendingExit_total b controls)
    change (EvalBody.applyBuiltinCountedSequence recp _ _ _ _ _).runState _ = _ at heq
    rw [heq]
    exact ⟨except_map_fuel_iff _ _, fun _ => ⟨rfl, rfl⟩⟩
  · exact (sim_consumer_nonpending ι hans b metadata args ctx env hcalls hplan hb hadm hbind).1 s ⟨hs, hp⟩

end Consumer

/-! ## 8. The fragments and their composition -/

open KatLang.HeapInsertionBinderExits (BinderCalls ProbeFuel CellInputsBlind sim_body bind_bodyInsertedAt)

/-- **The binder's failure**: the consumer fails with the binder's error, in the binder's final state. -/
theorem failure_run (rec : EvalRec) (b : Builtin) (metadata : SequenceBuiltinMetadata)
    (args : List ResolvedArgumentAlgorithm) (ctx : EvalCtx) (env : ValEnv) {s₀ s₁ : EvalState} {e : Error}
    (hbind : (rec.bindSequenceBuiltinArguments b metadata args ctx env).runState s₀ = (.error e, s₁)) :
    (evalStep rec (.applyBuiltinCountedSequence b metadata args ctx env)).runState s₀ = (.error e, s₁) := by
  show (rec.bindSequenceBuiltinArguments b metadata args ctx env >>= _).runState s₀ = _
  rw [EvalM.bind_runState, hbind]

/-- **THE CONSUMER'S FRAGMENT OF `BodyInserted`** (`HeapInsertionPendingStages.BodyInsertedAt`) at every call
    `applyBuiltinCountedSequence b metadata args ctx env`, on EVERY state of `P`: the binder's failure and all four
    alternatives of its answer. The premises: the binder request and the consumer's other requests lie in the domain,
    `P` implies the insertion frame, and `P` survives the consumer's own allocations that a request follows. -/
theorem consumer_bodyInsertedAt (Q : EvalCall → Prop) (P : EvalState → Prop) (base count plan : Nat)
    (b : Builtin) (metadata : SequenceBuiltinMetadata) (args : List ResolvedArgumentAlgorithm) (ctx : EvalCtx)
    (env : ValEnv) (hQ : Q (.bindSequenceBuiltinArguments b metadata args ctx env))
    (hcalls : ConsumerCalls Q b metadata ctx env) (hframe : ∀ s, P s → Frame base plan s)
    (hadm : ConsumerAdmissible P) :
    BodyInsertedAt Q P base count plan (.applyBuiltinCountedSequence b metadata args ctx env) (fun _ _ => True) := by
  intro ι hbase hcount hp recp reco hkeep hrec s hs
  have hans := answers_of hkeep hrec
  have hplan : ι.plan < ι.base := by rw [hbase, hp]; exact (hframe s hs.1).1
  have hb : ∀ t, P t → ι.base ≤ t.needs.size := fun t ht => by rw [hbase]; exact (hframe t ht).2.1
  by_cases hpending : PendingAt b metadata args ctx env reco s
  · exact consumer_pending_bodyInsertedAt Q P base count plan b metadata args ctx env hQ hframe
      ι hbase hcount hp recp reco hkeep hrec s ⟨hs.1, (pendingExitAt_iff b metadata args ctx env reco s).2 hpending⟩
  · exact (sim_consumer_nonpending ι hans b metadata args ctx env hcalls hplan hb hadm (hans _ hQ)).1 s
      ⟨hs.1, hpending⟩

/-- **A COLLECTION BUILTIN'S TWO CALLS**: the binder's fragment, from the states where its retained-collector probe
    is fuel-stable, beside the consumer's, from every state. -/
theorem collection_bodyInsertedAt (Q : EvalCall → Prop) (P : EvalState → Prop) (base count plan : Nat)
    (b : Builtin) (metadata : SequenceBuiltinMetadata) (args : List ResolvedArgumentAlgorithm) (ctx : EvalCtx)
    (env : ValEnv) (hQ : Q (.bindSequenceBuiltinArguments b metadata args ctx env))
    (hbinder : BinderCalls Q b metadata args ctx env) (hcalls : ConsumerCalls Q b metadata ctx env)
    (hframe : ∀ s, P s → Frame base plan s) (hadm : ConsumerAdmissible P)
    (hprobe : b.readsRetainedCollector = true → CellInputsBlind P) :
    BodyInsertedAt Q P base count plan (.bindSequenceBuiltinArguments b metadata args ctx env)
        (fun reco s => ProbeFuel reco b args count s) ∧
      BodyInsertedAt Q P base count plan (.applyBuiltinCountedSequence b metadata args ctx env) (fun _ _ => True) :=
  ⟨bind_bodyInsertedAt Q P base count plan b metadata args ctx env hbinder (fun s hs => (hframe s hs).2.1) hprobe,
    consumer_bodyInsertedAt Q P base count plan b metadata args ctx env hQ hcalls hframe hadm⟩

/-- **THE CONSUMER OVER THE BINDER'S BODY.** One evaluator step more: the consumer's binder request is answered by
    the binder body over the recursive answers (`HeapInsertionBinderExits.sim_body`), and its other requests by the
    bodies they reach. `hbodies` requires their simulation and preservation of `P`. From states where the binder's probe is
    fuel-stable, the plan side's two steps on the shifted call are production's, value shifted, completion agreeing
    in both directions, on every exit of both bodies. `HeapInsertionConsumerBodies.answers_bodies` proves `hbodies`
    (`consumer_after_bodies`). -/
theorem consumer_after_bind (ι : Insertion) (Q Q' : EvalCall → Prop) (P : EvalState → Prop) (recp reco : EvalRec)
    (hkeep : ∀ c, Q c → Keeps P (reco c))
    (hrec : ∀ c, Q c → Simulates P (embed ι) (fun o₁ o₂ => o₂ = Except.map (shiftRet ι.site c) o₁)
      (recp (shiftCall ι.site c)) (reco c))
    (hbodies : Answers Q' P ι (evalStep recp) (evalStep reco))
    (b : Builtin) (metadata : SequenceBuiltinMetadata) (args : List ResolvedArgumentAlgorithm) (ctx : EvalCtx)
    (env : ValEnv) (hbinder : BinderCalls Q b metadata args ctx env) (hcalls : ConsumerCalls Q' b metadata ctx env)
    (hplan : ι.plan < ι.base) (hb : ∀ s, P s → ι.base ≤ s.needs.size) (hadm : ConsumerAdmissible P)
    (hprobe : b.readsRetainedCollector = true → CellInputsBlind P) :
    SimOn (fun s => P s ∧ ProbeFuel reco b args ι.cells.length s) AnyState ι (shiftCounted ι.site)
      (evalStep (evalStep recp) (shiftCall ι.site (.applyBuiltinCountedSequence b metadata args ctx env)))
      (evalStep (evalStep reco) (.applyBuiltinCountedSequence b metadata args ctx env)) :=
  sim_consumer ι hbodies b metadata args ctx env hcalls hplan hb hadm
    (sim_body ι (answers_of hkeep hrec) hb b metadata args ctx env hbinder hprobe)

end KatLang.HeapInsertionConsumerExits
