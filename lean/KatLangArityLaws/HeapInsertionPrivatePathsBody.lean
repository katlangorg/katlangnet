import KatLangArityLaws.HeapInsertionPrivatePaths
import KatLangArityLaws.HeapInsertionBinderExits

open KatLang KatLang.CallPlan KatLang.EvaluatorCore

/-!
# The materializer's per-body step over private paths (ledger E-18.11)

`HeapInsertionPrivatePaths.lean` relates one allocation, one path read and one position of a
materialization across the heap insertion. This module relates the WHOLE body of the internal
`materializedBuiltin` application, for every pair of recursive answers that satisfy the premises
stated below, with the private-path records growing along the run.

* § 1 GROWING RECORDS. `Grows n S S'`: the records `S'` are `S` followed by records born at or above
  the heap size `n`. `PathSim D G ι f mp mo` is the simulation over `embedPaths`: from a production
  state with records `S` in `D`, the plan-side run from `embedPaths ι S s` is incomplete exactly when
  production's is; a completed run answers production's outcome with its value mapped by `f` and ends
  in `embedPaths ι S' t` for records `S'` that grow `S` from `s`'s heap size, with `t` in `G`, and the
  heap does not shrink. It is closed under `pure`, errors, `>>=` (`PathSim.bindFrom` also keeps a
  property of the value at its entry), `<$>`, `evalAttempt`, `withNestedMissingOutput` and
  `List.mapM`. A `HeapInsertionBinderExits.SimOn` over `embed` whose heap does not shrink is a
  simulation with no record (`pathSim_nil_of_simOn`).
* § 2 THE STEPS of the materializer, over any domain that survives the steps (`Stable`): a position
  read (`forcePosition`), the allocation and nested application demand of `materializeVia` (one new
  record at the fresh path cell), one position on a path (`materializePosition`: the cycle check on the
  translated path, a fresh deferred position, a value already), the traversal of a list (`mapM`) and
  the position discovery of a pending list (`LazyList.discover`, verdict cells read at their shifted
  addresses).
* § 3 THE BODY (`materialized_pathSim`). For EVERY pair of recursive answers with the premises:
  - `hD`, the VALID-PATH DOMAIN: `D` relates the states (`PathsFrame`) and holds the source argument as
    an existing cell that no record names;
  - `hpath`, the CALL-SPECIFIC PATH REPLY, from `D`: the plan side's read of the path argument answers
    production's path with its numbers translated (`retargetCounted`), so the plan side's visiting list
    is the translation of production's;
  - `hsource`, from the related states where no record names the source cell: the plan side's read of
    the source argument answers production's value shifted;
  - `hprivate`: there, the source value is valid in the read's entry heap and names no recorded cell;
  - `hdem` (`DemandsUnrecorded`): every VALUE demand of a cell that no record names answers production's
    value shifted (the position reads, the verdict reads and the nested applications).
  These are the three kinds of request the body makes: the path read, the source read and cell VALUE
  demands (`hdem` is stated for every cell no record names, like `BodyInserted`'s uniform premise). The
  plan side's body on the shifted call answers production's value shifted and ends in `embedPaths` of
  production's final state, with the records grown by the path cells of the body's own nested allocations
  and of its recursive answers.
* § 4 PRODUCTION. The path premise holds for the production evaluator at a recorded path cell
  (`pathRead_pathSim`, from `HeapInsertionPrivatePaths.pathRead_production`). A simulation of a body
  over production answers transfers to the production call (`pathSim_production`).

The uniform hypotheses quantify over every framed heap and every choice of records. A framed
heap can expose a recorded cell as data (`HeapInsertionPrivatePathsBridgeGuards.leakDiffers`).
For production on an admissible run use `HeapInsertionPrivatePathsAt.materialized_production_at`:
its source and demand obligations are restricted to the actual calls and exit records.
Public admission excludes host programs that embed `materializedBuiltin`. The helper equations still accept
arbitrary incoming paths. Authenticity and privacy of evaluator-created paths along an entire run remain open.
-/

namespace KatLang.HeapInsertionPrivatePathsBody

open KatLang.HeapInsertion KatLang.HeapInsertionPrivatePaths KatLang.AddressInvariant
open KatLang.RecursiveMapWholeRead (pathValue matSusp matAlloc materializeVia_lazy_run
  materializationPath_pathValue suppliedArg markCompleted)
open KatLang.HeapInsertionBinderExits (SimOn error_fuel_iff isIncomplete_eq_false map_ne_fuel verdict_shift)

/-! ## 1. Growing records and the simulation over private paths -/

/-- **The records grow.** `S'` is `S` followed by records born at or above the heap size `n`: no record is
    dropped, and none is added for a cell that existed before. -/
def Grows (n : Nat) (S S' : List PathCell) : Prop := ∃ N, S' = S ++ N ∧ ∀ r ∈ N, n ≤ r.cell

theorem Grows.refl (n : Nat) (S : List PathCell) : Grows n S S :=
  ⟨[], (List.append_nil S).symm, fun _ h => absurd h List.not_mem_nil⟩

theorem Grows.trans {n m : Nat} {S S' S'' : List PathCell} (h₁ : Grows n S S') (h₂ : Grows m S' S'')
    (hnm : n ≤ m) : Grows n S S'' := by
  obtain ⟨N₁, rfl, h₁⟩ := h₁
  obtain ⟨N₂, rfl, h₂⟩ := h₂
  refine ⟨N₁ ++ N₂, List.append_assoc _ _ _, fun r hr => ?_⟩
  rcases List.mem_append.1 hr with hr | hr
  · exact h₁ r hr
  · exact Nat.le_trans hnm (h₂ r hr)

theorem Grows.mono {n m : Nat} {S S' : List PathCell} (h : Grows m S S') (hnm : n ≤ m) : Grows n S S' := by
  obtain ⟨N, rfl, hN⟩ := h
  exact ⟨N, rfl, fun r hr => Nat.le_trans hnm (hN r hr)⟩

/-- One record born at `n` or above. -/
theorem Grows.single {n : Nat} (S : List PathCell) {r : PathCell} (h : n ≤ r.cell) : Grows n S (S ++ [r]) :=
  ⟨[r], rfl, fun q hq => by rw [List.mem_singleton.1 hq]; exact h⟩

theorem Grows.mem_or {n : Nat} {S S' : List PathCell} (h : Grows n S S') {r : PathCell} (hr : r ∈ S') :
    r ∈ S ∨ n ≤ r.cell := by
  obtain ⟨N, rfl, hN⟩ := h
  rcases List.mem_append.1 hr with hr | hr
  · exact .inl hr
  · exact .inr (hN r hr)

theorem Grows.mem {n : Nat} {S S' : List PathCell} (h : Grows n S S') {r : PathCell} (hr : r ∈ S) : r ∈ S' := by
  obtain ⟨N, rfl, -⟩ := h
  exact List.mem_append_left N hr

/-- An address below `n` that no record of `S` names is named by no record of `S'` either. -/
theorem Grows.unrecorded {n : Nat} {S S' : List PathCell} (h : Grows n S S') {a : Nat} (ha : a < n)
    (hu : ∀ r ∈ S, r.cell ≠ a) : ∀ r ∈ S', r.cell ≠ a := by
  intro r hr e
  rcases h.mem_or hr with hr | hr
  · exact hu r hr e
  · omega

/-- From no record, every record is born at or above `n`. -/
theorem grows_nil_iff (n : Nat) (S : List PathCell) : Grows n [] S ↔ ∀ r ∈ S, n ≤ r.cell :=
  ⟨fun ⟨N, h, hN⟩ => by rw [h, List.nil_append]; exact hN, fun h => ⟨S, (List.nil_append S).symm, h⟩⟩

/-- The production half of `InsertedPaths`: the insertion's frame, and the records holding their paths. -/
def PathsFrame (ι : Insertion) (S : List PathCell) (s : EvalState) : Prop :=
  Frame ι.base ι.plan s ∧ PathCells S s

theorem PathsFrame.insertedPaths {ι : Insertion} {S : List PathCell} {s : EvalState} (h : PathsFrame ι S s) :
    InsertedPaths ι S (embedPaths ι S s) s :=
  ⟨h.1, h.2, rfl⟩

/-- **THE SIMULATION OVER PRIVATE PATHS.** From every production state `s` with records `S` in `D`: the
    plan-side run of `mp` from `embedPaths ι S s` is incomplete exactly when production's run of `mo` is,
    and a completed run answers production's outcome with its value mapped by `f` and ends in
    `embedPaths ι S' t` of production's final state `t`, for records `S'` that grow `S` from `s`'s heap
    size, with `t` in `G` under `S'`; production's heap does not shrink. -/
def PathSim {α β : Type} (D G : List PathCell → EvalState → Prop) (ι : Insertion) (f : α → β)
    (mp : EvalM β) (mo : EvalM α) : Prop :=
  ∀ S s, D S s →
    ((mp.runState (embedPaths ι S s)).1 = .error .fuelExhausted ↔ (mo.runState s).1 = .error .fuelExhausted) ∧
    ((mo.runState s).1 ≠ .error .fuelExhausted →
      ∃ S', Grows s.needs.size S S' ∧ s.needs.size ≤ (mo.runState s).2.needs.size ∧ G S' (mo.runState s).2 ∧
        mp.runState (embedPaths ι S s) = (Except.map f (mo.runState s).1, embedPaths ι S' (mo.runState s).2))

theorem PathSim.mono {α β : Type} {D D' G G' : List PathCell → EvalState → Prop} {ι : Insertion} {f : α → β}
    {mp : EvalM β} {mo : EvalM α} (h : PathSim D G ι f mp mo) (hD : ∀ S s, D' S s → D S s)
    (hG : ∀ S s, G S s → G' S s) : PathSim D' G' ι f mp mo := by
  intro S s hs
  obtain ⟨hiff, hrun⟩ := h S s (hD S s hs)
  refine ⟨hiff, fun hne => ?_⟩
  obtain ⟨S', hg, hz, hG', heq⟩ := hrun hne
  exact ⟨S', hg, hz, hG _ _ hG', heq⟩

/-- Equal value maps give the same simulation. -/
theorem PathSim.congr {α β : Type} {D G : List PathCell → EvalState → Prop} {ι : Insertion} {f g : α → β}
    {mp mp' : EvalM β} {mo : EvalM α} (h : PathSim D G ι f mp mo) (hf : ∀ a, f a = g a) (hm : mp = mp') :
    PathSim D G ι g mp' mo := by
  subst hm
  have : f = g := funext hf
  subst this
  exact h

theorem pathSim_pure {α β : Type} {D G : List PathCell → EvalState → Prop} (hDG : ∀ S s, D S s → G S s)
    (ι : Insertion) (f : α → β) (a : α) : PathSim D G ι f (pure (f a)) (pure a) :=
  fun S s hs => ⟨⟨fun h => (nomatch h), fun h => (nomatch h)⟩,
    fun _ => ⟨S, Grows.refl _ S, Nat.le_refl _, hDG S s hs, rfl⟩⟩

theorem pathSim_pure_eq {α β : Type} {D G : List PathCell → EvalState → Prop} (hDG : ∀ S s, D S s → G S s)
    (ι : Insertion) {f : α → β} {a : α} {b : β} (h : b = f a) : PathSim D G ι f (pure b) (pure a) := by
  subst h; exact pathSim_pure hDG ι f a

/-- An error is its own simulation, the incomplete outcome included. -/
theorem pathSim_error {α β : Type} {D G : List PathCell → EvalState → Prop} (hDG : ∀ S s, D S s → G S s)
    (ι : Insertion) (f : α → β) (e : Error) : PathSim D G ι f (EvalM.error e : EvalM β) (EvalM.error e : EvalM α) :=
  fun S s hs => ⟨error_fuel_iff e, fun _ => ⟨S, Grows.refl _ S, Nat.le_refl _, hDG S s hs, rfl⟩⟩

/-- **Sequencing.** The plan side's continuation runs on the image of production's value, from the
    plan-side state of production's intermediate state with the intermediate records; the records keep
    growing. -/
theorem PathSim.bind {α β γ δ : Type} {D G : List PathCell → EvalState → Prop} {ι : Insertion} {f : α → β}
    {g : γ → δ} {mp : EvalM β} {mo : EvalM α} {kp : β → EvalM δ} {ko : α → EvalM γ}
    (h : PathSim D G ι f mp mo) (hk : ∀ a, PathSim G G ι g (kp (f a)) (ko a)) :
    PathSim D G ι g (mp >>= kp) (mo >>= ko) := by
  intro S s hs
  obtain ⟨hiff, hrun⟩ := h S s hs
  rw [EvalM.bind_runState, EvalM.bind_runState]
  rcases hm : mo.runState s with ⟨o, t⟩
  rw [hm] at hiff hrun
  rcases hmp : mp.runState (embedPaths ι S s) with ⟨op, tp⟩
  rw [hmp] at hiff hrun
  simp only at hiff hrun
  cases o with
  | error e =>
    by_cases he : e = .fuelExhausted
    · subst he
      have hop := hiff.2 rfl
      subst hop
      exact ⟨⟨fun _ => rfl, fun _ => rfl⟩, fun hne => absurd rfl hne⟩
    · have hne : (Except.error e : Except Error α) ≠ .error .fuelExhausted := fun h' => he (by injection h')
      obtain ⟨S', hg, hz, hG, heq⟩ := hrun hne
      injection heq with ho ht
      subst ho ht
      exact ⟨error_fuel_iff e, fun _ => ⟨S', hg, hz, hG, rfl⟩⟩
  | ok a =>
    obtain ⟨S', hg, hz, hG, heq⟩ := hrun (fun h' => nomatch h')
    injection heq with ho ht
    subst ho ht
    obtain ⟨hiff₂, hrun₂⟩ := hk a S' t hG
    refine ⟨hiff₂, fun hne => ?_⟩
    obtain ⟨S'', hg₂, hz₂, hG₂, heq₂⟩ := hrun₂ hne
    exact ⟨S'', hg.trans hg₂ hz, Nat.le_trans hz hz₂, hG₂, heq₂⟩

/-- `f <$>` on both sides. -/
theorem PathSim.map {α β γ δ : Type} {D G : List PathCell → EvalState → Prop} {ι : Insertion} {f : α → β}
    {g : γ → δ} {mp : EvalM β} {mo : EvalM α} {kp : β → δ} {ko : α → γ}
    (h : PathSim D G ι f mp mo) (hk : ∀ a, kp (f a) = g (ko a)) :
    PathSim D G ι g (kp <$> mp) (ko <$> mo) := by
  have e₁ : (kp <$> mp) = (mp >>= fun b => pure (kp b)) := rfl
  have e₂ : (ko <$> mo) = (mo >>= fun a => pure (ko a)) := rfl
  rw [e₁, e₂]
  exact h.bind (fun a => by rw [hk a]; exact pathSim_pure (fun _ _ h => h) ι g (ko a))

/-- **Sequencing from a known entry.** The continuation may use a property `Q` of production's value at the entry
    state and records of the first computation, and the growth of the records since that entry. -/
theorem PathSim.bindFrom {α β γ δ : Type} {D G H : List PathCell → EvalState → Prop} {ι : Insertion}
    {f : α → β} {g : γ → δ} {mp : EvalM β} {mo : EvalM α} {kp : β → EvalM δ} {ko : α → EvalM γ}
    {Q : List PathCell → EvalState → α → Prop}
    (h : PathSim D G ι f mp mo)
    (hQ : ∀ S s, D S s → ∀ a t, mo.runState s = (.ok a, t) → Q S s a)
    (hk : ∀ a S₀ s₀, D S₀ s₀ → Q S₀ s₀ a →
      PathSim (fun S s => G S s ∧ Grows s₀.needs.size S₀ S ∧ s₀.needs.size ≤ s.needs.size) H ι g (kp (f a)) (ko a))
    (hGH : ∀ S s, G S s → H S s) :
    PathSim D H ι g (mp >>= kp) (mo >>= ko) := by
  intro S s hs
  obtain ⟨hiff, hrun⟩ := h S s hs
  rw [EvalM.bind_runState, EvalM.bind_runState]
  rcases hm : mo.runState s with ⟨o, t⟩
  rw [hm] at hiff hrun
  rcases hmp : mp.runState (embedPaths ι S s) with ⟨op, tp⟩
  rw [hmp] at hiff hrun
  simp only at hiff hrun
  cases o with
  | error e =>
    by_cases he : e = .fuelExhausted
    · subst he
      have hop := hiff.2 rfl
      subst hop
      exact ⟨⟨fun _ => rfl, fun _ => rfl⟩, fun hne => absurd rfl hne⟩
    · have hne : (Except.error e : Except Error α) ≠ .error .fuelExhausted := fun h' => he (by injection h')
      obtain ⟨S', hg, hz, hG', heq⟩ := hrun hne
      injection heq with ho ht
      subst ho ht
      exact ⟨error_fuel_iff e, fun _ => ⟨S', hg, hz, hGH _ _ hG', rfl⟩⟩
  | ok a =>
    obtain ⟨S', hg, hz, hG', heq⟩ := hrun (fun h' => nomatch h')
    injection heq with ho ht
    subst ho ht
    obtain ⟨hiff₂, hrun₂⟩ := hk a S s hs (hQ S s hs a t hm) S' t ⟨hG', hg, hz⟩
    refine ⟨hiff₂, fun hne => ?_⟩
    obtain ⟨S'', hg₂, hz₂, hH, heq₂⟩ := hrun₂ hne
    exact ⟨S'', hg.trans hg₂ hz, Nat.le_trans hz hz₂, hH, heq₂⟩

/-- `evalAttempt` on both sides: an incomplete outcome propagates on both sides together, a completed one is
    captured with its value mapped. -/
theorem PathSim.attempt {α β : Type} {D G : List PathCell → EvalState → Prop} {ι : Insertion} {f : α → β}
    {mp : EvalM β} {mo : EvalM α} (h : PathSim D G ι f mp mo) :
    PathSim D G ι (Except.map f) (evalAttempt mp) (evalAttempt mo) := by
  intro S s hs
  obtain ⟨hiff, hrun⟩ := h S s hs
  rw [evalAttempt_run, evalAttempt_run]
  rcases hm : mo.runState s with ⟨o, t⟩
  rcases hmp : mp.runState (embedPaths ι S s) with ⟨op, tp⟩
  rw [hm, hmp] at hiff
  rw [hm, hmp] at hrun
  simp only at hiff hrun ⊢
  by_cases hc : o = .error .fuelExhausted
  · have hcp := hiff.2 hc
    subst hc hcp
    exact ⟨⟨fun _ => rfl, fun _ => rfl⟩, fun hne => absurd rfl hne⟩
  · obtain ⟨S', hg, hz, hG, heq⟩ := hrun hc
    injection heq with ho ht
    subst ho ht
    rw [isIncomplete_eq_false hc, isIncomplete_eq_false (map_ne_fuel f hc)]
    exact ⟨⟨fun h' => (nomatch h'), fun h' => (nomatch h')⟩, fun _ => ⟨S', hg, hz, hG, rfl⟩⟩

/-- `withNestedMissingOutput` on both sides: it rewrites the error, never the state. -/
theorem PathSim.nested {α β : Type} {D G : List PathCell → EvalState → Prop} {ι : Insertion} {f : α → β}
    {mp : EvalM β} {mo : EvalM α} (h : PathSim D G ι f mp mo) :
    PathSim D G ι f (withNestedMissingOutput mp) (withNestedMissingOutput mo) := by
  unfold withNestedMissingOutput
  refine h.attempt.bind (fun r => ?_)
  cases r with
  | ok a => exact pathSim_pure (fun _ _ h => h) ι f a
  | error e => exact pathSim_error (fun _ _ h => h) ι f _

/-- A simulation keeps the records' growth above a fixed size `n` and heaps at least that long. -/
theorem PathSim.within {α β : Type} {D G : List PathCell → EvalState → Prop} {ι : Insertion} {f : α → β}
    {mp : EvalM β} {mo : EvalM α} (h : PathSim D G ι f mp mo) (n : Nat) (S₀ : List PathCell) :
    PathSim (fun S s => D S s ∧ Grows n S₀ S ∧ n ≤ s.needs.size)
      (fun S s => G S s ∧ Grows n S₀ S ∧ n ≤ s.needs.size) ι f mp mo := by
  intro S s ⟨hs, hg₀, hn⟩
  obtain ⟨hiff, hrun⟩ := h S s hs
  refine ⟨hiff, fun hne => ?_⟩
  obtain ⟨S', hg, hz, hG, heq⟩ := hrun hne
  exact ⟨S', hg, hz, ⟨hG, hg₀.trans hg hn, Nat.le_trans hn hz⟩, heq⟩

/-- **A loop of simulating steps** (`List.mapM`'s accumulator loop) over the images of production's elements. -/
theorem pathSim_mapM_loop {α β γ δ : Type} {G : List PathCell → EvalState → Prop} {ι : Insertion} {f : γ → δ}
    (h : α → β) (gp : β → EvalM δ) (go : α → EvalM γ) (xs : List α)
    (hstep : ∀ x ∈ xs, PathSim G G ι f (gp (h x)) (go x)) :
    ∀ (acc : List γ),
      PathSim G G ι (List.map f) (List.mapM.loop gp (xs.map h) (acc.map f)) (List.mapM.loop go xs acc) := by
  induction xs with
  | nil =>
    intro acc
    show PathSim G G ι (List.map f) (pure (acc.map f).reverse) (pure acc.reverse)
    rw [← List.map_reverse]
    exact pathSim_pure (fun _ _ h => h) ι _ _
  | cons x xs ih =>
    intro acc
    show PathSim G G ι (List.map f) (gp (h x) >>= fun b => List.mapM.loop gp (xs.map h) (b :: acc.map f))
      (go x >>= fun b => List.mapM.loop go xs (b :: acc))
    exact (hstep x List.mem_cons_self).bind fun b =>
      ih (fun y hy => hstep y (List.mem_cons_of_mem _ hy)) (b :: acc)

theorem pathSim_mapM {α β γ δ : Type} {G : List PathCell → EvalState → Prop} {ι : Insertion} {f : γ → δ}
    (h : α → β) (gp : β → EvalM δ) (go : α → EvalM γ) (xs : List α)
    (hstep : ∀ x ∈ xs, PathSim G G ι f (gp (h x)) (go x)) :
    PathSim G G ι (List.map f) ((xs.map h).mapM gp) (xs.mapM go) :=
  pathSim_mapM_loop h gp go xs hstep []

/-- With no record and no record born, the simulation over private paths is the simulation over `embed`
    (`HeapInsertionBinderExits.SimOn`) when the heap does not shrink. -/
theorem pathSim_nil_of_simOn {α β : Type} {D P : EvalState → Prop} {ι : Insertion} {f : α → β} {mp : EvalM β}
    {mo : EvalM α} (h : SimOn D P ι f mp mo)
    (hz : ∀ s, D s → (mo.runState s).1 ≠ .error .fuelExhausted → s.needs.size ≤ (mo.runState s).2.needs.size) :
    PathSim (fun S s => S = [] ∧ D s) (fun S s => S = [] ∧ P s) ι f mp mo := by
  intro S s ⟨hS, hs⟩
  subst hS
  rw [embedPaths_nil]
  obtain ⟨hiff, hrun⟩ := h.1 s hs
  refine ⟨hiff, fun hne => ?_⟩
  obtain ⟨ho, ht⟩ := hrun hne
  refine ⟨[], Grows.refl _ _, hz s hs hne, ⟨rfl, h.2 s hs hne⟩, ?_⟩
  rw [embedPaths_nil]
  exact Prod.ext ho ht

/-! ## 2. The materializer's steps over private paths -/

/-- No record names the cell `a`. -/
def NoRecord (S : List PathCell) (a : Nat) : Prop := ∀ r ∈ S, r.cell ≠ a

/-- A domain of related production states that survives every simulation step: it holds the insertion's frame and
    the records' paths, and it is kept when the records grow from the state's heap size and the heap does not
    shrink. -/
structure Stable (ι : Insertion) (G : List PathCell → EvalState → Prop) : Prop where
  frame : ∀ S s, G S s → PathsFrame ι S s
  step : ∀ S s S' t, G S s → PathsFrame ι S' t → Grows s.needs.size S S' → s.needs.size ≤ t.needs.size → G S' t

theorem stable_pathsFrame (ι : Insertion) : Stable ι (PathsFrame ι) :=
  ⟨fun _ _ h => h, fun _ _ _ _ _ h _ _ => h⟩

/-- The related states reached from the records `S₀` at heap size `n`: every record born since lies at or above `n`,
    and the heap has at least `n` cells. -/
def Since (ι : Insertion) (n : Nat) (S₀ : List PathCell) (S : List PathCell) (s : EvalState) : Prop :=
  PathsFrame ι S s ∧ Grows n S₀ S ∧ n ≤ s.needs.size

theorem stable_since (ι : Insertion) (n : Nat) (S₀ : List PathCell) : Stable ι (Since ι n S₀) :=
  ⟨fun _ _ h => h.1, fun _ _ _ _ ⟨_, hg₀, hn⟩ hf hg hz => ⟨hf, hg₀.trans hg hn, Nat.le_trans hn hz⟩⟩

/-- There, an address below `n` that no record of `S₀` names is named by no record. -/
theorem Since.noRecord {ι : Insertion} {n : Nat} {S₀ S : List PathCell} {s : EvalState} (h : Since ι n S₀ S s)
    {a : Nat} (ha : a < n) (hu : NoRecord S₀ a) : NoRecord S a :=
  h.2.1.unrecorded ha hu

/-- A simulation ending in the frame, run from a stable domain inside its own, stays in the stable domain. -/
theorem PathSim.stable {α β : Type} {D G : List PathCell → EvalState → Prop} {ι : Insertion} {f : α → β}
    {mp : EvalM β} {mo : EvalM α} (h : PathSim D (PathsFrame ι) ι f mp mo) (hG : Stable ι G)
    (hD : ∀ S s, G S s → D S s) : PathSim G G ι f mp mo := by
  intro S s hs
  obtain ⟨hiff, hrun⟩ := h S s (hD S s hs)
  refine ⟨hiff, fun hne => ?_⟩
  obtain ⟨S', hg, hz, hf, heq⟩ := hrun hne
  exact ⟨S', hg, hz, hG.step S s S' _ hs hf hg hz, heq⟩

/-- **THE VALUE DEMAND OF A CELL NO RECORD NAMES** (`BodyInserted`'s premise for `demandNeedRecursive`, over private
    paths): the plan side's demand of the shifted cell answers production's value shifted, the records growing. -/
def DemandsUnrecorded (ι : Insertion) (recp reco : EvalRec) : Prop :=
  ∀ a, PathSim (fun S s => PathsFrame ι S s ∧ NoRecord S a) (PathsFrame ι) ι (shiftCounted ι.site)
    (recp.demandNeedRecursive (ι.site.addr a)) (reco.demandNeedRecursive a)

theorem matAlloc_size (s : EvalState) (v : Result) (vis : List Nat) :
    (matAlloc s v vis).needs.size = s.needs.size + 3 := by
  rw [matAlloc_needs]; simp only [Array.size_push]

section Steps

variable {ι : Insertion} {recp reco : EvalRec} (hdem : DemandsUnrecorded ι recp reco)
  {G : List PathCell → EvalState → Prop} (hG : Stable ι G)
include hdem hG

/-- **One position read** (`forcePosition`) of an item whose addresses no record names: a deferred item's cell is
    demanded on the plan side at its shifted address; any other item is a value already. -/
theorem pathSim_forcePosition (x : Result) (hx : ∀ S s, G S s → ∀ a, Mentions x a → NoRecord S a) :
    PathSim G G ι (shiftResult ι.site) (forcePosition recp.demandNeedRecursive (shiftResult ι.site x))
      (forcePosition reco.demandNeedRecursive x) := by
  cases x with
  | deferred c =>
    show PathSim G G ι (shiftResult ι.site)
      (withNestedMissingOutput (Prod.fst <$> recp.demandNeedRecursive (ι.site.addr c)))
      (withNestedMissingOutput (Prod.fst <$> reco.demandNeedRecursive c))
    refine PathSim.nested (PathSim.map ((hdem c).stable hG ?_) (fun _ => rfl))
    intro S s hs
    exact ⟨hG.frame S s hs, hx S s hs c (.deferred c)⟩
  | callRef a => exact pathSim_pure (fun _ _ h => h) ι _ _
  | argView a => exact pathSim_pure (fun _ _ h => h) ι _ _
  | sequenceValue rs => exact pathSim_pure (fun _ _ h => h) ι _ _
  | listValue rs => exact pathSim_pure (fun _ _ h => h) ι _ _
  | pendingList cs => exact pathSim_pure (fun _ _ h => h) ι _ _
  | atom n => exact pathSim_pure (fun _ _ h => h) ι _ _
  | str x => exact pathSim_pure (fun _ _ h => h) ι _ _
  | bool x => exact pathSim_pure (fun _ _ h => h) ι _ _

/-- **`materializeVia` over private paths.** A lazy value allocates its source, its path and its application on
    both sides — the plan side over the shifted value and the TRANSLATED path — which records the fresh path cell
    (`matAlloc_inserted`), and the application's VALUE demand is the demand of a cell no record names. A concrete
    value allocates nothing. Any visiting list. -/
theorem pathSim_materializeVia (w : Result) (vis : List Nat) :
    PathSim G G ι (shiftResult ι.site)
      (materializeVia recp.demandNeedRecursive (shiftResult ι.site w) (vis.map ι.site.addr))
      (materializeVia reco.demandNeedRecursive w vis) := by
  cases hlazy : w.isLazy with
  | false =>
    rw [KatLang.LazyCollections.materializeVia_concrete _ _ _ hlazy,
      KatLang.LazyCollections.materializeVia_concrete _ _ _ (by rw [isLazy_shift]; exact hlazy)]
    exact pathSim_pure (fun _ _ h => h) ι _ _
  | true =>
    intro S s hs
    obtain ⟨hf, hpc⟩ := hG.frame S s hs
    have hb : ι.base ≤ s.needs.size := hf.2.1
    have hsize := embedPaths_size ι S s hb
    have haddr : (embedPaths ι S s).needs.size + 2 = ι.site.addr (s.needs.size + 2) := by
      rw [ι.site.addr_ge (show ι.base ≤ s.needs.size + 2 by omega), hsize]
      show s.needs.size + ι.cells.length + 2 = s.needs.size + 2 + ι.cells.length
      omega
    rw [materializeVia_lazy_run reco.demandNeedRecursive w vis s hlazy,
      materializeVia_lazy_run recp.demandNeedRecursive (shiftResult ι.site w) (vis.map ι.site.addr)
        (embedPaths ι S s) (by rw [isLazy_shift]; exact hlazy),
      matAlloc_inserted ι S s w vis hb hf.1 hpc, haddr]
    have hd : PathSim (fun R u => PathsFrame ι R u ∧ NoRecord R (s.needs.size + 2)) (PathsFrame ι) ι
        (shiftResult ι.site) (Prod.fst <$> recp.demandNeedRecursive (ι.site.addr (s.needs.size + 2)))
        (Prod.fst <$> reco.demandNeedRecursive (s.needs.size + 2)) :=
      PathSim.map (hdem (s.needs.size + 2)) (fun _ => rfl)
    have hnew : NoRecord (S ++ [⟨s.needs.size + 1, vis⟩]) (s.needs.size + 2) := by
      intro r hr e
      rcases List.mem_append.1 hr with hr | hr
      · have := hpc.lt hr; omega
      · rw [List.mem_singleton.1 hr] at e; simp at e
    obtain ⟨hiff, hrun⟩ := hd (S ++ [⟨s.needs.size + 1, vis⟩]) (matAlloc s w vis)
      ⟨⟨frame_matAlloc w vis hf, pathCells_matAlloc w vis hpc⟩, hnew⟩
    refine ⟨hiff, fun hne => ?_⟩
    obtain ⟨S', hg, hz, hf', heq⟩ := hrun hne
    have hz0 : s.needs.size ≤ (matAlloc s w vis).needs.size := by rw [matAlloc_size]; omega
    have hg' : Grows s.needs.size S S' :=
      (Grows.single S (show s.needs.size ≤ s.needs.size + 1 by omega)).trans hg hz0
    exact ⟨S', hg', Nat.le_trans hz0 hz, hG.step S s S' _ hs hf' hg' (Nat.le_trans hz0 hz), heq⟩

/-- **One position of a materialization.** A deferred position on the path is the value's own cycle on both sides
    (the cycle check agrees on the translated path, `contains_map_addr`); a fresh one is read and its value
    materialized on the path extended by it — translated on the plan side; a value already is materialized on the
    same path. -/
theorem pathSim_materializePosition (vis : List Nat) (x : Result)
    (hx : ∀ S s, G S s → ∀ a, Mentions x a → NoRecord S a) :
    PathSim G G ι (shiftResult ι.site)
      (materializePosition recp.demandNeedRecursive (vis.map ι.site.addr) (shiftResult ι.site x))
      (materializePosition reco.demandNeedRecursive vis x) := by
  cases x with
  | deferred c =>
    cases hc : vis.contains c with
    | true =>
      have hp : (vis.map ι.site.addr).contains (ι.site.addr c) = true := by rw [contains_map_addr]; exact hc
      show PathSim G G ι (shiftResult ι.site)
        (materializePosition recp.demandNeedRecursive (vis.map ι.site.addr) (.deferred (ι.site.addr c)))
        (materializePosition reco.demandNeedRecursive vis (.deferred c))
      simp only [materializePosition, hc, hp, ↓reduceIte]
      exact pathSim_error (fun _ _ h => h) ι _ _
    | false =>
      obtain ⟨eo, ep⟩ := materializePosition_fresh_inserted ι.site recp.demandNeedRecursive
        reco.demandNeedRecursive vis c hc
      rw [eo, ep]
      exact (pathSim_forcePosition hdem hG (.deferred c) hx).bind
        (fun w => pathSim_materializeVia hdem hG w (c :: vis))
  | callRef a => exact pathSim_materializeVia hdem hG _ vis
  | argView a => exact pathSim_materializeVia hdem hG _ vis
  | sequenceValue rs => exact pathSim_materializeVia hdem hG _ vis
  | listValue rs => exact pathSim_materializeVia hdem hG _ vis
  | pendingList cs => exact pathSim_materializeVia hdem hG _ vis
  | atom n => exact pathSim_materializeVia hdem hG _ vis
  | str x => exact pathSim_materializeVia hdem hG _ vis
  | bool x => exact pathSim_materializeVia hdem hG _ vis

/-- **A list's positions, in order** (`List.mapM`): each item materialized on the same path, on the plan side the
    shifted item on the translated path. -/
theorem pathSim_positions (vis : List Nat) (items : List Result)
    (hx : ∀ x ∈ items, ∀ S s, G S s → ∀ a, Mentions x a → NoRecord S a) :
    PathSim G G ι (List.map (shiftResult ι.site))
      ((items.map (shiftResult ι.site)).mapM (materializePosition recp.demandNeedRecursive (vis.map ι.site.addr)))
      (items.mapM (materializePosition reco.demandNeedRecursive vis)) :=
  pathSim_mapM (shiftResult ι.site) _ _ items
    (fun x hmem => pathSim_materializePosition hdem hG vis x (hx x hmem))

omit hdem hG in
theorem pathSim_verdict (r : Result) : PathSim G G ι id (LazyList.verdict r) (LazyList.verdict r) := by
  unfold LazyList.verdict
  cases r.asBool? with
  | some x => exact pathSim_pure (fun _ _ h => h) ι id x
  | none => exact pathSim_error (fun _ _ h => h) ι id _

/-- **Position discovery of a pending list** on the shifted candidates: each verdict cell demanded and each accepted
    position visited at its shifted address, the limit counted the same, the same stop. -/
theorem pathSim_discover (vp vo : Nat → EvalM Result)
    (hv : ∀ a, (∀ S s, G S s → NoRecord S a) → PathSim G G ι (shiftResult ι.site) (vp (ι.site.addr a)) (vo a)) :
    ∀ (cs : List (Nat × Nat)), (∀ c ∈ cs, ∀ S s, G S s → NoRecord S c.1 ∧ NoRecord S c.2) →
      ∀ (limit : Option Nat),
      PathSim G G ι (List.map (shiftResult ι.site))
        (LazyList.discover recp.demandNeedRecursive vp limit (shiftCandidates ι.site cs))
        (LazyList.discover reco.demandNeedRecursive vo limit cs)
  | [], _, limit => by
    show PathSim G G ι _ (LazyList.discover recp.demandNeedRecursive vp limit []) _
    rw [LazyList.discover, LazyList.discover]
    exact pathSim_pure (fun _ _ h => h) ι _ []
  | (cell, verdictCell) :: rest, hcs, limit => by
    show PathSim G G ι _ (LazyList.discover recp.demandNeedRecursive vp limit
      ((ι.site.addr cell, ι.site.addr verdictCell) :: shiftCandidates ι.site rest)) _
    rw [LazyList.discover, LazyList.discover]
    have hhead := hcs (cell, verdictCell) List.mem_cons_self
    have hrest : ∀ c ∈ rest, ∀ S s, G S s → NoRecord S c.1 ∧ NoRecord S c.2 :=
      fun c hc => hcs c (List.mem_cons_of_mem _ hc)
    by_cases hl : (limit == some 0) = true
    · simp only [hl, ↓reduceIte]
      exact pathSim_pure (fun _ _ h => h) ι _ []
    · simp only [hl, Bool.false_eq_true, ↓reduceIte]
      refine ((hdem verdictCell).stable hG (fun S s hs => ⟨hG.frame S s hs, (hhead S s hs).2⟩)).bind
        (fun r => ?_)
      show PathSim G G ι _ (LazyList.verdict (shiftResult ι.site r.1) >>= _) (LazyList.verdict r.1 >>= _)
      rw [verdict_shift]
      refine (pathSim_verdict r.1).bind (fun x => ?_)
      cases x with
      | true =>
        refine (hv cell (fun S s hs => (hhead S s hs).1)).bind (fun item => ?_)
        refine (pathSim_discover vp vo hv rest hrest _).bind (fun tail => ?_)
        exact pathSim_pure (fun _ _ h => h) ι _ (item :: tail)
      | false => exact pathSim_discover vp vo hv rest hrest limit

end Steps

/-! ## 3. The body of the materializer -/

/-- **The plan side's reply to the read of a recorded path cell**: production's path with its numbers translated
    (a call-specific reply; `shiftRet` keeps the numbers). -/
def retargetPath (σ : Site) (v : Result) : Result := pathValue ((materializationPath v).map σ.addr)

def retargetCounted (σ : Site) (p : CountedResult) : CountedResult := (retargetPath σ p.1, p.2)

theorem materializationPath_retarget (σ : Site) (v : Result) :
    materializationPath (retargetPath σ v) = (materializationPath v).map σ.addr :=
  materializationPath_pathValue _

theorem retargetPath_pathValue (σ : Site) (vis : List Nat) :
    retargetPath σ (pathValue vis) = pathValue (vis.map σ.addr) := by
  unfold retargetPath; rw [materializationPath_pathValue]

/-- The materializer's arm after its two argument reads: the source value on the decoded path. -/
def materializedTail (demand : Nat → EvalM CountedResult) (visiting : List Nat) : Result → EvalM CountedResult
  | .listValue items => do pure (Result.listValue (← items.mapM (materializePosition demand visiting)), 1)
  | .pendingList candidates => do
      let concrete ← LazyList.discover demand (fun cell => materializePosition demand visiting (.deferred cell))
        none candidates
      pure (Result.listValue concrete, 1)
  | .sequenceValue items => do
      let concrete := Result.sequenceValue (← items.mapM (materializePosition demand visiting))
      pure (concrete, Result.valueCount concrete)
  | value => pure (value, Result.valueCount value)

/-- **The arm, as its two reads and its tail** (`HeapInsertionPrivatePaths.materialized_arm`, restated): the path
    argument's VALUE, then the source argument's VALUE, then `materializedTail` on the decoded path. -/
theorem materialized_arm_tail (rec : EvalRec) (source path : Nat) :
    evalStep rec (.applyBuiltinCounted .materializedBuiltin [suppliedArg source none, suppliedArg path none]
        EvalCtx.empty []) =
      withNestedMissingOutput
        ((Prod.fst <$> rec (.evalArgumentValueCounted (suppliedArg path none) EvalCtx.empty [])) >>= fun pv =>
          (Prod.fst <$> rec (.evalArgumentValueCounted (suppliedArg source none) EvalCtx.empty [])) >>= fun v =>
            materializedTail rec.demandNeedRecursive (materializationPath pv) v) := by
  rw [materialized_arm]
  congr 1

/-- The source value's addresses lie below `n` and no record of `S₀` names them. -/
def PrivateBelow (n : Nat) (S₀ : List PathCell) (v : Result) : Prop := ∀ a, Mentions v a → a < n ∧ NoRecord S₀ a

theorem PrivateBelow.list {n : Nat} {S₀ : List PathCell} {items : List Result}
    (h : PrivateBelow n S₀ (.listValue items)) : ∀ x ∈ items, PrivateBelow n S₀ x :=
  fun _ hx a ha => h a (.list hx ha)

theorem PrivateBelow.seq {n : Nat} {S₀ : List PathCell} {items : List Result}
    (h : PrivateBelow n S₀ (.sequenceValue items)) : ∀ x ∈ items, PrivateBelow n S₀ x :=
  fun _ hx a ha => h a (.seq hx ha)

section Tail

variable {ι : Insertion} {recp reco : EvalRec} (hdem : DemandsUnrecorded ι recp reco)
include hdem

omit hdem in
/-- An item whose addresses lie below `n` and are named by no record of `S₀` is named by no record of the states
    reached since. -/
theorem since_noRecord_of {n : Nat} {S₀ : List PathCell} {x : Result} (hx : PrivateBelow n S₀ x) :
    ∀ S s, Since ι n S₀ S s → ∀ a, Mentions x a → NoRecord S a :=
  fun _ _ hs a ha => hs.noRecord (hx a ha).1 (hx a ha).2

omit hdem in
theorem shiftResult_listValue (σ : Site) (items : List Result) :
    shiftResult σ (.listValue items) = .listValue (items.map (shiftResult σ)) := by
  rw [shiftResult, shiftResults_eq_map]

omit hdem in
theorem shiftResult_sequenceValue (σ : Site) (items : List Result) :
    shiftResult σ (.sequenceValue items) = .sequenceValue (items.map (shiftResult σ)) := by
  rw [shiftResult, shiftResults_eq_map]

/-- **The tail over private paths.** On a source value whose addresses lie below `n` and are named by no record of
    `S₀`: a list's positions materialized in order, a pending list's positions discovered and materialized, a
    sequence's items materialized, any other value returned — on the plan side over the shifted value and the
    TRANSLATED path, answering production's result shifted. -/
theorem pathSim_materializedTail (vis : List Nat) (v : Result) (n : Nat) (S₀ : List PathCell)
    (hv : PrivateBelow n S₀ v) :
    PathSim (Since ι n S₀) (Since ι n S₀) ι (shiftCounted ι.site)
      (materializedTail recp.demandNeedRecursive (vis.map ι.site.addr) (shiftResult ι.site v))
      (materializedTail reco.demandNeedRecursive vis v) := by
  have hG := stable_since ι n S₀
  have hpure : ∀ (a : CountedResult), PathSim (Since ι n S₀) (Since ι n S₀) ι (shiftCounted ι.site)
      (pure (shiftCounted ι.site a)) (pure a) := fun a => pathSim_pure (fun _ _ h => h) ι _ a
  cases v with
  | listValue items =>
    rw [shiftResult_listValue]
    show PathSim (Since ι n S₀) (Since ι n S₀) ι (shiftCounted ι.site)
      ((items.map (shiftResult ι.site)).mapM (materializePosition recp.demandNeedRecursive (vis.map ι.site.addr))
        >>= fun xs => pure (Result.listValue xs, 1))
      (items.mapM (materializePosition reco.demandNeedRecursive vis) >>= fun xs => pure (Result.listValue xs, 1))
    refine (pathSim_positions hdem hG vis items (fun x hx => since_noRecord_of (hv.list x hx))).bind
      (fun xs => ?_)
    exact pathSim_pure_eq (fun _ _ h => h) ι (by rw [shiftCounted, shiftResult_listValue])
  | pendingList cs =>
    show PathSim (Since ι n S₀) (Since ι n S₀) ι (shiftCounted ι.site)
      (LazyList.discover recp.demandNeedRecursive
          (fun cell => materializePosition recp.demandNeedRecursive (vis.map ι.site.addr) (.deferred cell)) none
          (shiftCandidates ι.site cs) >>= fun xs => pure (Result.listValue xs, 1))
      (LazyList.discover reco.demandNeedRecursive
          (fun cell => materializePosition reco.demandNeedRecursive vis (.deferred cell)) none cs
        >>= fun xs => pure (Result.listValue xs, 1))
    refine (pathSim_discover hdem hG _ _ (fun a ha => ?_) cs (fun c hc S s hs => ?_) none).bind (fun xs => ?_)
    · exact pathSim_materializePosition hdem hG vis (.deferred a)
        (fun S s hs b hb => by cases hb; exact ha S s hs)
    · exact ⟨hs.noRecord (hv c.1 (.pendingPosition hc)).1 (hv c.1 (.pendingPosition hc)).2,
        hs.noRecord (hv c.2 (.pendingVerdict hc)).1 (hv c.2 (.pendingVerdict hc)).2⟩
    · exact pathSim_pure_eq (fun _ _ h => h) ι (by rw [shiftCounted, shiftResult_listValue])
  | sequenceValue items =>
    rw [shiftResult_sequenceValue]
    show PathSim (Since ι n S₀) (Since ι n S₀) ι (shiftCounted ι.site)
      ((items.map (shiftResult ι.site)).mapM (materializePosition recp.demandNeedRecursive (vis.map ι.site.addr))
        >>= fun xs => pure (Result.sequenceValue xs, Result.valueCount (Result.sequenceValue xs)))
      (items.mapM (materializePosition reco.demandNeedRecursive vis)
        >>= fun xs => pure (Result.sequenceValue xs, Result.valueCount (Result.sequenceValue xs)))
    refine (pathSim_positions hdem hG vis items (fun x hx => since_noRecord_of (hv.seq x hx))).bind
      (fun xs => ?_)
    refine pathSim_pure_eq (fun _ _ h => h) ι ?_
    rw [shiftCounted, shiftResult_sequenceValue, ← shiftResult_sequenceValue, valueCount_shift]
  | callRef a => exact pathSim_pure_eq (fun _ _ h => h) ι (by rw [shiftCounted, valueCount_shift])
  | argView a => exact pathSim_pure_eq (fun _ _ h => h) ι (by rw [shiftCounted, valueCount_shift])
  | deferred c => exact pathSim_pure_eq (fun _ _ h => h) ι (by rw [shiftCounted, valueCount_shift])
  | atom x => exact pathSim_pure_eq (fun _ _ h => h) ι (by rw [shiftCounted, valueCount_shift])
  | str x => exact pathSim_pure_eq (fun _ _ h => h) ι (by rw [shiftCounted, valueCount_shift])
  | bool x => exact pathSim_pure_eq (fun _ _ h => h) ι (by rw [shiftCounted, valueCount_shift])

end Tail

/-- **THE MATERIALIZER'S BODY OVER PRIVATE PATHS.** For EVERY pair of recursive answers `recp`, `reco` and every
    domain `D` of related states that holds the source argument as an existing cell no record names (`hD`):
    * `hpath`, THE CALL-SPECIFIC PATH REPLY: from `D`, the plan side's read of the shifted path argument answers
      production's path with its numbers translated (`retargetCounted`), the records growing;
    * `hsource`: from the related states where no record names the source cell, the plan side's read of the shifted
      source argument answers production's value shifted;
    * `hprivate`: there, production's source value names only cells of the read's entry heap, and no record's;
    * `hdem`: the VALUE demand of every cell no record names answers production's value shifted
      (`DemandsUnrecorded`: the position reads, the verdict reads and the nested applications).
    Then the plan side's body on the SHIFTED call answers production's result shifted, and ends in `embedPaths` of
    production's final state with the records grown — by the path cells of the body's own nested allocations
    (`materializeVia` on every lazy position value) and those of the recursive answers. -/
theorem materialized_pathSim (ι : Insertion) (recp reco : EvalRec) (source path : Nat)
    (D : List PathCell → EvalState → Prop)
    (hD : ∀ S s, D S s → PathsFrame ι S s ∧ source < s.needs.size ∧ NoRecord S source)
    (hpath : PathSim D (PathsFrame ι) ι (retargetCounted ι.site)
      (recp (.evalArgumentValueCounted (suppliedArg (ι.site.addr path) none) EvalCtx.empty []))
      (reco (.evalArgumentValueCounted (suppliedArg path none) EvalCtx.empty [])))
    (hsource : PathSim (fun S s => PathsFrame ι S s ∧ NoRecord S source) (PathsFrame ι) ι (shiftCounted ι.site)
      (recp (.evalArgumentValueCounted (suppliedArg (ι.site.addr source) none) EvalCtx.empty []))
      (reco (.evalArgumentValueCounted (suppliedArg source none) EvalCtx.empty [])))
    (hprivate : ∀ S s, PathsFrame ι S s → NoRecord S source → ∀ v n t,
      (reco (.evalArgumentValueCounted (suppliedArg source none) EvalCtx.empty [])).runState s = (.ok (v, n), t) →
      RV s.needs v ∧ ∀ r ∈ S, ¬ Mentions v r.cell)
    (hdem : DemandsUnrecorded ι recp reco) :
    PathSim D (PathsFrame ι) ι (shiftCounted ι.site)
      (evalStep recp (shiftCall ι.site
        (.applyBuiltinCounted .materializedBuiltin [suppliedArg source none, suppliedArg path none] EvalCtx.empty [])))
      (evalStep reco (.applyBuiltinCounted .materializedBuiltin [suppliedArg source none, suppliedArg path none]
        EvalCtx.empty [])) := by
  show PathSim D (PathsFrame ι) ι (shiftCounted ι.site)
    (evalStep recp (.applyBuiltinCounted .materializedBuiltin
      [suppliedArg (ι.site.addr source) none, suppliedArg (ι.site.addr path) none] EvalCtx.empty [])) _
  rw [materialized_arm_tail, materialized_arm_tail]
  refine PathSim.nested ?_
  -- the path argument: the decoded plan-side path is production's, translated
  have hpv : PathSim D (PathsFrame ι) ι (retargetPath ι.site)
      (Prod.fst <$> recp (.evalArgumentValueCounted (suppliedArg (ι.site.addr path) none) EvalCtx.empty []))
      (Prod.fst <$> reco (.evalArgumentValueCounted (suppliedArg path none) EvalCtx.empty [])) :=
    PathSim.map hpath (fun _ => rfl)
  refine PathSim.bindFrom (Q := fun _ _ _ => True) hpv (fun _ _ _ _ _ _ => trivial)
    (fun pv S₀ s₀ hs₀ _ => ?_) (fun _ _ h => h)
  obtain ⟨-, hsrc₀, hun₀⟩ := hD S₀ s₀ hs₀
  rw [materializationPath_retarget]
  -- the source argument: production's value, shifted, private to the read's entry
  have hsv : PathSim (fun S s => PathsFrame ι S s ∧ Grows s₀.needs.size S₀ S ∧ s₀.needs.size ≤ s.needs.size)
      (PathsFrame ι) ι (shiftResult ι.site)
      (Prod.fst <$> recp (.evalArgumentValueCounted (suppliedArg (ι.site.addr source) none) EvalCtx.empty []))
      (Prod.fst <$> reco (.evalArgumentValueCounted (suppliedArg source none) EvalCtx.empty [])) :=
    by
      refine PathSim.mono (D := fun S s => PathsFrame ι S s ∧ NoRecord S source)
        (PathSim.map (kp := Prod.fst) (ko := Prod.fst) (g := shiftResult ι.site) hsource (fun _ => rfl)) ?_
        (fun _ _ h => h)
      intro S s h
      exact ⟨h.1, h.2.1.unrecorded hsrc₀ hun₀⟩
  refine PathSim.bindFrom (Q := fun S s v => RV s.needs v ∧ ∀ r ∈ S, ¬ Mentions v r.cell) hsv ?_
    (fun v S₁ s₁ hs₁ hq => ?_) (fun _ _ h => h)
  · intro S s hs v t hrun
    obtain ⟨⟨w, n⟩, hrun', hw⟩ := KatLang.BoundCollectionAlternatives.map_runState_ok_inv hrun
    rw [hw]
    exact hprivate S s hs.1 (hs.2.1.unrecorded hsrc₀ hun₀) w n t hrun'
  · have hpb : PrivateBelow s₁.needs.size S₁ v :=
      fun a ha => ⟨hq.1 a ha, fun r hr e => hq.2 r hr (by rw [e]; exact ha)⟩
    exact (pathSim_materializedTail hdem (materializationPath pv) v s₁.needs.size S₁ hpb).mono
      (fun _ _ h => h) (fun _ _ h => h.1)

/-! ## 4. Production -/

theorem frame_markCompleted {base plan : Nat} {s : EvalState} (h : Frame base plan s) (a : Nat)
    (o : Except Error CountedResult) : Frame base plan (markCompleted s a o) := by
  obtain ⟨h1, h2, h3⟩ := h
  refine ⟨h1, by simpa [markCompleted] using h2, ?_⟩
  simp only [markCompleted, Array.getElem?_modify]
  split
  · cases hc : s.needs[plan]? with
    | none => rfl
    | some c => simpa [hc] using h3
  · exact h3

/-- **THE PATH PREMISE FOR PRODUCTION.** At a recorded path cell, the production read of the supplied path argument
    answers production's path, and on the plan side its translation (`HeapInsertionPrivatePaths.pathRead_production`);
    the records stay the same. -/
theorem pathRead_pathSim (ι : Insertion) (p : Nat) :
    PathSim (fun S s => PathsFrame ι S s ∧ ∃ r ∈ S, r.cell = p) (PathsFrame ι) ι (retargetCounted ι.site)
      (evalUnbounded (.evalArgumentValueCounted (suppliedArg (ι.site.addr p) none) EvalCtx.empty []))
      (evalUnbounded (.evalArgumentValueCounted (suppliedArg p none) EvalCtx.empty [])) := by
  intro S s ⟨⟨hf, hpc⟩, r, hr, hp⟩
  subst hp
  obtain ⟨-, -, ho, hpl⟩ := pathRead_production ι S s r hf.2.1 hpc hr none EvalCtx.empty []
  have hpl' : (evalUnbounded (.evalArgumentValueCounted (suppliedArg (ι.site.addr r.cell) none) EvalCtx.empty
      [])).runState (embedPaths ι S s) =
      (.ok (pathValue (r.visiting.map ι.site.addr), 1),
        embedPaths ι S (markCompleted s r.cell (.ok (pathValue r.visiting, 1)))) := hpl
  rw [ho, hpl']
  refine ⟨⟨fun h => (nomatch h), fun h => (nomatch h)⟩, fun _ => ⟨S, Grows.refl _ _, ?_, ⟨frame_markCompleted hf _ _,
    (pathRead_body_inserted ι S s r hf.2.1 hpc hr evalUnbounded evalUnbounded).2.2.1⟩, ?_⟩⟩
  · simp [markCompleted]
  · show _ = ((Except.ok (retargetCounted ι.site (pathValue r.visiting, 1)) : Except Error CountedResult), _)
    rw [retargetCounted, retargetPath_pathValue]

/-- **A body's simulation over production answers is the production call's.** -/
theorem pathSim_production {D G : List PathCell → EvalState → Prop} {ι : Insertion} {c c' : EvalCall}
    {f : c.Ret → c'.Ret} (h : PathSim D G ι f (evalStep evalUnbounded c') (evalStep evalUnbounded c)) :
    PathSim D G ι f (evalUnbounded c') (evalUnbounded c) := by
  intro S s hs
  obtain ⟨hiff, hrun⟩ := h S s hs
  by_cases hc : ProductionCompletes (evalStep evalUnbounded c) s
  · have hcp : ProductionCompletes (evalStep evalUnbounded c') (embedPaths ι S s) := fun hp => hc (hiff.1 hp)
    rw [production_folds c s hc, production_folds c' _ hcp]
    exact ⟨hiff, hrun⟩
  · have hc' : ¬ ProductionCompletes (evalUnbounded c) s := fun h' => hc ((production_completes_iff_step c s).1 h')
    have hcp : ¬ ProductionCompletes (evalStep evalUnbounded c') (embedPaths ι S s) := by
      intro hp
      apply hc
      intro ho
      exact hp (hiff.2 ho)
    have hcp' : ¬ ProductionCompletes (evalUnbounded c') (embedPaths ι S s) :=
      fun h' => hcp ((production_completes_iff_step c' _).1 h')
    rw [production_incomplete_state c s hc', production_incomplete_state c' _ hcp']
    exact ⟨⟨fun _ => rfl, fun _ => rfl⟩, fun hne => absurd rfl hne⟩

/-- **The conclusion with private paths** (`HeapInsertionPrivatePaths.BridgedPaths`) of a completed counted
    computation, with records grown from the entry's. -/
theorem PathSim.bridgedPaths {D : List PathCell → EvalState → Prop} {ι : Insertion} {mp mo : EvalM CountedResult}
    (h : PathSim D (PathsFrame ι) ι (shiftCounted ι.site) mp mo) {S : List PathCell} {s : EvalState} (hs : D S s)
    (hc : ProductionCompletes mo s) :
    ∃ S', Grows s.needs.size S S' ∧ BridgedPaths ι S' (mp.runState (embedPaths ι S s)) (mo.runState s) := by
  obtain ⟨-, hrun⟩ := h S s hs
  obtain ⟨S', hg, -, hf, heq⟩ := hrun hc
  refine ⟨S', hg, ?_, hf.1, hf.2, ?_⟩
  · rw [heq, KatLang.PlanAlgorithmBridge.shiftExcept_eq_map]
  · rw [heq]

end KatLang.HeapInsertionPrivatePathsBody
