import KatLangArityLaws.HeapInsertionPendingStages
import KatLangArityLaws.MemberSettled

open KatLang KatLang.CallPlan KatLang.EvaluatorCore

/-!
# The binder's exits under the heap insertion (ledger E-18.11, E-33)

`HeapInsertionPendingCandidates.lean` proves the binder `EvalBody.bindSequenceBuiltinArguments` on its pending exit,
forward only, given matching probe misses. This module proves the binder on EVERY exit, in `BodyInserted`'s own
relation:
* the retained slice, the argument view (bound or refused), the pending list, the ordinary preparation;
* the arity refusal, a missing value and every failure of a demand or a control;
* completion in BOTH directions: the plan side's run is incomplete exactly when production's is.

The retained-collector probe that `count`, `first`, `last` and `take` make is followed through
`EvalBody.transparentRetainedCell?` and `EvalBody.staticReferenceTerminal`. A name goes through its lookup request. A
member path goes through the static selection `staticPathSelectWith` and the value-target request.

* **§1.** `SimOn D P ι f mp mo`, `Simulates` with the preservation `KeepsOn`, and its closure under `pure`, errors,
  `>>=`, `<$>` and `evalAttempt` (`SimOn.attempt`).
* **§2. The primitives.** The input-record write `noteCellInput` under `CellInputsBlind P`, the captured parameter
  read (`sim_capturedParameterActivation`) and the cell lookup (`sim_parameterNeedAddress`).
* **§3. The probe.**
  * The hop (`sim_transparentRetainedCell`).
  * The walk at EQUAL fuel (`sim_retainedCellSlice`).
  * **The probe exactly** (`sim_retainedSliceWith`). With no fuel premise, the plan side's probe of the shifted
    cell is production's walk with `ι.cells.length` more fuel (`retainedSliceWith`), because the plan side fuels the
    walk by its own, larger heap.
  * The probe itself (`sim_retainedSliceAt`), from the states where that walk is `FuelStable`, that is, where it
    answers the same with the extra fuel.
  * A walk that ENDS within the heap's size (`Settles`) is fuel-stable for every extra fuel
    (`fuelStable_of_settles`).
* **§4. The binder's other steps.** The collection demand (`sim_demandItem`), the controls (`sim_prepareControls`)
  and the ordinary preparation. The latter covers lazy discovery and forcing in `collectionPositions`
  (`sim_collectionPositions`) and `prepareSequenceBuiltinInput` (`sim_prepareInput`).
* **§5. The binder.**
  * `body_eq` and `body_arity` restate the binder after and before its arity gate.
  * `sim_afterProbe` covers every exit after a miss.
  * **THE BINDER EXACTLY** (`sim_body_exact`). With no fuel premise, the plan side's binder is production's binder
    whose probe has the extra fuel.
  * **THE BINDER** (`sim_body`), from the states of `P` where the probe is fuel-stable (`ProbeFuel`).
  * **ITS FRAGMENT OF `BodyInserted`** (`bind_bodyInsertedAt`) at every call `bindSequenceBuiltinArguments …`, on
    those states. It holds on every state of `P` for a builtin that does not probe
    (`bind_bodyInsertedAt_noProbe`) and on the states where every probing walk settles
    (`bind_bodyInsertedAt_settles`).

THE PREMISES of the fragment:
* the recursive answers that `BodyInsertedAt` supplies (`Answers`);
* the call's requests in the domain (`BinderCalls`);
* `P` placing the insertion base within the heap.

For a builtin that probes, the remaining premises are
* `P` does not constrain the input records (`CellInputsBlind`);
* the probe's reference reads lie in the domain (`ProbeCalls`).

For a member path headed by a name, `lookupLexicalPropertyRaw_shift` proves that its lexical selection, including
the full `open` walk, is invariant under shifting the context's need addresses.

THE FUEL PREMISE IS NECESSARY. `HeapInsertionBinderExitsGuards.not_bodyInsertedAt` refutes the fragment over every
state of the domain:
* a counter oracle meets both answer premises;
* production's walk runs out of fuel at the heap's size and misses, then fails on the collection demand;
* the plan side's larger fuel reaches a collector and binds the slice.

At that state the walk is not fuel-stable (`not_fuelStable`).

NOT proved here:
* that production keeps every probing walk fuel-stable. `HeapInsertionProbeSettles.lean` proves it on every state
  whose cells are born (`probeFuel_of_born`, `bind_bodyInsertedAt_born`), at every production retained-slice exit
  (`retained_exit_settles`) and at the binder entries of public runs certified by `public_entry_settles`. For a miss
  at the original fuel limit, `distinguishes_iff` gives the remaining condition. `HeapInsertionCellsBorn.lean`
  carries born cells from a builtin call over written arguments to its binder (`builtin_call_binder_born`) and
  states the per-body obligation of the other calls, which `BornPassProduction.lean` proves on every call: at every
  reached binder of every public run the walk settles within the entry heap's size and is fuel-stable
  (`BornPass.public_probe_fuelStable`);
* `P` preserved by production runs. `HeapInsertionInvariant.lean` states the invariant `Framed base plan`, proves
  `CellInputsBlind` and `base ≤ size` for it, proves that this binder's body keeps it whenever its recursive
  answers do (`collection_bodyKeepsAt`), and reduces its preservation on production runs to that of
  `Unrecorded plan`, which stays open;
* the consumer `EvalBody.applyBuiltinCountedSequence`, which `HeapInsertionConsumerExits.lean` proves on every exit
  (`consumer_bodyInsertedAt`) and composes with this binder (`consumer_after_bind`).

The shift tables (`shiftBound`, `historicalShiftBound`), the frozen layers and the numeric materialization path
(`HeapInsertionPrivatePaths.lean`) are unchanged.
-/

namespace KatLang.HeapInsertionBinderExits

open KatLang.HeapInsertion
open KatLang.PlanAlgorithmBridge (Simulates KeepsOn embedCell_suspension)
open KatLang.PlanConservativity (Keeps)
open KatLang.HeapInsertionPendingCandidates (CoversControlDemands collectSequenceCallableCallItems_shift
  prepareSequenceBuiltinSuffixArgItem_shift prepareSequenceBuiltinSuffixArgItem_stateless prepareControls_cons
  sequenceBuiltinValueDemandError?_shift pendingStageCandidates?_shift operandDescription_shift
  singleAtomicNumber?_shift)
open KatLang.HeapInsertionPendingStages (BodyInsertedAt embed_size)

/-! ## 1. Simulation at one insertion, with completion in both directions -/

/-- **`mp` simulates `mo` at the insertion `ι`.** From every production state of `D`: the plan-side run from the
    embedding is incomplete exactly when production's is, and a completed run answers production's outcome with its
    value mapped by `f` and ends in the embedding of production's state, which lies in `P`. -/
def SimOn {α β : Type} (D P : EvalState → Prop) (ι : Insertion) (f : α → β) (mp : EvalM β) (mo : EvalM α) : Prop :=
  Simulates D (embed ι) (fun o₁ o₂ => o₂ = Except.map f o₁) mp mo ∧ KeepsOn D P mo

/-- The same from the states of `P` back into `P`. -/
abbrev Sim {α β : Type} (P : EvalState → Prop) (ι : Insertion) (f : α → β) (mp : EvalM β) (mo : EvalM α) : Prop :=
  SimOn P P ι f mp mo

theorem SimOn.mono {α β : Type} {D D' P : EvalState → Prop} {ι : Insertion} {f : α → β} {mp : EvalM β}
    {mo : EvalM α} (h : SimOn D P ι f mp mo) (hD : ∀ s, D' s → D s) : SimOn D' P ι f mp mo :=
  ⟨fun s hs => h.1 s (hD s hs), fun s hs => h.2 s (hD s hs)⟩

/-- Equal value maps give the same simulation. -/
theorem SimOn.congr {α β : Type} {D P : EvalState → Prop} {ι : Insertion} {f g : α → β} {mp mp' : EvalM β}
    {mo : EvalM α} (h : SimOn D P ι f mp mo) (hf : ∀ a, f a = g a) (hm : mp = mp') : SimOn D P ι g mp' mo := by
  subst hm
  have : f = g := funext hf
  subst this
  exact h

theorem error_fuel_iff {α β : Type} (e : Error) :
    (Except.error e : Except Error α) = .error .fuelExhausted ↔ (Except.error e : Except Error β) = .error .fuelExhausted :=
  ⟨fun h => by injection h with h; rw [h], fun h => by injection h with h; rw [h]⟩

theorem simOn_pure {α β : Type} {D P : EvalState → Prop} (hDP : ∀ s, D s → P s) (ι : Insertion) (f : α → β)
    (a : α) : SimOn D P ι f (pure (f a)) (pure a) :=
  ⟨fun _ _ => ⟨⟨fun h => (nomatch h), fun h => (nomatch h)⟩, fun _ => ⟨rfl, rfl⟩⟩, fun s hs _ => hDP s hs⟩

/-- An error is its own simulation, the incomplete outcome included. -/
theorem simOn_error {α β : Type} {D P : EvalState → Prop} (hDP : ∀ s, D s → P s) (ι : Insertion) (f : α → β)
    (e : Error) : SimOn D P ι f (EvalM.error e : EvalM β) (EvalM.error e : EvalM α) :=
  ⟨fun _ _ => ⟨error_fuel_iff e, fun _ => ⟨rfl, rfl⟩⟩, fun s hs _ => hDP s hs⟩

theorem sim_pure {α β : Type} {P : EvalState → Prop} (ι : Insertion) (f : α → β) (a : α) :
    Sim P ι f (pure (f a)) (pure a) :=
  simOn_pure (fun _ h => h) ι f a

theorem sim_error {α β : Type} {P : EvalState → Prop} (ι : Insertion) (f : α → β) (e : Error) :
    Sim P ι f (EvalM.error e : EvalM β) (EvalM.error e : EvalM α) :=
  simOn_error (fun _ h => h) ι f e

/-- Sequence a head that keeps `P` with its continuation at the values and states the head reaches.
    A failed head returns immediately, so its final state must also satisfy the goal `G`. -/
theorem SimOn.bindAfter {α β γ δ : Type} {D P G : EvalState → Prop} {ι : Insertion} {f : α → β} {g : γ → δ}
    {mp : EvalM β} {mo : EvalM α} {kp : β → EvalM δ} {ko : α → EvalM γ} (hPG : ∀ s, P s → G s)
    (h : SimOn D P ι f mp mo)
    (hk : ∀ a, SimOn (fun t => P t ∧ PlanAlgorithmBridge.After D mo a t) G ι g (kp (f a)) (ko a)) :
    SimOn D G ι g (mp >>= kp) (mo >>= ko) := by
  refine ⟨fun s hs => ?_, fun s hs hne => ?_⟩
  · obtain ⟨hiff, hrun⟩ := h.1 s hs
    have hkeep := h.2 s hs
    rw [EvalM.bind_runState, EvalM.bind_runState]
    rcases hm : mo.runState s with ⟨o, t⟩
    rw [hm] at hiff hrun hkeep
    rcases hmp : mp.runState (embed ι s) with ⟨op, tp⟩
    rw [hmp] at hiff hrun
    simp only at hiff hrun hkeep
    cases o with
    | error e =>
      by_cases he : e = .fuelExhausted
      · subst he
        have hop := hiff.2 rfl
        subst hop
        exact ⟨⟨fun _ => rfl, fun _ => rfl⟩, fun hne => absurd rfl hne⟩
      · have hne : (Except.error e : Except Error α) ≠ .error .fuelExhausted := fun h' => he (by injection h')
        obtain ⟨hR, hT⟩ := hrun hne
        subst hR hT
        exact ⟨error_fuel_iff e, fun _ => ⟨rfl, rfl⟩⟩
    | ok a =>
      obtain ⟨hR, hT⟩ := hrun (fun h' => nomatch h')
      subst hR hT
      exact (hk a).1 t ⟨hkeep (fun h' => nomatch h'), s, hs, hm⟩
  · rw [EvalM.bind_runState] at hne ⊢
    have hkeep := h.2 s hs
    rcases hm : mo.runState s with ⟨o, t⟩
    rw [hm] at hne hkeep
    cases o with
    | error e => exact hPG _ (hkeep (fun h' => hne (by injection h' with h'; subst h'; rfl)))
    | ok a => exact (hk a).2 t ⟨hkeep (fun h' => nomatch h'), s, hs, hm⟩ hne

/-- **Sequencing.** The plan side's continuation runs on the image of production's value, from the embedding of a
    state of `P`. -/
theorem SimOn.bind {α β γ δ : Type} {D P : EvalState → Prop} {ι : Insertion} {f : α → β} {g : γ → δ}
    {mp : EvalM β} {mo : EvalM α} {kp : β → EvalM δ} {ko : α → EvalM γ} (h : SimOn D P ι f mp mo)
    (hk : ∀ a, Sim P ι g (kp (f a)) (ko a)) : SimOn D P ι g (mp >>= kp) (mo >>= ko) :=
  h.bindAfter (fun _ hs => hs) (fun a => (hk a).mono (fun _ hs => hs.1))

/-- A computation's simulation from the states of `P` (its recursive answer: `BodyInserted`'s premise at a call of
    the domain). -/
theorem sim_of {α : Type} {P : EvalState → Prop} {ι : Insertion} {f : α → α} {mp mo : EvalM α}
    (h : Simulates P (embed ι) (fun o₁ o₂ => o₂ = Except.map f o₁) mp mo) (hk : Keeps P mo) : Sim P ι f mp mo :=
  ⟨h, hk⟩

/-- `f <$>` on both sides. -/
theorem SimOn.map {α β γ δ : Type} {D P : EvalState → Prop} {ι : Insertion} {f : α → β} {g : γ → δ}
    {mp : EvalM β} {mo : EvalM α} {kp : β → δ} {ko : α → γ} (h : SimOn D P ι f mp mo)
    (hk : ∀ a, kp (f a) = g (ko a)) : SimOn D P ι g (kp <$> mp) (ko <$> mo) := by
  have e₁ : (kp <$> mp) = (mp >>= fun b => pure (kp b)) := rfl
  have e₂ : (ko <$> mo) = (mo >>= fun a => pure (ko a)) := rfl
  rw [e₁, e₂]
  exact h.bind (fun a => by rw [hk a]; exact sim_pure ι g (ko a))

/-- A value given by its image. -/
theorem sim_pure_eq {α β : Type} {P : EvalState → Prop} (ι : Insertion) {f : α → β} {a : α} {b : β}
    (h : b = f a) : Sim P ι f (pure b) (pure a) := by
  subst h; exact sim_pure ι f a

/-- `throw` is `EvalM.error`. -/
theorem sim_throw {α β : Type} {P : EvalState → Prop} (ι : Insertion) (f : α → β) (e : Error) :
    Sim P ι f (throw e : EvalM β) (throw e : EvalM α) :=
  sim_error ι f e

/-! ## 2. The primitives the binder runs -/

/-- `BodyInserted`'s premises on the recursive answers at the insertion `ι`, over the call domain `Q`: each answer
    simulates with its result shifted by `shiftRet` and keeps `P`. -/
def Answers (Q : EvalCall → Prop) (P : EvalState → Prop) (ι : Insertion) (recp reco : EvalRec) : Prop :=
  ∀ c, Q c → Sim P ι (shiftRet ι.site c) (recp (shiftCall ι.site c)) (reco c)

theorem answers_of {Q : EvalCall → Prop} {P : EvalState → Prop} {ι : Insertion} {recp reco : EvalRec}
    (hkeep : ∀ c, Q c → Keeps P (reco c))
    (hrec : ∀ c, Q c → Simulates P (embed ι) (fun o₁ o₂ => o₂ = Except.map (shiftRet ι.site c) o₁)
      (recp (shiftCall ι.site c)) (reco c)) : Answers Q P ι recp reco :=
  fun c hc => ⟨hrec c hc, hkeep c hc⟩

/-- `P` does not constrain the input records (`EvalState.cellInputs`): the one state component that the probe's
    parameter lookup and the static selections write. -/
def CellInputsBlind (P : EvalState → Prop) : Prop :=
  ∀ s (inputs : CellRecords), P s → P { s with cellInputs := inputs }

theorem evalAttempt_run {A : Type} (m : EvalM A) (s : EvalState) :
    (evalAttempt m).runState s =
      (if (m.runState s).1.isIncomplete then (.error .fuelExhausted, (m.runState s).2)
       else (.ok (m.runState s).1, (m.runState s).2)) := rfl

theorem isIncomplete_eq_false {α : Type} {o : Except Error α} (h : o ≠ .error .fuelExhausted) :
    o.isIncomplete = false := by
  cases o with
  | ok _ => rfl
  | error e => cases e <;> first | rfl | exact absurd rfl h

theorem map_ne_fuel {α β : Type} (f : α → β) {o : Except Error α} (h : o ≠ .error .fuelExhausted) :
    Except.map f o ≠ .error .fuelExhausted := by
  cases o with
  | ok _ => exact fun h' => nomatch h'
  | error e => exact fun h' => h (by injection h' with h'; rw [h'])

/-- **`evalAttempt` on both sides**: an incomplete outcome propagates on both sides together, and a completed one is
    captured with its value mapped. -/
theorem SimOn.attempt {α β : Type} {D P : EvalState → Prop} {ι : Insertion} {f : α → β} {mp : EvalM β}
    {mo : EvalM α} (h : SimOn D P ι f mp mo) : SimOn D P ι (Except.map f) (evalAttempt mp) (evalAttempt mo) := by
  refine ⟨fun s hs => ?_, fun s hs hne => ?_⟩
  · obtain ⟨hiff, hrun⟩ := h.1 s hs
    rw [evalAttempt_run, evalAttempt_run]
    rcases hm : mo.runState s with ⟨o, t⟩
    rcases hmp : mp.runState (embed ι s) with ⟨op, tp⟩
    rw [hm, hmp] at hiff
    rw [hm, hmp] at hrun
    simp only at hiff hrun ⊢
    by_cases hc : o = .error .fuelExhausted
    · have hcp := hiff.2 hc
      subst hc hcp
      exact ⟨⟨fun _ => rfl, fun _ => rfl⟩, fun hne => absurd rfl hne⟩
    · obtain ⟨hR, hT⟩ := hrun hc
      subst hR hT
      rw [isIncomplete_eq_false hc, isIncomplete_eq_false (map_ne_fuel f hc)]
      exact ⟨⟨fun h' => (nomatch h'), fun h' => (nomatch h')⟩, fun _ => ⟨rfl, rfl⟩⟩
  · have hk := h.2 s hs
    rw [evalAttempt_run] at hne ⊢
    rcases hm : mo.runState s with ⟨o, t⟩
    rw [hm] at hne hk
    simp only at hne hk ⊢
    by_cases hc : o = .error .fuelExhausted
    · subst hc; exact absurd rfl hne
    · rw [isIncomplete_eq_false hc]; exact hk hc

/-- The input records are kept by the embedding, and a shifted context names the same record. -/
theorem lateRefusedFor_embed (ι : Insertion) (s : EvalState) (ctx : EvalCtx) (a : Nat) :
    (embed ι s).lateRefusedFor (shiftCtx ι.site ctx) a = s.lateRefusedFor ctx a := rfl

theorem embed_noteInput (ι : Insertion) (s : EvalState) (ctx : EvalCtx) (a : Nat) :
    (embed ι s).noteInput (shiftCtx ι.site ctx) a = embed ι (s.noteInput ctx a) := by
  unfold EvalState.noteInput
  show (match ctx.inputRecord with
    | none => embed ι s
    | some cell => { embed ι s with cellInputs := { (embed ι s).cellInputs with
        records := noteCellInputsAt cell a (embed ι s).cellInputs.records } }) = _
  cases ctx.inputRecord <;> rfl

/-- **A step of the input records** is its own simulation when `P` ignores them. -/
theorem sim_cellInputsStep {α : Type} {P : EvalState → Prop} (ι : Insertion) (hci : CellInputsBlind P)
    (step : CellRecords → Except Error (α × CellRecords)) :
    Sim P ι id (cellInputsStep step) (cellInputsStep step) := by
  refine ⟨fun s _ => ?_, fun s hs _ => ?_⟩
  · rw [cellInputsStep_run, cellInputsStep_run]
    have hc : (embed ι s).cellInputs = s.cellInputs := rfl
    rw [hc]
    rcases step s.cellInputs with e | ⟨v, inputs⟩
    · exact ⟨Iff.rfl, fun _ => ⟨rfl, rfl⟩⟩
    · exact ⟨⟨fun h' => (nomatch h'), fun h' => (nomatch h')⟩, fun _ => ⟨rfl, rfl⟩⟩
  · rw [cellInputsStep_run]
    cases step s.cellInputs with
    | error e => exact hs
    | ok r => exact hci s r.2 hs

/-- An input read (`noteCellInput`): the same note on both sides. -/
theorem sim_noteCellInput {P : EvalState → Prop} (ι : Insertion) (hci : CellInputsBlind P) (ctx : EvalCtx)
    (a : Nat) (e : Error) :
    Sim P ι id (noteCellInput (shiftCtx ι.site ctx) a e) (noteCellInput ctx a e) := by
  show Sim P ι id (noteCellInput ctx a e) (noteCellInput ctx a e)
  unfold noteCellInput
  cases ctx.inputRecord with
  | none => exact sim_pure ι id ()
  | some cell => exact sim_cellInputsStep ι hci _

theorem embed_lexicalActivations (ι : Insertion) (s : EvalState) (id : Nat) :
    (embed ι s).lexicalActivations[id]? = (s.lexicalActivations[id]?).map (shiftActivation ι.site) := by
  show ((s.lexicalActivations.toList.map (shiftActivation ι.site)).toArray)[id]? = _
  rw [List.getElem?_toArray, List.getElem?_map, Array.getElem?_toList]

/-- A read of the state whose plan-side value is the image of production's. -/
theorem sim_read {α β : Type} {P : EvalState → Prop} (ι : Insertion) (F : EvalState → α) (G : EvalState → β)
    (f : α → β) (h : ∀ s, P s → G (embed ι s) = f (F s)) :
    Sim P ι f (get >>= fun s => pure (G s)) (get >>= fun s => pure (F s)) := by
  refine ⟨fun s hs => ?_, fun s hs _ => hs⟩
  have e₁ : (get >>= fun s => pure (F s) : EvalM α).runState s = (.ok (F s), s) := rfl
  have e₂ : (get >>= fun s => pure (G s) : EvalM β).runState (embed ι s) = (.ok (G (embed ι s)), embed ι s) := rfl
  rw [e₁, e₂, h s hs]
  exact ⟨⟨fun h' => (nomatch h'), fun h' => (nomatch h')⟩, fun _ => ⟨rfl, rfl⟩⟩

theorem capturedParameter_shift (σ : Site) (name : Ident) (ctx : EvalCtx) :
    capturedParameter name (shiftCtx σ ctx) = capturedParameter name ctx := rfl

theorem push_shift (σ : Site) (a : Algorithm) (ctx : EvalCtx) : (shiftCtx σ ctx).push a = shiftCtx σ (ctx.push a) :=
  rfl

/-- **The captured activation of a parameter** on a shifted context: the same decision, the same note, and the
    recorded activation shifted. -/
theorem sim_capturedParameterActivation {P : EvalState → Prop} (ι : Insertion) (hci : CellInputsBlind P)
    (name : Ident) (ctx : EvalCtx) :
    Sim P ι (Option.map (shiftActivation ι.site)) (capturedParameterActivation? name (shiftCtx ι.site ctx))
      (capturedParameterActivation? name ctx) := by
  unfold capturedParameterActivation?
  rw [capturedParameter_shift]
  cases capturedParameter name ctx with
  | own => exact sim_pure ι _ none
  | unavailable => exact sim_throw ι _ _
  | activation id =>
    exact (sim_noteCellInput ι hci ctx id _).bind (fun _ =>
      sim_read ι (fun s => s.lexicalActivations[id]?) (fun s => s.lexicalActivations[id]?) _
        (fun s _ => embed_lexicalActivations ι s id))

theorem lookupAssoc_shiftNeedEnv (σ : Site) (name : Ident) (env : NeedEnv) :
    lookupAssoc name (shiftNeedEnv σ env) = (lookupAssoc name env).map σ.addr := by
  induction env with
  | nil => rfl
  | cons p env ih =>
    rcases p with ⟨k, v⟩
    show (if name = k then some (σ.addr v) else lookupAssoc name (shiftNeedEnv σ env)) =
      (if name = k then some v else lookupAssoc name env).map σ.addr
    by_cases h : name = k
    · simp only [h, ↓reduceIte, Option.map_some]
    · simp only [h, ↓reduceIte, ih]

/-- **The cell a parameter holds** (`parameterNeedAddress?`) on a shifted context: its shifted address. -/
theorem sim_parameterNeedAddress {P : EvalState → Prop} (ι : Insertion) (hci : CellInputsBlind P)
    (name : Ident) (ctx : EvalCtx) :
    Sim P ι (Option.map ι.site.addr) (parameterNeedAddress? name (shiftCtx ι.site ctx))
      (parameterNeedAddress? name ctx) := by
  unfold parameterNeedAddress?
  refine (sim_capturedParameterActivation ι hci name ctx).bind (fun act => sim_pure_eq ι ?_)
  cases act with
  | none => exact lookupAssoc_shiftNeedEnv ι.site name ctx.needEnv
  | some a => exact lookupAssoc_shiftNeedEnv ι.site name a.needs

/-- **Reading the state, then running a computation chosen by it**: the plan side's choice is made on the embedding. -/
theorem sim_get {α β : Type} {D P : EvalState → Prop} (ι : Insertion) {f : α → β} {kp : EvalState → EvalM β}
    {ko : EvalState → EvalM α} (h : ∀ s, D s → SimOn (· = s) P ι f (kp (embed ι s)) (ko s)) :
    SimOn D P ι f (get >>= kp) (get >>= ko) := by
  refine ⟨fun s hs => ?_, fun s hs hne => ?_⟩
  · exact (h s hs).1 s rfl
  · exact (h s hs).2 s rfl hne

/-- A computation that reads and writes no state is its own simulation. -/
theorem sim_stateFree {α : Type} {P : EvalState → Prop} (ι : Insertion) {m : EvalM α}
    (h : MemberSettled.StateFree m) : Sim P ι id m m := by
  obtain ⟨o, ho⟩ := h
  refine ⟨fun s _ => ?_, fun s hs _ => by rw [ho]; exact hs⟩
  rw [ho, ho]
  cases o with
  | error e => exact ⟨Iff.rfl, fun _ => ⟨rfl, rfl⟩⟩
  | ok a => exact ⟨⟨fun h' => (nomatch h'), fun h' => (nomatch h')⟩, fun _ => ⟨rfl, rfl⟩⟩

/-! ## 3. The retained-collector probe

The probe of the binder (`EvalBody.retainedSliceAt?`) walks a chain of cells: a collector is its hit; a suspended
written reference continues at the cell its transparent target reads (`EvalBody.transparentRetainedCell?`), found by
the static VALUE terminal of the reference (`EvalBody.staticReferenceTerminal`): a NAME by the recursive request
`lookupLexicalValueProperty`, a MEMBER PATH by the static selection `staticPathSelectWith` (each receiver's static
structure by the recursive request `resolveAliasChase`) and the recursive request `resolveAliasValueTarget`. The cell
it reads is the parameter row's own cell (`parameterNeedAddress?`), which may NOTE an input read. -/

/-- The requests the probe's static reference read makes from the context `caller`. -/
def ProbeCalls (Q : EvalCall → Prop) (caller : EvalCtx) : Prop :=
  (∀ owner name, Q (.lookupLexicalValueProperty owner name caller)) ∧
    (∀ receiver, Q (.resolveAliasChase false false receiver caller [] none)) ∧
    (∀ alg, Q (.resolveAliasValueTarget alg caller))

theorem noteMemberAccess_shift (σ : Site) (ctx : EvalCtx) (reads : List Nat) (e : Error) :
    noteMemberAccess (shiftCtx σ ctx) reads e = noteMemberAccess ctx reads e := rfl

theorem noteOpenAccess_shift (σ : Site) (ctx : EvalCtx) (r : ResolvedProperty) :
    noteOpenAccess (shiftCtx σ ctx) r = noteOpenAccess ctx r := rfl

theorem admitMember?_shift (σ : Site) (ctx : EvalCtx) (container : Algorithm) (p : PropDef) :
    admitMember? (shiftCtx σ ctx) container p = admitMember? ctx container p := rfl

theorem childOfInContext_shift (σ : Site) (parent child : Algorithm) (ctx : EvalCtx) :
    childOfInContext parent child (shiftCtx σ ctx) = childOfInContext parent child ctx := rfl

theorem wireToCaller_shift (σ : Site) (ctx : EvalCtx) (a : Algorithm) :
    wireToCaller (shiftCtx σ ctx) a = wireToCaller ctx a := rfl

private theorem openNavigate_shift (σ : Site) (structureOf : Algorithm → EvalM (Algorithm × List OpenAdmission))
    (ctx : EvalCtx) (e : Error) (value : Algorithm) (rn : String) (steps : List Ident) :
    openNavigateWith structureOf (shiftCtx σ ctx) e value rn steps =
      openNavigateWith structureOf ctx e value rn steps := by
  induction steps generalizing rn value with
  | nil => rfl
  | cons member rest ih =>
    simp only [openNavigateWith, admitMember?_shift, childOfInContext_shift, ih]

private theorem openStructure_shift (σ : Site) (ctx : EvalCtx) (fuel : Nat) (a : Algorithm) :
    openStructure fuel (shiftCtx σ ctx) a = openStructure fuel ctx a := by
  induction fuel generalizing a with
  | zero => rfl
  | succ n ih =>
    simp only [openStructure, ih, openNavigate_shift, childOfInContext_shift]

private theorem resolveAlgForOpen_shift (σ : Site) (ctx : EvalCtx) (e : Expr) :
    resolveAlgForOpen e (shiftCtx σ ctx) = resolveAlgForOpen e ctx := by
  induction e using resolveAlgForOpen.induct ctx with
  | case7 o n a ih =>
    simp only [resolveAlgForOpen, ih, openStructure_shift, admitMember?_shift, childOfInContext_shift]
  | _ => unfold resolveAlgForOpen <;> (first | rfl | simp_all)

/-- The head's duplicate refusal reads the call stack and the head's scope in context, never the need
    environment the shift rewrites. -/
private theorem openTargetHeadDuplicate?_shift (σ : Site) (ctx : EvalCtx) (e : Expr) :
    openTargetHeadDuplicate? e (shiftCtx σ ctx) = openTargetHeadDuplicate? e ctx := rfl

private theorem resolveOpen_shift (σ : Site) (ctx : EvalCtx) (e : Expr) :
    resolveOpen e (shiftCtx σ ctx) = resolveOpen e ctx := by
  simp only [resolveOpen, openTargetHeadDuplicate?_shift, resolveAlgForOpen_shift, openStructure_shift]

private theorem resolveAllOpens_shift (σ : Site) (ctx : EvalCtx) (a : Algorithm) :
    resolveAllOpens a (shiftCtx σ ctx) = resolveAllOpens a ctx := by
  simp only [resolveAllOpens, resolveOpen_shift]

private theorem lookupOpenProperties_shift (σ : Site) (ctx : EvalCtx) (a : Algorithm) (name : Ident) :
    lookupOpenProperties a name (shiftCtx σ ctx) = lookupOpenProperties a name ctx := by
  have hp : { (shiftCtx σ ctx).push a with headScope := some (scopeInContext a (shiftCtx σ ctx)) } =
      shiftCtx σ { ctx.push a with headScope := some (scopeInContext a ctx) } := rfl
  simp only [lookupOpenProperties, hp, resolveAllOpens_shift, childOfInContext_shift, admitMember?_shift]

private theorem lookupOpenParent_shift (σ : Site) (ctx : EvalCtx) (name : Ident) (sc : ScopeCtx) :
    lookupOpenPropertiesInParentChain sc name (shiftCtx σ ctx) = lookupOpenPropertiesInParentChain sc name ctx := by
  induction sc using lookupOpenPropertiesInParentChain.induct with
  | _ t ih =>
    cases t with
    | mk parent params opens props output l a id =>
      cases parent <;> dsimp only at ih <;> unfold lookupOpenPropertiesInParentChain <;>
        simp only [lookupOpenProperties_shift, ih]

private theorem lookupOpenPropertiesInChain_shift (σ : Site) (a : Algorithm) (name : Ident) (ctx : EvalCtx) :
    lookupOpenPropertiesInChain a name (shiftCtx σ ctx) = lookupOpenPropertiesInChain a name ctx := by
  simp only [lookupOpenPropertiesInChain, lookupOpenProperties_shift, lookupOpenParent_shift]

/-- The raw selection of a name-headed member path is invariant under the need-address shift, including when
    selection consults the current level's opens or an enclosing level's opens. -/
theorem lookupLexicalPropertyRaw_shift (σ : Site) (a : Algorithm) (name : Ident) (ctx : EvalCtx) :
    lookupLexicalPropertyRaw a name (shiftCtx σ ctx) = lookupLexicalPropertyRaw a name ctx := by
  unfold lookupLexicalPropertyRaw
  rw [lookupOpenPropertiesInChain_shift]
  rfl

section Selection

variable {P : EvalState → Prop} (ι : Insertion) (hci : CellInputsBlind P)
include hci

theorem sim_noteMemberAccess (ctx : EvalCtx) (reads : List Nat) (e : Error) :
    Sim P ι id (noteMemberAccess ctx reads e) (noteMemberAccess ctx reads e) := by
  unfold noteMemberAccess
  cases ctx.inputRecord with
  | none => exact sim_pure ι id ()
  | some cell => exact sim_cellInputsStep ι hci _

theorem sim_noteOpenAdmissions (ctx : EvalCtx) :
    ∀ admissions : List OpenAdmission,
      Sim P ι id (admissions.forM (noteOpenAdmission ctx)) (admissions.forM (noteOpenAdmission ctx))
  | [] => sim_pure ι id ()
  | admission :: rest => by
    show Sim P ι id (noteOpenAdmission ctx admission >>= fun _ => rest.forM (noteOpenAdmission ctx))
      (noteOpenAdmission ctx admission >>= fun _ => rest.forM (noteOpenAdmission ctx))
    refine SimOn.bind (f := id) ?_ (fun _ => sim_noteOpenAdmissions ctx rest)
    unfold noteOpenAdmission
    cases ctx.inputRecord with
    | none => exact sim_pure ι id ()
    | some cell => exact sim_cellInputsStep ι hci _

theorem sim_noteOpenAccess (ctx : EvalCtx) (r : ResolvedProperty) :
    Sim P ι id (noteOpenAccess ctx r) (noteOpenAccess ctx r) := by
  unfold noteOpenAccess
  cases r.openAccess with
  | none => exact sim_pure ι id ()
  | some access =>
    exact (sim_noteOpenAdmissions ι hci ctx _).bind (fun _ => sim_noteMemberAccess ι hci ctx _ _)

/-- **The selection a NAME head makes**, noted, on a shifted context: the same binding and the same notes. -/
theorem sim_lookupLexicalPropertyNoted (a : Algorithm) (name : Ident)
    (ctx : EvalCtx) :
    Sim P ι id (lookupLexicalPropertyNoted a name (shiftCtx ι.site ctx)) (lookupLexicalPropertyNoted a name ctx) := by
  unfold lookupLexicalPropertyNoted
  rw [lookupLexicalPropertyRaw_shift]
  exact (sim_stateFree ι (MemberSettled.sf_lookupLexicalPropertyRaw a name ctx)).bind (fun r => by
    rw [noteOpenAccess_shift]
    exact (sim_noteOpenAccess ι hci ctx r).bind (fun _ => sim_pure ι id r))

/-- **The member steps of a static path** on a shifted context, from receivers' structures that simulate. -/
theorem sim_aliasStepNavigate (sop soo : Algorithm → EvalCtx → EvalM (Option Algorithm)) (stepCtx : EvalCtx)
    (notStatic : Error) (hso : ∀ v, Sim P ι id (sop v (shiftCtx ι.site stepCtx)) (soo v stepCtx)) :
    ∀ (steps : List Ident) (value : Algorithm) (last : Option ResolvedProperty) (rn : String),
      Sim P ι id (aliasStepNavigateWith sop (shiftCtx ι.site stepCtx) notStatic value last rn steps)
        (aliasStepNavigateWith soo stepCtx notStatic value last rn steps)
  | [], value, last, rn => by
    rw [aliasStepNavigateWith, aliasStepNavigateWith]
    exact sim_pure ι id last
  | member :: rest, value, last, rn => by
    rw [aliasStepNavigateWith, aliasStepNavigateWith]
    refine (hso value).bind (fun r => ?_)
    cases r with
    | none => exact sim_error ι id _
    | some receiver =>
      simp only [id_eq, admitMember?_shift, noteMemberAccess_shift, childOfInContext_shift]
      cases Algorithm.lookupPropDefAny? receiver member with
      | none =>
        dsimp only
        split
        · exact sim_error ι id _
        · exact sim_error ι id _
      | some p =>
        dsimp only
        -- A member the receiver declares twice is refused on both sides (`memberDuplicate?`).
        cases memberDuplicate? receiver member with
        | some duplicate => exact sim_error ι id _
        | none =>
        dsimp only
        cases admitMember? stepCtx receiver p with
        | none => exact sim_error ι id _
        | some reads =>
          exact (sim_noteMemberAccess ι hci stepCtx _ _).bind
            (fun _ => sim_aliasStepNavigate sop soo stepCtx notStatic hso rest _ _ _)

/-- **The binding a static path selects** on a shifted context. -/
theorem sim_staticPathSelect
    (sop soo : Algorithm → EvalCtx → EvalM (Option Algorithm)) (owner : Algorithm) (target : Expr)
    (stepCtx : EvalCtx) (hso : ∀ v, Sim P ι id (sop v (shiftCtx ι.site stepCtx)) (soo v stepCtx)) :
    Sim P ι id (staticPathSelectWith sop owner target (shiftCtx ι.site stepCtx))
      (staticPathSelectWith soo owner target stepCtx) := by
  unfold staticPathSelectWith
  split
  · exact sim_error ι id _
  · refine (sim_lookupLexicalPropertyNoted ι hci owner _ stepCtx).bind (fun resolved => ?_)
    refine (sim_aliasStepNavigate ι hci sop soo stepCtx _ hso _ _ _ _).bind (fun o => ?_)
    cases o with
    | none => exact sim_error ι id _
    | some found => exact sim_pure ι id found
  · rw [wireToCaller_shift]
    refine (sim_aliasStepNavigate ι hci sop soo stepCtx _ hso _ _ _ _).bind (fun o => ?_)
    cases o with
    | none => exact sim_error ι id _
    | some found => exact sim_pure ι id found
  · exact sim_error ι id _

end Selection

/-- The static structure of a receiver that a member path's static selection reads, as
    `EvalBody.staticReferenceTerminal` passes it. -/
def structureVia (rec : EvalRec) (receiver : Algorithm) (stepCtx : EvalCtx) : EvalM (Option Algorithm) := do
  match <- rec.resolveAliasChase false false receiver stepCtx [] none with
  | .identity found _ => pure (some found)
  | _ => pure none

/-- A NAME's terminal is its one recursive request. -/
theorem staticReferenceTerminal_name (rec : EvalRec) (owner : Algorithm) (name : Ident) (ctx : EvalCtx) :
    EvalBody.staticReferenceTerminal rec owner (.resolve name) ctx = rec.lookupLexicalValueProperty owner name ctx :=
  rfl

/-- Any other reference's terminal is the static selection followed by the VALUE target request. -/
theorem staticReferenceTerminal_path (rec : EvalRec) (owner : Algorithm) (reference : Expr) (ctx : EvalCtx)
    (h : ∀ name, reference ≠ .resolve name) :
    EvalBody.staticReferenceTerminal rec owner reference ctx =
      (staticPathSelectWith (structureVia rec) owner reference ctx >>= fun selected =>
        rec.resolveAliasValueTarget selected.alg ctx) := by
  cases reference <;> first | rfl | exact absurd rfl (h _)

section Probe

variable {Q : EvalCall → Prop} {P : EvalState → Prop} (ι : Insertion) {recp reco : EvalRec}
  (hans : Answers Q P ι recp reco) (hci : CellInputsBlind P)
include hans hci

omit hci in
theorem sim_structureVia (stepCtx : EvalCtx) (hQ : ∀ receiver, Q (.resolveAliasChase false false receiver stepCtx [] none))
    (v : Algorithm) : Sim P ι id (structureVia recp v (shiftCtx ι.site stepCtx)) (structureVia reco v stepCtx) := by
  unfold structureVia
  refine SimOn.bind (f := id) (hans _ (hQ v)) (fun r => ?_)
  cases r <;> exact sim_pure ι id _

/-- **The static VALUE terminal of a written reference** on a shifted context: the same terminal, its requests
    answered on the plan side. -/
theorem sim_staticReferenceTerminal (owner : Algorithm) (reference : Expr) (caller : EvalCtx)
    (hQ : ProbeCalls Q caller) :
    Sim P ι id (EvalBody.staticReferenceTerminal recp owner reference (shiftCtx ι.site caller))
      (EvalBody.staticReferenceTerminal reco owner reference caller) := by
  by_cases hname : ∃ name, reference = .resolve name
  · obtain ⟨name, rfl⟩ := hname
    rw [staticReferenceTerminal_name, staticReferenceTerminal_name]
    exact hans _ (hQ.1 owner name)
  · have h : ∀ name, reference ≠ .resolve name := fun name e => hname ⟨name, e⟩
    rw [staticReferenceTerminal_path _ _ _ _ h, staticReferenceTerminal_path _ _ _ _ h]
    exact (sim_staticPathSelect ι hci _ _ owner reference caller
      (sim_structureVia ι hans caller hQ.2.1)).bind (fun selected => hans _ (hQ.2.2 selected.alg))

/-- **THE PROBE'S HOP** (`EvalBody.transparentRetainedCell?`) on a shifted context: the plan side reads the SHIFTED
    cell of production's, through the same terminal, the same row and the same input note; an incomplete terminal
    read is incomplete on both sides. -/
theorem sim_transparentRetainedCell (reference : Expr) (caller : EvalCtx) (hQ : ProbeCalls Q caller) :
    Sim P ι (Option.map ι.site.addr) (EvalBody.transparentRetainedCell? recp reference (shiftCtx ι.site caller))
      (EvalBody.transparentRetainedCell? reco reference caller) := by
  unfold EvalBody.transparentRetainedCell?
  rw [show (shiftCtx ι.site caller).callStack = caller.callStack from rfl]
  cases Expr.staticAliasPath? reference with
  | none => exact sim_pure ι _ none
  | some p =>
    cases hcs : caller.callStack with
    | nil => exact sim_pure ι _ none
    | cons owner rest =>
      dsimp only
      refine (sim_staticReferenceTerminal ι hans hci owner reference caller hQ).attempt.bind (fun o => ?_)
      cases o with
      | error e => exact sim_pure ι _ none
      | ok terminal =>
        dsimp only [Except.map, id]
        rcases terminal.transparentParameterRow? with _ | ⟨alias, row⟩
        · exact sim_pure ι _ none
        · cases row
          all_goals first
            | exact sim_pure ι _ none
            | skip
          rename_i row
          dsimp only
          rw [push_shift, capturedParameter_shift]
          cases capturedParameter row (caller.push alias) with
          | unavailable => exact sim_pure ι _ none
          | own => exact sim_parameterNeedAddress ι hci row (caller.push alias)
          | activation id => exact sim_parameterNeedAddress ι hci row (caller.push alias)

end Probe

theorem get_bind_run {α : Type} (k : EvalState → EvalM α) (s : EvalState) :
    (get >>= k).runState s = (k s).runState s := rfl

section Walk

variable {Q : EvalCall → Prop} {P : EvalState → Prop} (ι : Insertion) {recp reco : EvalRec}
  (hans : Answers Q P ι recp reco) (hci : CellInputsBlind P)
  (hQ : ∀ caller, ProbeCalls Q caller) (hb : ∀ s, P s → ι.base ≤ s.needs.size)
include hans hci hQ hb

/-- **THE WALK AT EQUAL FUEL.** With the same fuel on both sides, the plan side's walk from the SHIFTED cell is
    production's walk with its slice shifted: each cell read is the shifted cell (`embedNeeds_shifted`), a collector
    the shifted slice, each hop the shifted next cell. -/
theorem sim_retainedCellSlice : ∀ (fuel address : Nat),
    Sim P ι (Option.map (List.map ι.site.addr)) (EvalBody.retainedCellSlice? recp fuel (ι.site.addr address))
      (EvalBody.retainedCellSlice? reco fuel address)
  | 0, _ => by
    rw [EvalBody.retainedCellSlice?, EvalBody.retainedCellSlice?]
    exact sim_pure ι _ none
  | Nat.succ fuel, address => by
    rw [EvalBody.retainedCellSlice?, EvalBody.retainedCellSlice?]
    refine sim_get ι (fun s hs => ?_)
    have hD : ∀ t, t = s → P t := fun t h => h ▸ hs
    have hcell : (embed ι s).needs[ι.site.addr address]? = (s.needs[address]?).map (embedCell ι address) :=
      embedNeeds_shifted ι s.needs (hb s hs) address
    rw [hcell]
    cases s.needs[address]? with
    | none => exact simOn_pure hD ι _ none
    | some cell =>
      dsimp only [Option.map]
      rw [embedCell_suspension]
      cases cell.suspension with
      | collector slice => exact simOn_pure hD ι _ (some slice)
      | ready v => exact simOn_pure hD ι _ none
      | applied callee cells caller values name => exact simOn_pure hD ι _ none
      | expression source caller values =>
        dsimp only [shiftSuspension]
        refine ((sim_transparentRetainedCell ι hans hci source caller (hQ caller)).mono hD).bind (fun o => ?_)
        cases o with
        | none => exact sim_pure ι _ none
        | some next => exact sim_retainedCellSlice fuel next

/-- **THE PROBE'S EXACT FUEL PREMISE.** Production's walk from `address` at `s` answers the same, outcome and state,
    with `k` more fuel than the heap's size it is given. On the plan side the heap has the `ι.cells.length` inserted
    cells more, and so does the fuel. -/
def FuelStable (rec : EvalRec) (k address : Nat) (s : EvalState) : Prop :=
  (EvalBody.retainedCellSlice? rec (s.needs.size + k) address).runState s =
    (EvalBody.retainedCellSlice? rec s.needs.size address).runState s

omit hans hci hQ hb in
theorem embed_needs_size (s : EvalState) (h : ι.base ≤ s.needs.size) :
    (embed ι s).needs.size = s.needs.size + ι.cells.length :=
  embedNeeds_size ι s.needs h

/-- **THE PROBE** (`EvalBody.retainedSliceAt?`): from the states where production's walk is fuel-stable, the plan
    side's probe of the shifted cell, fuelled by its LARGER heap, is production's probe with its slice shifted. -/
theorem sim_retainedSliceAt (address : Nat) :
    SimOn (fun s => P s ∧ FuelStable reco ι.cells.length address s) P ι (Option.map (List.map ι.site.addr))
      (EvalBody.retainedSliceAt? recp (ι.site.addr address)) (EvalBody.retainedSliceAt? reco address) := by
  unfold EvalBody.retainedSliceAt?
  refine sim_get ι (fun s hs => ?_)
  have hsize := embed_needs_size ι s (hb s hs.1)
  have hw := sim_retainedCellSlice ι hans hci hQ hb (s.needs.size + ι.cells.length) address
  refine ⟨fun t ht => ?_, fun t ht hne => ?_⟩
  · subst ht
    have h1 := hw.1 t hs.1
    rw [hs.2] at h1
    rw [hsize]
    exact h1
  · subst ht
    have h2 := hw.2 t hs.1
    rw [hs.2] at h2
    exact h2 hne

end Walk

/-- **A walk that ENDS within `n` hops** from `address` at `s`: an absent cell, a cell that is no suspended written
    reference, a hop that answers no next cell (a miss or a failure), or a hop to a next cell whose walk ends within
    `n - 1` hops from the hop's exit state. -/
inductive Settles (rec : EvalRec) : Nat → Nat → EvalState → Prop
  | absent {n a : Nat} {s : EvalState} : s.needs[a]? = none → Settles rec (n + 1) a s
  | stops {n a : Nat} {s : EvalState} {c : NeedCell} : s.needs[a]? = some c →
      (∀ source caller values, c.suspension ≠ .expression source caller values) → Settles rec (n + 1) a s
  | ends {n a : Nat} {s t : EvalState} {c : NeedCell} {source : Expr} {caller : EvalCtx} {values : ValEnv}
      {o : Except Error (Option Nat)} : s.needs[a]? = some c → c.suspension = .expression source caller values →
      (EvalBody.transparentRetainedCell? rec source caller).runState s = (o, t) → (∀ next, o ≠ .ok (some next)) →
      Settles rec (n + 1) a s
  | hop {n a next : Nat} {s t : EvalState} {c : NeedCell} {source : Expr} {caller : EvalCtx} {values : ValEnv} :
      s.needs[a]? = some c → c.suspension = .expression source caller values →
      (EvalBody.transparentRetainedCell? rec source caller).runState s = (.ok (some next), t) →
      Settles rec n next t → Settles rec (n + 1) a s

/-- A walk that ends within `n` hops answers the same at every larger fuel. -/
theorem settles_run {rec : EvalRec} {n a : Nat} {s : EvalState} (h : Settles rec n a s) :
    ∀ m, n ≤ m → (EvalBody.retainedCellSlice? rec m a).runState s = (EvalBody.retainedCellSlice? rec n a).runState s := by
  induction h with
  | @absent n a s hn =>
    intro m hm
    obtain ⟨m', rfl⟩ : ∃ m', m = m' + 1 := ⟨m - 1, by omega⟩
    rw [EvalBody.retainedCellSlice?, EvalBody.retainedCellSlice?, get_bind_run, get_bind_run, hn]
  | @stops n a s c hc hne =>
    intro m hm
    obtain ⟨m', rfl⟩ : ∃ m', m = m' + 1 := ⟨m - 1, by omega⟩
    rw [EvalBody.retainedCellSlice?, EvalBody.retainedCellSlice?, get_bind_run, get_bind_run, hc]
    dsimp only
    cases hs : c.suspension with
    | expression source caller values => exact absurd hs (hne source caller values)
    | collector slice => rfl
    | ready v => rfl
    | applied callee cells caller values name => rfl
  | @ends n a s t c source caller values o hc hs ho hno =>
    intro m hm
    obtain ⟨m', rfl⟩ : ∃ m', m = m' + 1 := ⟨m - 1, by omega⟩
    rw [EvalBody.retainedCellSlice?, EvalBody.retainedCellSlice?, get_bind_run, get_bind_run, hc]
    dsimp only
    rw [hs]
    dsimp only
    rw [EvalM.bind_runState, EvalM.bind_runState, ho]
    cases o with
    | error e => rfl
    | ok r =>
      cases r with
      | none => rfl
      | some next => exact absurd rfl (hno next)
  | @hop n a next s t c source caller values hc hs ho _ ih =>
    intro m hm
    obtain ⟨m', rfl⟩ : ∃ m', m = m' + 1 := ⟨m - 1, by omega⟩
    rw [EvalBody.retainedCellSlice?, EvalBody.retainedCellSlice?, get_bind_run, get_bind_run, hc]
    dsimp only
    rw [hs]
    dsimp only
    rw [EvalM.bind_runState, EvalM.bind_runState, ho]
    exact ih m' (by omega)

/-- **The sufficient criterion**: a walk that ends within the heap's size is fuel-stable for every extra fuel. -/
theorem fuelStable_of_settles {rec : EvalRec} {n a : Nat} {s : EvalState} (h : Settles rec n a s)
    (hn : n ≤ s.needs.size) (k : Nat) : FuelStable rec k a s := by
  unfold FuelStable
  rw [settles_run h _ (by omega), settles_run h _ hn]

/-! ## 4. The binder's other steps: the collection demand, the controls, the ordinary preparation -/

theorem error_bind {α β : Type} (e : Error) (k : α → EvalM β) : (EvalM.error e >>= k) = EvalM.error e :=
  EvalM.ext (fun s => by rw [EvalM.bind_runState]; rfl)

/-- `withNestedMissingOutput` on both sides: it rewrites the error, never the state. -/
theorem SimOn.nested {α β : Type} {D P : EvalState → Prop} {ι : Insertion} {f : α → β} {mp : EvalM β}
    {mo : EvalM α} (h : SimOn D P ι f mp mo) : SimOn D P ι f (withNestedMissingOutput mp) (withNestedMissingOutput mo) := by
  unfold withNestedMissingOutput
  refine h.attempt.bind (fun r => ?_)
  cases r with
  | ok a => exact sim_pure ι f a
  | error e => exact sim_error ι f _

section Steps

variable {Q : EvalCall → Prop} {P : EvalState → Prop} (ι : Insertion) {recp reco : EvalRec}
  (hans : Answers Q P ι recp reco)
include hans

/-- The collection demand of a call item. -/
theorem sim_demandItem (item : CallableCallItem) (ctx : EvalCtx) (env : ValEnv)
    (hQ : Q (.demandSequenceBuiltinCallItemValue item ctx env)) :
    Sim P ι (shiftItem ι.site) (recp.demandSequenceBuiltinCallItemValue (shiftItem ι.site item) (shiftCtx ι.site ctx)
      (shiftValEnv ι.site env)) (reco.demandSequenceBuiltinCallItemValue item ctx env) :=
  hans _ hQ

omit hans in
/-- A stateless computation and its image. -/
theorem sim_stateless {α β : Type} (f : α → β) (m : EvalM α) (h : ∃ o, ∀ s, m.runState s = (o, s)) :
    Sim P ι f (f <$> m) m := by
  obtain ⟨o, ho⟩ := h
  refine ⟨fun s _ => ?_, fun s hs _ => by rw [ho]; exact hs⟩
  have hmap : (f <$> m).runState (embed ι s) = (Except.map f o, embed ι s) := by
    show (m >>= fun a => pure (f a)).runState (embed ι s) = _
    rw [EvalM.bind_runState, ho]
    cases o <;> rfl
  rw [hmap, ho]
  cases o with
  | error e => exact ⟨error_fuel_iff e, fun _ => ⟨rfl, rfl⟩⟩
  | ok a => exact ⟨⟨fun h' => (nomatch h'), fun h' => (nomatch h')⟩, fun _ => ⟨rfl, rfl⟩⟩

/-- **Control preparation** (`prepareControls`) on the shifted call items: the shifted controls, each demanded
    control's demand answered on the plan side. Its mismatch refusal and every control failure are the same on both
    sides, and an incomplete demand is incomplete on both. -/
theorem sim_prepareControls (b : Builtin) (ctx : EvalCtx) (env : ValEnv) :
    ∀ (ds : List SequenceBuiltinSuffixArgDescriptor) (xs : List CallableCallItem),
      CoversControlDemands (fun x => Q (.demandSequenceBuiltinCallItemValue x ctx env)) ds xs →
      Sim P ι (List.map (shiftSuffix ι.site))
        (EvalBody.bindSequenceBuiltinArguments.prepareControls recp b (shiftCtx ι.site ctx) (shiftValEnv ι.site env) ds
          (xs.map (shiftItem ι.site)))
        (EvalBody.bindSequenceBuiltinArguments.prepareControls reco b ctx env ds xs)
  | [], [], _ => by
    rw [List.map_nil]
    unfold EvalBody.bindSequenceBuiltinArguments.prepareControls
    exact sim_pure ι _ []
  | [], _ :: _, _ => by
    rw [List.map_cons]
    unfold EvalBody.bindSequenceBuiltinArguments.prepareControls internalSequenceBuiltinSuffixArgMetadataError
    exact sim_error ι _ _
  | _ :: _, [], _ => by
    rw [List.map_nil]
    unfold EvalBody.bindSequenceBuiltinArguments.prepareControls internalSequenceBuiltinSuffixArgMetadataError
    exact sim_error ι _ _
  | d :: ds, x :: xs, hcov => by
    rw [List.map_cons, prepareControls_cons, prepareControls_cons]
    have hstep : Sim P ι (shiftItem ι.site)
        ((match d.kind with
          | .algorithm => pure (shiftItem ι.site x)
          | _ => if d.deferred then pure (shiftItem ι.site x)
                 else recp.demandSequenceBuiltinCallItemValue (shiftItem ι.site x) (shiftCtx ι.site ctx)
                   (shiftValEnv ι.site env)) : EvalM CallableCallItem)
        ((match d.kind with
          | .algorithm => pure x
          | _ => if d.deferred then pure x else reco.demandSequenceBuiltinCallItemValue x ctx env) :
            EvalM CallableCallItem) := by
      cases hk : d.kind
      · exact sim_pure ι _ x
      all_goals
        dsimp only
        cases hdf : d.deferred
        · exact sim_demandItem ι hans x ctx env
            (hcov d x List.mem_cons_self (by rw [hk]; nofun) hdf)
        · exact sim_pure ι _ x
    refine hstep.bind (fun item => ?_)
    rw [prepareSequenceBuiltinSuffixArgItem_shift]
    refine (sim_stateless ι (shiftSuffix ι.site) _ (prepareSequenceBuiltinSuffixArgItem_stateless b d item)).bind
      (fun p => ?_)
    refine (sim_prepareControls b ctx env ds xs (fun d' x' hm => hcov d' x' (List.mem_cons_of_mem _ hm))).bind
      (fun tail => ?_)
    exact sim_pure ι _ (p :: tail)

/-! ### The ordinary preparation's position reads -/

variable (hd : ∀ a, Q (.demandNeedRecursive a))
include hd

/-- One position read (`forcePosition`): a deferred item's cell demanded on the plan side at its shifted address. -/
theorem sim_forcePosition (v : Result) :
    Sim P ι (shiftResult ι.site) (forcePosition recp.demandNeedRecursive (shiftResult ι.site v))
      (forcePosition reco.demandNeedRecursive v) := by
  cases v with
  | deferred cell =>
    exact SimOn.nested ((hans _ (hd cell)).map (fun r => rfl))
  | atom n => exact sim_pure ι _ _
  | str x => exact sim_pure ι _ _
  | bool x => exact sim_pure ι _ _
  | sequenceValue rs => exact sim_pure ι _ _
  | listValue rs => exact sim_pure ι _ _
  | callRef a => exact sim_pure ι _ _
  | argView a => exact sim_pure ι _ _
  | pendingList cs => exact sim_pure ι _ _

omit hans hd in
theorem normalize_shift (σ : Site) : ∀ r : Result, (shiftResult σ r).normalize = shiftResult σ r.normalize
  | .sequenceValue rs => by
    have hm : (rs.map (shiftResult σ)).map Result.normalize = (rs.map Result.normalize).map (shiftResult σ) := by
      rw [List.map_map, List.map_map]
      exact List.map_congr_left (fun x hx => by
        have := List.sizeOf_lt_of_mem hx
        exact normalize_shift σ x)
    rw [shiftResult, shiftResults_eq_map]
    simp only [Result.normalize, hm]
    cases rs.map Result.normalize with
    | nil => rfl
    | cons x t =>
      cases t with
      | nil => rfl
      | cons y t => simp only [List.map_cons, shiftResult, shiftResults_eq_map]
  | .listValue rs => by
    have hm : (rs.map (shiftResult σ)).map Result.normalize = (rs.map Result.normalize).map (shiftResult σ) := by
      rw [List.map_map, List.map_map]
      exact List.map_congr_left (fun x hx => by
        have := List.sizeOf_lt_of_mem hx
        exact normalize_shift σ x)
    rw [shiftResult, shiftResults_eq_map]
    simp only [Result.normalize, hm, shiftResult, shiftResults_eq_map]
  | .atom _ => by simp only [shiftResult, Result.normalize]
  | .str _ => by simp only [shiftResult, Result.normalize]
  | .bool _ => by simp only [shiftResult, Result.normalize]
  | .callRef _ => by simp only [shiftResult, Result.normalize]
  | .argView _ => by simp only [shiftResult, Result.normalize]
  | .deferred _ => by simp only [shiftResult, Result.normalize]
  | .pendingList _ => by simp only [shiftResult, Result.normalize]
termination_by r => sizeOf r

omit hans hd in
theorem asBool?_shift (σ : Site) (r : Result) : (shiftResult σ r).asBool? = r.asBool? := by
  cases r with
  | sequenceValue rs =>
    have h := normalize_shift σ (.sequenceValue rs)
    rw [shiftResult] at h
    simp only [Result.asBool?, shiftResult, h]
    cases (Result.sequenceValue rs).normalize <;> rfl
  | _ => rfl

omit hans hd in
theorem verdict_shift (σ : Site) (r : Result) : LazyList.verdict (shiftResult σ r) = LazyList.verdict r := by
  unfold LazyList.verdict booleanRequiredMessage
  rw [asBool?_shift, operandDescription_shift]

omit hans hd in
theorem sim_verdict (r : Result) : Sim P ι id (LazyList.verdict r) (LazyList.verdict r) := by
  unfold LazyList.verdict
  cases r.asBool? with
  | some x => exact sim_pure ι id x
  | none => exact sim_error ι id _

/-- **Position discovery of a pending list** on the shifted candidates: each verdict cell demanded and each accepted
    position visited at its shifted address, the limit counted the same, the same stop. -/
theorem sim_discover (vp vo : Nat → EvalM Result)
    (hv : ∀ a, Sim P ι (shiftResult ι.site) (vp (ι.site.addr a)) (vo a)) :
    ∀ (cs : List (Nat × Nat)) (limit : Option Nat),
      Sim P ι (List.map (shiftResult ι.site))
        (LazyList.discover recp.demandNeedRecursive vp limit (shiftCandidates ι.site cs))
        (LazyList.discover reco.demandNeedRecursive vo limit cs)
  | [], limit => by
    show Sim P ι _ (LazyList.discover recp.demandNeedRecursive vp limit []) _
    rw [LazyList.discover, LazyList.discover]
    exact sim_pure ι _ []
  | (cell, verdictCell) :: rest, limit => by
    show Sim P ι _ (LazyList.discover recp.demandNeedRecursive vp limit
      ((ι.site.addr cell, ι.site.addr verdictCell) :: shiftCandidates ι.site rest)) _
    rw [LazyList.discover, LazyList.discover]
    by_cases hl : (limit == some 0) = true
    · simp only [hl, ↓reduceIte]
      exact sim_pure ι _ []
    · simp only [hl, Bool.false_eq_true, ↓reduceIte]
      refine (hans _ (hd verdictCell)).bind (fun r => ?_)
      show Sim P ι _ (LazyList.verdict (shiftResult ι.site r.1) >>= _) (LazyList.verdict r.1 >>= _)
      rw [verdict_shift]
      refine (sim_verdict ι r.1).bind (fun x => ?_)
      cases x with
      | true =>
        refine (hv cell).bind (fun item => ?_)
        refine (sim_discover vp vo hv rest _).bind (fun tail => ?_)
        exact sim_pure ι _ (item :: tail)
      | false => exact sim_discover vp vo hv rest limit

theorem sim_positions (limit : Option Nat) (cs : List (Nat × Nat)) :
    Sim P ι (List.map (shiftResult ι.site)) (LazyList.positions recp.demandNeedRecursive limit (shiftCandidates ι.site cs))
      (LazyList.positions reco.demandNeedRecursive limit cs) :=
  sim_discover ι hans hd _ _ (fun a => sim_pure ι _ (Result.deferred a)) cs limit

theorem sim_values (cs : List (Nat × Nat)) :
    Sim P ι (List.map (shiftResult ι.site)) (LazyList.values recp.demandNeedRecursive (shiftCandidates ι.site cs))
      (LazyList.values reco.demandNeedRecursive cs) :=
  sim_discover ι hans hd _ _ (fun a => sim_forcePosition ι hans hd (Result.deferred a)) cs none

omit hans hd in
theorem projectionItems_shift (σ : Site) (r : Result) :
    (shiftResult σ r).projectionItems = r.projectionItems.map (shiftResult σ) := by
  cases r with
  | sequenceValue rs => exact shiftResults_eq_map σ rs
  | listValue rs => exact shiftResults_eq_map σ rs
  | _ => rfl

theorem sim_discoveredPositions (limit : Option Nat) (v : Result) :
    Sim P ι (List.map (shiftResult ι.site)) (discoveredPositions recp.demandNeedRecursive limit (shiftResult ι.site v))
      (discoveredPositions reco.demandNeedRecursive limit v) := by
  cases v with
  | pendingList cs => exact sim_positions ι hans hd limit cs
  | _ => exact sim_pure_eq ι (projectionItems_shift ι.site _)

omit hans hd in
/-- A loop of simulating steps (`List.mapM`'s accumulator loop) over the images of production's elements. -/
theorem sim_mapM_loop {α β γ δ : Type} {f : γ → δ} (h : α → β) (gp : β → EvalM δ) (go : α → EvalM γ)
    (hstep : ∀ x, Sim P ι f (gp (h x)) (go x)) :
    ∀ (xs : List α) (acc : List γ),
      Sim P ι (List.map f) (List.mapM.loop gp (xs.map h) (acc.map f)) (List.mapM.loop go xs acc)
  | [], acc => by
    show Sim P ι (List.map f) (pure (acc.map f).reverse) (pure acc.reverse)
    rw [← List.map_reverse]
    exact sim_pure ι _ _
  | x :: xs, acc => by
    show Sim P ι (List.map f) (gp (h x) >>= fun b => List.mapM.loop gp (xs.map h) (b :: acc.map f))
      (go x >>= fun b => List.mapM.loop go xs (b :: acc))
    exact (hstep x).bind fun b => sim_mapM_loop h gp go hstep xs (b :: acc)

theorem sim_forceLevel (v : Result) :
    Sim P ι (shiftResult ι.site) (forceLevel recp.demandNeedRecursive (shiftResult ι.site v))
      (forceLevel reco.demandNeedRecursive v) := by
  cases v with
  | listValue items =>
    show Sim P ι _ (Result.listValue <$> (shiftResults ι.site items).mapM (forcePosition recp.demandNeedRecursive)) _
    rw [shiftResults_eq_map]
    refine (sim_mapM_loop ι (shiftResult ι.site) _ _ (fun x => sim_forcePosition ι hans hd x) items []).map
      (fun rs => ?_)
    rw [shiftResult, shiftResults_eq_map]
  | pendingList cs => exact (sim_values ι hans hd cs).map (fun rs => by rw [shiftResult, shiftResults_eq_map])
  | _ => exact sim_pure ι _ _

/-- **The one-level collection view the ordinary binding reads** (`collectionPositions`): a position builtin's
    discovered positions, a strict builtin's forced level, each read at the shifted cells. -/
theorem sim_collectionPositions (b : Builtin) (v : Result) :
    Sim P ι (List.map (shiftResult ι.site)) (collectionPositions recp.demandNeedRecursive b (shiftResult ι.site v))
      (collectionPositions reco.demandNeedRecursive b v) := by
  unfold collectionPositions
  cases b.readsPositions
  · simp only [Bool.false_eq_true, ↓reduceIte]
    exact (sim_forceLevel ι hans hd v).map (fun r => projectionItems_shift ι.site r)
  · simp only [↓reduceIte]
    exact sim_discoveredPositions ι hans hd _ v

end Steps

/-- The plan-side prepared input of a production-side one: its items shifted, its numeric projection kept. -/
def shiftInput (σ : Site) (input : PreparedSequenceBuiltinInput) : PreparedSequenceBuiltinInput :=
  { input with items := input.items.map (shiftResult σ) }

theorem describeSequenceItem_shift (σ : Site) (r : Result) :
    describeSequenceItem (shiftResult σ r) = describeSequenceItem r := by
  cases r with
  | sequenceValue rs => cases rs <;> rfl
  | listValue rs => cases rs <;> rfl
  | _ => rfl

section Input

variable {P : EvalState → Prop} (ι : Insertion)

theorem sim_collectSingleAtomicNumbers (b : Builtin) :
    ∀ (index : Nat) (items : List Result),
      Sim P ι id (collectSingleAtomicNumbers b index (items.map (shiftResult ι.site)))
        (collectSingleAtomicNumbers b index items)
  | _, [] => by
    rw [List.map_nil, collectSingleAtomicNumbers]
    exact sim_pure ι id []
  | index, item :: rest => by
    rw [List.map_cons, collectSingleAtomicNumbers, collectSingleAtomicNumbers, singleAtomicNumber?_shift]
    cases Result.singleAtomicNumber? item with
    | some n =>
      exact (sim_collectSingleAtomicNumbers b (index + 1) rest).bind (fun tail => sim_pure ι id (n :: tail))
    | none =>
      dsimp only
      rw [show numericSequenceItemErrorContext b index (shiftResult ι.site item) =
        numericSequenceItemErrorContext b index item by
          unfold numericSequenceItemErrorContext; rw [describeSequenceItem_shift]]
      exact sim_error ι id _

/-- **The prepared input** over shifted items: the same empty-collection refusal, the same numeric refusal at the
    same index, and the shifted items with the same numeric projection. -/
theorem sim_prepareInput (b : Builtin) (metadata : SequenceBuiltinMetadata) (items : List Result) :
    Sim P ι (shiftInput ι.site) (prepareSequenceBuiltinInput b metadata { items := items.map (shiftResult ι.site) })
      (prepareSequenceBuiltinInput b metadata { items := items }) := by
  unfold prepareSequenceBuiltinInput applySequenceBuiltinEmptyPolicy
  have hlen : ({ items := items.map (shiftResult ι.site) } : CollectedSequenceBuiltinInput).totalItemCount =
      ({ items := items } : CollectedSequenceBuiltinInput).totalItemCount := List.length_map _
  refine SimOn.bind (f := fun c : CollectedSequenceBuiltinInput => ({ items := c.items.map (shiftResult ι.site) } :
    CollectedSequenceBuiltinInput)) ?_ (fun c => ?_)
  · cases metadata.emptyPolicy with
    | allowEmpty => exact sim_pure ι _ ({ items := items } : CollectedSequenceBuiltinInput)
    | requireAnyItem =>
      dsimp only
      rw [hlen]
      split
      · exact sim_error ι _ _
      · exact sim_pure ι _ ({ items := items } : CollectedSequenceBuiltinInput)
    | requireSelectablePosition =>
      dsimp only
      rw [hlen]
      split
      · exact sim_error ι _ _
      · exact sim_pure ι _ ({ items := items } : CollectedSequenceBuiltinInput)
  · cases metadata.itemShapeConstraint with
    | any => exact sim_pure ι (shiftInput ι.site) { items := c.items, numericItems? := none }
    | singleNumeric =>
      dsimp only
      exact (sim_collectSingleAtomicNumbers ι b 0 c.items).bind
        (fun ns => sim_pure ι (shiftInput ι.site) { items := c.items, numericItems? := some ns })

end Input

/-! ## 5. The binder: every exit

`EvalBody.bindSequenceBuiltinArguments` elaborates with its continuation inlined in every branch. Once the arity gate
passes it IS the retained-collector probe (`probeOf`) followed, on a hit, by the controls and the retained slice, and
on a miss by the collection demand and the three other exits (`afterProbe`, its source text verbatim): `body_eq`,
closed by unfolding the model. -/

/-- The binder after the probe missed (its source text from the collection demand on). -/
def afterProbe (rec : EvalRec) (b : Builtin) (metadata : SequenceBuiltinMetadata) (ctx : EvalCtx) (env : ValEnv)
    (collectionItem : CallableCallItem) (controlItems : List CallableCallItem) : EvalM BoundSequenceBuiltinArguments := do
  let collectionItem <- rec.demandSequenceBuiltinCallItemValue collectionItem ctx env
  let collectionValue <-
    match collectionItem.value? with
    | some value => pure value
    | none =>
        match sequenceBuiltinValueDemandError? collectionItem with
        | some err => .error err
        | none => .error Error.badArity
  if let .argView a := collectionValue then
    if b.readsArgumentView then
      return .argumentView a
    else
      .error (Error.typeMismatch (argumentViewUnsupportedMessage (builtinDisplayName b)))
  if let some candidates := pendingStageCandidates? b collectionValue then
    let suffixArgs <- EvalBody.bindSequenceBuiltinArguments.prepareControls rec b ctx env metadata.suffixArgs controlItems
    return .pendingCandidates candidates suffixArgs
  let collectionValues <- collectionPositions rec.demandNeedRecursive b collectionValue
  let collected : CollectedSequenceBuiltinInput := { items := collectionValues }
  let preparedInput <- prepareSequenceBuiltinInput b metadata collected
  let suffixArgs <- EvalBody.bindSequenceBuiltinArguments.prepareControls rec b ctx env metadata.suffixArgs controlItems
  pure (.ordinary preparedInput suffixArgs)

/-- The binder's retained-collector probe: only a builtin that observes a retained collector probes, and only a
    collection item with a cell. -/
def probeOf (rec : EvalRec) (b : Builtin) (collectionItem : CallableCallItem) : EvalM (Option (List Nat)) :=
  if b.readsRetainedCollector then
    match collectionItem.need? with
    | some address => EvalBody.retainedSliceAt? rec address
    | none => pure none
  else pure none

/-- **The binder, restated** once the arity gate passes: the probe, then the retained slice or the rest. -/
theorem body_eq (rec : EvalRec) (b : Builtin) (metadata : SequenceBuiltinMetadata)
    (args : List ResolvedArgumentAlgorithm) (ctx : EvalCtx) (env : ValEnv) (ci : CallableCallItem)
    (rest : List CallableCallItem) (hitems : collectSequenceCallableCallItems args = ci :: rest)
    (harity : rest.length = metadata.suffixArgs.length) :
    EvalBody.bindSequenceBuiltinArguments rec b metadata args ctx env =
      (probeOf rec b ci >>= fun o => match o with
        | some slice =>
          EvalBody.bindSequenceBuiltinArguments.prepareControls rec b ctx env metadata.suffixArgs rest >>=
            fun suffixArgs => pure (.retainedSlice slice suffixArgs)
        | none => afterProbe rec b metadata ctx env ci rest) := by
  have hlen : ((ci :: rest).length != 1 + metadata.suffixArgs.length) = false := by
    simp [harity, Nat.add_comm]
  unfold EvalBody.bindSequenceBuiltinArguments probeOf
  simp only [hitems, hlen, Bool.false_eq_true, ↓reduceIte]
  cases b.readsRetainedCollector <;> cases ci.need? <;> simp only [Bool.false_eq_true, ↓reduceIte, EvalM.pure_bind]
  · rfl
  · rfl
  · rfl
  · congr 1
    funext o
    cases o <;> rfl

/-- **The arity refusal**: a supply of the wrong cardinality is refused before anything is read or demanded. -/
theorem body_arity (rec : EvalRec) (b : Builtin) (metadata : SequenceBuiltinMetadata)
    (args : List ResolvedArgumentAlgorithm) (ctx : EvalCtx) (env : ValEnv)
    (h : (collectSequenceCallableCallItems args).length ≠ 1 + metadata.suffixArgs.length) :
    EvalBody.bindSequenceBuiltinArguments rec b metadata args ctx env =
      EvalM.error (Error.arityMismatch (1 + metadata.suffixArgs.length) (collectSequenceCallableCallItems args).length) := by
  have hne : ((collectSequenceCallableCallItems args).length != 1 + metadata.suffixArgs.length) = true := by
    simp [h]
  unfold EvalBody.bindSequenceBuiltinArguments
  simp only [hne, ↓reduceIte]
  exact error_bind _ _

/-- The requests the binder can make for the call `bindSequenceBuiltinArguments b metadata args ctx env`: the
    collection demand and each strictly demanded control, every cell read of the ordinary preparation, and — for a
    builtin that probes for a retained collector — the probe's static reference reads from every context. -/
def BinderCalls (Q : EvalCall → Prop) (b : Builtin) (metadata : SequenceBuiltinMetadata)
    (args : List ResolvedArgumentAlgorithm) (ctx : EvalCtx) (env : ValEnv) : Prop :=
  (∀ ci rest, collectSequenceCallableCallItems args = ci :: rest →
    Q (.demandSequenceBuiltinCallItemValue ci ctx env) ∧
      CoversControlDemands (fun x => Q (.demandSequenceBuiltinCallItemValue x ctx env)) metadata.suffixArgs rest) ∧
  (∀ a, Q (.demandNeedRecursive a)) ∧
  (b.readsRetainedCollector = true → ∀ caller, ProbeCalls Q caller)

/-- **THE PROBE'S STATE PREMISE at the binder**: for a builtin that probes, production's walk from the collection
    item's cell is fuel-stable for `k` more fuel (`FuelStable`). Vacuous for every other builtin and for an item
    without a cell. -/
def ProbeFuel (rec : EvalRec) (b : Builtin) (args : List ResolvedArgumentAlgorithm) (k : Nat) (s : EvalState) : Prop :=
  ∀ ci rest a, collectSequenceCallableCallItems args = ci :: rest → b.readsRetainedCollector = true →
    ci.need? = some a → FuelStable rec k a s

section Binder

variable {Q : EvalCall → Prop} {P : EvalState → Prop} (ι : Insertion) {recp reco : EvalRec}
  (hans : Answers Q P ι recp reco)
include hans

/-- The binder after a value is in hand, for a value that is no argument view: a pending list a stage keeps, or the
    ordinary preparation. -/
theorem sim_afterValue (hd : ∀ a, Q (.demandNeedRecursive a)) (b : Builtin) (metadata : SequenceBuiltinMetadata)
    (ctx : EvalCtx) (env : ValEnv) (rest : List CallableCallItem)
    (hQc : CoversControlDemands (fun x => Q (.demandSequenceBuiltinCallItemValue x ctx env)) metadata.suffixArgs rest)
    (v : Result) :
    Sim P ι (shiftBound ι.site)
      (match pendingStageCandidates? b (shiftResult ι.site v) with
        | some candidates => do
          let suffixArgs ← EvalBody.bindSequenceBuiltinArguments.prepareControls recp b (shiftCtx ι.site ctx)
            (shiftValEnv ι.site env) metadata.suffixArgs (rest.map (shiftItem ι.site))
          pure (BoundSequenceBuiltinArguments.pendingCandidates candidates suffixArgs)
        | _ => do
          let collectionValues ← collectionPositions recp.demandNeedRecursive b (shiftResult ι.site v)
          let preparedInput ← prepareSequenceBuiltinInput b metadata { items := collectionValues }
          let suffixArgs ← EvalBody.bindSequenceBuiltinArguments.prepareControls recp b (shiftCtx ι.site ctx)
            (shiftValEnv ι.site env) metadata.suffixArgs (rest.map (shiftItem ι.site))
          pure (BoundSequenceBuiltinArguments.ordinary preparedInput suffixArgs))
      (match pendingStageCandidates? b v with
        | some candidates => do
          let suffixArgs ← EvalBody.bindSequenceBuiltinArguments.prepareControls reco b ctx env metadata.suffixArgs rest
          pure (BoundSequenceBuiltinArguments.pendingCandidates candidates suffixArgs)
        | _ => do
          let collectionValues ← collectionPositions reco.demandNeedRecursive b v
          let preparedInput ← prepareSequenceBuiltinInput b metadata { items := collectionValues }
          let suffixArgs ← EvalBody.bindSequenceBuiltinArguments.prepareControls reco b ctx env metadata.suffixArgs rest
          pure (BoundSequenceBuiltinArguments.ordinary preparedInput suffixArgs)) := by
  rw [pendingStageCandidates?_shift]
  cases pendingStageCandidates? b v with
  | some cs =>
    exact (sim_prepareControls ι hans b ctx env _ _ hQc).bind
      (fun controls => sim_pure ι (shiftBound ι.site) (.pendingCandidates cs controls))
  | none =>
    exact (sim_collectionPositions ι hans hd b v).bind (fun items =>
      (sim_prepareInput ι b metadata items).bind (fun input =>
        (sim_prepareControls ι hans b ctx env _ _ hQc).bind (fun controls =>
          sim_pure ι (shiftBound ι.site) (.ordinary input controls))))

/-- **The binder after a probe miss** (`afterProbe`), every exit: the collection demand (its failure or incomplete
    run on both sides), a missing value's refusal, an argument view (bound, or refused by a builtin that reads none),
    a pending list a stage keeps, and the ordinary preparation. -/
theorem sim_afterProbe (hd : ∀ a, Q (.demandNeedRecursive a)) (b : Builtin) (metadata : SequenceBuiltinMetadata)
    (ctx : EvalCtx) (env : ValEnv) (ci : CallableCallItem) (rest : List CallableCallItem)
    (hQ : Q (.demandSequenceBuiltinCallItemValue ci ctx env))
    (hQc : CoversControlDemands (fun x => Q (.demandSequenceBuiltinCallItemValue x ctx env)) metadata.suffixArgs rest) :
    Sim P ι (shiftBound ι.site)
      (afterProbe recp b metadata (shiftCtx ι.site ctx) (shiftValEnv ι.site env) (shiftItem ι.site ci)
        (rest.map (shiftItem ι.site)))
      (afterProbe reco b metadata ctx env ci rest) := by
  unfold afterProbe
  refine (sim_demandItem ι hans ci ctx env hQ).bind (fun item => ?_)
  have hv : (shiftItem ι.site item).value? = item.value?.map (shiftResult ι.site) := rfl
  rw [hv, sequenceBuiltinValueDemandError?_shift]
  cases item.value? with
  | none =>
    dsimp only [Option.map]
    cases sequenceBuiltinValueDemandError? item with
    | none => rw [error_bind, error_bind]; exact sim_error ι _ _
    | some err => rw [error_bind, error_bind]; exact sim_error ι _ _
  | some v =>
    dsimp only [Option.map]
    simp only [EvalM.pure_bind]
    have hafter := sim_afterValue ι hans hd b metadata ctx env rest hQc
    cases v with
    | argView a =>
      rw [show shiftResult ι.site (.argView a) = .argView (ι.site.addr a) from rfl]
      dsimp only
      cases b.readsArgumentView
      · simp only [Bool.false_eq_true, ↓reduceIte]
        rw [error_bind, error_bind]
        exact sim_error ι _ _
      · simp only [↓reduceIte]
        exact sim_pure ι (shiftBound ι.site) (.argumentView a)
    | atom n => exact hafter (.atom n)
    | str t => exact hafter (.str t)
    | bool x => exact hafter (.bool x)
    | sequenceValue rs => exact hafter (.sequenceValue rs)
    | listValue rs => exact hafter (.listValue rs)
    | callRef c => exact hafter (.callRef c)
    | deferred c => exact hafter (.deferred c)
    | pendingList cs => exact hafter (.pendingList cs)

end Binder

/-! ### The probe, exactly

The plan side's probe is fuelled by ITS heap, `ι.cells.length` cells larger. Its exact production counterpart is
therefore production's walk with that much more fuel (`retainedSliceWith`), which is production's probe exactly at
the states where the walk is `FuelStable`. -/

/-- Production's probe with `k` more fuel than its heap's size: `retainedSliceAt?` at `k = 0`. -/
def retainedSliceWith (rec : EvalRec) (k address : Nat) : EvalM (Option (List Nat)) := do
  EvalBody.retainedCellSlice? rec ((← get).needs.size + k) address

theorem retainedSliceWith_zero (rec : EvalRec) (address : Nat) :
    retainedSliceWith rec 0 address = EvalBody.retainedSliceAt? rec address := rfl

/-- `FuelStable` is exactly the agreement of the two fuels' runs. -/
theorem retainedSliceWith_run {rec : EvalRec} {k a : Nat} {s : EvalState} :
    (retainedSliceWith rec k a).runState s = (EvalBody.retainedSliceAt? rec a).runState s ↔ FuelStable rec k a s :=
  Iff.rfl

/-- The binder's probe with `k` more fuel: `probeOf` at `k = 0`. -/
def probeWith (rec : EvalRec) (k : Nat) (b : Builtin) (collectionItem : CallableCallItem) :
    EvalM (Option (List Nat)) :=
  if b.readsRetainedCollector then
    match collectionItem.need? with
    | some address => retainedSliceWith rec k address
    | none => pure none
  else pure none

theorem probeWith_zero (rec : EvalRec) (b : Builtin) (ci : CallableCallItem) : probeWith rec 0 b ci = probeOf rec b ci :=
  rfl

/-- The binder after its probe: a hit binds the retained slice after the controls, a miss runs `afterProbe`. -/
def binderTail (rec : EvalRec) (b : Builtin) (metadata : SequenceBuiltinMetadata) (ctx : EvalCtx) (env : ValEnv)
    (ci : CallableCallItem) (rest : List CallableCallItem) : Option (List Nat) → EvalM BoundSequenceBuiltinArguments
  | some slice =>
    EvalBody.bindSequenceBuiltinArguments.prepareControls rec b ctx env metadata.suffixArgs rest >>=
      fun suffixArgs => pure (.retainedSlice slice suffixArgs)
  | none => afterProbe rec b metadata ctx env ci rest

theorem body_eq_tail (rec : EvalRec) (b : Builtin) (metadata : SequenceBuiltinMetadata)
    (args : List ResolvedArgumentAlgorithm) (ctx : EvalCtx) (env : ValEnv) (ci : CallableCallItem)
    (rest : List CallableCallItem) (hitems : collectSequenceCallableCallItems args = ci :: rest)
    (harity : rest.length = metadata.suffixArgs.length) :
    EvalBody.bindSequenceBuiltinArguments rec b metadata args ctx env =
      (probeOf rec b ci >>= binderTail rec b metadata ctx env ci rest) := by
  rw [body_eq rec b metadata args ctx env ci rest hitems harity]
  congr 1

/-- A simulation transfers along production runs that agree on the domain. -/
theorem SimOn.run_congr {α β : Type} {D P : EvalState → Prop} {ι : Insertion} {f : α → β} {mp : EvalM β}
    {mo mo' : EvalM α} (h : SimOn D P ι f mp mo') (he : ∀ s, D s → mo.runState s = mo'.runState s) :
    SimOn D P ι f mp mo :=
  ⟨fun s hs => by rw [he s hs]; exact h.1 s hs, fun s hs hne => by rw [he s hs] at hne ⊢; exact h.2 s hs hne⟩

section Exact

variable {Q : EvalCall → Prop} {P : EvalState → Prop} (ι : Insertion) {recp reco : EvalRec}
  (hans : Answers Q P ι recp reco) (hb : ∀ s, P s → ι.base ≤ s.needs.size)
include hans hb

/-- **THE PROBE, EXACTLY**: with no fuel premise, the plan side's probe of the shifted cell is production's walk
    given the inserted cells' count more fuel, its slice shifted. -/
theorem sim_retainedSliceWith (hci : CellInputsBlind P)
    (hQ : ∀ caller, ProbeCalls Q caller) (address : Nat) :
    Sim P ι (Option.map (List.map ι.site.addr)) (EvalBody.retainedSliceAt? recp (ι.site.addr address))
      (retainedSliceWith reco ι.cells.length address) := by
  unfold EvalBody.retainedSliceAt? retainedSliceWith
  refine sim_get ι (fun s hs => ?_)
  rw [embed_needs_size ι s (hb s hs)]
  exact (sim_retainedCellSlice ι hans hci hQ hb _ address).mono (fun t ht => ht ▸ hs)

/-- **THE BINDER, EXACTLY** (arity passed): with no fuel premise, the plan side's binder on the shifted call is
    production's binder whose probe is given the inserted cells' count more fuel, its binding shifted — the retained
    slice, the argument view, the pending list, the ordinary preparation and every failure, with an incomplete run
    on exactly one side never. -/
theorem sim_body_exact (hd : ∀ a, Q (.demandNeedRecursive a)) (b : Builtin) (metadata : SequenceBuiltinMetadata)
    (args : List ResolvedArgumentAlgorithm) (ctx : EvalCtx) (env : ValEnv) (ci : CallableCallItem)
    (rest : List CallableCallItem) (hitems : collectSequenceCallableCallItems args = ci :: rest)
    (harity : rest.length = metadata.suffixArgs.length)
    (hQ : Q (.demandSequenceBuiltinCallItemValue ci ctx env))
    (hQc : CoversControlDemands (fun x => Q (.demandSequenceBuiltinCallItemValue x ctx env)) metadata.suffixArgs rest)
    (hprobe : b.readsRetainedCollector = true →
      CellInputsBlind P ∧ ∀ caller, ProbeCalls Q caller) :
    Sim P ι (shiftBound ι.site)
      (EvalBody.bindSequenceBuiltinArguments recp b metadata (args.map (shiftArgument ι.site)) (shiftCtx ι.site ctx)
        (shiftValEnv ι.site env))
      (probeWith reco ι.cells.length b ci >>= binderTail reco b metadata ctx env ci rest) := by
  have hitems' : collectSequenceCallableCallItems (args.map (shiftArgument ι.site)) =
      shiftItem ι.site ci :: rest.map (shiftItem ι.site) := by
    rw [collectSequenceCallableCallItems_shift, hitems]; rfl
  have harity' : (rest.map (shiftItem ι.site)).length = metadata.suffixArgs.length := by
    rw [List.length_map]; exact harity
  rw [body_eq_tail recp b metadata _ _ _ _ _ hitems' harity']
  refine SimOn.bind (f := Option.map (List.map ι.site.addr)) ?_ (fun o => ?_)
  · unfold probeOf probeWith
    have hn : (shiftItem ι.site ci).need? = ci.need?.map ι.site.addr := rfl
    rw [hn]
    cases hr : b.readsRetainedCollector
    · exact sim_pure ι _ none
    · obtain ⟨hci, hQp⟩ := hprobe hr
      cases ci.need? with
      | none => exact sim_pure ι _ none
      | some a => exact sim_retainedSliceWith ι hans hb hci hQp a
  · cases o with
    | none => exact sim_afterProbe ι hans hd b metadata ctx env ci rest hQ hQc
    | some slice =>
      exact (sim_prepareControls ι hans b ctx env _ _ hQc).bind
        (fun controls => sim_pure ι (shiftBound ι.site) (.retainedSlice slice controls))

end Exact

/-- At a fuel-stable state the probe with more fuel IS the probe. -/
theorem probeWith_run (rec : EvalRec) (k : Nat) (b : Builtin) (args : List ResolvedArgumentAlgorithm)
    (ci : CallableCallItem) (rest : List CallableCallItem) (hitems : collectSequenceCallableCallItems args = ci :: rest)
    (s : EvalState) (h : ProbeFuel rec b args k s) :
    (probeWith rec k b ci).runState s = (probeOf rec b ci).runState s := by
  unfold probeWith probeOf
  cases hr : b.readsRetainedCollector
  · rfl
  · cases hn : ci.need? with
    | none => rfl
    | some a => exact h ci rest a hitems hr hn

/-- **The arity refusal on both sides**: the shifted call supplies as many items. -/
theorem sim_body_arity {P : EvalState → Prop} (ι : Insertion) {recp reco : EvalRec} (b : Builtin)
    (metadata : SequenceBuiltinMetadata) (args : List ResolvedArgumentAlgorithm) (ctx : EvalCtx) (env : ValEnv)
    (h : (collectSequenceCallableCallItems args).length ≠ 1 + metadata.suffixArgs.length) :
    Sim P ι (shiftBound ι.site)
      (EvalBody.bindSequenceBuiltinArguments recp b metadata (args.map (shiftArgument ι.site)) (shiftCtx ι.site ctx)
        (shiftValEnv ι.site env))
      (EvalBody.bindSequenceBuiltinArguments reco b metadata args ctx env) := by
  have hlen : (collectSequenceCallableCallItems (args.map (shiftArgument ι.site))).length =
      (collectSequenceCallableCallItems args).length := by
    rw [collectSequenceCallableCallItems_shift, List.length_map]
  rw [body_arity reco b metadata args ctx env h, body_arity recp b metadata _ _ _ (by rw [hlen]; exact h), hlen]
  exact sim_error ι _ _

section Premised

variable {Q : EvalCall → Prop} {P : EvalState → Prop} (ι : Insertion) {recp reco : EvalRec}
  (hans : Answers Q P ι recp reco) (hb : ∀ s, P s → ι.base ≤ s.needs.size)
include hans hb

/-- **THE BINDER, EVERY EXIT**, from the states of `P` where the probe is fuel-stable (`ProbeFuel`, vacuous for a
    builtin that does not probe): the plan side's binder on the shifted call is production's binder with its
    binding shifted, completion agreeing in both directions. -/
theorem sim_body (b : Builtin) (metadata : SequenceBuiltinMetadata) (args : List ResolvedArgumentAlgorithm)
    (ctx : EvalCtx) (env : ValEnv) (hcalls : BinderCalls Q b metadata args ctx env)
    (hprobe : b.readsRetainedCollector = true → CellInputsBlind P) :
    SimOn (fun s => P s ∧ ProbeFuel reco b args ι.cells.length s) P ι (shiftBound ι.site)
      (EvalBody.bindSequenceBuiltinArguments recp b metadata (args.map (shiftArgument ι.site)) (shiftCtx ι.site ctx)
        (shiftValEnv ι.site env))
      (EvalBody.bindSequenceBuiltinArguments reco b metadata args ctx env) := by
  obtain ⟨hdem, hd, hpc⟩ := hcalls
  by_cases harity : (collectSequenceCallableCallItems args).length = 1 + metadata.suffixArgs.length
  · cases hitems : collectSequenceCallableCallItems args with
    | nil => rw [hitems, List.length_nil] at harity; omega
    | cons ci rest =>
      rw [hitems, List.length_cons] at harity
      have harity' : rest.length = metadata.suffixArgs.length := by omega
      obtain ⟨hQ, hQc⟩ := hdem ci rest hitems
      have hexact := sim_body_exact ι hans hb hd b metadata args ctx env ci rest hitems harity' hQ hQc
        (fun hr => ⟨hprobe hr, hpc hr⟩)
      refine (hexact.mono (fun s hs => hs.1)).run_congr (fun s hs => ?_)
      rw [body_eq_tail reco b metadata args ctx env ci rest hitems harity', EvalM.bind_runState,
        EvalM.bind_runState, probeWith_run reco _ b args ci rest hitems s hs.2]
  · exact (sim_body_arity ι b metadata args ctx env harity).mono (fun s hs => hs.1)

end Premised

/-! ### The fragment of `BodyInserted` at the binder -/

/-- Arity is checked before the probe or any demand. A refused call therefore imposes no request,
    fuel, insertion-base or preservation premise on the entry domain. -/
theorem bind_bodyInsertedAt_badArity (Q : EvalCall → Prop) (P : EvalState → Prop) (base count plan : Nat)
    (b : Builtin) (metadata : SequenceBuiltinMetadata) (args : List ResolvedArgumentAlgorithm) (ctx : EvalCtx)
    (env : ValEnv) (h : (collectSequenceCallableCallItems args).length ≠ 1 + metadata.suffixArgs.length) :
    BodyInsertedAt Q P base count plan (.bindSequenceBuiltinArguments b metadata args ctx env) (fun _ _ => True) := by
  intro ι _ _ _ recp reco _ _ s hs
  exact (sim_body_arity ι (recp := recp) (reco := reco) b metadata args ctx env h (P := P)).1 s hs.1

/-- **THE BINDER'S FRAGMENT OF `BodyInserted`** (`HeapInsertionPendingStages.BodyInsertedAt`) at every call
    `bindSequenceBuiltinArguments b metadata args ctx env`: from the states of `P` where production's probe is
    fuel-stable for the inserted cells' count. The premises: the call's requests lie in the domain
    (`BinderCalls`), `P` places the insertion site within the heap, and — only for a builtin that probes — `P` does
    not constrain the input records. -/
theorem bind_bodyInsertedAt (Q : EvalCall → Prop) (P : EvalState → Prop) (base count plan : Nat) (b : Builtin)
    (metadata : SequenceBuiltinMetadata) (args : List ResolvedArgumentAlgorithm) (ctx : EvalCtx) (env : ValEnv)
    (hcalls : BinderCalls Q b metadata args ctx env) (hb : ∀ s, P s → base ≤ s.needs.size)
    (hprobe : b.readsRetainedCollector = true → CellInputsBlind P) :
    BodyInsertedAt Q P base count plan (.bindSequenceBuiltinArguments b metadata args ctx env)
      (fun reco s => ProbeFuel reco b args count s) := by
  intro ι hbase hc _ recp reco hkeep hrec
  subst hbase hc
  exact (sim_body ι (answers_of hkeep hrec) hb b metadata args ctx env hcalls hprobe).1

/-- **A builtin that does not probe**: the binder's fragment holds from EVERY state of `P`. -/
theorem bind_bodyInsertedAt_noProbe (Q : EvalCall → Prop) (P : EvalState → Prop) (base count plan : Nat)
    (b : Builtin) (metadata : SequenceBuiltinMetadata) (args : List ResolvedArgumentAlgorithm) (ctx : EvalCtx)
    (env : ValEnv) (hcalls : BinderCalls Q b metadata args ctx env) (hb : ∀ s, P s → base ≤ s.needs.size)
    (hr : b.readsRetainedCollector = false) :
    BodyInsertedAt Q P base count plan (.bindSequenceBuiltinArguments b metadata args ctx env) (fun _ _ => True) := by
  intro ι hbase hc hp recp reco hkeep hrec s hs
  exact bind_bodyInsertedAt Q P base count plan b metadata args ctx env hcalls hb
    (fun h => absurd (h.symm.trans hr) Bool.noConfusion) ι hbase hc hp recp reco hkeep hrec s
    ⟨hs.1, fun _ _ _ _ h => absurd (h.symm.trans hr) Bool.noConfusion⟩

/-- Every probing walk of the binder ENDS within the heap's size (`Settles`). -/
def ProbeSettles (rec : EvalRec) (b : Builtin) (args : List ResolvedArgumentAlgorithm) (s : EvalState) : Prop :=
  ∀ ci rest a, collectSequenceCallableCallItems args = ci :: rest → b.readsRetainedCollector = true →
    ci.need? = some a → ∃ n, n ≤ s.needs.size ∧ Settles rec n a s

theorem probeFuel_of_settles {rec : EvalRec} {b : Builtin} {args : List ResolvedArgumentAlgorithm} {s : EvalState}
    (h : ProbeSettles rec b args s) (k : Nat) : ProbeFuel rec b args k s := fun ci rest a hi hr hn => by
  obtain ⟨n, hn', hs⟩ := h ci rest a hi hr hn
  exact fuelStable_of_settles hs hn' k

/-- **The sufficient form**: the binder's fragment from the states where every probing walk settles. -/
theorem bind_bodyInsertedAt_settles (Q : EvalCall → Prop) (P : EvalState → Prop) (base count plan : Nat)
    (b : Builtin) (metadata : SequenceBuiltinMetadata) (args : List ResolvedArgumentAlgorithm) (ctx : EvalCtx)
    (env : ValEnv) (hcalls : BinderCalls Q b metadata args ctx env) (hb : ∀ s, P s → base ≤ s.needs.size)
    (hprobe : b.readsRetainedCollector = true → CellInputsBlind P) :
    BodyInsertedAt Q P base count plan (.bindSequenceBuiltinArguments b metadata args ctx env)
      (fun reco s => ProbeSettles reco b args s) := by
  intro ι hbase hc hp recp reco hkeep hrec s hs
  exact bind_bodyInsertedAt Q P base count plan b metadata args ctx env hcalls hb hprobe ι hbase hc hp recp reco
    hkeep hrec s ⟨hs.1, probeFuel_of_settles hs.2 count⟩

end KatLang.HeapInsertionBinderExits
