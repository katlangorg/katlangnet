import KatLangArityLaws.PlanAlgorithmBridge
import KatLangArityLaws.IterationItemsErasure

open KatLang KatLang.CallPlan KatLang.EvaluatorCore

/-!
# A bound pending list's candidates under the heap insertion (ledger E-18.11, E-33)

The plan side of the `.Algorithm` bridge runs every call SHIFTED past the cells it inserts
(`HeapInsertionCalls`). The pending-list alternative of a collection binding holds the candidates
of the pending-list VALUE the binder read (`pendingStageCandidates?`): each a POSITION cell and the
VERDICT cell that decides it. `shiftResult` shifts both cells of every candidate of that value
(`HeapInsertion.shiftResult_pendingList`); by the owner decision of 2026-12-03 `shiftBound`
shifts the bound candidates by the same map (`shiftCandidates`), keeping each pair and the
candidates' order, and shifts the controls as before. This module proves that this is the plan-side
binding, and what the historical table `historicalShiftBound`, which kept the candidates, gets
wrong:

* § 1 THE CANDIDATE MAP keeps the order and the pairing (`shiftCandidates_getElem?`). A site moves a
  candidate list exactly when it inserts cells and a candidate cell is at or above its base
  (`shiftCandidates_eq_self_iff`); candidates inside a heap the size of the base stay
  (`shiftCandidates_valid`).
* § 2 THE TWO TABLES agree except on a pending binding whose candidates the site moves
  (`shiftBound_eq_historicalShiftBound_iff`), so on every binding valid at the insertion base
  (`shiftBound_eq_historicalShiftBound_of_valid`).
* § 3 SHIFTING BEFORE BINDING AND SHIFTING THE BOUND CANDIDATES AFTERWARDS AGREE. The binder's
  decision commutes with the value shift for every builtin and value (`pendingStageCandidates?_shift`,
  `pending_binding_commutes`). Under the binder's ACTUAL premises for the pending alternative — the
  arity gate passed, the retained-collector probe missed (`ProbeMisses`), the collection demand
  completed with a pending-list value the builtin keeps pending, the controls prepared — the binder
  body (`EvalBody.bindSequenceBuiltinArguments`) run on the shifted call, whose own requests are
  answered with the shifts of production's answers, binds the current shift of production's binding
  (`bind_pending_shift`), and never the historical one when a candidate moves
  (`bind_pending_historical_ne`).
* § 4 CONTROL PREPARATION commutes with the shift (`prepareSequenceBuiltinSuffixArgItem_shift`,
  `prepareControls_shift`), from the plan-side answers to the control demands.
* § 5 THE PER-BODY OBLIGATION AT THE PENDING EXIT. From the premises `PlanAlgorithmBridge.BodySimulates`
  gives a body at an insertion — every recursive answer of the call domain keeps `P` and simulates with
  its result shifted by `shiftRet` — every production run of the binder that completes through its
  pending exit satisfies the equation of `PlanAlgorithmBridge.BodyInserted` for its call
  (`bind_pending_inserted`, `bindStep_pending_simulates`), given that the retained-collector probe
  misses on both sides and `P` holds after it. The call domain need only cover the collection demand
  and the supplied controls that the binder demands (`CoversControlDemands`). The probe misses for
  every builtin that keeps a pending list but `take`
  (`probing_pending_builtin`), for a collection item without a cell, and for an absent cell or one the
  probe passes over (`probeMisses_inserted`). Under the historical table the same runs refute the
  equation whenever a candidate moves (`bindStep_pending_historical_ne`).
* § 6 THE FROZEN LAYERS under the current table: the E-33 and E-32 shift equalities with the pending
  list's candidates shifted (`shiftBound_ofProduct_current`, `toProduct_shiftBound_current`,
  `legacyShiftBound_current_candidates`). The frozen statements themselves name `historicalShiftBound`.
* § 7 WITNESSES on a three-cell heap (the plan cell, a candidate's position cell and its verdict cell),
  one cell inserted: at base 1 (the minimal witness: both cells at or above the base), at base 2 (the
  pair straddles the base) and at base 3 (both below). Each shows the cells every address denotes before
  and after the insertion: the current shift's candidate denotes production's two cells, the historical
  one the inserted link cell and the position cell (base 1) or the position cell and the link cell
  (base 2); below the base the tables agree. `HeapInsertionPendingCandidatesGuards.lean` runs the
  production binder on both sides for `map`, `filter` and `take`.

NOT proved here (ledger E-18.11): the other exits of the binder (the retained slice, the argument view,
the ordinary preparation through `collectionPositions`, the failures), the retained-collector probe
through a static alias path read (`transparentRetainedCell?`) — `HeapInsertionBinderExits.lean` proves these, with
completion in both directions, from the states where the probe is fuel-stable — the consumer
`EvalBody.applyBuiltinCountedSequence` (`HeapInsertionPendingStages.lean` proves the allocation law of
`HeapInsertion.embed` and the consumer's pending exits except the two eager fallbacks), `BodyKeeps`, and an
invariant `P` preserved by production runs.
-/

namespace KatLang.HeapInsertionPendingCandidates

open KatLang.HeapInsertion KatLang.AddressInvariant
open KatLang.PlanAlgorithmBridge (Simulates embedCell_suspension)
open KatLang.PlanConservativity (Keeps)
open KatLang.BoundCollectionAlternatives (ProductBoundSequenceBuiltinArguments ofProduct toProduct
  productShiftBound map_bind_left map_bind' map_error')
open KatLang.IterationItemsErasure (withIteration legacyShiftBound)

/-! ## 1. The candidate map -/

theorem shiftCandidates_length (σ : Site) (cs : List (Nat × Nat)) :
    (shiftCandidates σ cs).length = cs.length :=
  List.length_map _

/-- Candidate `i` of the shifted list is candidate `i` with its position cell and its verdict cell each
    shifted: the order and the pairing are kept. -/
theorem shiftCandidates_getElem? (σ : Site) (cs : List (Nat × Nat)) (i : Nat) :
    (shiftCandidates σ cs)[i]? = cs[i]?.map (fun c => (σ.addr c.1, σ.addr c.2)) :=
  List.getElem?_map

theorem Site.addr_eq_self_iff (σ : Site) (i : Nat) : σ.addr i = i ↔ i < σ.base ∨ σ.count = 0 := by
  unfold Site.addr
  split <;> omega

/-- A site keeps a candidate list exactly when it inserts no cell or every candidate cell is below its base. -/
theorem shiftCandidates_eq_self_iff (σ : Site) (cs : List (Nat × Nat)) :
    shiftCandidates σ cs = cs ↔ σ.count = 0 ∨ ∀ c ∈ cs, c.1 < σ.base ∧ c.2 < σ.base := by
  induction cs with
  | nil => simp [shiftCandidates]
  | cons c cs ih =>
    simp only [shiftCandidates, List.map_cons, List.cons.injEq, List.mem_cons, forall_eq_or_imp] at ih ⊢
    rw [ih, Prod.ext_iff, Site.addr_eq_self_iff, Site.addr_eq_self_iff]
    constructor
    · rintro ⟨⟨h1, h2⟩, h3⟩
      by_cases hc : σ.count = 0
      · exact .inl hc
      · exact .inr ⟨⟨h1.resolve_right hc, h2.resolve_right hc⟩, h3.resolve_left hc⟩
    · rintro (hc | ⟨⟨h1, h2⟩, h3⟩)
      · exact ⟨⟨.inr hc, .inr hc⟩, .inl hc⟩
      · exact ⟨⟨.inl h1, .inl h2⟩, .inr h3⟩

/-- Candidates inside a heap whose size is the insertion base are kept. -/
theorem shiftCandidates_valid {h : Array NeedCell} {σ : Site} (hσ : σ.base = h.size) {cs : List (Nat × Nat)}
    (v : CandV h cs) : shiftCandidates σ cs = cs :=
  (shiftCandidates_eq_self_iff σ cs).2 (.inr fun c hc => hσ ▸ v c hc)

/-! ## 2. The current and the historical table -/

theorem shiftBound_pendingCandidates (σ : Site) (cs : List (Nat × Nat)) (controls : List PreparedSequenceBuiltinSuffixArg) :
    shiftBound σ (.pendingCandidates cs controls) = .pendingCandidates (shiftCandidates σ cs) (controls.map (shiftSuffix σ)) :=
  rfl

theorem historicalShiftBound_pendingCandidates (σ : Site) (cs : List (Nat × Nat))
    (controls : List PreparedSequenceBuiltinSuffixArg) :
    historicalShiftBound σ (.pendingCandidates cs controls) = .pendingCandidates cs (controls.map (shiftSuffix σ)) :=
  rfl

/-- The tables agree on every alternative but a pending binding whose candidates the site moves. -/
theorem shiftBound_eq_historicalShiftBound_iff (σ : Site) (x : BoundSequenceBuiltinArguments) :
    shiftBound σ x = historicalShiftBound σ x ↔
      ∀ cs controls, x = .pendingCandidates cs controls → shiftCandidates σ cs = cs := by
  cases x with
  | pendingCandidates cs controls =>
    constructor
    · intro h cs' controls' e
      injection e with e1 e2
      subst e1 e2
      injection h
    · intro h
      rw [shiftBound_pendingCandidates, historicalShiftBound_pendingCandidates, h cs controls rfl]
  | ordinary input controls => exact ⟨fun _ _ _ e => (nomatch e), fun _ => rfl⟩
  | argumentView a => exact ⟨fun _ _ _ e => (nomatch e), fun _ => rfl⟩
  | retainedSlice slice controls => exact ⟨fun _ _ _ e => (nomatch e), fun _ => rfl⟩

/-- On a binding valid at the insertion base the tables agree. -/
theorem shiftBound_eq_historicalShiftBound_of_valid {h : Array NeedCell} {σ : Site} (hσ : σ.base = h.size)
    {x : BoundSequenceBuiltinArguments} (v : BoundV h x) : shiftBound σ x = historicalShiftBound σ x :=
  (shiftBound_eq_historicalShiftBound_iff σ x).2 fun _ _ e => by
    subst e
    exact shiftCandidates_valid hσ v.1

/-! ## 3. Shifting before binding and shifting the bound candidates afterwards agree -/

/-- The binder's pending decision over a shifted value is the shift of its decision, for every builtin and value. -/
theorem pendingStageCandidates?_shift (σ : Site) (b : Builtin) (v : Result) :
    pendingStageCandidates? b (shiftResult σ v) = (pendingStageCandidates? b v).map (shiftCandidates σ) := by
  cases v <;> simp only [shiftResult, pendingStageCandidates?, Option.map] <;> (try cases b.keepsPendingList) <;> rfl

/-- The pending alternative bound from a shifted value with shifted controls is the shift of the alternative bound
    from the value, for every builtin, value and controls. -/
theorem pending_binding_commutes (σ : Site) (b : Builtin) (v : Result) (controls : List PreparedSequenceBuiltinSuffixArg) :
    (pendingStageCandidates? b (shiftResult σ v)).map
        (fun cs => BoundSequenceBuiltinArguments.pendingCandidates cs (controls.map (shiftSuffix σ))) =
      (pendingStageCandidates? b v).map (fun cs => shiftBound σ (.pendingCandidates cs controls)) := by
  rw [pendingStageCandidates?_shift, Option.map_map]
  rfl

/-- The call items of shifted arguments are the shifted call items. -/
theorem collectSequenceCallableCallItems_shift (σ : Site) (args : List ResolvedArgumentAlgorithm) :
    collectSequenceCallableCallItems (args.map (shiftArgument σ)) =
      (collectSequenceCallableCallItems args).map (shiftItem σ) := by
  simp only [collectSequenceCallableCallItems, List.map_map]
  rfl

/-- The binder's retained-collector probe misses from `s₀` and ends in `s₁`: the builtin makes no probe or the
    collection item has no cell (`s₁ = s₀`), or the probe of the item's cell answers `none`. -/
def ProbeMisses (rec : EvalRec) (b : Builtin) (collectionItem : CallableCallItem) (s₀ s₁ : EvalState) : Prop :=
  match b.readsRetainedCollector, collectionItem.need? with
  | true, some address => (EvalBody.retainedSliceAt? rec address).runState s₀ = (.ok none, s₁)
  | _, _ => s₁ = s₀

/-- Of the builtins that keep a pending list pending (`take`, `map`, `filter`), only `take` makes the probe. -/
theorem probing_pending_builtin {b : Builtin} (hk : b.keepsPendingList = true)
    (hr : b.readsRetainedCollector = true) : b = .takeBuiltin := by
  cases b <;> simp_all [Builtin.keepsPendingList, Builtin.readsRetainedCollector]

/-- **The binder's pending exit.** For every oracle: the arity gate passes, the retained-collector probe misses,
    the collection demand completes with an item whose value is a pending list the builtin keeps pending, and the
    controls prepare; then the binder binds those candidates and controls. -/
theorem bind_pending_exit (rec : EvalRec) (b : Builtin) (metadata : SequenceBuiltinMetadata)
    (args : List ResolvedArgumentAlgorithm) (ctx : EvalCtx) (env : ValEnv)
    {collectionItem : CallableCallItem} {controlItems : List CallableCallItem}
    (hitems : collectSequenceCallableCallItems args = collectionItem :: controlItems)
    (harity : controlItems.length = metadata.suffixArgs.length)
    {s₀ s₁ s₂ s₃ : EvalState} {item : CallableCallItem} {value : Result} {candidates : List (Nat × Nat)}
    {controls : List PreparedSequenceBuiltinSuffixArg}
    (hprobe : ProbeMisses rec b collectionItem s₀ s₁)
    (hdemand : (rec.demandSequenceBuiltinCallItemValue collectionItem ctx env).runState s₁ = (.ok item, s₂))
    (hvalue : item.value? = some value)
    (hpending : pendingStageCandidates? b value = some candidates)
    (hcontrols : (EvalBody.bindSequenceBuiltinArguments.prepareControls rec b ctx env metadata.suffixArgs
        controlItems).runState s₂ = (.ok controls, s₃)) :
    (EvalBody.bindSequenceBuiltinArguments rec b metadata args ctx env).runState s₀ =
      (.ok (.pendingCandidates candidates controls), s₃) := by
  have hv : ∃ cs, value = .pendingList cs := by
    cases value <;> simp [pendingStageCandidates?] at hpending
    exact ⟨_, rfl⟩
  obtain ⟨cs, rfl⟩ := hv
  have hlen : ((collectionItem :: controlItems).length != 1 + metadata.suffixArgs.length) = false := by
    simp [harity, Nat.add_comm]
  unfold EvalBody.bindSequenceBuiltinArguments
  simp only [hitems, hlen, Bool.false_eq_true, ↓reduceIte]
  unfold ProbeMisses at hprobe
  cases hrc : b.readsRetainedCollector <;> cases hneed : collectionItem.need? <;>
    simp only [hrc, hneed, Bool.false_eq_true, ↓reduceIte] at hprobe ⊢
  all_goals first
    | (subst hprobe; skip)
    | (rw [EvalM.bind_runState, hprobe]; dsimp only)
  all_goals (
    rw [EvalM.bind_runState, hdemand]
    simp only [hvalue, EvalM.pure_bind, hpending]
    rw [EvalM.bind_runState, hcontrols]
    rfl)

/-- **Shifting before binding and shifting the bound candidates afterwards agree.** Under production's premises
    for the pending exit, a binder run on the SHIFTED call — whose probe misses, whose collection demand answers
    the shifted item and whose controls prepare to the shifted controls (each the shift of production's answer to
    the same request) — binds the current shift (`shiftBound`) of production's binding. -/
theorem bind_pending_shift (σ : Site) (recp reco : EvalRec) (b : Builtin) (metadata : SequenceBuiltinMetadata)
    (args : List ResolvedArgumentAlgorithm) (ctx : EvalCtx) (env : ValEnv)
    {collectionItem : CallableCallItem} {controlItems : List CallableCallItem}
    (hitems : collectSequenceCallableCallItems args = collectionItem :: controlItems)
    (harity : controlItems.length = metadata.suffixArgs.length)
    {s₀ s₁ s₂ s₃ t₀ t₁ t₂ t₃ : EvalState} {item : CallableCallItem} {value : Result}
    {candidates : List (Nat × Nat)} {controls : List PreparedSequenceBuiltinSuffixArg}
    (hprobe : ProbeMisses reco b collectionItem s₀ s₁)
    (hdemand : (reco.demandSequenceBuiltinCallItemValue collectionItem ctx env).runState s₁ = (.ok item, s₂))
    (hvalue : item.value? = some value)
    (hpending : pendingStageCandidates? b value = some candidates)
    (hcontrols : (EvalBody.bindSequenceBuiltinArguments.prepareControls reco b ctx env metadata.suffixArgs
        controlItems).runState s₂ = (.ok controls, s₃))
    (hprobep : ProbeMisses recp b (shiftItem σ collectionItem) t₀ t₁)
    (hdemandp : (recp.demandSequenceBuiltinCallItemValue (shiftItem σ collectionItem) (shiftCtx σ ctx)
        (shiftValEnv σ env)).runState t₁ = (.ok (shiftItem σ item), t₂))
    (hcontrolsp : (EvalBody.bindSequenceBuiltinArguments.prepareControls recp b (shiftCtx σ ctx) (shiftValEnv σ env)
        metadata.suffixArgs (controlItems.map (shiftItem σ))).runState t₂ = (.ok (controls.map (shiftSuffix σ)), t₃)) :
    (EvalBody.bindSequenceBuiltinArguments reco b metadata args ctx env).runState s₀ =
        (.ok (.pendingCandidates candidates controls), s₃) ∧
      (EvalBody.bindSequenceBuiltinArguments recp b metadata (args.map (shiftArgument σ)) (shiftCtx σ ctx)
        (shiftValEnv σ env)).runState t₀ = (.ok (shiftBound σ (.pendingCandidates candidates controls)), t₃) := by
  refine ⟨bind_pending_exit reco b metadata args ctx env hitems harity hprobe hdemand hvalue hpending hcontrols, ?_⟩
  have hp : pendingStageCandidates? b (shiftResult σ value) = some (shiftCandidates σ candidates) := by
    rw [pendingStageCandidates?_shift, hpending]; rfl
  have hv : (shiftItem σ item).value? = some (shiftResult σ value) := by
    simp only [shiftItem, hvalue, Option.map_some]
  exact bind_pending_exit recp b metadata _ _ _ (by rw [collectSequenceCallableCallItems_shift, hitems]; rfl)
    (by rw [List.length_map]; exact harity) hprobep hdemandp hv hp hcontrolsp

/-- **The historical table is not the plan-side binding** once a candidate moves: the plan-side run of the
    shifted call binds `shiftBound`'s candidates, so it never binds `historicalShiftBound`'s. -/
theorem bind_pending_historical_ne (σ : Site) (recp : EvalRec) (b : Builtin) (metadata : SequenceBuiltinMetadata)
    (args : List ResolvedArgumentAlgorithm) (ctx : EvalCtx) (env : ValEnv) {t₀ t₃ : EvalState}
    {candidates : List (Nat × Nat)} {controls : List PreparedSequenceBuiltinSuffixArg}
    (hplan : (EvalBody.bindSequenceBuiltinArguments recp b metadata (args.map (shiftArgument σ)) (shiftCtx σ ctx)
        (shiftValEnv σ env)).runState t₀ = (.ok (shiftBound σ (.pendingCandidates candidates controls)), t₃))
    (hmoved : shiftCandidates σ candidates ≠ candidates) :
    (EvalBody.bindSequenceBuiltinArguments recp b metadata (args.map (shiftArgument σ)) (shiftCtx σ ctx)
        (shiftValEnv σ env)).runState t₀ ≠ (.ok (historicalShiftBound σ (.pendingCandidates candidates controls)), t₃) := by
  rw [hplan]
  intro h
  apply hmoved
  injection h with h1 _
  injection h1 with h2
  injection h2 with h3 _

/-! ## 4. Control preparation -/

mutual
  theorem resultDiagnosticString_shift (σ : Site) :
      ∀ r : Result, resultDiagnosticString (shiftResult σ r) = resultDiagnosticString r
    | .atom _ => rfl
    | .str _ => rfl
    | .bool _ => rfl
    | .sequenceValue rs => by
      rw [shiftResult, resultDiagnosticString, resultDiagnosticString, resultDiagnosticStrings_shift σ rs]
    | .listValue rs => by
      rw [shiftResult, resultDiagnosticString, resultDiagnosticString, resultDiagnosticStrings_shift σ rs]
    | .callRef _ => rfl
    | .argView _ => rfl
    | .deferred _ => rfl
    | .pendingList _ => rfl

  theorem resultDiagnosticStrings_shift (σ : Site) :
      ∀ rs : List Result, resultDiagnosticStrings (shiftResults σ rs) = resultDiagnosticStrings rs
    | [] => rfl
    | r :: rs => by
      rw [shiftResults, resultDiagnosticStrings, resultDiagnosticStrings, resultDiagnosticString_shift σ r,
        resultDiagnosticStrings_shift σ rs]
end

/-- A value's description renders no address. -/
theorem operandDescription_shift (σ : Site) (r : Result) :
    operandDescription (shiftResult σ r) = operandDescription r := by
  have hl : ∀ rs : List Result, (shiftResults σ rs).length = rs.length := fun rs => by
    rw [shiftResults_eq_map, List.length_map]
  cases r with
  | sequenceValue rs =>
    have h := resultDiagnosticString_shift σ (.sequenceValue rs)
    rw [shiftResult] at h ⊢
    simp only [operandDescription, hl]
    rw [h]
  | listValue rs =>
    have h := resultDiagnosticString_shift σ (.listValue rs)
    rw [shiftResult] at h ⊢
    simp only [operandDescription, hl]
    rw [h]
  | _ => rfl

theorem singleAtomicNumber?_shift (σ : Site) (r : Result) :
    Result.singleAtomicNumber? (shiftResult σ r) = Result.singleAtomicNumber? r := by
  cases r <;> rfl

theorem sequenceBuiltinValueDemandErrorWith?_shift (refine : Algorithm → Error → Error) (σ : Site)
    (item : CallableCallItem) :
    sequenceBuiltinValueDemandErrorWith? refine (shiftItem σ item) = sequenceBuiltinValueDemandErrorWith? refine item :=
  rfl

theorem sequenceBuiltinValueDemandError?_shift (σ : Site) (item : CallableCallItem) :
    sequenceBuiltinValueDemandError? (shiftItem σ item) = sequenceBuiltinValueDemandError? item :=
  rfl

theorem demandedSequenceBuiltinValue_shift (b : Builtin) (d : SequenceBuiltinSuffixArgDescriptor) (σ : Site)
    (item : CallableCallItem) :
    demandedSequenceBuiltinValue b d (shiftItem σ item) = shiftResult σ <$> demandedSequenceBuiltinValue b d item := by
  have hv : (shiftItem σ item).value? = item.value?.map (shiftResult σ) := rfl
  unfold demandedSequenceBuiltinValue
  rw [hv]
  simp only [sequenceBuiltinValueDemandErrorWith?_shift]
  cases item.value? with
  | some v => rfl
  | none =>
    simp only [Option.map_none]
    split <;> exact (map_error' _ _).symm

/-- A control prepared from a shifted call item is the shifted control, outcome and error alike. -/
theorem prepareSequenceBuiltinSuffixArgItem_shift (b : Builtin) (d : SequenceBuiltinSuffixArgDescriptor) (σ : Site)
    (item : CallableCallItem) :
    prepareSequenceBuiltinSuffixArgItem b d (shiftItem σ item) =
      shiftSuffix σ <$> prepareSequenceBuiltinSuffixArgItem b d item := by
  have hn : (shiftItem σ item).need? = item.need?.map σ.addr := rfl
  have hv : (shiftItem σ item).value? = item.value?.map (shiftResult σ) := rfl
  have ha : (shiftItem σ item).algorithm? = item.algorithm? := rfl
  have he : (shiftItem σ item).error? = item.error? := rfl
  unfold prepareSequenceBuiltinSuffixArgItem
  cases hk : d.kind with
  | algorithm =>
    simp only [hn, ha, he]
    cases item.need? with
    | some a => rfl
    | none =>
      simp only [Option.map_none]
      cases item.algorithm? with
      | some alg => rfl
      | none => cases item.error? <;> exact (map_error' _ _).symm
  | value =>
    simp only
    cases d.deferred
    · simp only [Bool.false_eq_true, ↓reduceIte]
      rw [demandedSequenceBuiltinValue_shift, map_bind_left, map_bind']
      rfl
    · rfl
  | wholeNumber =>
    simp only [hv, sequenceBuiltinValueDemandError?_shift]
    cases item.value? with
    | some v =>
      simp only [Option.map_some, singleAtomicNumber?_shift, operandDescription_shift]
      split
      · rfl
      · exact (map_error' _ _).symm
    | none =>
      simp only [Option.map_none]
      split <;> exact (map_error' _ _).symm

/-- Control preparation reads no state: its outcome does not depend on the entry state, which it returns. -/
theorem prepareSequenceBuiltinSuffixArgItem_stateless (b : Builtin) (d : SequenceBuiltinSuffixArgDescriptor)
    (item : CallableCallItem) :
    ∃ o, ∀ s, (prepareSequenceBuiltinSuffixArgItem b d item).runState s = (o, s) := by
  unfold prepareSequenceBuiltinSuffixArgItem demandedSequenceBuiltinValue
  cases d.kind with
  | algorithm =>
    cases item.need? with
    | some a => exact ⟨_, fun _ => rfl⟩
    | none =>
      cases item.algorithm? with
      | some alg => exact ⟨_, fun _ => rfl⟩
      | none => cases item.error? <;> exact ⟨_, fun _ => rfl⟩
  | value =>
    cases d.deferred
    · simp only [Bool.false_eq_true, ↓reduceIte]
      cases item.value? with
      | some v => exact ⟨_, fun _ => rfl⟩
      | none =>
        simp only
        split <;> exact ⟨_, fun s => by rw [EvalM.bind_runState]; rfl⟩
    · exact ⟨_, fun _ => rfl⟩
  | wholeNumber =>
    cases item.value? with
    | some v => simp only; split <;> exact ⟨_, fun _ => rfl⟩
    | none => simp only; split <;> exact ⟨_, fun _ => rfl⟩

/-- One control step of the binder's helper, with its item step as one computation. -/
theorem prepareControls_cons (rec : EvalRec) (b : Builtin) (ctx : EvalCtx) (env : ValEnv)
    (d : SequenceBuiltinSuffixArgDescriptor) (ds : List SequenceBuiltinSuffixArgDescriptor)
    (x : CallableCallItem) (xs : List CallableCallItem) :
    EvalBody.bindSequenceBuiltinArguments.prepareControls rec b ctx env (d :: ds) (x :: xs) =
      ((match d.kind with
        | .algorithm => pure x
        | _ => if d.deferred then pure x else rec.demandSequenceBuiltinCallItemValue x ctx env) :
          EvalM CallableCallItem) >>= fun item =>
      prepareSequenceBuiltinSuffixArgItem b d item >>= fun prepared =>
      EvalBody.bindSequenceBuiltinArguments.prepareControls rec b ctx env ds xs >>= fun tail =>
      pure (prepared :: tail) := by
  rw [EvalBody.bindSequenceBuiltinArguments.prepareControls]
  rcases d with ⟨name, kind, deferred⟩
  cases kind <;> cases deferred <;> rfl

theorem map_runState_of {α β : Type} {f : α → β} {m : EvalM α} {s s' : EvalState} {a : α}
    (h : m.runState s = (.ok a, s')) : (f <$> m).runState s = (.ok (f a), s') := by
  show (m >>= fun a => pure (f a)).runState s = _
  rw [EvalM.bind_runState, h]
  rfl

theorem bind_runState_ok_inv {α β : Type} {m : EvalM α} {f : α → EvalM β} {s s' : EvalState} {r : β}
    (h : (m >>= f).runState s = (.ok r, s')) :
    ∃ a t, m.runState s = (.ok a, t) ∧ (f a).runState t = (.ok r, s') := by
  rw [EvalM.bind_runState] at h
  rcases hm : m.runState s with ⟨e | a, t⟩
  · rw [hm] at h; cases h
  · rw [hm] at h; exact ⟨a, t, rfl, h⟩

/-- The demand law is needed only for controls that the binder actually demands. Pair each
    descriptor with its supplied item and select its strict value and whole-number slots. -/
def CoversControlDemands (D : CallableCallItem → Prop) (ds : List SequenceBuiltinSuffixArgDescriptor)
    (xs : List CallableCallItem) : Prop :=
  ∀ d x, (d, x) ∈ ds.zip xs → d.kind ≠ .algorithm → d.deferred = false → D x

/-- **Control preparation over shifted call items**, from the plan-side answers to the control demands: whenever
    each completed demand from a state of `D` reaches a state of `D` and is answered on the plan side with the
    shifted item, from `T` of the entry state to `T` of the exit state, the prepared controls are the shifted
    controls. -/
theorem prepareControls_shift (σ : Site) (recp reco : EvalRec) (b : Builtin) (ctx : EvalCtx) (env : ValEnv)
    (D : EvalState → Prop) (T : EvalState → EvalState) :
    ∀ (ds : List SequenceBuiltinSuffixArgDescriptor) (xs : List CallableCallItem) (s s' : EvalState)
      (controls : List PreparedSequenceBuiltinSuffixArg),
      CoversControlDemands (fun item => ∀ t item' t', D t →
        (reco.demandSequenceBuiltinCallItemValue item ctx env).runState t = (.ok item', t') →
        D t' ∧ (recp.demandSequenceBuiltinCallItemValue (shiftItem σ item) (shiftCtx σ ctx)
          (shiftValEnv σ env)).runState (T t) = (.ok (shiftItem σ item'), T t')) ds xs →
      D s →
      (EvalBody.bindSequenceBuiltinArguments.prepareControls reco b ctx env ds xs).runState s = (.ok controls, s') →
      D s' ∧ (EvalBody.bindSequenceBuiltinArguments.prepareControls recp b (shiftCtx σ ctx) (shiftValEnv σ env) ds
        (xs.map (shiftItem σ))).runState (T s) = (.ok (controls.map (shiftSuffix σ)), T s')
  | [], [], s, s', controls, _, hD, h => by
    unfold EvalBody.bindSequenceBuiltinArguments.prepareControls at h ⊢
    cases h
    exact ⟨hD, rfl⟩
  | [], _ :: _, s, s', controls, _, hD, h => by
    unfold EvalBody.bindSequenceBuiltinArguments.prepareControls internalSequenceBuiltinSuffixArgMetadataError at h
    cases h
  | _ :: _, [], s, s', controls, _, hD, h => by
    unfold EvalBody.bindSequenceBuiltinArguments.prepareControls internalSequenceBuiltinSuffixArgMetadataError at h
    cases h
  | d :: ds, x :: xs, s, s', controls, hdemand, hD, h => by
    rw [prepareControls_cons] at h
    rw [List.map_cons, prepareControls_cons]
    obtain ⟨item, t, hitem, h⟩ := bind_runState_ok_inv h
    obtain ⟨p, t', hp, h⟩ := bind_runState_ok_inv h
    obtain ⟨tail, t'', htail, h⟩ := bind_runState_ok_inv h
    injection h with h1 h2
    injection h1 with h1
    subst h1 h2
    obtain ⟨o, ho⟩ := prepareSequenceBuiltinSuffixArgItem_stateless b d item
    rw [ho] at hp
    injection hp with hpo ht
    subst hpo ht
    have hstep : D t ∧ ((match d.kind with
        | .algorithm => pure (shiftItem σ x)
        | _ => if d.deferred then pure (shiftItem σ x)
               else recp.demandSequenceBuiltinCallItemValue (shiftItem σ x) (shiftCtx σ ctx) (shiftValEnv σ env)) :
          EvalM CallableCallItem).runState (T s) = (.ok (shiftItem σ item), T t) := by
      cases hk : d.kind <;> simp only [hk] at hitem ⊢
      · cases hitem; exact ⟨hD, rfl⟩
      all_goals
        cases hdf : d.deferred <;> simp only [hdf, Bool.false_eq_true, ↓reduceIte] at hitem ⊢
        · exact hdemand d x List.mem_cons_self (by simp [hk]) hdf s item t hD hitem
        · cases hitem; exact ⟨hD, rfl⟩
    obtain ⟨hDt, hstep⟩ := hstep
    obtain ⟨hD'', htail'⟩ := prepareControls_shift σ recp reco b ctx env D T ds xs t t'' tail
      (fun d' x' hm => hdemand d' x' (List.mem_cons_of_mem _ hm)) hDt htail
    refine ⟨hD'', ?_⟩
    rw [EvalM.bind_runState, hstep]
    dsimp only
    rw [EvalM.bind_runState, prepareSequenceBuiltinSuffixArgItem_shift, map_runState_of (ho (T t))]
    dsimp only
    rw [EvalM.bind_runState, htail']
    rfl

/-! ## 5. The per-body obligation at the binder's pending exit -/

/-- A cell the retained-collector probe passes over without reading further: a Ready cell, an applied cell, or a
    written expression that is no static alias path read or has no caller owner. A collector is the probe's hit. -/
def ProbeInert : NeedSuspension → Prop
  | .ready _ => True
  | .applied .. => True
  | .expression source caller _ => Expr.staticAliasPath? source = none ∨ caller.callStack = []
  | .collector _ => False

theorem probeInert_shift (σ : Site) {susp : NeedSuspension} (h : ProbeInert susp) :
    ProbeInert (shiftSuspension σ susp) := by
  cases susp with
  | ready v => trivial
  | applied callee cells caller values name => trivial
  | expression source caller values => exact h
  | collector slice => exact h

/-- The probe of an absent or inert cell answers `none` and changes nothing, at every fuel. -/
theorem retainedCellSlice_inert (rec : EvalRec) (fuel address : Nat) (s : EvalState)
    (h : ∀ c, s.needs[address]? = some c → ProbeInert c.suspension) :
    (EvalBody.retainedCellSlice? rec fuel address).runState s = (.ok none, s) := by
  cases fuel with
  | zero => rw [EvalBody.retainedCellSlice?]; rfl
  | succ fuel =>
    rw [EvalBody.retainedCellSlice?, EvalM.bind_runState]
    show (match (s.needs[address]?) with
      | none => pure none
      | some cell => _ : EvalM (Option (List Nat))).runState s = _
    cases hc : s.needs[address]? with
    | none => rfl
    | some c =>
      have hi := h c hc
      dsimp only
      cases hs : c.suspension with
      | ready v => rfl
      | applied callee cells caller values name => rfl
      | collector slice => rw [hs] at hi; exact absurd hi id
      | expression source caller values =>
        rw [hs] at hi
        dsimp only
        rw [EvalM.bind_runState]
        unfold EvalBody.transparentRetainedCell?
        rcases hi with hp | hcs
        · rw [hp]; rfl
        · rw [hcs]; cases Expr.staticAliasPath? source <;> rfl

theorem retainedSliceAt_inert (rec : EvalRec) (address : Nat) (s : EvalState)
    (h : ∀ c, s.needs[address]? = some c → ProbeInert c.suspension) :
    (EvalBody.retainedSliceAt? rec address).runState s = (.ok none, s) := by
  unfold EvalBody.retainedSliceAt?
  rw [EvalM.bind_runState]
  exact retainedCellSlice_inert rec _ address s h

/-- **The retained-collector probe misses on both sides** when the builtin makes none (of the builtins that keep a
    pending list, every one but `take`), the collection item has no cell, or its cell is absent or inert: production
    from `s`, the plan side from `embed ι s`, each changing nothing. -/
theorem probeMisses_inserted (ι : Insertion) (recp reco : EvalRec) (b : Builtin) (item : CallableCallItem)
    (s : EvalState) (hb : ι.base ≤ s.needs.size)
    (h : b.readsRetainedCollector = true →
      ∀ address c, item.need? = some address → s.needs[address]? = some c → ProbeInert c.suspension) :
    ProbeMisses reco b item s s ∧ ProbeMisses recp b (shiftItem ι.site item) (embed ι s) (embed ι s) := by
  have hn : (shiftItem ι.site item).need? = item.need?.map ι.site.addr := rfl
  unfold ProbeMisses
  rw [hn]
  cases hrc : b.readsRetainedCollector with
  | false => exact ⟨rfl, rfl⟩
  | true =>
    have h := h hrc
    cases hneed : item.need? with
    | none => exact ⟨rfl, rfl⟩
    | some address =>
      refine ⟨retainedSliceAt_inert reco address s (h address · hneed), ?_⟩
      apply retainedSliceAt_inert recp (ι.site.addr address) (embed ι s)
      intro c' hc'
      have hs : (embed ι s).needs = embedNeeds ι s.needs := rfl
      rw [hs, embedNeeds_shifted ι s.needs hb address] at hc'
      cases hc : s.needs[address]? with
      | none => rw [hc] at hc'; cases hc'
      | some c =>
        rw [hc] at hc'
        cases hc'
        rw [embedCell_suspension]
        exact probeInert_shift ι.site (h address c hneed hc)

/-- A recursive answer's simulation, forward: a completed production answer from a state of `P` is answered on the
    plan side, from `T` of that state, with its image under `f`, ending in `T` of production's state, which is in
    `P`. -/
theorem simulates_forward {α : Type} {P : EvalState → Prop} {T : EvalState → EvalState} {f : α → α}
    {mp mo : EvalM α} (h : Simulates P T (fun o₁ o₂ => o₂ = Except.map f o₁) mp mo) (hk : Keeps P mo)
    {s s' : EvalState} {a : α} (hP : P s) (ho : mo.runState s = (.ok a, s')) :
    P s' ∧ mp.runState (T s) = (.ok (f a), T s') := by
  obtain ⟨-, hrun⟩ := h s hP
  have hne : (mo.runState s).1 ≠ .error .fuelExhausted := by rw [ho]; nofun
  obtain ⟨hR, hT⟩ := hrun hne
  have hPs := hk s hP hne
  rw [ho] at hR hT hPs
  exact ⟨hPs, Prod.ext hR hT⟩

/-- The plan-side answers to the binder's demand requests, from `BodySimulates`' premises at an insertion. -/
theorem demand_forward (ι : Insertion) (Q : EvalCall → Prop) (P : EvalState → Prop) (recp reco : EvalRec)
    (hkeep : ∀ c, Q c → Keeps P (reco c))
    (hrec : ∀ c, Q c → Simulates P (embed ι) (fun o₁ o₂ => o₂ = Except.map (shiftRet ι.site c) o₁)
      (recp (shiftCall ι.site c)) (reco c))
    (ctx : EvalCtx) (env : ValEnv) (item : CallableCallItem) (hQ : Q (.demandSequenceBuiltinCallItemValue item ctx env)) :
    ∀ s item' s', P s → (reco.demandSequenceBuiltinCallItemValue item ctx env).runState s = (.ok item', s') →
      P s' ∧ (recp.demandSequenceBuiltinCallItemValue (shiftItem ι.site item) (shiftCtx ι.site ctx)
        (shiftValEnv ι.site env)).runState (embed ι s) = (.ok (shiftItem ι.site item'), embed ι s') :=
  fun _ _ _ hP ho => simulates_forward (hrec _ hQ) (hkeep _ hQ) hP ho

/-- **The binder's pending exit satisfies the per-body insertion equation.** From the premises
    `PlanAlgorithmBridge.BodySimulates` gives at an insertion `ι` — over a call domain `Q` holding the binder's
    demand requests, every recursive answer keeps `P` and simulates with its result shifted by `shiftRet` — and
    production's premises for the pending exit with `P` at the collection demand: production's step binds the
    candidates and controls, and the plan side's step on the shifted call, from the plan-side state, binds their
    current shift and ends in the plan-side state of production's. -/
theorem bind_pending_inserted (ι : Insertion) (Q : EvalCall → Prop) (P : EvalState → Prop) (recp reco : EvalRec)
    (hkeep : ∀ c, Q c → Keeps P (reco c))
    (hrec : ∀ c, Q c → Simulates P (embed ι) (fun o₁ o₂ => o₂ = Except.map (shiftRet ι.site c) o₁)
      (recp (shiftCall ι.site c)) (reco c))
    (b : Builtin) (metadata : SequenceBuiltinMetadata) (args : List ResolvedArgumentAlgorithm) (ctx : EvalCtx)
    (env : ValEnv)
    {collectionItem : CallableCallItem} {controlItems : List CallableCallItem}
    (hQ : Q (.demandSequenceBuiltinCallItemValue collectionItem ctx env))
    (hQc : CoversControlDemands (fun x => Q (.demandSequenceBuiltinCallItemValue x ctx env))
      metadata.suffixArgs controlItems)
    (hitems : collectSequenceCallableCallItems args = collectionItem :: controlItems)
    (harity : controlItems.length = metadata.suffixArgs.length)
    {s₀ s₁ s₂ s₃ : EvalState} {item : CallableCallItem} {value : Result}
    {candidates : List (Nat × Nat)} {controls : List PreparedSequenceBuiltinSuffixArg}
    (hP : P s₁)
    (hprobe : ProbeMisses reco b collectionItem s₀ s₁)
    (hprobep : ProbeMisses recp b (shiftItem ι.site collectionItem) (embed ι s₀) (embed ι s₁))
    (hdemand : (reco.demandSequenceBuiltinCallItemValue collectionItem ctx env).runState s₁ = (.ok item, s₂))
    (hvalue : item.value? = some value)
    (hpending : pendingStageCandidates? b value = some candidates)
    (hcontrols : (EvalBody.bindSequenceBuiltinArguments.prepareControls reco b ctx env metadata.suffixArgs
        controlItems).runState s₂ = (.ok controls, s₃)) :
    (evalStep reco (.bindSequenceBuiltinArguments b metadata args ctx env)).runState s₀ =
        (.ok (.pendingCandidates candidates controls), s₃) ∧
      (evalStep recp (shiftCall ι.site (.bindSequenceBuiltinArguments b metadata args ctx env))).runState
        (embed ι s₀) = (.ok (shiftBound ι.site (.pendingCandidates candidates controls)), embed ι s₃) := by
  have hd := demand_forward ι Q P recp reco hkeep hrec ctx env
  obtain ⟨hP₂, hdemandp⟩ := hd collectionItem hQ s₁ item s₂ hP hdemand
  obtain ⟨-, hcontrolsp⟩ := prepareControls_shift ι.site recp reco b ctx env P (embed ι) metadata.suffixArgs
    controlItems s₂ s₃ controls (fun d x hm hk hf => hd x (hQc d x hm hk hf)) hP₂ hcontrols
  exact bind_pending_shift ι.site recp reco b metadata args ctx env hitems harity hprobe hdemand hvalue hpending
    hcontrols hprobep hdemandp hcontrolsp

/-- The same in `BodySimulates`' relation: at the pending exit the plan-side step's run is production's with the
    outcome mapped by `shiftRet` and the state embedded. -/
theorem bindStep_pending_simulates (ι : Insertion) (Q : EvalCall → Prop) (P : EvalState → Prop) (recp reco : EvalRec)
    (hkeep : ∀ c, Q c → Keeps P (reco c))
    (hrec : ∀ c, Q c → Simulates P (embed ι) (fun o₁ o₂ => o₂ = Except.map (shiftRet ι.site c) o₁)
      (recp (shiftCall ι.site c)) (reco c))
    (b : Builtin) (metadata : SequenceBuiltinMetadata) (args : List ResolvedArgumentAlgorithm) (ctx : EvalCtx)
    (env : ValEnv)
    {collectionItem : CallableCallItem} {controlItems : List CallableCallItem}
    (hQ : Q (.demandSequenceBuiltinCallItemValue collectionItem ctx env))
    (hQc : CoversControlDemands (fun x => Q (.demandSequenceBuiltinCallItemValue x ctx env))
      metadata.suffixArgs controlItems)
    (hitems : collectSequenceCallableCallItems args = collectionItem :: controlItems)
    (harity : controlItems.length = metadata.suffixArgs.length)
    {s₀ s₁ s₂ s₃ : EvalState} {item : CallableCallItem} {value : Result}
    {candidates : List (Nat × Nat)} {controls : List PreparedSequenceBuiltinSuffixArg}
    (hP : P s₁)
    (hprobe : ProbeMisses reco b collectionItem s₀ s₁)
    (hprobep : ProbeMisses recp b (shiftItem ι.site collectionItem) (embed ι s₀) (embed ι s₁))
    (hdemand : (reco.demandSequenceBuiltinCallItemValue collectionItem ctx env).runState s₁ = (.ok item, s₂))
    (hvalue : item.value? = some value)
    (hpending : pendingStageCandidates? b value = some candidates)
    (hcontrols : (EvalBody.bindSequenceBuiltinArguments.prepareControls reco b ctx env metadata.suffixArgs
        controlItems).runState s₂ = (.ok controls, s₃)) :
    (evalStep recp (shiftCall ι.site (.bindSequenceBuiltinArguments b metadata args ctx env))).runState
        (embed ι s₀) =
      (Except.map (shiftRet ι.site (.bindSequenceBuiltinArguments b metadata args ctx env))
          ((evalStep reco (.bindSequenceBuiltinArguments b metadata args ctx env)).runState s₀).1,
        embed ι ((evalStep reco (.bindSequenceBuiltinArguments b metadata args ctx env)).runState s₀).2) := by
  obtain ⟨hprod, hplan⟩ := bind_pending_inserted ι Q P recp reco hkeep hrec b metadata args ctx env hQ hQc hitems
    harity hP hprobe hprobep hdemand hvalue hpending hcontrols
  rw [hplan, hprod]
  rfl

/-- **Under the historical table the per-body equation fails at the pending exit** whenever a candidate moves: the
    plan side's step binds `shiftBound`'s candidates, never `historicalShiftBound`'s. -/
theorem bindStep_pending_historical_ne (ι : Insertion) (Q : EvalCall → Prop) (P : EvalState → Prop)
    (recp reco : EvalRec)
    (hkeep : ∀ c, Q c → Keeps P (reco c))
    (hrec : ∀ c, Q c → Simulates P (embed ι) (fun o₁ o₂ => o₂ = Except.map (shiftRet ι.site c) o₁)
      (recp (shiftCall ι.site c)) (reco c))
    (b : Builtin) (metadata : SequenceBuiltinMetadata) (args : List ResolvedArgumentAlgorithm) (ctx : EvalCtx)
    (env : ValEnv)
    {collectionItem : CallableCallItem} {controlItems : List CallableCallItem}
    (hQ : Q (.demandSequenceBuiltinCallItemValue collectionItem ctx env))
    (hQc : CoversControlDemands (fun x => Q (.demandSequenceBuiltinCallItemValue x ctx env))
      metadata.suffixArgs controlItems)
    (hitems : collectSequenceCallableCallItems args = collectionItem :: controlItems)
    (harity : controlItems.length = metadata.suffixArgs.length)
    {s₀ s₁ s₂ s₃ : EvalState} {item : CallableCallItem} {value : Result}
    {candidates : List (Nat × Nat)} {controls : List PreparedSequenceBuiltinSuffixArg}
    (hP : P s₁)
    (hprobe : ProbeMisses reco b collectionItem s₀ s₁)
    (hprobep : ProbeMisses recp b (shiftItem ι.site collectionItem) (embed ι s₀) (embed ι s₁))
    (hdemand : (reco.demandSequenceBuiltinCallItemValue collectionItem ctx env).runState s₁ = (.ok item, s₂))
    (hvalue : item.value? = some value)
    (hpending : pendingStageCandidates? b value = some candidates)
    (hcontrols : (EvalBody.bindSequenceBuiltinArguments.prepareControls reco b ctx env metadata.suffixArgs
        controlItems).runState s₂ = (.ok controls, s₃))
    (hmoved : shiftCandidates ι.site candidates ≠ candidates) :
    (evalStep recp (shiftCall ι.site (.bindSequenceBuiltinArguments b metadata args ctx env))).runState
        (embed ι s₀) ≠
      (.ok (historicalShiftBound ι.site (.pendingCandidates candidates controls)), embed ι s₃) :=
  bind_pending_historical_ne ι.site recp b metadata args ctx env
    (bind_pending_inserted ι Q P recp reco hkeep hrec b metadata args ctx env hQ hQc hitems harity hP hprobe hprobep
      hdemand hvalue hpending hcontrols).2 hmoved

/-! ## 6. The frozen E-33 and E-32 shift equalities under the current table

The frozen statements (`BoundCollectionAlternatives.shiftBound_ofProduct`, `toProduct_shiftBound`,
`IterationItemsErasure.legacyShiftBound_current`) name `historicalShiftBound`. With the current table they hold
with the former record's pending candidates shifted by `shiftCandidates`; everything else is the former shift. -/

/-- On EVERY former record, read in the precedence. -/
theorem shiftBound_ofProduct_current (σ : Site) (r : ProductBoundSequenceBuiltinArguments) :
    shiftBound σ (ofProduct r) =
      ofProduct { productShiftBound σ r with pending? := r.pending?.map (shiftCandidates σ) } := by
  rcases r with ⟨p, sa, _ | a, _ | slice, _ | cs⟩ <;> rfl

/-- On the records the former producer builds. -/
theorem toProduct_shiftBound_current (σ : Site) (x : BoundSequenceBuiltinArguments) :
    toProduct (shiftBound σ x) =
      { productShiftBound σ (toProduct x) with pending? := (toProduct x).pending?.map (shiftCandidates σ) } := by
  cases x <;> rfl

/-- On the E-32 former record of a current answer. -/
theorem legacyShiftBound_current_candidates (σ : Site) (x : BoundSequenceBuiltinArguments) :
    withIteration (toProduct (shiftBound σ x)) =
      { legacyShiftBound σ (withIteration (toProduct x)) with
        pending? := (toProduct x).pending?.map (shiftCandidates σ) } := by
  rw [toProduct_shiftBound_current, IterationItemsErasure.legacyShiftBound_withIteration]
  rfl

/-! ## 7. Witnesses

A three-cell production heap: the plan cell 0 (its content is immaterial; no binder step reads it), a pending
list's POSITION cell 1 and its VERDICT cell 2. The one candidate is `(1, 2)`. The plan side inserts ONE cell, its
callee link, with the plan cell 0 below it (`HeapInsertion.Frame` holds at every base below). Each witness shows
the cell every address denotes before and after the insertion. -/

namespace Witness

def planCell : NeedCell := { suspension := .collector [] }
def itemCell : NeedCell := { suspension := .ready (.atom 7, 1) }
def verdictCell : NeedCell := { suspension := .ready (.bool true, 1) }
def heap : Array NeedCell := #[planCell, itemCell, verdictCell]
def candidate : Nat × Nat := (1, 2)
/-- The cell the plan side inserts: its callee link. -/
def linkCell : NeedCell := { suspension := .collector [], invocation := .link }
/-- One cell inserted at `base`, plan cell 0. -/
def insertionAt (base : Nat) : Insertion := { base := base, cells := [linkCell], plan := 0 }
def state : EvalState := { needs := heap }

/-- Every insertion below satisfies the production-side frame of `HeapInsertion.Inserted`. -/
theorem frames : Frame 1 0 state ∧ Frame 2 0 state ∧ Frame 3 0 state := by decide

/-- Before the insertion the candidate denotes the position cell and the verdict cell. -/
theorem before : heap[candidate.1]? = some itemCell ∧ heap[candidate.2]? = some verdictCell := ⟨rfl, rfl⟩

/-- **The minimal witness** (base 1, both cells at or above the base). After the insertion the plan-side heap holds
    the link at 1, the position cell at 2 and the verdict cell at 3. The current shift's candidate `(2, 3)` denotes
    production's two cells; the historical table's `(1, 2)` denotes the inserted link as the position and the
    position cell as the verdict. -/
theorem above :
    (embedNeeds (insertionAt 1) heap)[0]? = some { planCell with callee := some 1 } ∧
    (embedNeeds (insertionAt 1) heap)[1]? = some linkCell ∧
    (embedNeeds (insertionAt 1) heap)[2]? = some itemCell ∧
    (embedNeeds (insertionAt 1) heap)[3]? = some verdictCell ∧
    shiftBound (insertionAt 1).site (.pendingCandidates [candidate] []) = .pendingCandidates [(2, 3)] [] ∧
    historicalShiftBound (insertionAt 1).site (.pendingCandidates [candidate] []) = .pendingCandidates [(1, 2)] [] :=
  ⟨rfl, rfl, rfl, rfl, rfl, rfl⟩

/-- **The pair straddles the base** (base 2: the position cell below, the verdict cell at the base). The plan-side
    heap holds the position cell at 1, the link at 2 and the verdict cell at 3. The current shift's `(1, 3)` denotes
    production's two cells; the historical `(1, 2)` denotes the position cell and the inserted link as the
    verdict. -/
theorem straddle :
    (embedNeeds (insertionAt 2) heap)[1]? = some itemCell ∧
    (embedNeeds (insertionAt 2) heap)[2]? = some linkCell ∧
    (embedNeeds (insertionAt 2) heap)[3]? = some verdictCell ∧
    shiftBound (insertionAt 2).site (.pendingCandidates [candidate] []) = .pendingCandidates [(1, 3)] [] ∧
    historicalShiftBound (insertionAt 2).site (.pendingCandidates [candidate] []) = .pendingCandidates [(1, 2)] [] :=
  ⟨rfl, rfl, rfl, rfl, rfl⟩

/-- **Both cells below the base** (base 3). The plan-side heap holds the position cell at 1, the verdict cell at 2 and
    the link at 3. Both tables keep `(1, 2)`, which denotes production's two cells. -/
theorem below :
    (embedNeeds (insertionAt 3) heap)[1]? = some itemCell ∧
    (embedNeeds (insertionAt 3) heap)[2]? = some verdictCell ∧
    (embedNeeds (insertionAt 3) heap)[3]? = some linkCell ∧
    shiftBound (insertionAt 3).site (.pendingCandidates [candidate] []) = .pendingCandidates [(1, 2)] [] ∧
    historicalShiftBound (insertionAt 3).site (.pendingCandidates [candidate] []) = .pendingCandidates [(1, 2)] [] :=
  ⟨rfl, rfl, rfl, rfl, rfl⟩

/-- The tables differ exactly where a candidate cell is at or above the base. -/
theorem tables_differ :
    shiftBound (insertionAt 1).site (.pendingCandidates [candidate] []) ≠
        historicalShiftBound (insertionAt 1).site (.pendingCandidates [candidate] []) ∧
      shiftBound (insertionAt 2).site (.pendingCandidates [candidate] []) ≠
        historicalShiftBound (insertionAt 2).site (.pendingCandidates [candidate] []) ∧
      shiftBound (insertionAt 3).site (.pendingCandidates [candidate] []) =
        historicalShiftBound (insertionAt 3).site (.pendingCandidates [candidate] []) := by
  refine ⟨fun h => ?_, fun h => ?_, rfl⟩
  · have := ((shiftBound_eq_historicalShiftBound_iff _ _).1 h) [candidate] [] rfl
    exact absurd this (by decide)
  · have := ((shiftBound_eq_historicalShiftBound_iff _ _).1 h) [candidate] [] rfl
    exact absurd this (by decide)

end Witness

end KatLang.HeapInsertionPendingCandidates
