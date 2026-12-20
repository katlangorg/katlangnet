import KatLangArityLaws.PlanAlgorithmBridge
import KatLangArityLaws.EvalMapLaws

open KatLang KatLang.CallPlan KatLang.EvaluatorCore

/-! Binding and control preparation under heap insertion. A view projection is inert
for the retained-collector probe, even when its source is a slice. -/
namespace KatLang.HeapInsertionControls

open KatLang.HeapInsertion KatLang.AddressInvariant
open KatLang.PlanAlgorithmBridge (Simulates embedCell_suspension)
open KatLang.PlanConservativity (Keeps)
open KatLang.EvalMapLaws (map_bind_left map_bind' map_error')

theorem Site.addr_eq_self_iff (σ : Site) (i : Nat) : σ.addr i = i ↔ i < σ.base ∨ σ.count = 0 := by
  unfold Site.addr
  split <;> omega

/-- The call items of shifted arguments are the shifted call items. -/
theorem collectSequenceCallableCallItems_shift (σ : Site) (args : List ResolvedArgumentAlgorithm) :
    collectSequenceCallableCallItems (args.map (shiftArgument σ)) =
      (collectSequenceCallableCallItems args).map (shiftItem σ) := by
  simp only [collectSequenceCallableCallItems, List.map_map]
  rfl

/-- The binder's retained-collector probe misses from `s₀` and ends in `s₁`: the builtin makes no probe
    (`s₁ = s₀`), or the probe of the collection item's cell answers `none`. -/
def ProbeMisses (rec : EvalRec) (b : Builtin) (collectionItem : CallableCallItem) (s₀ s₁ : EvalState) : Prop :=
  match b.readsRetainedCollector with
  | true => (EvalBody.retainedSliceAt? rec collectionItem.need).runState s₀ = (.ok none, s₁)
  | false => s₁ = s₀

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
  have hv : (shiftItem σ item).value? = item.value?.map (shiftResult σ) := rfl
  unfold prepareSequenceBuiltinSuffixArgItem
  cases hk : d.kind with
  | algorithm => rfl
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
  | algorithm => exact ⟨_, fun _ => rfl⟩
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
theorem prepareControls_cons (rec : EvalRec) (b : Builtin) (ctx : EvalCtx)
    (d : SequenceBuiltinSuffixArgDescriptor) (ds : List SequenceBuiltinSuffixArgDescriptor)
    (x : CallableCallItem) (xs : List CallableCallItem) :
    EvalBody.bindSequenceBuiltinArguments.prepareControls rec b ctx (d :: ds) (x :: xs) =
      ((match d.kind with
        | .algorithm => pure x
        | _ => if d.deferred then pure x else rec.demandSequenceBuiltinCallItemValue x ctx) :
          EvalM CallableCallItem) >>= fun item =>
      prepareSequenceBuiltinSuffixArgItem b d item >>= fun prepared =>
      EvalBody.bindSequenceBuiltinArguments.prepareControls rec b ctx ds xs >>= fun tail =>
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
  · rw [hm] at h; cases h

/-- The demand law is needed only for controls that the binder actually demands. Pair each
    descriptor with its supplied item and select its strict value and whole-number slots. -/
def CoversControlDemands (D : CallableCallItem → Prop) (ds : List SequenceBuiltinSuffixArgDescriptor)
    (xs : List CallableCallItem) : Prop :=
  ∀ d x, (d, x) ∈ ds.zip xs → d.kind ≠ .algorithm → d.deferred = false → D x

/-- **Control preparation over shifted call items**, from the plan-side answers to the control demands: whenever
    each completed demand from a state of `D` reaches a state of `D` and is answered on the plan side with the
    shifted item, from `T` of the entry state to `T` of the exit state, the prepared controls are the shifted
    controls. -/
theorem prepareControls_shift (σ : Site) (recp reco : EvalRec) (b : Builtin) (ctx : EvalCtx)
    (D : EvalState → Prop) (T : EvalState → EvalState) :
    ∀ (ds : List SequenceBuiltinSuffixArgDescriptor) (xs : List CallableCallItem) (s s' : EvalState)
      (controls : List PreparedSequenceBuiltinSuffixArg),
      CoversControlDemands (fun item => ∀ t item' t', D t →
        (reco.demandSequenceBuiltinCallItemValue item ctx).runState t = (.ok item', t') →
        D t' ∧ (recp.demandSequenceBuiltinCallItemValue (shiftItem σ item) (shiftCtx σ ctx)).runState (T t) = (.ok (shiftItem σ item'), T t')) ds xs →
      D s →
      (EvalBody.bindSequenceBuiltinArguments.prepareControls reco b ctx ds xs).runState s = (.ok controls, s') →
      D s' ∧ (EvalBody.bindSequenceBuiltinArguments.prepareControls recp b (shiftCtx σ ctx) ds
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
               else recp.demandSequenceBuiltinCallItemValue (shiftItem σ x) (shiftCtx σ ctx)) :
          EvalM CallableCallItem).runState (T s) = (.ok (shiftItem σ item), T t) := by
      cases hk : d.kind <;> simp only [hk] at hitem ⊢
      · cases hitem; exact ⟨hD, rfl⟩
      all_goals
        cases hdf : d.deferred <;> simp only [hdf, Bool.false_eq_true, ↓reduceIte] at hitem ⊢
        · exact hdemand d x List.mem_cons_self (by simp [hk]) hdf s item t hD hitem
        · cases hitem; exact ⟨hD, rfl⟩
    obtain ⟨hDt, hstep⟩ := hstep
    obtain ⟨hD'', htail'⟩ := prepareControls_shift σ recp reco b ctx D T ds xs t t'' tail
      (fun d' x' hm => hdemand d' x' (List.mem_cons_of_mem _ hm)) hDt htail
    refine ⟨hD'', ?_⟩
    rw [EvalM.bind_runState, hstep]
    dsimp only
    rw [EvalM.bind_runState, prepareSequenceBuiltinSuffixArgItem_shift, map_runState_of (ho (T t))]
    dsimp only
    rw [EvalM.bind_runState, htail']
    rfl

/-- A cell the retained-collector probe passes over without reading further: a Ready cell, an applied cell, or a
    written expression that is no static alias path read or has no caller owner. A collector is the probe's hit. -/
def ProbeInert : NeedSuspension → Prop
  | .ready _ => True
  | .viewTarget _ => True
  | .applied .. => True
  | .expression source caller _ => Expr.staticAliasPath? source = none ∨ caller.callStack = []
  | .collector _ => False

theorem probeInert_shift (σ : Site) {susp : NeedSuspension} (h : ProbeInert susp) :
    ProbeInert (shiftSuspension σ susp) := by
  cases susp with
  | ready v => trivial
  | viewTarget src => cases src <;> trivial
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
      | viewTarget _ => rfl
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

/-- The retained-collector probe misses when the builtin makes none or the collection cell
    is absent or inert. Production and the inserted plan then leave their states unchanged. -/
theorem probeMisses_inserted (ι : Insertion) (recp reco : EvalRec) (b : Builtin) (item : CallableCallItem)
    (s : EvalState) (hb : ι.base ≤ s.needs.size)
    (h : b.readsRetainedCollector = true →
      ∀ c, s.needs[item.need]? = some c → ProbeInert c.suspension) :
    ProbeMisses reco b item s s ∧ ProbeMisses recp b (shiftItem ι.site item) (embed ι s) (embed ι s) := by
  have hn : (shiftItem ι.site item).need = ι.site.addr item.need := rfl
  unfold ProbeMisses
  rw [hn]
  cases hrc : b.readsRetainedCollector with
  | false => exact ⟨rfl, rfl⟩
  | true =>
    have h := h hrc
    refine ⟨retainedSliceAt_inert reco item.need s h, ?_⟩
    apply retainedSliceAt_inert recp (ι.site.addr item.need) (embed ι s)
    intro c' hc'
    have hs : (embed ι s).needs = embedNeeds ι s.needs := rfl
    rw [hs, embedNeeds_shifted ι s.needs hb item.need] at hc'
    cases hc : s.needs[item.need]? with
    | none => rw [hc] at hc'; cases hc'
    | some c =>
      rw [hc] at hc'
      cases hc'
      rw [embedCell_suspension]
      exact probeInert_shift ι.site (h c hc)

/-- A recursive answer's simulation, forward: a completed production answer from a state of `P` is answered on the
    plan side, from `T` of that state, with its image under `f`, ending in `T` of production's state, which is in
    `P`. -/
theorem simulates_forward {α : Type} {P : EvalState → Prop} {T : EvalState → EvalState} {f : α → α}
    {mp mo : EvalM α} (h : Simulates P T (fun o₁ o₂ => o₂ = EvalOutcome.map f o₁) mp mo) (hk : Keeps P mo)
    {s s' : EvalState} {a : α} (hP : P s) (ho : mo.runState s = (.ok a, s')) :
    P s' ∧ mp.runState (T s) = (.ok (f a), T s') := by
  obtain ⟨-, hrun⟩ := h s hP
  have hne : (mo.runState s).1 ≠ .incomplete := by rw [ho]; nofun
  obtain ⟨hR, hT⟩ := hrun hne
  have hPs := hk s hP hne
  rw [ho] at hR hT hPs
  exact ⟨hPs, Prod.ext hR hT⟩

/-- The plan-side answers to the binder's demand requests, from `BodySimulates`' premises at an insertion. -/
theorem demand_forward (ι : Insertion) (Q : EvalCall → Prop) (P : EvalState → Prop) (recp reco : EvalRec)
    (hkeep : ∀ c, Q c → Keeps P (reco c))
    (hrec : ∀ c, Q c → Simulates P (embed ι) (fun o₁ o₂ => o₂ = EvalOutcome.map (shiftRet ι.site c) o₁)
      (recp (shiftCall ι.site c)) (reco c))
    (ctx : EvalCtx) (item : CallableCallItem) (hQ : Q (.demandSequenceBuiltinCallItemValue item ctx)) :
    ∀ s item' s', P s → (reco.demandSequenceBuiltinCallItemValue item ctx).runState s = (.ok item', s') →
      P s' ∧ (recp.demandSequenceBuiltinCallItemValue (shiftItem ι.site item) (shiftCtx ι.site ctx)).runState (embed ι s) = (.ok (shiftItem ι.site item'), embed ι s') :=
  fun _ _ _ hP ho => simulates_forward (hrec _ hQ) (hkeep _ hQ) hP ho
namespace Witness

def planCell : NeedCell := { suspension := .collector [] }
/-- The cell the plan side inserts: its callee link. -/
def linkCell : NeedCell := { suspension := .collector [], invocation := .link }
/-- One cell inserted at `base`, plan cell 0. -/
def insertionAt (base : Nat) : Insertion := { base := base, cells := [linkCell], plan := 0 }
end Witness
end KatLang.HeapInsertionControls
