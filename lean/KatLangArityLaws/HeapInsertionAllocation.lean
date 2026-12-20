import KatLangArityLaws.HeapInsertionControls
import KatLangArityLaws.StageControlCheck

open KatLang KatLang.CallPlan KatLang.EvaluatorCore

/-! Allocation, control checks and per-body simulations shared by the live consumers. -/
namespace KatLang.HeapInsertionAllocation

open KatLang.HeapInsertion
open KatLang.PlanAlgorithmBridge (Simulates BodyInserted)
open KatLang.PlanConservativity (Keeps)
theorem mapIdx_push {α β : Type} (f : Nat → α → β) (xs : Array α) (x : α) :
    (xs.push x).mapIdx f = (xs.mapIdx f).push (f xs.size x) := by
  apply Array.ext_getElem?
  intro i
  simp only [Array.getElem?_mapIdx, Array.getElem?_push, Array.size_mapIdx]
  split <;> simp_all

/-- Appending a production cell appends its embedding (at or above the insertion). -/
theorem embedNeeds_push (ι : Insertion) (h : Array NeedCell) (c : NeedCell) (hb : ι.base ≤ h.size) :
    embedNeeds ι (h.push c) = (embedNeeds ι h).push (embedCell ι h.size c) := by
  apply Array.ext_getElem?
  intro j
  have hb' : ι.base ≤ (h.push c).size := by rw [Array.size_push]; omega
  simp only [embedNeeds_getElem? ι _ hb', embedNeeds_getElem? ι h hb, Array.getElem?_push, embedNeeds_size ι h hb]
  by_cases h1 : j < ι.base
  · rw [ite_eq_left h1, ite_eq_left h1, ite_eq_right (by omega), ite_eq_right (by omega)]
  · by_cases h2 : j < ι.base + ι.cells.length
    · rw [ite_eq_right h1, ite_eq_left h2, ite_eq_right (by omega), ite_eq_right h1, ite_eq_left h2]
    · by_cases h3 : j = h.size + ι.cells.length
      · rw [ite_eq_right h1, ite_eq_right h2, ite_eq_left (by omega), ite_eq_left h3]
        have : j - ι.cells.length = h.size := by omega
        rw [this]
        rfl
      · rw [ite_eq_right h1, ite_eq_right h2, ite_eq_right (by omega), ite_eq_right h3, ite_eq_right h1, ite_eq_right h2]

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
    mp.runState (embed ι s) = (EvalOutcome.map f (mo.runState s).1, embed ι (mo.runState s).2) ∧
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
  · rw [hmo] at hgrow
    exact ⟨rfl, hgrow⟩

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
    stageControlMismatch? ds (cs.map (shiftSuffix σ)) index =
      stageControlMismatch? ds cs index := by
  induction ds generalizing cs index with
  | nil => cases cs <;> rfl
  | cons d ds ih =>
    cases cs with
    | nil => rfl
    | cons c cs =>
      obtain ⟨name, kind, deferred⟩ := d
      cases kind <;> cases deferred <;> cases c <;>
        simp only [List.map_cons, shiftSuffix, stageControlMismatch?, ih]

/-- **The stage control check under the insertion** (owner decision 2026-12-08): it reads the descriptors and the
    controls' count and kinds, which the shift keeps, and its refusals render no control, so on the shifted controls it
    is the same check, outcome and error alike. -/
theorem checkStageCallback_shift (σ : Site) (b : Builtin) (metadata : SequenceBuiltinMetadata)
    (controls : List PreparedSequenceBuiltinSuffixArg) :
    checkStageCallback b metadata (controls.map (shiftSuffix σ)) =
      checkStageCallback b metadata controls := by
  unfold checkStageCallback expectPreparedSequenceBuiltinSuffixArgAt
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

/-! ## 6. The discharged fragment of `BodyInserted` -/

/-- **`PlanAlgorithmBridge.BodyInserted` at ONE call `c`, on the production states `S` selects.** For every insertion
    of `count` cells at `base` with plan cell `plan` and every pair of recursive answers with `BodySimulates`' premises
    over `Q`, the plan-side step on the shifted call simulates production's step from the states of `P` that `S`
    selects (`S` may read production's recursive answers). -/
def BodyInsertedAt (Q : EvalCall → Prop) (P : EvalState → Prop) (base count plan : Nat) (c : EvalCall)
    (S : EvalRec → EvalState → Prop) : Prop :=
  ∀ ι : Insertion, ι.base = base → ι.cells.length = count → ι.plan = plan →
    ∀ recp reco : EvalRec, (∀ c, Q c → Keeps P (reco c)) →
      (∀ c, Q c → Simulates P (embed ι) (fun o₁ o₂ => o₂ = EvalOutcome.map (shiftRet ι.site c) o₁)
        (recp (shiftCall ι.site c)) (reco c)) →
      Simulates (fun s => P s ∧ S reco s) (embed ι) (fun o₁ o₂ => o₂ = EvalOutcome.map (shiftRet ι.site c) o₁)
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

theorem except_map_fuel_iff {α β : Type} (f : α → β) (o : EvalOutcome α) :
    EvalOutcome.map f o = .incomplete ↔ o = .incomplete := by
  cases o <;> simp [EvalOutcome.map]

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
  change ((EvalOutcome.ok s.needs.size : EvalOutcome Nat), { s with needs := s.needs.push cell }) = _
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

end KatLang.HeapInsertionAllocation
