import KatLangArityLaws.HeapInsertionPrivatePathsBody

open KatLang KatLang.CallPlan KatLang.EvaluatorCore

/-!
# The `.Algorithm` bridge over private paths (ledger E-18.11)

`PlanAlgorithmBridge.algorithm_core_bridge` composes two contracts at ONE insertion each, both over
`HeapInsertion.embed`: the receiver read from the entry domain and the tail from the admissible tail
entries. On `([[tick()]] == [[1]]).Algorithm(0)` the receiver-read contract is FALSE in all four written
forms (`HeapInsertionPrivatePathsGuards.formLocalized`): the read materializes a nested lazy list and the
plan side's path cell holds the translated numbers. This module composes the same two contracts over
`HeapInsertionPrivatePaths.embedPaths`, with the private-path records GROWING along the run.

* § 1 THE CONTRACT WITH PRIVATE PATHS (`InsertedPathsAt D G ι ρ mp mo`): from the production records and
  states of `D`, the plan-side run from `embedPaths ι S s` completes exactly when production's does, and
  then answers production's outcome shifted by `ρ` and ends in `embedPaths ι S' t` for records `S'` that
  grow `S` from `s`'s heap size (`HeapInsertionPrivatePathsBody.Grows`), with `t` in `G` under `S'`. The
  former contract is its case with no record (`insertedPathsAt_of_insertedAt`), and every simulation of
  `HeapInsertionPrivatePathsBody` gives it (`PathSim.insertedPathsAt`).
* § 2 THE PLAN SIDE FROM ANY READ (`planned_value_run_of`, `tail_bridge_of`): the plan's establishment,
  its receiver cell's completion shell and its tail, from any plan-side state that is the embedding of
  some state. With private paths that state is `retargetPaths` of production's. The plan cell, the
  parameter's cell and every other cell of the flight heap are no record, since every record is born
  after the flight (`recordAt?_none_of_grows`). A heap whose recorded callees belong to plan cells keeps
  that property under the translation (`planCallees_retarget`).
* § 3 THE BRIDGES. The non-parameter core composes the receiver read from the flight with NO record
  (`S = []` and `E`) into records `G`. It then composes the tail from those records and its admissible
  entries back into `G`. The conclusion is `HeapInsertionPrivatePaths.BridgedPaths` at
  `finalInsertion` with final records in `G`, every one born after the flight
  (`algorithm_core_bridge_paths`). The dot and grouped forms follow (`algorithm_bridge_dot_paths`,
  `algorithm_bridge_grouped_paths`). A parameter receiver inserts one cell
  (`algorithm_core_bridge_param_paths`, `algorithm_bridge_dot_param_paths`,
  `algorithm_bridge_grouped_param_paths`).
* § 4 THE FORMER BRIDGES ARE THE CASE WITH NO RECORD. `G := fun S _ => S = []` and the former contracts
  give back `Bridged` exactly. `algorithm_core_bridge_of_paths` and `algorithm_core_bridge_param_of_paths`
  re-derive the hypotheses and conclusions of `PlanAlgorithmBridge.algorithm_core_bridge` and
  `algorithm_core_bridge_param` through this module. The historical statements themselves are unchanged.

The premises of every former bridge are kept, apart from `cread` and `ctail`. These are now contracts
over private paths with a record domain `G` that implies `PathCells`. With `HistoryFrom`, the tail
extends the receiver's supplied event history (`tail_extends_history`).
`HeapInsertionPrivatePathsBridgeGuards` checks the structural contracts on the four-form witness.
Production discharge on arbitrary reached states and privacy along an entire run remain open.
-/

namespace KatLang.HeapInsertionPrivatePathsBridge

open KatLang.HeapInsertion KatLang.HeapInsertionPrivatePaths KatLang.HeapInsertionPrivatePathsBody
open KatLang.PlanAlgorithmBridge KatLang.PlanRouteBridge
open KatLang.AddressInvariant (Inv)
open KatLang.FiniteLoop (ctxOutcome ctx_run)
open KatLang.MemberStability (parameterAddressIn)

/-! ## 1. The contract with private paths -/

/-- **THE CONTRACT WITH PRIVATE PATHS at one insertion.** From the production records and states of `D`: the
    plan-side run of `mp` from `embedPaths ι S s` completes exactly when production's run of `mo` does, and a
    completed run answers production's outcome with its value shifted by `ρ` (an error unchanged) and ends in
    `embedPaths ι S' t` of production's final state `t`, for records `S'` that grow `S` from `s`'s heap size,
    with `t` in `G` under `S'`. -/
def InsertedPathsAt {α : Type} (D G : List PathCell → EvalState → Prop) (ι : Insertion) (ρ : Site → α → α)
    (mp mo : EvalM α) : Prop :=
  ∀ S s, D S s →
    ((mp.runState (embedPaths ι S s)).1 = .error .fuelExhausted ↔ (mo.runState s).1 = .error .fuelExhausted) ∧
    ((mo.runState s).1 ≠ .error .fuelExhausted →
      ∃ S', Grows s.needs.size S S' ∧ G S' (mo.runState s).2 ∧
        mp.runState (embedPaths ι S s) = (shiftExcept (ρ ι.site) (mo.runState s).1, embedPaths ι S' (mo.runState s).2))

/-- **The former contract is the case with no record**: `PlanAlgorithmBridge.InsertedAt` from `E` is the contract
    with private paths from `E` with no record, ending with no record. -/
theorem insertedPathsAt_of_insertedAt {α : Type} {E : EvalState → Prop} {ι : Insertion} {ρ : Site → α → α}
    {mp mo : EvalM α} (h : InsertedAt E ι ρ mp mo) :
    InsertedPathsAt (fun S s => S = [] ∧ E s) (fun S _ => S = []) ι ρ mp mo := by
  intro S s ⟨hS, hs⟩
  subst hS
  rw [embedPaths_nil]
  obtain ⟨hiff, hrun⟩ := h s hs
  refine ⟨hiff, fun hne => ⟨[], Grows.refl _ _, rfl, ?_⟩⟩
  rw [embedPaths_nil]
  exact hrun hne

/-- ... and conversely, with no record. -/
theorem insertedAt_of_insertedPathsAt {α : Type} {E : EvalState → Prop} {ι : Insertion} {ρ : Site → α → α}
    {mp mo : EvalM α} (h : InsertedPathsAt (fun S s => S = [] ∧ E s) (fun S _ => S = []) ι ρ mp mo) :
    InsertedAt E ι ρ mp mo := by
  intro s hs
  obtain ⟨hiff, hrun⟩ := h [] s ⟨rfl, hs⟩
  rw [embedPaths_nil] at hiff hrun
  refine ⟨hiff, fun hne => ?_⟩
  obtain ⟨S', -, hS', heq⟩ := hrun hne
  subst hS'
  rw [embedPaths_nil] at heq
  exact heq

/-- Every simulation over private paths gives the contract. -/
theorem PathSim.insertedPathsAt {α : Type} {D G : List PathCell → EvalState → Prop} {ι : Insertion}
    {ρ : Site → α → α} {mp mo : EvalM α} (h : PathSim D G ι (ρ ι.site) mp mo) : InsertedPathsAt D G ι ρ mp mo := by
  intro S s hs
  obtain ⟨hiff, hrun⟩ := h S s hs
  refine ⟨hiff, fun hne => ?_⟩
  obtain ⟨S', hg, -, hG, heq⟩ := hrun hne
  exact ⟨S', hg, hG, by rw [heq, shiftExcept_eq_map]⟩

/-! ## 2. The plan side from any plan-side read -/

/-- A record lists a cell born at or above the heap size it grew from, so every cell below is no record. -/
theorem recordAt?_none_of_grows {n i : Nat} {S : List PathCell} (hg : Grows n [] S) (hi : i < n) :
    recordAt? S i = none := by
  rw [recordAt?, List.find?_eq_none]
  intro r hr
  have := ((grows_nil_iff n S).1 hg) r hr
  simp only [beq_iff_eq]
  omega

/-- A cell that is no record reads the same in the translated state. -/
theorem retargetPaths_get_of_none (σ : Site) {S : List PathCell} {s : EvalState} {i : Nat}
    (h : recordAt? S i = none) : (retargetPaths σ S s).needs[i]? = s.needs[i]? := by
  rw [retargetPaths_getElem?]
  cases s.needs[i]? with
  | none => rfl
  | some c => rw [Option.map_some, retargetAt_of_none h]

/-- **A recorded callee still belongs to a plan cell after the translation**: a record holds a Ready path, which is
    no plan, so it records no callee; every other cell is unchanged. -/
theorem planCallees_retarget (σ : Site) {S : List PathCell} {s : EvalState} (hp : PlanCallees s)
    (hS : PathCells S s) : PlanCallees (retargetPaths σ S s) := by
  intro b cell hb hcal
  rw [retargetPaths_getElem?] at hb
  cases hc : s.needs[b]? with
  | none => rw [hc] at hb; cases hb
  | some c =>
    rw [hc, Option.map_some, Option.some.injEq] at hb
    subst hb
    cases hr : recordAt? S b with
    | none =>
      rw [retargetAt_of_none hr] at hcal ⊢
      exact hp b c hc hcal
    | some r =>
      have hmem := List.mem_of_find?_eq_some hr
      have hcell := List.find?_some hr
      simp only [beq_iff_eq] at hcell
      obtain ⟨c', hc', hsusp, -⟩ := hS r hmem
      rw [hcell, hc] at hc'
      injection hc' with hc'
      subst hc'
      have hcal' : c.callee.isSome := by
        unfold retargetAt at hcal
        rw [hr] at hcal
        exact hcal
      have := hp b c hc hcal'
      rw [hsusp] at this
      cases this

/-- **The plan side up to the receiver VALUE, from any plan-side read.** As `PlanAlgorithmBridge.planned_value_run`,
    with the plan side's receiver read given as an equation: from the embedding of the flight state at the plan's
    insertion with its receiver cell `evaluating`, it answers the shifted completed outcome `o` and ends in the
    embedding of a state `y` at least as long as the flight's. The plan's head then answers that outcome and ends in
    the embedding of `y` with the receiver cell completed with the memoized outcome. -/
theorem planned_value_run_of (a : Nat) (x : EvalState) (ca : NeedCell) (shape : NeedPlan.CallShape)
    (receiver fallback : Expr) (hinv : Inv x) (ha : x.needs[a]? = some ca) (hnone : ca.callee = none)
    (hshape : NeedPlan.ofSuspension? ca.suspension = some shape) (hroute : ca.route = some .algorithm)
    (hedge : shape.callee = .dotMember receiver "Algorithm" fallback none) (hnp : ∀ p, receiver ≠ .param p)
    (o : Except Error Result) (y : EvalState) (ho : o ≠ .error .fuelExhausted) (hle : x.needs.size ≤ y.needs.size)
    (hrun : (invocationReceiverValue receiver shape.caller shape.values).runState
        (embed (planInsertion x.needs.size a shape.callee shape.caller shape.values .evaluating) x) =
      (shiftExcept (shiftResult ⟨x.needs.size, 2⟩) o,
        embed (planInsertion x.needs.size a shape.callee shape.caller shape.values .evaluating) y)) :
    (NeedPlan.calleeCell productionPlanRoute.classify a >>= plannedValue).runState x =
      (shiftExcept (shiftResult ⟨x.needs.size, 2⟩) o,
        embed (planInsertion x.needs.size a shape.callee shape.caller shape.values
          (.completed (receiverMemo ⟨x.needs.size, 2⟩ o))) y) := by
  obtain ⟨x₁, hcal, hrcv⟩ := establish_run a x ca shape receiver fallback hinv ha hnone hshape hroute hedge hnp
  have hlink : linkEdge? shape.callee = some (receiver, fallback) := by rw [hedge]; exact linkEdge_algorithm _ _
  have hplan : NeedPlan.callShape? shape.callee shape.caller shape.values = none := by rw [hedge]; rfl
  have hle0 : (planInsertion x.needs.size a shape.callee shape.caller shape.values .suspended).base ≤ x.needs.size :=
    Nat.le_refl _
  have hgetL : (embed (planInsertion x.needs.size a shape.callee shape.caller shape.values .suspended) x).needs[x.needs.size]? =
      some (linkCell shape.callee shape.caller shape.values (x.needs.size + 1)) :=
    embedNeeds_inserted (planInsertion x.needs.size a shape.callee shape.caller shape.values .suspended) x.needs hle0 0
      (Nat.zero_lt_succ 1)
  have hgetR : (embed (planInsertion x.needs.size a shape.callee shape.caller shape.values .suspended) x).needs[x.needs.size + 1]? =
      some (receiverCellOf shape.callee shape.caller shape.values .suspended) :=
    embedNeeds_inserted (planInsertion x.needs.size a shape.callee shape.caller shape.values .suspended) x.needs hle0 1
      (Nat.lt_succ_self 1)
  have hmark : withState (x.needs.size + 1) .evaluating
      (embed (planInsertion x.needs.size a shape.callee shape.caller shape.values .suspended) x) =
      embed (planInsertion x.needs.size a shape.callee shape.caller shape.values .evaluating) x :=
    embed_modify_inserted (planInsertion x.needs.size a shape.callee shape.caller shape.values .suspended) x hle0 1
      (Nat.lt_succ_self 1) (fun c => { c with state := .evaluating })
  have hcp : ProductionCompletes (invocationReceiverValue receiver shape.caller shape.values)
      (embed (planInsertion x.needs.size a shape.callee shape.caller shape.values .evaluating) x) := by
    unfold ProductionCompletes
    rw [hrun]
    cases o with
    | ok v => nofun
    | error e => cases e <;> first | exact absurd rfl ho | nofun
  have hgetR3 : (embed (planInsertion x.needs.size a shape.callee shape.caller shape.values .evaluating) x).needs[x.needs.size + 1]? =
      some (receiverCellOf shape.callee shape.caller shape.values .evaluating) :=
    embedNeeds_inserted (planInsertion x.needs.size a shape.callee shape.caller shape.values .evaluating) x.needs hle0 1
      (Nat.lt_succ_self 1)
  have hsup := receiver_cell_run (x.needs.size + 1) shape.callee receiver fallback shape.caller shape.values
    (embed (planInsertion x.needs.size a shape.callee shape.caller shape.values .evaluating) x) _ hlink hgetR3 rfl hcp
  have hsupRun : (reCountValueBoundary <$> evalSuppliedAt (x.needs.size + 1) shape.callee shape.caller shape.values).runState
      (withState (x.needs.size + 1) .evaluating
        (embed (planInsertion x.needs.size a shape.callee shape.caller shape.values .suspended) x)) =
      (receiverMemo ⟨x.needs.size, 2⟩ o,
        embed (planInsertion x.needs.size a shape.callee shape.caller shape.values .evaluating) y) := by
    rw [hmark, map_run, hsup, bind_run, hrun]
    cases o <;> rfl
  have hsupc : ProductionCompletes (evalSuppliedAt (x.needs.size + 1) shape.callee shape.caller shape.values)
      (withState (x.needs.size + 1) .evaluating
        (embed (planInsertion x.needs.size a shape.callee shape.caller shape.values .suspended) x)) := by
    unfold ProductionCompletes
    rw [hmark, hsup, bind_run, hrun]
    cases o with
    | ok v => nofun
    | error e => cases e <;> first | exact absurd rfl ho | nofun
  have hdem := demand_expression_run (x.needs.size + 1)
    (embed (planInsertion x.needs.size a shape.callee shape.caller shape.values .suspended) x)
    (receiverCellOf shape.callee shape.caller shape.values .suspended) shape.callee shape.caller shape.values
    hgetR rfl rfl hplan hsupc
  rw [hsupRun] at hdem
  have hmemo : withState (x.needs.size + 1) (.completed (receiverMemo ⟨x.needs.size, 2⟩ o))
      (embed (planInsertion x.needs.size a shape.callee shape.caller shape.values .evaluating) y) =
      embed (planInsertion x.needs.size a shape.callee shape.caller shape.values
        (.completed (receiverMemo ⟨x.needs.size, 2⟩ o))) y :=
    embed_modify_inserted (planInsertion x.needs.size a shape.callee shape.caller shape.values .evaluating) y hle 1
      (Nat.lt_succ_self 1) (fun c => { c with state := .completed (receiverMemo ⟨x.needs.size, 2⟩ o) })
  have hninc : (receiverMemo ⟨x.needs.size, 2⟩ o).isIncomplete = false := by
    cases o with
    | ok v => rfl
    | error e => cases e <;> first | exact absurd rfl ho | rfl
  have hshell : (demandNeedRecursive (x.needs.size + 1)).runState
      (embed (planInsertion x.needs.size a shape.callee shape.caller shape.values .suspended) x) =
      (receiverMemo ⟨x.needs.size, 2⟩ o,
        embed (planInsertion x.needs.size a shape.callee shape.caller shape.values
          (.completed (receiverMemo ⟨x.needs.size, 2⟩ o))) y) := by
    rw [hdem]
    unfold shellOutcome
    simp only [hninc, Bool.false_eq_true, ite_false]
    rw [hmemo]
  have hprv : plannedReceiverValue (linkCell shape.callee shape.caller shape.values (x.needs.size + 1))
      (x.needs.size + 1) = Prod.fst <$> demandNeedRecursive (x.needs.size + 1) :=
    plannedReceiverValue_cell _ _ shape.callee receiver fallback shape.caller shape.values rfl hlink hnp
  rw [bind_run, hcal]
  unfold plannedValue
  simp only [bind_run, hrcv, get_run, hgetL]
  rw [hprv, map_run, hshell]
  cases o <;> rfl

/-- **The plan side's tail from any plan-side state.** As `PlanAlgorithmBridge.tail_bridge`, from the embedding of a
    state `y` holding the plan cell `a` (a written invocation below the base) whose recorded callees belong to plan
    cells, with the link recording its receiver cell `rc` completed with the shifted VALUE, when the plan side's
    `algorithmOfValue` over that VALUE from the embedding completes with the pair `R`. -/
theorem tail_bridge_of (a : Nat) (shape : NeedPlan.CallShape) (ι : Insertion) (rc : Nat) (y : EvalState)
    (v : Result) (ca cl cr : NeedCell) (cnt : Nat)
    (hplan : ι.plan = a) (hlt : a < ι.base) (hle : ι.base ≤ y.needs.size) (hplans : PlanCallees y)
    (hca : y.needs[a]? = some ca) (hplanCell : (NeedPlan.ofSuspension? ca.suspension).isSome)
    (hyl : (embed ι y).needs[ι.base]? = some cl) (hrcv : cl.receiver = some rc)
    (hyr : (embed ι y).needs[rc]? = some cr)
    (hst : cr.state = .completed (.ok (shiftResult ι.site v, cnt)))
    (R : Except Error CountedResult × EvalState) (hR : R.1 ≠ .error .fuelExhausted)
    (hrun : (algorithmOfValue (shiftResult ι.site v) (some shape.args) shape.caller shape.values).runState
      (embed ι y) = R) :
    (planTail a shape shape.ctxMsg (shiftResult ι.site v)).runState (embed ι y) = ctxOutcome shape.ctxMsg R := by
  have hya := embedNeeds_below ι y.needs hle a hlt ca hca
  have hcal : (embedCell ι a ca).callee = some ι.base := by
    rw [← hplan]; exact embedCell_plan_callee ι ca
  have hplans' : ∀ p cell, shiftResult ι.site v = .callRef p →
      (embed ι y).needs[p]? = some cell → cell.callee.isSome →
      (NeedPlan.ofSuspension? cell.suspension).isSome := by
    intro p cell hv hcell hcal'
    obtain ⟨p₀, -, hp⟩ := shiftResult_callRef_inv _ v p hv
    subst hp
    have hsh := embedNeeds_shifted ι y.needs hle p₀
    have hcell' : (embedNeeds ι y.needs)[ι.site.addr p₀]? = some cell := hcell
    rw [hsh] at hcell'
    cases hc₀ : y.needs[p₀]? with
    | none => rw [hc₀] at hcell'; cases hcell'
    | some cell₀ =>
      rw [hc₀] at hcell'
      simp only [Option.map_some, Option.some.injEq] at hcell'
      subst hcell'
      rw [embedCell_suspension, ofSuspension_shift_isSome]
      by_cases hap : ι.plan = p₀
      · rw [hplan] at hap
        subst hap
        rw [hca] at hc₀
        injection hc₀ with hc₀
        subst hc₀
        exact hplanCell
      · have hcal₀ : cell₀.callee.isSome := by
          rw [embedCell_callee_other _ _ _ hap] at hcal'
          cases hcc : cell₀.callee with
          | none => rw [hcc] at hcal'; cases hcal'
          | some c => rfl
        exact hplans p₀ cell₀ hc₀ hcal₀
  have htail := plan_tail_run a ι.base rc shape shape.ctxMsg (shiftResult ι.site v) (embed ι y)
    _ cl cr cnt hya hcal hyl hrcv hyr hst hplans'
  have hcp : ProductionCompletes (algorithmOfValue (shiftResult ι.site v) (some shape.args)
      shape.caller shape.values) (embed ι y) := by
    unfold ProductionCompletes
    rw [hrun]
    exact hR
  have hcc := (algorithmOfValue_completes_iff _ _ _ _ _).1 hcp
  rw [← algorithmOfValue_eq _ _ _ _ _ hcc, hrun] at htail
  exact htail

/-! ## 3. The bridges over private paths -/

theorem shiftExcept_ne_fuel {α : Type} (f : α → α) {o : Except Error α} (h : o ≠ .error .fuelExhausted) :
    shiftExcept f o ≠ .error .fuelExhausted := by
  cases o with
  | ok _ => nofun
  | error e => exact fun h' => h (by injection h' with h'; rw [h'])

/-- **THE `.Algorithm` BRIDGE OVER PRIVATE PATHS, at the production core.** The premises of
    `PlanAlgorithmBridge.algorithm_core_bridge`, with its two contracts over `embedPaths` and a record domain `G`
    implying `PathCells`:

    * `cread` — from the entry domain with NO record (the plan side's flight state is `embed` of `x`), the plan's
      receiver read at its insertion with the receiver cell `evaluating` ends in `embedPaths` of production's
      state, the records grown into `G`;
    * `ctail` — for each receiver VALUE `v`, from the admissible tail entries of `v` with records in `G`, the tail at
      the insertion with the receiver cell completed with `v` ends in `embedPaths` of production's state, the
      records grown in `G`.

    Then the plan's ordinary call and production are `BridgedPaths` at `finalInsertion`, for final records in `G`
    that were all born after the flight. Completion is assumed of the production side only. -/
theorem algorithm_core_bridge_paths (E : EvalState → Prop) (G : List PathCell → EvalState → Prop)
    (hG : ∀ S t, G S t → PathCells S t) (a : Nat) (shape : NeedPlan.CallShape)
    (receiver fallback : Expr) (x : EvalState) (ca : NeedCell)
    (hedge : shape.callee = .dotMember receiver "Algorithm" fallback none) (hnp : ∀ p, receiver ≠ .param p)
    (ha : x.needs[a]? = some ca) (hshape : NeedPlan.ofSuspension? ca.suspension = some shape)
    (hroute : ca.route = some .algorithm) (hnone : ca.callee = none)
    (hinv : Inv x) (hE : E x)
    (cread : InsertedPathsAt (fun S s => S = [] ∧ E s) G
      (planInsertion x.needs.size a shape.callee shape.caller shape.values .evaluating) shiftResult
      (invocationReceiverValue receiver shape.caller shape.values)
      (invocationReceiverValue receiver shape.caller shape.values))
    (kread : KeepsOn E (Unrecorded a) (invocationReceiverValue receiver shape.caller shape.values))
    (hentry : ∀ v t, After E (invocationReceiverValue receiver shape.caller shape.values) v t → PlanCallees t)
    (ctail : ∀ v, InsertedPathsAt
      (fun S t => After E (invocationReceiverValue receiver shape.caller shape.values) v t ∧ G S t) G
      (planInsertion x.needs.size a shape.callee shape.caller shape.values
        (.completed (receiverMemo ⟨x.needs.size, 2⟩ (.ok v))))
      shiftCounted
      (algorithmOfValue (shiftResult ⟨x.needs.size, 2⟩ v) (some shape.args) shape.caller shape.values)
      (algorithmOfValue v (some shape.args) shape.caller shape.values))
    (ktail : ∀ v, KeepsOn (After E (invocationReceiverValue receiver shape.caller shape.values) v) (Unrecorded a)
      (algorithmOfValue v (some shape.args) shape.caller shape.values))
    (hcomp : ProductionCompletes
      (algorithmProduction shape.ctxMsg receiver shape.args shape.caller shape.values) x) :
    ∃ S, Grows x.needs.size [] S ∧
      G S ((algorithmProduction shape.ctxMsg receiver shape.args shape.caller shape.values).runState x).2 ∧
      BridgedPaths (finalInsertion x a shape receiver) S
        ((ordinaryCall productionPlanRoute a shape .algorithm).runState x)
        ((algorithmProduction shape.ctxMsg receiver shape.args shape.caller shape.values).runState x) := by
  have halt : a < x.needs.size := valid_of_get ha
  -- production's receiver read completes
  have hU1c : ProductionCompletes (invocationReceiverValue receiver shape.caller shape.values) x := by
    intro hinc
    apply hcomp
    unfold algorithmProduction algorithmCore
    rw [map_run, ctx_run, bind_run]
    rcases hr : (invocationReceiverValue receiver shape.caller shape.values).runState x with ⟨o, t⟩
    rw [hr] at hinc
    simp only at hinc
    subst hinc
    rfl
  -- the receiver read under its contract: records `S₁`, born after the flight
  obtain ⟨-, hrun₁⟩ := cread [] x ⟨rfl, hE⟩
  obtain ⟨S₁, hg₁, hG₁, hrun₁⟩ := hrun₁ hU1c
  rw [embedPaths_nil] at hrun₁
  have hK1 : HeapKept x.needs ((invocationReceiverValue receiver shape.caller shape.values).runState x).2.needs :=
    disciplined_invocationReceiverValue receiver shape.caller shape.values x
  have hhead := planned_value_run_of a x ca shape receiver fallback hinv ha hnone hshape hroute hedge hnp
    ((invocationReceiverValue receiver shape.caller shape.values).runState x).1
    (retargetPaths ⟨x.needs.size, 2⟩ S₁ ((invocationReceiverValue receiver shape.caller shape.values).runState x).2)
    hU1c (by rw [retargetPaths_size]; exact heapKept_size hK1) hrun₁
  have hframe := production_frame E a shape.ctxMsg receiver shape.args shape.caller shape.values x ca ha hE kread
    ktail hcomp
  -- the plan's run, branch by branch on production's receiver read
  obtain ⟨S, hgS, hGS, hplanRun⟩ : ∃ S, Grows x.needs.size [] S ∧
      G S ((algorithmProduction shape.ctxMsg receiver shape.args shape.caller shape.values).runState x).2 ∧
      (algorithmPlanCall a shape).runState x =
        (shiftExcept (shiftCounted ⟨x.needs.size, 2⟩)
            ((algorithmProduction shape.ctxMsg receiver shape.args shape.caller shape.values).runState x).1,
          embedPaths (finalInsertion x a shape receiver) S
            ((algorithmProduction shape.ctxMsg receiver shape.args shape.caller shape.values).runState x).2) := by
    unfold finalInsertion
    unfold algorithmProduction algorithmCore at hcomp ⊢
    unfold ProductionCompletes at hcomp
    rw [map_run, ctx_run, bind_run] at hcomp ⊢
    rw [algorithmPlanCall_split, map_run, bind_run, ctx_run, hhead]
    rcases hr : (invocationReceiverValue receiver shape.caller shape.values).runState x with ⟨o₁, x₄⟩
    rw [hr] at hcomp hK1 hG₁
    simp only at hK1 hG₁
    have hle₄ : x.needs.size ≤ x₄.needs.size := heapKept_size hK1
    cases o₁ with
    | error e =>
      refine ⟨S₁, hg₁, ?_, ?_⟩
      · cases e <;> first | exact absurd rfl hcomp | exact hG₁
      · simp only at hcomp
        cases e <;> first | exact absurd rfl hcomp | rfl
    | ok v =>
      dsimp only at hcomp ⊢
      -- production's tail completes
      have htc : ProductionCompletes (algorithmOfValue v (some shape.args) shape.caller shape.values) x₄ := by
        intro hinc
        apply hcomp
        rcases ht : (algorithmOfValue v (some shape.args) shape.caller shape.values).runState x₄ with ⟨o, t⟩
        rw [ht] at hinc
        simp only at hinc
        subst hinc
        rfl
      -- the tail under its contract, from the records the read left
      obtain ⟨-, hrun₂⟩ := ctail v S₁ x₄ ⟨⟨x, hE, hr⟩, hG₁⟩
      obtain ⟨S₂, hg₂, hG₂, hrun₂⟩ := hrun₂ htc
      have hnoA : recordAt? S₁ a = none := recordAt?_none_of_grows hg₁ halt
      obtain ⟨ca₄, hca₄, kca⟩ := hK1 a ca ha
      have hplanCell : (NeedPlan.ofSuspension? ca₄.suspension).isSome := by
        rw [kca.suspension, hshape]; rfl
      have hle₄' : x.needs.size ≤ (retargetPaths ⟨x.needs.size, 2⟩ S₁ x₄).needs.size := by
        rw [retargetPaths_size]; exact hle₄
      have hyl := embedNeeds_inserted (planInsertion x.needs.size a shape.callee shape.caller shape.values
        (.completed (receiverMemo ⟨x.needs.size, 2⟩ (.ok v)))) (retargetPaths ⟨x.needs.size, 2⟩ S₁ x₄).needs
        hle₄' 0 (Nat.zero_lt_succ 1)
      have hyr := embedNeeds_inserted (planInsertion x.needs.size a shape.callee shape.caller shape.values
        (.completed (receiverMemo ⟨x.needs.size, 2⟩ (.ok v)))) (retargetPaths ⟨x.needs.size, 2⟩ S₁ x₄).needs
        hle₄' 1 (Nat.lt_succ_self 1)
      have hne₂ : ((algorithmOfValue v (some shape.args) shape.caller shape.values).runState x₄).1 ≠
          .error .fuelExhausted := htc
      have htail := tail_bridge_of a shape
        (planInsertion x.needs.size a shape.callee shape.caller shape.values
          (.completed (receiverMemo ⟨x.needs.size, 2⟩ (.ok v)))) (x.needs.size + 1)
        (retargetPaths ⟨x.needs.size, 2⟩ S₁ x₄) v ca₄ _ _
        (Result.valueCount (shiftResult ⟨x.needs.size, 2⟩ v)) rfl halt hle₄'
        (planCallees_retarget _ (hentry v x₄ ⟨x, hE, hr⟩) (hG _ _ hG₁))
        (by rw [retargetPaths_get_of_none _ hnoA]; exact hca₄) hplanCell hyl rfl hyr rfl _
        (shiftExcept_ne_fuel _ hne₂) hrun₂
      simp only [planInsertion_site] at htail
      rcases ht : (algorithmOfValue v (some shape.args) shape.caller shape.values).runState x₄ with ⟨o₂, x₅⟩
      rw [ht] at hcomp htail hG₂
      have hne₂' : o₂ ≠ .error .fuelExhausted := by
        intro h
        subst h
        exact hcomp rfl
      refine ⟨S₂, hg₁.trans hg₂ hle₄, ?_, ?_⟩
      · cases o₂ with
        | ok r => exact hG₂
        | error e => cases e <;> first | exact absurd rfl hne₂' | exact hG₂
      · have hctxv : ctxOutcome shape.ctxMsg
            (shiftExcept (shiftResult ⟨x.needs.size, 2⟩) (Except.ok v),
              embed (planInsertion x.needs.size a shape.callee shape.caller shape.values
                (.completed (receiverMemo ⟨x.needs.size, 2⟩ (.ok v)))) (retargetPaths ⟨x.needs.size, 2⟩ S₁ x₄)) =
            (.ok (shiftResult ⟨x.needs.size, 2⟩ v),
              embed (planInsertion x.needs.size a shape.callee shape.caller shape.values
                (.completed (receiverMemo ⟨x.needs.size, 2⟩ (.ok v)))) (retargetPaths ⟨x.needs.size, 2⟩ S₁ x₄)) :=
          rfl
        rw [hctxv]
        dsimp only
        rw [htail]
        cases o₂ with
        | ok r =>
          show ((Except.ok (reCountValueBoundary (shiftCounted ⟨x.needs.size, 2⟩ r)) : Except Error CountedResult), _) = _
          rw [reCount_shift]
          rfl
        | error e => cases e <;> first | exact absurd rfl hne₂' | rfl
  have hplanc : ((algorithmPlanCall a shape).runState x).1 ≠ .error .fuelExhausted := by
    rw [hplanRun]
    exact shiftExcept_ne_fuel _ hcomp
  have hrunEq := (ordinaryCall_algorithm_is_production a shape x hplanc).trans hplanRun
  exact ⟨S, hgS, hGS, congrArg Prod.fst hrunEq, hframe, hG _ _ hGS, congrArg Prod.snd hrunEq⟩


theorem InsertedPathsAt.mono {α : Type} {D D' G G' : List PathCell → EvalState → Prop} {ι : Insertion}
    {ρ : Site → α → α} {mp mo : EvalM α} (h : InsertedPathsAt D G ι ρ mp mo) (hD : ∀ S s, D' S s → D S s)
    (hG : ∀ S s, G S s → G' S s) : InsertedPathsAt D' G' ι ρ mp mo := by
  intro S s hs
  obtain ⟨hiff, hrun⟩ := h S s (hD S s hs)
  refine ⟨hiff, fun hne => ?_⟩
  obtain ⟨S', hg, hG', heq⟩ := hrun hne
  exact ⟨S', hg, hG _ _ hG', heq⟩

/-- **THE `.Algorithm` BRIDGE OVER PRIVATE PATHS, dot form `target.Algorithm(args)`**, when selection chooses the
    intrinsic: `PlanAlgorithmBridge.algorithm_bridge_dot` with its two contracts over private paths. -/
theorem algorithm_bridge_dot_paths (E : EvalState → Prop) (G : List PathCell → EvalState → Prop)
    (hG : ∀ S t, G S t → PathCells S t) (a : Nat) (target fallback : Expr) (args : OutputBundle)
    (ctx : EvalCtx) (env : ValEnv) (x x' : EvalState) (alg? : Option Algorithm) (ca : NeedCell)
    (hnp : ∀ p, target ≠ .param p)
    (ha : x.needs[a]? = some ca)
    (hsus : ca.suspension = .expression (.dotMember target "Algorithm" fallback (some args)) ctx env)
    (hroute : ca.route = some .algorithm) (hnone : ca.callee = none)
    (hprobe : (resolveDotReceiver? target ctx).runState x = (.ok alg?, x'))
    (hmiss : selectDotEdge ctx target "Algorithm" alg? = .ok (.miss .algorithm))
    (hinv : Inv x) (hE : E x)
    (cread : InsertedPathsAt (fun S s => S = [] ∧ E s) G
      (planInsertion x.needs.size a (.dotMember target "Algorithm" fallback none) ctx env .evaluating)
      shiftResult (invocationReceiverValue target ctx env) (invocationReceiverValue target ctx env))
    (kread : KeepsOn E (Unrecorded a) (invocationReceiverValue target ctx env))
    (hentry : ∀ v t, After E (invocationReceiverValue target ctx env) v t → PlanCallees t)
    (ctail : ∀ v, InsertedPathsAt (fun S t => After E (invocationReceiverValue target ctx env) v t ∧ G S t) G
      (planInsertion x.needs.size a (.dotMember target "Algorithm" fallback none) ctx env
        (.completed (receiverMemo ⟨x.needs.size, 2⟩ (.ok v))))
      shiftCounted
      (algorithmOfValue (shiftResult ⟨x.needs.size, 2⟩ v) (some args) ctx env)
      (algorithmOfValue v (some args) ctx env))
    (ktail : ∀ v, KeepsOn (After E (invocationReceiverValue target ctx env) v) (Unrecorded a)
      (algorithmOfValue v (some args) ctx env))
    (hprod : ProductionCompletes (evalCounted (.dotMember target "Algorithm" fallback (some args)) ctx env) x) :
    ∃ S, Grows x.needs.size [] S ∧
      G S ((reCountValueBoundary <$> evalCounted (.dotMember target "Algorithm" fallback (some args)) ctx env).runState
        x).2 ∧
      BridgedPaths (finalInsertion x a (dotShape target fallback args ctx env) target) S
        ((ordinaryCall productionPlanRoute a (dotShape target fallback args ctx env) .algorithm).runState x)
        ((reCountValueBoundary <$> evalCounted (.dotMember target "Algorithm" fallback (some args)) ctx env).runState
          x) := by
  have hprodEq : (algorithmProduction (CtxMsg.dotCall target "Algorithm") target args ctx env).runState x =
      (reCountValueBoundary <$> evalCounted (.dotMember target "Algorithm" fallback (some args)) ctx env).runState x := by
    unfold algorithmProduction
    rw [map_run, map_run, ctx_run, dot_is_core target fallback args ctx env x x' alg? hprobe hmiss hprod]
  have hcomp : ProductionCompletes (algorithmProduction (CtxMsg.dotCall target "Algorithm") target args ctx env) x := by
    unfold ProductionCompletes
    rw [hprodEq]
    exact map_completes _ _ x hprod
  have h := algorithm_core_bridge_paths E G hG a (dotShape target fallback args ctx env) target fallback x ca rfl hnp
    ha (by rw [hsus]; rfl) hroute hnone hinv hE cread kread hentry ctail ktail hcomp
  have he : algorithmProduction (NeedPlan.CallShape.ctxMsg (dotShape target fallback args ctx env)) target
      (dotShape target fallback args ctx env).args (dotShape target fallback args ctx env).caller
      (dotShape target fallback args ctx env).values =
      algorithmProduction (CtxMsg.dotCall target "Algorithm") target args ctx env := rfl
  rw [he, hprodEq] at h
  exact h

/-- **THE `.Algorithm` BRIDGE OVER PRIVATE PATHS, grouped form `(receiver.Algorithm)(args)`**:
    `PlanAlgorithmBridge.algorithm_bridge_grouped` with its two contracts over private paths. -/
theorem algorithm_bridge_grouped_paths (E : EvalState → Prop) (G : List PathCell → EvalState → Prop)
    (hG : ∀ S t, G S t → PathCells S t) (a : Nat) (receiver fallback : Expr) (args : OutputBundle)
    (ctx : EvalCtx) (env : ValEnv) (s x : EvalState) (ca : NeedCell)
    (hnp : ∀ p, receiver ≠ .param p)
    (hdecided : (withCtx (CtxMsg.call (.dotMember receiver "Algorithm" fallback none))
      (algorithmIntrinsicRoute receiver ctx)).runState s = (.ok true, x))
    (ha : x.needs[a]? = some ca)
    (hsus : ca.suspension = .expression (.call (.dotMember receiver "Algorithm" fallback none) args) ctx env)
    (hroute : ca.route = some .algorithm) (hnone : ca.callee = none)
    (hinv : Inv x) (hE : E x)
    (cread : InsertedPathsAt (fun S s => S = [] ∧ E s) G
      (planInsertion x.needs.size a (.dotMember receiver "Algorithm" fallback none) ctx env .evaluating)
      shiftResult (invocationReceiverValue receiver ctx env) (invocationReceiverValue receiver ctx env))
    (kread : KeepsOn E (Unrecorded a) (invocationReceiverValue receiver ctx env))
    (hentry : ∀ v t, After E (invocationReceiverValue receiver ctx env) v t → PlanCallees t)
    (ctail : ∀ v, InsertedPathsAt (fun S t => After E (invocationReceiverValue receiver ctx env) v t ∧ G S t) G
      (planInsertion x.needs.size a (.dotMember receiver "Algorithm" fallback none) ctx env
        (.completed (receiverMemo ⟨x.needs.size, 2⟩ (.ok v))))
      shiftCounted
      (algorithmOfValue (shiftResult ⟨x.needs.size, 2⟩ v) (some args) ctx env)
      (algorithmOfValue v (some args) ctx env))
    (ktail : ∀ v, KeepsOn (After E (invocationReceiverValue receiver ctx env) v) (Unrecorded a)
      (algorithmOfValue v (some args) ctx env))
    (hprod : ProductionCompletes
      (evalCallCountedExpr (.dotMember receiver "Algorithm" fallback none) args ctx env) s) :
    ∃ S, Grows x.needs.size [] S ∧
      G S ((reCountValueBoundary <$>
        evalCallCountedExpr (.dotMember receiver "Algorithm" fallback none) args ctx env).runState s).2 ∧
      BridgedPaths (finalInsertion x a (groupedShape receiver fallback args ctx env) receiver) S
        ((ordinaryCall productionPlanRoute a (groupedShape receiver fallback args ctx env) .algorithm).runState x)
        ((reCountValueBoundary <$>
          evalCallCountedExpr (.dotMember receiver "Algorithm" fallback none) args ctx env).runState s) := by
  have hprodEq : (algorithmProduction (CtxMsg.call (.dotMember receiver "Algorithm" fallback none)) receiver args
        ctx env).runState x =
      (reCountValueBoundary <$>
        evalCallCountedExpr (.dotMember receiver "Algorithm" fallback none) args ctx env).runState s := by
    unfold algorithmProduction
    rw [map_run, map_run, ctx_run,
      grouped_is_core (.dotMember receiver "Algorithm" fallback none) receiver fallback args ctx env s x
        (linkEdge_algorithm receiver fallback) hdecided hprod]
  have hcomp : ProductionCompletes (algorithmProduction (CtxMsg.call (.dotMember receiver "Algorithm" fallback none))
      receiver args ctx env) x := by
    unfold ProductionCompletes
    rw [hprodEq]
    exact map_completes _ _ s hprod
  have h := algorithm_core_bridge_paths E G hG a (groupedShape receiver fallback args ctx env) receiver fallback x ca
    rfl hnp ha (by rw [hsus]; rfl) hroute hnone hinv hE cread kread hentry ctail ktail hcomp
  have he : algorithmProduction (NeedPlan.CallShape.ctxMsg (groupedShape receiver fallback args ctx env)) receiver
      (groupedShape receiver fallback args ctx env).args (groupedShape receiver fallback args ctx env).caller
      (groupedShape receiver fallback args ctx env).values =
      algorithmProduction (CtxMsg.call (.dotMember receiver "Algorithm" fallback none)) receiver args ctx env := rfl
  rw [he, hprodEq] at h
  exact h

/-- **THE `.Algorithm` BRIDGE OVER PRIVATE PATHS over a PARAMETER receiver, at the production core**:
    `PlanAlgorithmBridge.algorithm_core_bridge_param` with its two contracts over private paths. The parameter's
    cell `b` lies in the flight heap, so no record names it, and the tail reads it unchanged. -/
theorem algorithm_core_bridge_param_paths (E : EvalState → Prop) (G : List PathCell → EvalState → Prop)
    (hG : ∀ S t, G S t → PathCells S t) (a : Nat) (shape : NeedPlan.CallShape)
    (name : Ident) (fallback : Expr) (x : EvalState) (ca : NeedCell) (b : Nat)
    (hedge : shape.callee = .dotMember (.param name) "Algorithm" fallback none)
    (ha : x.needs[a]? = some ca) (hshape : NeedPlan.ofSuspension? ca.suspension = some shape)
    (hroute : ca.route = some .algorithm) (hnone : ca.callee = none)
    (hbound : parameterAddressIn x.lexicalActivations name shape.caller = some b) (hq : shape.caller.inputRecord = none)
    (hbk : b < x.needs.size)
    (hinv : Inv x) (hE : E x)
    (cread : InsertedPathsAt (fun S s => S = [] ∧ E s) G
      (paramInsertion x.needs.size a shape.callee shape.caller shape.values b) shiftResult
      (invocationReceiverValue (.param name) shape.caller shape.values)
      (invocationReceiverValue (.param name) shape.caller shape.values))
    (kread : KeepsOn E (Unrecorded a) (invocationReceiverValue (.param name) shape.caller shape.values))
    (hmemo : ∀ v, ((invocationReceiverValue (.param name) shape.caller shape.values).runState x).1 = .ok v →
      ∃ cell cnt, ((invocationReceiverValue (.param name) shape.caller shape.values).runState x).2.needs[b]? = some cell ∧
        cell.state = .completed (.ok (v, cnt)))
    (hentry : ∀ v t, After E (invocationReceiverValue (.param name) shape.caller shape.values) v t → PlanCallees t)
    (ctail : ∀ v, InsertedPathsAt
      (fun S t => After E (invocationReceiverValue (.param name) shape.caller shape.values) v t ∧ G S t) G
      (paramInsertion x.needs.size a shape.callee shape.caller shape.values b) shiftCounted
      (algorithmOfValue (shiftResult ⟨x.needs.size, 1⟩ v) (some shape.args) shape.caller shape.values)
      (algorithmOfValue v (some shape.args) shape.caller shape.values))
    (ktail : ∀ v, KeepsOn (After E (invocationReceiverValue (.param name) shape.caller shape.values) v) (Unrecorded a)
      (algorithmOfValue v (some shape.args) shape.caller shape.values))
    (hcomp : ProductionCompletes
      (algorithmProduction shape.ctxMsg (.param name) shape.args shape.caller shape.values) x) :
    ∃ S, Grows x.needs.size [] S ∧
      G S ((algorithmProduction shape.ctxMsg (.param name) shape.args shape.caller shape.values).runState x).2 ∧
      BridgedPaths (paramInsertion x.needs.size a shape.callee shape.caller shape.values b) S
        ((ordinaryCall productionPlanRoute a shape .algorithm).runState x)
        ((algorithmProduction shape.ctxMsg (.param name) shape.args shape.caller shape.values).runState x) := by
  have halt : a < x.needs.size := valid_of_get ha
  have hframeFinal := production_frame E a shape.ctxMsg (.param name) shape.args shape.caller shape.values x ca ha hE
    kread ktail hcomp
  have hU1c : ProductionCompletes (invocationReceiverValue (.param name) shape.caller shape.values) x := by
    intro hinc
    apply hcomp
    unfold algorithmProduction algorithmCore
    rw [map_run, ctx_run, bind_run]
    rcases hr : (invocationReceiverValue (.param name) shape.caller shape.values).runState x with ⟨o, t⟩
    rw [hr] at hinc
    simp only at hinc
    subst hinc
    rfl
  have hlink : linkEdge? shape.callee = some (.param name, fallback) := by rw [hedge]; exact linkEdge_algorithm _ _
  obtain ⟨x₁, hcal, hrcv⟩ := establish_run_param a x ca shape name fallback b hinv ha hnone hshape hroute hedge hbound hq
  have hle : (paramInsertion x.needs.size a shape.callee shape.caller shape.values b).base ≤ x.needs.size :=
    Nat.le_refl _
  have hgetL : (embed (paramInsertion x.needs.size a shape.callee shape.caller shape.values b) x).needs[x.needs.size]? =
      some (linkCell shape.callee shape.caller shape.values b) :=
    embedNeeds_inserted (paramInsertion x.needs.size a shape.callee shape.caller shape.values b) x.needs hle 0
      (Nat.zero_lt_succ 0)
  have hprv : plannedReceiverValue (linkCell shape.callee shape.caller shape.values b) b =
      invocationReceiverValue (.param name) shape.caller shape.values :=
    plannedReceiverValue_param _ _ shape.callee fallback name shape.caller shape.values rfl hlink
  -- the receiver read under its contract: records `S₁`, born after the flight
  obtain ⟨-, hrun₁⟩ := cread [] x ⟨rfl, hE⟩
  obtain ⟨S₁, hg₁, hG₁, hrun₁⟩ := hrun₁ hU1c
  rw [embedPaths_nil] at hrun₁
  have hhead : (NeedPlan.calleeCell productionPlanRoute.classify a >>= plannedValue).runState x =
      (shiftExcept (shiftResult ⟨x.needs.size, 1⟩)
          ((invocationReceiverValue (.param name) shape.caller shape.values).runState x).1,
        embed (paramInsertion x.needs.size a shape.callee shape.caller shape.values b)
          (retargetPaths ⟨x.needs.size, 1⟩ S₁
            ((invocationReceiverValue (.param name) shape.caller shape.values).runState x).2)) := by
    rw [bind_run, hcal]
    unfold plannedValue
    simp only [bind_run, hrcv, get_run, hgetL]
    rw [hprv]
    exact hrun₁
  have hK1 : HeapKept x.needs ((invocationReceiverValue (.param name) shape.caller shape.values).runState x).2.needs :=
    disciplined_invocationReceiverValue (.param name) shape.caller shape.values x
  obtain ⟨S, hgS, hGS, hplanRun⟩ : ∃ S, Grows x.needs.size [] S ∧
      G S ((algorithmProduction shape.ctxMsg (.param name) shape.args shape.caller shape.values).runState x).2 ∧
      (algorithmPlanCall a shape).runState x =
        (shiftExcept (shiftCounted ⟨x.needs.size, 1⟩)
            ((algorithmProduction shape.ctxMsg (.param name) shape.args shape.caller shape.values).runState x).1,
          embedPaths (paramInsertion x.needs.size a shape.callee shape.caller shape.values b) S
            ((algorithmProduction shape.ctxMsg (.param name) shape.args shape.caller shape.values).runState x).2) := by
    unfold algorithmProduction algorithmCore at hcomp ⊢
    unfold ProductionCompletes at hcomp
    rw [map_run, ctx_run, bind_run] at hcomp ⊢
    rw [algorithmPlanCall_split, map_run, bind_run, ctx_run, hhead]
    rcases hr : (invocationReceiverValue (.param name) shape.caller shape.values).runState x with ⟨o₁, x₄⟩
    rw [hr] at hcomp hK1 hmemo hG₁
    simp only at hK1 hmemo hG₁
    have hle₄ : x.needs.size ≤ x₄.needs.size := heapKept_size hK1
    cases o₁ with
    | error e =>
      refine ⟨S₁, hg₁, ?_, ?_⟩
      · cases e <;> first | exact absurd rfl hcomp | exact hG₁
      · simp only at hcomp
        cases e <;> first | exact absurd rfl hcomp | rfl
    | ok v =>
      dsimp only at hcomp ⊢
      have htc : ProductionCompletes (algorithmOfValue v (some shape.args) shape.caller shape.values) x₄ := by
        intro hinc
        apply hcomp
        rcases ht : (algorithmOfValue v (some shape.args) shape.caller shape.values).runState x₄ with ⟨o, t⟩
        rw [ht] at hinc
        simp only at hinc
        subst hinc
        rfl
      obtain ⟨-, hrun₂⟩ := ctail v S₁ x₄ ⟨⟨x, hE, hr⟩, hG₁⟩
      obtain ⟨S₂, hg₂, hG₂, hrun₂⟩ := hrun₂ htc
      have hnoA : recordAt? S₁ a = none := recordAt?_none_of_grows hg₁ halt
      have hnoB : recordAt? S₁ b = none := recordAt?_none_of_grows hg₁ hbk
      obtain ⟨ca₄, hca₄, kca⟩ := hK1 a ca ha
      have hplanCell : (NeedPlan.ofSuspension? ca₄.suspension).isSome := by
        rw [kca.suspension, hshape]; rfl
      obtain ⟨cellb, cnt, hcb, hstb⟩ := hmemo v rfl
      have hle₄' : x.needs.size ≤ (retargetPaths ⟨x.needs.size, 1⟩ S₁ x₄).needs.size := by
        rw [retargetPaths_size]; exact hle₄
      have hyl := embedNeeds_inserted (paramInsertion x.needs.size a shape.callee shape.caller shape.values b)
        (retargetPaths ⟨x.needs.size, 1⟩ S₁ x₄).needs hle₄' 0 (Nat.zero_lt_succ 0)
      have hyr := embedNeeds_below (paramInsertion x.needs.size a shape.callee shape.caller shape.values b)
        (retargetPaths ⟨x.needs.size, 1⟩ S₁ x₄).needs hle₄' b hbk cellb
        (by rw [retargetPaths_get_of_none _ hnoB]; exact hcb)
      have hst : (embedCell (paramInsertion x.needs.size a shape.callee shape.caller shape.values b) b cellb).state =
          .completed (.ok (shiftResult (paramInsertion x.needs.size a shape.callee shape.caller shape.values b).site v,
            cnt)) := by
        rw [embedCell_state, hstb]
        rfl
      have hne₂ : ((algorithmOfValue v (some shape.args) shape.caller shape.values).runState x₄).1 ≠
          .error .fuelExhausted := htc
      have htail := tail_bridge_of a shape
        (paramInsertion x.needs.size a shape.callee shape.caller shape.values b) b
        (retargetPaths ⟨x.needs.size, 1⟩ S₁ x₄) v ca₄ _ _ cnt rfl halt hle₄'
        (planCallees_retarget _ (hentry v x₄ ⟨x, hE, hr⟩) (hG _ _ hG₁))
        (by rw [retargetPaths_get_of_none _ hnoA]; exact hca₄) hplanCell hyl rfl hyr hst _
        (shiftExcept_ne_fuel _ hne₂) hrun₂
      simp only [paramInsertion_site] at htail
      rcases ht : (algorithmOfValue v (some shape.args) shape.caller shape.values).runState x₄ with ⟨o₂, x₅⟩
      rw [ht] at hcomp htail hG₂
      have hne₂' : o₂ ≠ .error .fuelExhausted := by
        intro h
        subst h
        exact hcomp rfl
      refine ⟨S₂, hg₁.trans hg₂ hle₄, ?_, ?_⟩
      · cases o₂ with
        | ok r => exact hG₂
        | error e => cases e <;> first | exact absurd rfl hne₂' | exact hG₂
      · have hctxv : ctxOutcome shape.ctxMsg
            (shiftExcept (shiftResult ⟨x.needs.size, 1⟩) (Except.ok v),
              embed (paramInsertion x.needs.size a shape.callee shape.caller shape.values b)
                (retargetPaths ⟨x.needs.size, 1⟩ S₁ x₄)) =
            (.ok (shiftResult ⟨x.needs.size, 1⟩ v),
              embed (paramInsertion x.needs.size a shape.callee shape.caller shape.values b)
                (retargetPaths ⟨x.needs.size, 1⟩ S₁ x₄)) := rfl
        rw [hctxv]
        dsimp only
        rw [htail]
        cases o₂ with
        | ok r =>
          show ((Except.ok (reCountValueBoundary (shiftCounted ⟨x.needs.size, 1⟩ r)) : Except Error CountedResult), _) = _
          rw [reCount_shift]
          rfl
        | error e => cases e <;> first | exact absurd rfl hne₂' | rfl
  have hplanc : ((algorithmPlanCall a shape).runState x).1 ≠ .error .fuelExhausted := by
    rw [hplanRun]
    exact shiftExcept_ne_fuel _ hcomp
  have hrunEq := (ordinaryCall_algorithm_is_production a shape x hplanc).trans hplanRun
  exact ⟨S, hgS, hGS, congrArg Prod.fst hrunEq, hframeFinal, hG _ _ hGS, congrArg Prod.snd hrunEq⟩

/-- **THE `.Algorithm` BRIDGE OVER PRIVATE PATHS over a PARAMETER receiver, dot form `r.Algorithm(args)`.** -/
theorem algorithm_bridge_dot_param_paths (E : EvalState → Prop) (G : List PathCell → EvalState → Prop)
    (hG : ∀ S t, G S t → PathCells S t) (a : Nat) (name : Ident) (fallback : Expr)
    (args : OutputBundle) (ctx : EvalCtx) (env : ValEnv) (x x' : EvalState) (alg? : Option Algorithm)
    (ca : NeedCell) (b : Nat)
    (ha : x.needs[a]? = some ca)
    (hsus : ca.suspension = .expression (.dotMember (.param name) "Algorithm" fallback (some args)) ctx env)
    (hroute : ca.route = some .algorithm) (hnone : ca.callee = none)
    (hprobe : (resolveDotReceiver? (.param name) ctx).runState x = (.ok alg?, x'))
    (hmiss : selectDotEdge ctx (.param name) "Algorithm" alg? = .ok (.miss .algorithm))
    (hbound : parameterAddressIn x.lexicalActivations name ctx = some b) (hq : ctx.inputRecord = none)
    (hbk : b < x.needs.size)
    (hinv : Inv x) (hE : E x)
    (cread : InsertedPathsAt (fun S s => S = [] ∧ E s) G
      (paramInsertion x.needs.size a (.dotMember (.param name) "Algorithm" fallback none) ctx env b) shiftResult
      (invocationReceiverValue (.param name) ctx env) (invocationReceiverValue (.param name) ctx env))
    (kread : KeepsOn E (Unrecorded a) (invocationReceiverValue (.param name) ctx env))
    (hmemo : ∀ v, ((invocationReceiverValue (.param name) ctx env).runState x).1 = .ok v →
      ∃ cell cnt, ((invocationReceiverValue (.param name) ctx env).runState x).2.needs[b]? = some cell ∧
        cell.state = .completed (.ok (v, cnt)))
    (hentry : ∀ v t, After E (invocationReceiverValue (.param name) ctx env) v t → PlanCallees t)
    (ctail : ∀ v, InsertedPathsAt (fun S t => After E (invocationReceiverValue (.param name) ctx env) v t ∧ G S t) G
      (paramInsertion x.needs.size a (.dotMember (.param name) "Algorithm" fallback none) ctx env b) shiftCounted
      (algorithmOfValue (shiftResult ⟨x.needs.size, 1⟩ v) (some args) ctx env)
      (algorithmOfValue v (some args) ctx env))
    (ktail : ∀ v, KeepsOn (After E (invocationReceiverValue (.param name) ctx env) v) (Unrecorded a)
      (algorithmOfValue v (some args) ctx env))
    (hprod : ProductionCompletes
      (evalCounted (.dotMember (.param name) "Algorithm" fallback (some args)) ctx env) x) :
    ∃ S, Grows x.needs.size [] S ∧
      G S ((reCountValueBoundary <$>
        evalCounted (.dotMember (.param name) "Algorithm" fallback (some args)) ctx env).runState x).2 ∧
      BridgedPaths (paramInsertion x.needs.size a (.dotMember (.param name) "Algorithm" fallback none) ctx env b) S
        ((ordinaryCall productionPlanRoute a (dotShape (.param name) fallback args ctx env) .algorithm).runState x)
        ((reCountValueBoundary <$>
          evalCounted (.dotMember (.param name) "Algorithm" fallback (some args)) ctx env).runState x) := by
  have hprodEq : (algorithmProduction (CtxMsg.dotCall (.param name) "Algorithm") (.param name) args ctx env).runState x =
      (reCountValueBoundary <$>
        evalCounted (.dotMember (.param name) "Algorithm" fallback (some args)) ctx env).runState x := by
    unfold algorithmProduction
    rw [map_run, map_run, ctx_run, dot_is_core (.param name) fallback args ctx env x x' alg? hprobe hmiss hprod]
  have hcomp : ProductionCompletes
      (algorithmProduction (CtxMsg.dotCall (.param name) "Algorithm") (.param name) args ctx env) x := by
    unfold ProductionCompletes
    rw [hprodEq]
    exact map_completes _ _ x hprod
  have h := algorithm_core_bridge_param_paths E G hG a (dotShape (.param name) fallback args ctx env) name fallback x
    ca b rfl ha (by rw [hsus]; rfl) hroute hnone hbound hq hbk hinv hE cread kread hmemo hentry ctail ktail hcomp
  have he : algorithmProduction (NeedPlan.CallShape.ctxMsg (dotShape (.param name) fallback args ctx env)) (.param name)
      (dotShape (.param name) fallback args ctx env).args (dotShape (.param name) fallback args ctx env).caller
      (dotShape (.param name) fallback args ctx env).values =
      algorithmProduction (CtxMsg.dotCall (.param name) "Algorithm") (.param name) args ctx env := rfl
  rw [he, hprodEq] at h
  exact h

/-- **THE `.Algorithm` BRIDGE OVER PRIVATE PATHS over a PARAMETER receiver, grouped form `(r.Algorithm)(args)`.** -/
theorem algorithm_bridge_grouped_param_paths (E : EvalState → Prop) (G : List PathCell → EvalState → Prop)
    (hG : ∀ S t, G S t → PathCells S t) (a : Nat) (name : Ident) (fallback : Expr)
    (args : OutputBundle) (ctx : EvalCtx) (env : ValEnv) (s x : EvalState) (ca : NeedCell) (b : Nat)
    (hdecided : (withCtx (CtxMsg.call (.dotMember (.param name) "Algorithm" fallback none))
      (algorithmIntrinsicRoute (.param name) ctx)).runState s = (.ok true, x))
    (ha : x.needs[a]? = some ca)
    (hsus : ca.suspension = .expression (.call (.dotMember (.param name) "Algorithm" fallback none) args) ctx env)
    (hroute : ca.route = some .algorithm) (hnone : ca.callee = none)
    (hbound : parameterAddressIn x.lexicalActivations name ctx = some b) (hq : ctx.inputRecord = none)
    (hbk : b < x.needs.size)
    (hinv : Inv x) (hE : E x)
    (cread : InsertedPathsAt (fun S s => S = [] ∧ E s) G
      (paramInsertion x.needs.size a (.dotMember (.param name) "Algorithm" fallback none) ctx env b) shiftResult
      (invocationReceiverValue (.param name) ctx env) (invocationReceiverValue (.param name) ctx env))
    (kread : KeepsOn E (Unrecorded a) (invocationReceiverValue (.param name) ctx env))
    (hmemo : ∀ v, ((invocationReceiverValue (.param name) ctx env).runState x).1 = .ok v →
      ∃ cell cnt, ((invocationReceiverValue (.param name) ctx env).runState x).2.needs[b]? = some cell ∧
        cell.state = .completed (.ok (v, cnt)))
    (hentry : ∀ v t, After E (invocationReceiverValue (.param name) ctx env) v t → PlanCallees t)
    (ctail : ∀ v, InsertedPathsAt (fun S t => After E (invocationReceiverValue (.param name) ctx env) v t ∧ G S t) G
      (paramInsertion x.needs.size a (.dotMember (.param name) "Algorithm" fallback none) ctx env b) shiftCounted
      (algorithmOfValue (shiftResult ⟨x.needs.size, 1⟩ v) (some args) ctx env)
      (algorithmOfValue v (some args) ctx env))
    (ktail : ∀ v, KeepsOn (After E (invocationReceiverValue (.param name) ctx env) v) (Unrecorded a)
      (algorithmOfValue v (some args) ctx env))
    (hprod : ProductionCompletes
      (evalCallCountedExpr (.dotMember (.param name) "Algorithm" fallback none) args ctx env) s) :
    ∃ S, Grows x.needs.size [] S ∧
      G S ((reCountValueBoundary <$>
        evalCallCountedExpr (.dotMember (.param name) "Algorithm" fallback none) args ctx env).runState s).2 ∧
      BridgedPaths (paramInsertion x.needs.size a (.dotMember (.param name) "Algorithm" fallback none) ctx env b) S
        ((ordinaryCall productionPlanRoute a (groupedShape (.param name) fallback args ctx env) .algorithm).runState x)
        ((reCountValueBoundary <$>
          evalCallCountedExpr (.dotMember (.param name) "Algorithm" fallback none) args ctx env).runState s) := by
  have hprodEq : (algorithmProduction (CtxMsg.call (.dotMember (.param name) "Algorithm" fallback none)) (.param name)
        args ctx env).runState x =
      (reCountValueBoundary <$>
        evalCallCountedExpr (.dotMember (.param name) "Algorithm" fallback none) args ctx env).runState s := by
    unfold algorithmProduction
    rw [map_run, map_run, ctx_run,
      grouped_is_core (.dotMember (.param name) "Algorithm" fallback none) (.param name) fallback args ctx env s x
        (linkEdge_algorithm (.param name) fallback) hdecided hprod]
  have hcomp : ProductionCompletes
      (algorithmProduction (CtxMsg.call (.dotMember (.param name) "Algorithm" fallback none)) (.param name) args
        ctx env) x := by
    unfold ProductionCompletes
    rw [hprodEq]
    exact map_completes _ _ s hprod
  have h := algorithm_core_bridge_param_paths E G hG a (groupedShape (.param name) fallback args ctx env) name fallback
    x ca b rfl ha (by rw [hsus]; rfl) hroute hnone hbound hq hbk hinv hE cread kread hmemo hentry ctail ktail hcomp
  have he : algorithmProduction (NeedPlan.CallShape.ctxMsg (groupedShape (.param name) fallback args ctx env))
      (.param name) (groupedShape (.param name) fallback args ctx env).args
      (groupedShape (.param name) fallback args ctx env).caller
      (groupedShape (.param name) fallback args ctx env).values =
      algorithmProduction (CtxMsg.call (.dotMember (.param name) "Algorithm" fallback none)) (.param name) args
        ctx env := rfl
  rw [he, hprodEq] at h
  exact h

/-! ### Carrying allocation provenance through the same two contracts

`Grows` preserves record addresses and their order. To carry their allocation provenance,
instantiate any of the four bridges' `G` with `HistoryFrom entry prior`. The receiver supplies
a history. The tail accepts that particular history and returns an extension of it.
These are conditional contracts. The executable four-form comparison uses structural records.
-/

/-- History is stored in reverse execution order. An extension keeps the supplied events as a suffix. -/
def HistoryFrom (entry : EvalState) (prior : List PathEvent) (S : List PathCell) (t : EvalState) : Prop :=
  PathCells S t ∧ ∃ more, PathHistory entry (more ++ prior) S t

/-- A tail contract that extends each incoming history gives the tail premise of every written-form
bridge with `G := HistoryFrom entry prior`. It can add events and path records on that same run. -/
theorem tail_extends_history {α : Type} {entry : EvalState} (prior : List PathEvent)
    {D : EvalState → Prop} {ι : Insertion} {ρ : Site → α → α} {mp mo : EvalM α}
    (tail : ∀ past, InsertedPathsAt (fun S t => D t ∧ PathHistory entry past S t)
      (HistoryFrom entry past) ι ρ mp mo) :
    InsertedPathsAt (fun S t => D t ∧ HistoryFrom entry prior S t) (HistoryFrom entry prior) ι ρ mp mo := by
  intro S s ⟨hd, _, earlier, history⟩
  obtain ⟨hi, hr⟩ := tail (earlier ++ prior) S s ⟨hd, history⟩
  refine ⟨hi, fun hn => ?_⟩
  obtain ⟨R, hg, ⟨hc, later, extended⟩, eq⟩ := hr hn
  exact ⟨R, hg, ⟨hc, later ++ earlier, by simpa only [List.append_assoc] using extended⟩, eq⟩

/-- The conclusion of the composed bridge at this `G` carries the prior events and a private insertion. -/
theorem private_of_history_bridge {entry : EvalState} {prior : List PathEvent} {ι : Insertion}
    {plan prod : Except Error CountedResult × EvalState}
    (bridge : ∃ S, Grows entry.needs.size [] S ∧ HistoryFrom entry prior S prod.2 ∧
      BridgedPaths ι S plan prod) :
    ∃ S more, Grows entry.needs.size [] S ∧ plan.1 = shiftExcept (shiftCounted ι.site) prod.1 ∧
      PrivateInsertion ι entry (more ++ prior) S plan.2 prod.2 := by
  obtain ⟨S, hg, ⟨_, more, history⟩, outcome, inserted⟩ := bridge
  exact ⟨S, more, hg, outcome, history, inserted⟩

/-! ## 4. The former bridges are the case with no record -/

theorem pathCells_nil_of {S : List PathCell} {t : EvalState} (h : S = []) : PathCells S t := by
  subst h
  exact fun _ hr => absurd hr List.not_mem_nil

/-- **`PlanAlgorithmBridge.algorithm_core_bridge`, re-derived through private paths**: its exact hypotheses and
    conclusion, from `algorithm_core_bridge_paths` with no record (`G := fun S _ => S = []`). -/
theorem algorithm_core_bridge_of_paths (E : EvalState → Prop) (a : Nat) (shape : NeedPlan.CallShape)
    (receiver fallback : Expr) (x : EvalState) (ca : NeedCell)
    (hedge : shape.callee = .dotMember receiver "Algorithm" fallback none) (hnp : ∀ p, receiver ≠ .param p)
    (ha : x.needs[a]? = some ca) (hshape : NeedPlan.ofSuspension? ca.suspension = some shape)
    (hroute : ca.route = some .algorithm) (hnone : ca.callee = none)
    (hinv : Inv x) (hE : E x)
    (cread : InsertedAt E (planInsertion x.needs.size a shape.callee shape.caller shape.values .evaluating)
      shiftResult
      (invocationReceiverValue receiver shape.caller shape.values)
      (invocationReceiverValue receiver shape.caller shape.values))
    (kread : KeepsOn E (Unrecorded a) (invocationReceiverValue receiver shape.caller shape.values))
    (hentry : ∀ v t, After E (invocationReceiverValue receiver shape.caller shape.values) v t → PlanCallees t)
    (ctail : ∀ v, InsertedAt (After E (invocationReceiverValue receiver shape.caller shape.values) v)
      (planInsertion x.needs.size a shape.callee shape.caller shape.values
        (.completed (receiverMemo ⟨x.needs.size, 2⟩ (.ok v))))
      shiftCounted
      (algorithmOfValue (shiftResult ⟨x.needs.size, 2⟩ v) (some shape.args) shape.caller shape.values)
      (algorithmOfValue v (some shape.args) shape.caller shape.values))
    (ktail : ∀ v, KeepsOn (After E (invocationReceiverValue receiver shape.caller shape.values) v) (Unrecorded a)
      (algorithmOfValue v (some shape.args) shape.caller shape.values))
    (hcomp : ProductionCompletes
      (algorithmProduction shape.ctxMsg receiver shape.args shape.caller shape.values) x) :
    Bridged (finalInsertion x a shape receiver)
      ((ordinaryCall productionPlanRoute a shape .algorithm).runState x)
      ((algorithmProduction shape.ctxMsg receiver shape.args shape.caller shape.values).runState x) := by
  obtain ⟨S, -, hS, h⟩ := algorithm_core_bridge_paths E (fun S _ => S = []) (fun _ _ h => pathCells_nil_of h) a shape
    receiver fallback x ca hedge hnp ha hshape hroute hnone hinv hE (insertedPathsAt_of_insertedAt cread) kread hentry
    (fun v => (insertedPathsAt_of_insertedAt (ctail v)).mono (fun _ _ h => ⟨h.2, h.1⟩) (fun _ _ h => h)) ktail hcomp
  subst hS
  exact (bridgedPaths_nil_iff _ _ _).1 h

/-- **`PlanAlgorithmBridge.algorithm_core_bridge_param`, re-derived through private paths.** -/
theorem algorithm_core_bridge_param_of_paths (E : EvalState → Prop) (a : Nat) (shape : NeedPlan.CallShape)
    (name : Ident) (fallback : Expr) (x : EvalState) (ca : NeedCell) (b : Nat)
    (hedge : shape.callee = .dotMember (.param name) "Algorithm" fallback none)
    (ha : x.needs[a]? = some ca) (hshape : NeedPlan.ofSuspension? ca.suspension = some shape)
    (hroute : ca.route = some .algorithm) (hnone : ca.callee = none)
    (hbound : parameterAddressIn x.lexicalActivations name shape.caller = some b) (hq : shape.caller.inputRecord = none)
    (hbk : b < x.needs.size)
    (hinv : Inv x) (hE : E x)
    (cread : InsertedAt E (paramInsertion x.needs.size a shape.callee shape.caller shape.values b) shiftResult
      (invocationReceiverValue (.param name) shape.caller shape.values)
      (invocationReceiverValue (.param name) shape.caller shape.values))
    (kread : KeepsOn E (Unrecorded a) (invocationReceiverValue (.param name) shape.caller shape.values))
    (hmemo : ∀ v, ((invocationReceiverValue (.param name) shape.caller shape.values).runState x).1 = .ok v →
      ∃ cell cnt, ((invocationReceiverValue (.param name) shape.caller shape.values).runState x).2.needs[b]? = some cell ∧
        cell.state = .completed (.ok (v, cnt)))
    (hentry : ∀ v t, After E (invocationReceiverValue (.param name) shape.caller shape.values) v t → PlanCallees t)
    (ctail : ∀ v, InsertedAt (After E (invocationReceiverValue (.param name) shape.caller shape.values) v)
      (paramInsertion x.needs.size a shape.callee shape.caller shape.values b) shiftCounted
      (algorithmOfValue (shiftResult ⟨x.needs.size, 1⟩ v) (some shape.args) shape.caller shape.values)
      (algorithmOfValue v (some shape.args) shape.caller shape.values))
    (ktail : ∀ v, KeepsOn (After E (invocationReceiverValue (.param name) shape.caller shape.values) v) (Unrecorded a)
      (algorithmOfValue v (some shape.args) shape.caller shape.values))
    (hcomp : ProductionCompletes
      (algorithmProduction shape.ctxMsg (.param name) shape.args shape.caller shape.values) x) :
    Bridged (paramInsertion x.needs.size a shape.callee shape.caller shape.values b)
      ((ordinaryCall productionPlanRoute a shape .algorithm).runState x)
      ((algorithmProduction shape.ctxMsg (.param name) shape.args shape.caller shape.values).runState x) := by
  obtain ⟨S, -, hS, h⟩ := algorithm_core_bridge_param_paths E (fun S _ => S = []) (fun _ _ h => pathCells_nil_of h) a
    shape name fallback x ca b hedge ha hshape hroute hnone hbound hq hbk hinv hE (insertedPathsAt_of_insertedAt cread)
    kread hmemo hentry
    (fun v => (insertedPathsAt_of_insertedAt (ctail v)).mono (fun _ _ h => ⟨h.2, h.1⟩) (fun _ _ h => h)) ktail hcomp
  subst hS
  exact (bridgedPaths_nil_iff _ _ _).1 h

end KatLang.HeapInsertionPrivatePathsBridge
