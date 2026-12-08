import KatLangArityLaws.AddressInvariantProduction
import KatLangArityLaws.HeapAddressValidityGuards
import KatLangArityLaws.InvocationPlanGuards
import KatLangArityLaws.ArgumentViewGuards
import KatLangArityLaws.RuntimeAliasGuards
import KatLangArityLaws.MetaLoopGuards

open KatLang KatLang.NeedControl.Allocation KatLang.HeapAddressValidity KatLang.AddressInvariant
open KatLang.EvaluatorCore

/-!
# FG-H1-FU-01 guards: the whole-evaluator invariant `Inv`

Two kinds of evidence, complementing (never replacing) the universal theorems of
`AddressInvariant*.lean`:

* **Total-layer contract counterexamples** (kernel theorems). A `StateValid` state may hold a
  prepared plan supply naming a cell outside the heap (`badPlan`): `StateValid` constrains only
  collectors, expression tiers and activation tiers. On that state the plan readers
  (`NeedPlan.prepare`, `viewCells`, `viewSupply`) return the dangling address, so their contracts
  are FALSE over `StateValid` and need `Inv` (whose `CellV.plan` clause rules the state out);
  and allocating the collector a binder forms from that supply (`.collector [5]`) breaks
  `StateValid` itself. Each call-contract premise is shown necessary by a labelled
  counterexample.
* **Production guards** (`#guard`, executed). The production evaluator `evalUnbounded` runs
  through the kernel-opaque fuel search, so whole runs are evidence by execution: on the
  malformed state the production spread and VALUE channel reproduce the two legacy-premise
  counterexamples (FG-H1's `SpreadSound evalSupplySpread` and `ChannelsSound bindingChannels`
  are FALSE over `StateValid`); on whole programs every final state passes `invOk`, the
  clause-by-clause executable reading of `Inv` (every address a cell, activation, cache entry or
  alias cell holds is below the heap size; collector members precede their collector).
* **The reading is exact** (kernel theorems `resultOk_iff`, `invOk_iff`): `resultOk n r` holds
  exactly when every address `Mentions r` names is below `n` — call references, argument views,
  deferred list positions and both cells of every pending candidate, at any depth of sequence and
  list values — and `invOk s` holds exactly when `Inv s` does, clause by clause, so every final
  state that passes `invOk` is an `Inv` state (`invOk_sound`). `fullState_inv` and `fault_not_inv`
  decide, in the kernel, a state that populates every clause with nested deferred positions or
  pending candidates in each result-bearing field, and one single-address fault per clause.
  Lazy-collection controls put in-range and out-of-range positions and candidates, nested in lists
  and sequences, in every place an `Inv` state stores a `Result` and in a real final state; whole
  runs that retain deferred positions and pending lists pass. The negative controls
  (`readyDeferred_not_inv`, `activationPendingPosition_not_inv`, `cachePendingVerdict_not_inv`)
  are states outside `Inv` that the former catch-all `| _ => true` reading of results accepted.
-/

namespace KatLang.AddressInvariantGuards

/-! ## The executable reading of `Inv` -/

mutual
/-- `RV`: every need address the result carries (`Mentions`) is below `n` — a call reference, an
    argument view, a deferred list position and BOTH cells (position and verdict) of every pending
    candidate, at any depth of sequence and list values. One arm per `Result` constructor, no
    catch-all: a new constructor must be classified here. Structurally recursive (through
    `resultsOk`), so the kernel evaluates it (`decide`). `resultOk_iff` proves the reading exact. -/
def resultOk (n : Nat) : Result → Bool
  | .callRef a => decide (a < n)
  | .argView a => decide (a < n)
  | .deferred a => decide (a < n)
  | .pendingList cs => cs.all fun c => decide (c.1 < n) && decide (c.2 < n)
  | .sequenceValue xs => resultsOk n xs
  | .listValue xs => resultsOk n xs
  | .atom _ | .str _ | .bool _ => true

/-- `resultOk` of every item of a sequence or list value (`resultsOk_eq_all`). -/
def resultsOk (n : Nat) : List Result → Bool
  | [] => true
  | x :: xs => resultOk n x && resultsOk n xs
end

theorem resultsOk_eq_all (n : Nat) : (xs : List Result) → resultsOk n xs = xs.all (resultOk n)
  | [] => rfl
  | x :: xs => by rw [resultsOk, List.all_cons, resultsOk_eq_all n xs]

/-- `OptAddr`: a recorded address, if any, is below `n`. -/
def optOk (n : Nat) : Option Nat → Bool
  | some a => decide (a < n)
  | none => true

/-- `SuspV` of the suspension stored at address `a`, with the collector order of
    `ValidCollectorHeap`: a collector's members precede it (and so lie below `n`, since `a < n`).
    One arm per `NeedSuspension` constructor, no catch-all. -/
def suspOk (n a : Nat) : NeedSuspension → Bool
  | .expression _ caller values =>
    caller.needEnv.all (fun p => decide (p.2 < n)) && values.all (fun p => resultOk n p.2)
  | .collector slice => slice.all (fun b => decide (b < a))
  | .applied _ cells caller values _ =>
    cells.all (fun p => decide (p.1 < n)) && caller.needEnv.all (fun p => decide (p.2 < n)) &&
      values.all (fun p => resultOk n p.2)
  | .ready v => resultOk n v.1

/-- `StateV`: a completed VALUE. One arm per state and outcome, no catch-all. -/
def stateOk (n : Nat) : NeedState → Bool
  | .completed (.ok r) => resultOk n r.1
  | .completed (.error _) => true
  | .suspended => true
  | .evaluating => true

/-- `PlanV`: a prepared plan supply. One arm per supply and outcome, no catch-all. -/
def planOk (n : Nat) : NeedPlanSupply → Bool
  | .prepared (.ok cells) => cells.all (fun p => decide (p.1 < n))
  | .prepared (.error _) => true
  | .unprepared => true
  | .preparing => true

/-- `CellV` at address `a` (plus the collector order of `ValidCollectorHeap`). The CALLABLE state,
    the route and the invocation role hold no need address (`CellV`). -/
def cellOk (n a : Nat) (c : NeedCell) : Bool :=
  suspOk n a c.suspension && stateOk n c.state && planOk n c.plan && optOk n c.callee &&
    optOk n c.receiver

/-- Every clause of `Inv` (`invOk_iff`). -/
def invOk (s : EvalState) : Bool :=
  let n := s.needs.size
  (List.range n).all (fun a => match s.needs[a]? with | some c => cellOk n a c | none => true) &&
  s.lexicalActivations.toList.all (fun act =>
    act.needs.all (fun p => decide (p.2 < n)) && act.values.all (fun p => resultOk n p.2)) &&
  s.zeroArgPropertyCache.all (fun p => resultOk n p.2.1) &&
  s.aliasCells.all (fun p => decide (p.2 < n))

/-- `resultOk` decides `Mentions`: it holds exactly when every address the result mentions is below
    `n`, for every `Result` — deferred positions and pending candidates included. -/
theorem resultOk_iff (n : Nat) : (r : Result) → (resultOk n r = true ↔ ∀ a, Mentions r a → a < n)
  | .callRef b => by
    simp only [resultOk, decide_eq_true_eq]
    exact ⟨fun h a m => by cases m; exact h, fun h => h b (.callRef b)⟩
  | .argView b => by
    simp only [resultOk, decide_eq_true_eq]
    exact ⟨fun h a m => by cases m; exact h, fun h => h b (.argView b)⟩
  | .deferred b => by
    simp only [resultOk, decide_eq_true_eq]
    exact ⟨fun h a m => by cases m; exact h, fun h => h b (.deferred b)⟩
  | .pendingList cs => by
    simp only [resultOk, List.all_eq_true, Bool.and_eq_true, decide_eq_true_eq]
    refine ⟨fun h a m => ?_, fun h c hc => ⟨h _ (.pendingPosition hc), h _ (.pendingVerdict hc)⟩⟩
    cases m with
    | pendingPosition hc => exact (h _ hc).1
    | pendingVerdict hc => exact (h _ hc).2
  | .sequenceValue xs => by
    have ih : ∀ x ∈ xs, (resultOk n x = true ↔ ∀ a, Mentions x a → a < n) := fun x _ => resultOk_iff n x
    simp only [resultOk, resultsOk_eq_all, List.all_eq_true]
    refine ⟨fun h a m => ?_, fun h x hx => (ih x hx).2 fun a m => h a (.seq hx m)⟩
    cases m with
    | seq hx m => exact (ih _ hx).1 (h _ hx) a m
  | .listValue xs => by
    have ih : ∀ x ∈ xs, (resultOk n x = true ↔ ∀ a, Mentions x a → a < n) := fun x _ => resultOk_iff n x
    simp only [resultOk, resultsOk_eq_all, List.all_eq_true]
    refine ⟨fun h a m => ?_, fun h x hx => (ih x hx).2 fun a m => h a (.list hx m)⟩
    cases m with
    | list hx m => exact (ih _ hx).1 (h _ hx) a m
  | .atom _ => by simp only [resultOk, true_iff]; intro a m; cases m
  | .str _ => by simp only [resultOk, true_iff]; intro a m; cases m
  | .bool _ => by simp only [resultOk, true_iff]; intro a m; cases m

/-- Hence `resultOk h.size` decides `RV h`, the result clause of every `Inv` clause that stores a
    `Result` (a Ready payload, a captured value environment, a completed VALUE, a saved
    activation's values, a property-cache entry). -/
theorem resultOk_iff_RV (h : Array NeedCell) (r : Result) : resultOk h.size r = true ↔ RV h r :=
  resultOk_iff h.size r

/-! ## The whole reading is exact: `invOk s = true ↔ Inv s`

Each clause of `invOk` decides one clause of `Inv`: `optOk`, `suspOk`, `stateOk` and `planOk` decide
`OptAddr`, `SuspV` (with the collector order at the cell's own address), `StateV` and `PlanV`, and
every result clause is `resultOk_iff_RV`. So `#guard invOk s` is evidence of `Inv s`,
`#guard !invOk s` of `¬ Inv s`, and an `invOk s` the kernel decides proves either
(`fullState_inv`, `fault_not_inv`). -/

theorem optOk_iff (h : Array NeedCell) : (o : Option Nat) → (optOk h.size o = true ↔ OptAddr h o)
  | some b => ⟨fun hb _ e => (by cases e; exact of_decide_eq_true hb), fun hv => decide_eq_true (hv b rfl)⟩
  | none => ⟨fun _ _ e => (by cases e), fun _ => rfl⟩

/-- At a cell's own address `a`, `suspOk` decides `SuspV` and the collector order. -/
theorem suspOk_iff {h : Array NeedCell} {a : Nat} (ha : a < h.size) : (susp : NeedSuspension) →
    (suspOk h.size a susp = true ↔
      SuspV h susp ∧ ∀ slice, susp = .collector slice → ∀ b ∈ slice, b < a)
  | .expression _ caller values => by
    simp only [suspOk, SuspV, ValidCtx, ValidNeedEnv, VEV, Bool.and_eq_true, List.all_eq_true,
      decide_eq_true_eq, resultOk_iff_RV]
    exact ⟨fun hv => ⟨hv, fun _ e => by cases e⟩, fun hv => hv.1⟩
  | .collector slice => by
    simp only [suspOk, SuspV, ValidAddresses, List.all_eq_true, decide_eq_true_eq]
    refine ⟨fun hs => ⟨fun b hb => Nat.lt_trans (hs b hb) ha, fun _ e => ?_⟩, fun hv => hv.2 slice rfl⟩
    cases e
    exact hs
  | .applied _ cells caller values _ => by
    simp only [suspOk, SuspV, ValidSourced, ValidCtx, ValidNeedEnv, VEV, Bool.and_eq_true,
      List.all_eq_true, decide_eq_true_eq, resultOk_iff_RV]
    exact ⟨fun hv => ⟨⟨hv.1.1, hv.1.2, hv.2⟩, fun _ e => by cases e⟩,
      fun hv => ⟨⟨hv.1.1, hv.1.2.1⟩, hv.1.2.2⟩⟩
  | .ready v => by
    simp only [suspOk, SuspV, CRV, resultOk_iff_RV]
    exact ⟨fun hv => ⟨hv, fun _ e => by cases e⟩, fun hv => hv.1⟩

theorem stateOk_iff (h : Array NeedCell) : (st : NeedState) → (stateOk h.size st = true ↔ StateV h st)
  | .completed (.ok r) => resultOk_iff_RV h r.1
  | .completed (.error _) => ⟨fun _ => trivial, fun _ => rfl⟩
  | .suspended => ⟨fun _ => trivial, fun _ => rfl⟩
  | .evaluating => ⟨fun _ => trivial, fun _ => rfl⟩

theorem planOk_iff (h : Array NeedCell) : (p : NeedPlanSupply) → (planOk h.size p = true ↔ PlanV h p)
  | .prepared (.ok cells) => by
    simp only [planOk, PlanV, ValidSourced, List.all_eq_true, decide_eq_true_eq]
  | .prepared (.error _) => ⟨fun _ => trivial, fun _ => rfl⟩
  | .unprepared => ⟨fun _ => trivial, fun _ => rfl⟩
  | .preparing => ⟨fun _ => trivial, fun _ => rfl⟩

/-- At a cell's own address `a`, `cellOk` decides `CellV` and the collector order. -/
theorem cellOk_iff {h : Array NeedCell} {a : Nat} (ha : a < h.size) (c : NeedCell) :
    cellOk h.size a c = true ↔
      CellV h c ∧ ∀ slice, c.suspension = .collector slice → ∀ b ∈ slice, b < a := by
  simp only [cellOk, Bool.and_eq_true, suspOk_iff ha, stateOk_iff, planOk_iff, optOk_iff]
  exact ⟨fun ⟨⟨⟨⟨⟨hs, ho⟩, hst⟩, hp⟩, hce⟩, hre⟩ => ⟨⟨hs, hst, hp, hce, hre⟩, ho⟩,
    fun ⟨⟨hs, hst, hp, hce, hre⟩, ho⟩ => ⟨⟨⟨⟨⟨hs, ho⟩, hst⟩, hp⟩, hce⟩, hre⟩⟩

/-- **The executable reading of `Inv` is exact**: a state passes `invOk` exactly when it is an `Inv`
    state — every stored cell (`CellV`) with the collector order (`ValidCollectorHeap`), every saved
    activation (`ActV`), every property-cache value and every alias cell. -/
theorem invOk_iff (s : EvalState) : invOk s = true ↔ Inv s := by
  simp only [invOk, Bool.and_eq_true, List.all_eq_true, List.mem_range, decide_eq_true_eq,
    resultOk_iff_RV]
  constructor
  · rintro ⟨⟨⟨hcells, hacts⟩, hcache⟩, halias⟩
    have hcell : ∀ a c, s.needs[a]? = some c →
        CellV s.needs c ∧ ∀ slice, c.suspension = .collector slice → ∀ b ∈ slice, b < a := by
      intro a c hc
      obtain ⟨ha, -⟩ := Array.getElem?_eq_some_iff.1 hc
      have hok := hcells a ha
      rw [hc] at hok
      exact (cellOk_iff ha c).1 hok
    exact
      { collectors := fun a c hc => (hcell a c hc).2
        cells := fun a c hc => (hcell a c hc).1
        activations := fun i act hi =>
          hacts act (Array.mem_toList_iff.2 (Array.mem_iff_getElem?.2 ⟨i, hi⟩))
        cache := hcache
        aliasCells := halias }
  · intro hinv
    refine ⟨⟨⟨fun a ha => ?_, fun act hm => ?_⟩, hinv.cache⟩, hinv.aliasCells⟩
    · cases hc : s.needs[a]? with
      | none => rfl
      | some c => exact (cellOk_iff ha c).2 ⟨hinv.cells a c hc, hinv.collectors a c hc⟩
    · obtain ⟨i, hi⟩ := Array.mem_iff_getElem?.1 (Array.mem_toList_iff.1 hm)
      exact hinv.activations i act hi

/-- The soundness half of `invOk_iff`: a state that passes `invOk` is an `Inv` state. -/
theorem invOk_sound {s : EvalState} (h : invOk s = true) : Inv s := (invOk_iff s).1 h

/-! ## The malformed `StateValid` state -/

def emptyCtx : EvalCtx := { callStack := [] }

/-- A call-shaped cell whose route is recorded and whose prepared supply names cell 5 in a
    one-cell heap. -/
def planCell : NeedCell :=
  { suspension := .expression (.call (.resolve "F") []) emptyCtx [],
    route := some .call, plan := .prepared (.ok [(5, none)]) }

def badPlan : EvalState := { needs := #[planCell] }

theorem badPlan_stateValid : StateValid badPlan := by
  refine ⟨?_, ?_, ?_⟩
  · intro a c h slice hs
    match a, h with
    | 0, h => simp [badPlan] at h; subst h; simp [planCell] at hs
  · intro a c h source caller values hs p m
    match a, h with
    | 0, h =>
      simp [badPlan] at h; subst h; simp [planCell] at hs
      obtain ⟨_, rfl, _⟩ := hs
      simp [emptyCtx] at m
  · intro i act h
    simp [badPlan] at h

/-- `Inv` rules the state out: its `CellV.plan` clause is exactly the missing constraint. -/
theorem badPlan_not_inv : ¬ Inv badPlan := by
  intro h
  have := (h.cells 0 planCell rfl).plan (5, none) (by simp)
  simp [badPlan] at this

/-- The shape `viewCells` / `prepare` see at cell 0. -/
def planShape : NeedPlan.CallShape := ⟨.resolve "F", [], emptyCtx, [], .call⟩

/-- No spread callback, no classification: the readers never consult them on `badPlan`. -/
def refuse : NeedSupply.SpreadEval := fun _ _ _ => throw Error.divByZero
def noClassify : NeedPlan.CallShape → EvalM PlanRoute := fun _ => throw Error.divByZero

theorem badPlan_prepare :
    (NeedPlan.prepare refuse 0 planShape).runState badPlan = (.ok [(5, none)], badPlan) := rfl

theorem badPlan_viewCells :
    (NeedPlan.viewCells refuse noClassify 0).runState badPlan = (.ok [(5, none)], badPlan) := rfl

theorem badPlan_viewSupply :
    (NeedPlan.viewSupply refuse noClassify 0).runState badPlan = (.ok (.cells [(5, none)]), badPlan) := rfl

/-- **Total-layer counterexample (prepare)**: over `StateValid`, a plan reread is not valid. -/
theorem prepare_contract_false_over_stateValid :
    ¬ Sound (fun _ => True) (NeedPlan.prepare refuse 0 planShape) (fun xs h => ValidSourced h xs) := by
  intro h
  have r := (h badPlan badPlan_stateValid trivial).2.2 [(5, none)] (by rw [badPlan_prepare])
  rw [badPlan_prepare] at r
  have := r (5, none) (by simp)
  simp [badPlan] at this

/-- **Total-layer counterexample (viewSupply)**: an argument view's transported cells may dangle. -/
theorem viewSupply_contract_false_over_stateValid :
    ¬ Sound (fun _ => True) (NeedPlan.viewSupply refuse noClassify 0) (fun x h => SpreadSupplyValid h x) := by
  intro h
  have r := (h badPlan badPlan_stateValid trivial).2.2 (.cells [(5, none)]) (by rw [badPlan_viewSupply])
  rw [badPlan_viewSupply] at r
  have := r (5, none) (by simp)
  simp [badPlan] at this

/-- ... while over `Inv` the same readers are valid (`viewSupply_spec`), whatever the callbacks
    return: `badPlan` is simply not an `Inv` state. -/
theorem viewSupply_contract_over_inv (spread : NeedSupply.SpreadEval) (classify : NeedPlan.CallShape → EvalM PlanRoute)
    (hs : SpreadSpec spread) (hc : ClassifySpec classify) (a : Nat) :
    SoundOver Inv (fun _ => True) (NeedPlan.viewSupply spread classify a) (fun x h => SupplyV h x) :=
  viewSupply_spec hs hc (fun _ _ _ _ => trivial)

/-- The collector a binder forms from that supply. -/
def badCollector : EvalState := { needs := #[planCell, { suspension := .collector [5] }] }

theorem badPlan_allocate :
    (allocateNeed (.collector [5])).runState badPlan = (.ok 1, badCollector) := rfl

/-- **Total-layer counterexample (allocation)**: after `allocateNeed (.collector [5])` the state
    is neither `StateValid` nor `Inv`. -/
theorem badCollector_not_stateValid : ¬ StateValid badCollector := by
  intro h
  have := h.collectors 1 _ rfl [5] rfl 5 (by simp)
  omega

theorem badCollector_not_inv : ¬ Inv badCollector := fun h => badCollector_not_stateValid h.toStateValid

theorem allocate_collector_contract_false :
    ¬ Sound (fun _ => True) (allocateNeed (.collector [5])) (fun a h => a < h.size) := by
  intro h
  have v := (h badPlan badPlan_stateValid trivial).1
  rw [badPlan_allocate] at v
  exact badCollector_not_stateValid v

/-! ## Labelled call-contract counterexamples: each precondition is needed -/

def ctxWith (env : NeedEnv) : EvalCtx := { callStack := [], needEnv := env }

/-- `supply` (`CallPre`'s valid caller tier): a dangling tier forwards a dangling address. -/
theorem contract_supply_needs_tier :
    ¬ SoundOver Inv (fun _ => True) (supplyNeed (.param "x") (ctxWith [("x", 9)]) []) (fun a h => a < h.size) := by
  intro h
  have r := (h EvalState.empty empty_inv trivial).2.2 9 rfl
  exact absurd r (by decide)

/-- `ready` (a valid Ready payload): a Ready payload naming cell 9 breaks `CellV.susp`. -/
theorem contract_ready_needs_payload :
    ¬ SoundOver Inv (fun _ => True) (readyNeed (.callRef 9, 1)) (fun a h => a < h.size) := by
  intro h
  have v := (h EvalState.empty empty_inv trivial).1
  have := (v.cells 0 { suspension := .ready (.callRef 9, 1) } rfl).susp 9 (.callRef 9)
  exact absurd this (by decide)

/-- `allocate` (a valid collector slice): `.collector [0]` in the empty heap breaks the order. -/
theorem contract_collector_needs_slice :
    ¬ SoundOver Inv (fun _ => True) (allocateNeed (.collector [0])) (fun a h => a < h.size) := by
  intro h
  have v := (h EvalState.empty empty_inv trivial).1
  have := v.collectors 0 _ rfl [0] rfl 0 (by simp)
  omega

/-- `spread` callbacks: a callback transporting a dangling cell fails `SpreadSpec`. -/
theorem contract_spread_callback :
    ¬ SpreadSpec HeapAddressValidityGuards.danglingSpread := by
  intro h
  have ps : ValidCtx EvalState.empty.needs (ctxWith []) ∧ VEV EvalState.empty.needs [] :=
    ⟨fun _ m => by simp [ctxWith] at m, fun _ m => by simp at m⟩
  have r := (h (.num 0) (ctxWith []) [] (hmono_ctx_env _ _)) EvalState.empty empty_inv ps
  have := r.2.2 (.cells [(9, none)]) rfl (9, none) (by simp)
  exact absurd this (by decide)

/-! ## Production: the legacy premises are FALSE over `StateValid` (executed) -/

-- FG-H1 `SpreadSound evalSupplySpread emptyCtx [("V", .argView 0)]` fails at `badPlan`: the
-- production spread of an argument view returns cell 5 in a one-cell heap.
#guard match (evalSupplySpread (.sequenceSpread (.param "V")) emptyCtx [("V", .argView 0)]).runState badPlan with
  | (.ok (.cells [(5, none)]), s) => s.needs.size == 1 && !invOk s
  | _ => false

/-- `Fxs(*xs) = 7` declared in the caller tier of cell 1, which spreads the view of cell 0.
    The collector is deliberately unused, so VALUE succeeds with the malformed collector stored. -/
def fxsCtx : EvalCtx :=
  { callStack := [algPrivate [] []
      [("Fxs", algWithParameters [{ name := "xs", kind := .collecting }] [] [] [.num 7])] []] }

def channelState : EvalState :=
  { needs := #[planCell,
      { suspension := .expression (.call (.resolve "Fxs") [.sequenceSpread (.param "V")]) fxsCtx
          [("V", .argView 0)] }] }

theorem channelState_stateValid : StateValid channelState := by
  refine ⟨?_, ?_, ?_⟩
  · intro a c h slice hs
    match a, h with
    | 0, h => simp [channelState] at h; subst h; simp [planCell] at hs
    | 1, h => simp [channelState] at h; subst h; simp at hs
  · intro a c h source caller values hs p m
    match a, h with
    | 0, h =>
      simp [channelState] at h; subst h; simp [planCell] at hs
      obtain ⟨_, rfl, _⟩ := hs
      simp [emptyCtx] at m
    | 1, h =>
      simp [channelState] at h; subst h; simp at hs
      obtain ⟨_, rfl, _⟩ := hs
      simp [fxsCtx] at m
  · intro i act h
    simp [channelState] at h

-- FG-H1 `ChannelsSound bindingChannels` fails at `channelState`: the production VALUE channel
-- binds `xs` to a collector `[5]` at address 2 in a 3-cell heap (neither `StateValid` nor `Inv`).
#guard match (bindingChannels.value 1).runState channelState with
  | (.ok (.atom 7, 1), s) => s.needs.size == 3 && !invOk s &&
      (match s.needs[2]? with | some c => (match c.suspension with | .collector [5] => true | _ => false) | none => false)
  | _ => false

/-! ## Production: whole programs keep `Inv` (executed) -/

open KatLang.CallReferenceGuards in
/-- The fixtures of `CallReferenceGuards` / `ArgumentViewGuards` / `AlgorithmProjectionGuards` /
    `RuntimeAliasGuards`, plus `L = [R, R.Arguments]` (a cached zero-argument property holding a
    call reference and an argument view) and `Outer2(k) = { In = k ⏎ In + 1 }` (a captured
    parameter tier). -/
def fixtures : List (Ident × Algorithm) :=
  ArgumentViewGuards.extra ++ AlgorithmProjectionGuards.extra.filter (fun p => p.1 != "Pick") ++
  RuntimeAliasGuards.extraRA ++ refR ++
  [("L", alg [] [] [] [.listLiteral [.resolve "R", ArgumentViewGuards.args (.resolve "R")]]),
   -- `In` reads `k`, so it is local-only (EXPORTED-DETACHED: an exported property is evaluated detached).
   ("Outer2", alg ["k"] [] [privateLocalProp "In" (.localCapturedAncestorParams ["k"]) (alg [] [] [] [.param "k"])]
      [CallReferenceGuards.add (.resolve "In") (.num 1)]),
   ("AR", RuntimeAliasGuards.alias (AlgorithmProjectionGuards.algorithm (.resolve "R")))]

def stateOf (e : Expr) : Option (Result × EvalState) :=
  match runResultWithState e with
  | .ok p => some p
  | .error _ => none

/-- The run succeeds with `v`, its final heap is nonempty, and its final state passes `invOk`. -/
def keeps (rows : List Expr) (v : Result) : Bool :=
  match stateOf (CallReferenceGuards.program fixtures rows) with
  | some (r, s) => r == v && s.needs.size > 0 && invOk s
  | none => false

open KatLang.CallReferenceGuards KatLang.ArgumentViewGuards

-- Computed `.items` spread (Ready items of `Pair()*`), and `.cells` transport of an argument view.
#guard keeps [callF "Add" [.sequenceSpread (callF "Pair" [])]] (.atom 3)
#guard keeps [callF "Sq" [.sequenceSpread (args R)]] (.atom 25)
-- The plan supply re-read twice (one prepared supply, `CellV.plan`).
#guard keeps [add (.index (args R) [.num 0]) (.index (args R) [.num 0])] (.atom 10)
#guard keeps [dot (args R) "count"] (.atom 1)
-- Ready / nested payloads: a cached zero-argument property holding a call reference and a view.
#guard keeps [dot (.resolve "L") "count"] (.atom 2)
#guard keeps [invoke (.index (.resolve "L") [.num 0])] (.atom 25)
-- Callee / receiver / runtime-alias paths.
#guard keeps [invoke R] (.atom 25)
#guard keeps [.call (AlgorithmProjectionGuards.algorithm R) [.num 3]] (.atom 9)
#guard keeps [callF "AR" [.num 4]] (.atom 16)
#guard keeps [callF "UseA" [.resolve "Sq"]] (.atom 81)
-- Direct and captured parameter tiers.
#guard keeps [invoke (callF "Fwd2" [callF "Sq" [.num 2]])] (.atom 4)
#guard keeps [callF "Outer2" [.num 6]] (.atom 7)
-- Binder: deconstruction, clause family, META capture.
#guard keeps [callF "Mix" [.listLiteral [.num 4], callF "Sq" [.num 1]]] (.atom 4)
#guard keeps [callF "Sign" [.num 0], callF "Sign" [.num 5]] (.sequenceValue [.atom 100, .atom 5])
#guard keeps [callF "Both" [.num 1, callF "Sq" [.num 3]]] (.atom 10)

/-! ### The stored payloads, supplies and links those runs leave (observed, then `invOk`) -/

/-- The result carries a call reference or an argument view, at any depth of sequence and list
    values. Deferred positions and pending candidates are observed by the lazy-collection guards
    below (`twoDeferred`, `threeCandidates`). One arm per `Result` constructor, no catch-all: a new
    constructor must be classified here. -/
def mentionsAny : Result → Bool
  | .callRef _ => true
  | .argView _ => true
  | .sequenceValue xs => xs.attach.any fun ⟨x, _⟩ => mentionsAny x
  | .listValue xs => xs.attach.any fun ⟨x, _⟩ => mentionsAny x
  | .deferred _ | .pendingList _ => false
  | .atom _ | .str _ | .bool _ => false

def count (s : EvalState) (p : NeedCell → Bool) : Nat := (s.needs.toList.filter p).length

def isReady (c : NeedCell) : Bool := match c.suspension with | .ready _ => true | _ => false
def readyRef (c : NeedCell) : Bool := match c.suspension with | .ready v => mentionsAny v.1 | _ => false
def isCollector (c : NeedCell) : Bool := match c.suspension with | .collector _ => true | _ => false
def prepared (c : NeedCell) : Bool := match c.plan with | .prepared (.ok (_ :: _)) => true | _ => false
def completedRef (c : NeedCell) : Bool := match c.state with | .completed (.ok v) => mentionsAny v.1 | _ => false
def cacheRefs (s : EvalState) : Nat := (s.zeroArgPropertyCache.filter fun p => mentionsAny p.2.1).length
def tiers (s : EvalState) : Nat := (s.lexicalActivations.toList.filter fun a => !a.needs.isEmpty).length

/-- The run succeeds with `v`, its final state shows `obs` and passes `invOk`. -/
def observes (rows : List Expr) (v : Result) (obs : EvalState → Bool) : Bool :=
  match stateOf (CallReferenceGuards.program fixtures rows) with
  | some (r, s) => r == v && obs s && invOk s
  | none => false

-- `Pair()*`: two fresh Ready item cells (heap 2).
#guard observes [callF "Add" [.sequenceSpread (callF "Pair" [])]] (.atom 3)
  fun s => s.needs.size == 2 && count s isReady == 2
-- `Sq(*R.Arguments)`: ONE prepared plan supply, transported; a Ready reference, a completed VALUE
-- holding a reference and a cached reference are all stored.
#guard observes [callF "Sq" [.sequenceSpread (args R)]] (.atom 25)
  fun s => count s prepared == 1 && count s readyRef == 1 && count s completedRef == 1 && cacheRefs s == 1
-- The plan supply re-read across an intervening evaluation: still ONE prepared supply.
#guard observes [add (.index (args R) [.num 0]) (.index (args R) [.num 0])] (.atom 10)
  fun s => count s prepared == 1
-- `L = [R, R.Arguments]` (lazy collections, issue #204): counting the list reads no position, so
-- neither the reference nor the view is stored anywhere.
#guard observes [dot (.resolve "L") "count"] (.atom 2) fun s => cacheRefs s == 0 && count s completedRef == 0
-- `distinct(L)` reads both positions: their completed cells hold the reference and the view. The
-- cache holds `R`'s reference; `L`'s cached list holds its position cells, not their values.
#guard observes [dot (callF "distinct" [.resolve "L"]) "count"] (.atom 2)
  fun s => cacheRefs s == 1 && count s completedRef == 4
-- `R.Algorithm(3)`: a recorded callee cell; `AR(4)`: a recorded callee, receiver and alias cell.
#guard observes [.call (AlgorithmProjectionGuards.algorithm R) [.num 3]] (.atom 9)
  fun s => count s (fun c => c.callee.isSome) == 1
#guard observes [callF "AR" [.num 4]] (.atom 16)
  fun s => count s (fun c => c.callee.isSome) == 1 && count s (fun c => c.receiver.isSome) == 1 &&
    s.aliasCells.length == 1
-- Captured / forwarded tiers: saved activations with nonempty need tiers.
#guard observes [invoke (callF "Fwd2" [callF "Sq" [.num 2]])] (.atom 4) fun s => tiers s == 5
#guard observes [callF "Outer2" [.num 6]] (.atom 7) fun s => tiers s == 1
-- Deconstruction: structural Ready items; a collecting parameter: one collector cell.
#guard observes [callF "Mix" [.listLiteral [.num 4], callF "Sq" [.num 1]]] (.atom 4)
  fun s => count s isReady == 2 && count s readyRef == 1
#guard observes [callF "Coll" [.num 1, .num 2]] (.listValue [.atom 1, .atom 2])
  fun s => count s isCollector == 1

/-- META builtins (`while(meta step)`, `repeat(meta step, count)`) over the `MetaLoopGuards`
    fixtures. -/
def loopKeeps (rows : List Expr) (v : Result) : Bool :=
  match stateOf (MetaLoopGuards.program [] rows) with
  | some (r, s) => r == v && s.needs.size > 0 && invOk s
  | none => false

#guard loopKeeps [MetaLoopGuards.callN "while" [MetaLoopGuards.callN "Step" [.num 0]]] (.atom 3)
#guard loopKeeps [MetaLoopGuards.callN "repeat" [MetaLoopGuards.callN "Inc" [.num 0], .num 5]] (.atom 5)
#guard loopKeeps [MetaLoopGuards.dot (MetaLoopGuards.callN "Fib" [.sequenceSpread (.resolve "P")]) "repeat"
    (some [.num 10])] (.sequenceValue [.atom 55, .atom 89])

/-! ## Production: an ordinary error retains a valid prefix; the incomplete core retains nothing -/

def rootCtx : EvalCtx := { callStack := [preludeAlg] }

-- Ready payloads retain addresses through both list and sequence nesting. The first cell
-- provides a valid address; the second allocation stores, and VALUE returns, that exact payload.
def nestedPayload : Result := .listValue [.sequenceValue [.callRef 0, .argView 0]]

#guard match (do
    let a ← readyNeed (nestedPayload, 1)
    let r ← bindingChannels.value a
    pure r : EvalM CountedResult).runState HeapAddressValidityGuards.oneReady with
  | (.ok (r, 1), s) => r == nestedPayload && s.needs.size == 2 && invOk s &&
      (match s.needs[1]? with
       | some c => match c.suspension with
         | .ready (stored, 1) => stored == nestedPayload
         | _ => false
       | _ => false)
  | _ => false

-- Supply formation itself fails in the computed spread, after storing the first suspended
-- argument. Pin the ordinary error and the exact retained prefix, rather than a later binder error.
#guard match (formNeedSupplySourced [.num 5, .sequenceSpread (.binary .div (.num 1) (.num 0))]
    rootCtx []).runState EvalState.empty with
  | (.error .divByZero, s) => s.needs.size == 1 && invOk s &&
      (match s.needs[0]? with
       | some c => match c.suspension with
         | .expression (.num 5) _ [] => true
         | _ => false
       | _ => false)
  | _ => false

-- An ordinary failure after a valid prefix: the error is returned from a NONEMPTY retained heap
-- that keeps `Inv` (`production_sound_all` claims every outcome).
#guard match (eval (CallReferenceGuards.program [] [callF "Add" [.num 5, .binary .div (.num 1) (.num 0)]]) rootCtx []).runState
    EvalState.empty with
  | (.error e, s) => CallPlanGuards.failsAs (Except.error e : Except Error Result) .divByZero &&
      s.needs.size > 0 && invOk s
  | _ => false

-- The completed error from a nonempty `Inv` state keeps the entry cells.
#guard match (eval (.binary .div (.num 1) (.num 0)) rootCtx []).runState HeapAddressValidityGuards.oneReady with
  | (.error .divByZero, s) => s.needs.size == 1 && invOk s
  | _ => false

/-- The incomplete outcome of the fuel core returns `EvalState.empty` (it retains nothing, and
    `Inv` holds of it: `incomplete_core_state`), whatever the entry state. -/
theorem incomplete_core_empty :
    (evalFuel 0 (.evalCounted (.num 1) rootCtx [])).runState HeapAddressValidityGuards.oneReady =
      (.error .fuelExhausted, {}) := rfl

#guard invOk {}
#guard invOk HeapAddressValidityGuards.oneReady
#guard !invOk badPlan

/-! ## Lazy-collection addresses: deferred positions and pending candidates

`Mentions` names a deferred list position (`deferred`) and both cells of every pending candidate
(`pendingPosition`, `pendingVerdict`), at any depth of sequence and list values. `resultOk` reads
each of them (`resultOk_iff`). The former reading ended in a catch-all `| _ => true`, which
accepted every deferred position and every pending list whatever its addresses, so `invOk` passed
states outside `Inv`: the negative controls below are such states. -/

-- Direct forms: in range, and one past the heap. Each candidate cell is checked, not only the first
-- candidate; the empty pending list and the scalars mention nothing.
#guard resultOk 2 (.deferred 1) && !resultOk 2 (.deferred 2)
#guard resultOk 2 (.pendingList [(0, 1), (1, 0)])
#guard !resultOk 2 (.pendingList [(0, 1), (2, 0)]) && !resultOk 2 (.pendingList [(0, 1), (1, 2)])
#guard resultOk 0 (.pendingList []) && resultOk 0 (.atom 5) && resultOk 0 (.str "s") && resultOk 0 (.bool true)

/-- A deferred position `a` inside a sequence inside a list. -/
def nestedDeferred (a : Nat) : Result := .listValue [.atom 1, .sequenceValue [.str "s", .deferred a]]

/-- A pending list inside a list inside a sequence: the candidate `(0, 1)`, then `(p, v)`. -/
def nestedPending (p v : Nat) : Result :=
  .sequenceValue [.bool true, .listValue [.atom 3, .pendingList [(0, 1), (p, v)]]]

#guard resultOk 2 (nestedDeferred 1) && !resultOk 2 (nestedDeferred 2)
#guard resultOk 2 (nestedPending 1 0) && !resultOk 2 (nestedPending 2 0) && !resultOk 2 (nestedPending 1 2)

/-! ### Retained states: every `Inv` clause that stores a `Result`

Each state has a two-cell heap, so address 1 is in range and 2 is not; the payload is the only
place where the controls differ. -/

def baseCell : NeedCell := { suspension := .ready (.atom 0, 1) }

/-- `CellV.susp`, a Ready payload. -/
def readyHolding (r : Result) : EvalState := { needs := #[baseCell, { suspension := .ready (r, 1) }] }

/-- `CellV.susp`, an expression suspension's captured value environment. -/
def expressionHolding (r : Result) : EvalState :=
  { needs := #[baseCell, { suspension := .expression (.num 0) emptyCtx [("v", r)] }] }

/-- `CellV.susp`, a deferred application's captured value environment. -/
def appliedHolding (r : Result) : EvalState :=
  { needs := #[baseCell, { suspension := .applied (alg [] [] [] [.num 0]) [] emptyCtx [("v", r)] "F" }] }

/-- `CellV.state`, a completed VALUE. -/
def completedHolding (r : Result) : EvalState :=
  { needs := #[baseCell, { suspension := .expression (.num 0) emptyCtx [], state := .completed (.ok (r, 1)) }] }

/-- `Inv.activations`, a saved activation's values. -/
def activationHolding (r : Result) : EvalState :=
  { needs := #[baseCell, baseCell], lexicalActivations := #[{ values := [("v", r)] }] }

def cacheKey : ZeroArgPropertyCacheKey :=
  { accessKind := .lexical, owner := "O", hostOwners := [], componentOwners := [], propertyName := "P",
    propertyAlgorithm := "", valEnv := none, bindingContext := none }

/-- `Inv.cache`, a property-cache entry. -/
def cacheHolding (r : Result) : EvalState :=
  { needs := #[baseCell, baseCell], zeroArgPropertyCache := [(cacheKey, (r, 1))] }

/-- In range the place keeps `invOk`; a position, a candidate position or a candidate verdict one
    past the heap breaks it. -/
def lazyControls (holding : Result → EvalState) : Bool :=
  invOk (holding (nestedDeferred 1)) && invOk (holding (nestedPending 1 0)) &&
  !invOk (holding (nestedDeferred 2)) && !invOk (holding (nestedPending 2 0)) &&
  !invOk (holding (nestedPending 1 2))

#guard lazyControls readyHolding
#guard lazyControls expressionHolding
#guard lazyControls appliedHolding
#guard lazyControls completedHolding
#guard lazyControls activationHolding
#guard lazyControls cacheHolding

/-! ### Negative controls: states the former catch-all accepted are not `Inv` (kernel) -/

/-- A Ready payload naming the deferred position 2 of a two-cell heap. -/
theorem readyDeferred_not_inv : ¬ Inv (readyHolding (nestedDeferred 2)) := by
  intro h
  have := (h.cells 1 _ rfl).susp 2
    (.list (x := .sequenceValue [.str "s", .deferred 2]) (by simp) (.seq (by simp) (.deferred 2)))
  simp [readyHolding] at this

/-- A saved activation's value holding the pending candidate `(2, 0)`: its POSITION dangles. -/
theorem activationPendingPosition_not_inv : ¬ Inv (activationHolding (nestedPending 2 0)) := by
  intro h
  have := (h.activations 0 _ rfl).2 _ (List.mem_singleton_self _) 2
    (.seq (x := .listValue [.atom 3, .pendingList [(0, 1), (2, 0)]]) (by simp)
      (.list (by simp) (.pendingPosition (cs := [(0, 1), (2, 0)]) (c := (2, 0)) (by simp))))
  simp [activationHolding] at this

/-- A property-cache entry holding the pending candidate `(1, 2)`: its VERDICT dangles. -/
theorem cachePendingVerdict_not_inv : ¬ Inv (cacheHolding (nestedPending 1 2)) := by
  intro h
  have := h.cache _ (List.mem_singleton_self _) 2
    (.seq (x := .listValue [.atom 3, .pendingList [(0, 1), (1, 2)]]) (by simp)
      (.list (by simp) (.pendingVerdict (cs := [(0, 1), (1, 2)]) (c := (1, 2)) (by simp))))
  simp [cacheHolding] at this

#guard !invOk (readyHolding (nestedDeferred 2))
#guard !invOk (activationHolding (nestedPending 2 0))
#guard !invOk (cacheHolding (nestedPending 1 2))

/-! ### One fault per clause: every clause of `invOk` and `Inv` is needed (kernel)

`fullState none` gives every clause something to check: a Ready payload; an expression suspension
with its caller tier and captured values, a completed VALUE, a prepared plan supply and both
recorded links; a collector over earlier cells; a deferred application with its formed supply,
caller tier and values; two saved activations, two property-cache entries and two alias cells.
Every place that stores a `Result` holds deferred positions or pending candidates under list and
sequence nesting. `fullState (some p)` changes the ONE address at place `p`: one past the heap
(4), or, for the collector order, the collector's own address (in range, not earlier). The kernel
decides each `invOk` (`resultOk` is structural), so through `invOk_iff` the well-formed state is
an `Inv` state and every single fault is not: dropping the clause that reads `p`, from `invOk` or
from `Inv`, would let a bad heap pass. The deferred application is the heap's LAST cell, and every
list `invOk` walks itself — a need tier, a supply, a slice, a value environment, the activations,
the cache entries, the alias cells — carries its fault in its LAST entry (the faulty activation
value is a shadowed entry, which `VEV` bounds too), so a reading that stops early fails as well. -/

/-- The places `invOk` reads an address (`fullState`). -/
inductive Place where
  | readyPosition | readyVerdict
  | expressionTier | expressionValue
  | completedValue | planCell | callee | receiver
  | collectorOrder | collectorBound
  | appliedCell | appliedTier | appliedValue
  | activationNeed | activationValue
  | cacheValue | aliasCell
  deriving DecidableEq, Repr

/-- The address at place `p`: `ok` in the well-formed state, `bad` when `p` is the fault. -/
def addrAt (fault : Option Place) (p : Place) (ok bad : Nat) : Nat :=
  if fault = some p then bad else ok

def aliasKey : AliasBindingCellKey := .key { hostMarks := [], componentMarks := [], remainder := "A" }

/-- Four cells (0 Ready, 1 expression, 2 collector, 3 deferred application). -/
def fullState (fault : Option Place) : EvalState :=
  let pick (p : Place) (ok : Nat) : Nat := addrAt fault p ok 4
  { needs := #[
      { suspension := .ready (.sequenceValue [.atom 1, .listValue [.deferred (pick .readyPosition 1),
          .pendingList [(0, 1), (2, pick .readyVerdict 3)]]], 1) },
      { suspension := .expression (.num 0) (ctxWith [("x", 0), ("y", pick .expressionTier 3)])
          [("u", .atom 0), ("v", .listValue [.pendingList [(0, 3), (pick .expressionValue 2, 0)]])],
        state := .completed (.ok (.sequenceValue [.deferred 0, .deferred (pick .completedValue 3)], 1)),
        plan := .prepared (.ok [(0, none), (pick .planCell 3, none)]),
        callee := some (pick .callee 3), receiver := some (pick .receiver 2) },
      { suspension := .collector [0, addrAt fault .collectorOrder (pick .collectorBound 1) 2] },
      { suspension := .applied (alg [] [] [] [.num 0]) [(1, none), (pick .appliedCell 3, none)]
          (ctxWith [("x", 0), ("y", pick .appliedTier 2)])
          [("u", .atom 0), ("v", .listValue [.pendingList [(1, 0), (1, pick .appliedValue 3)]])] "F" }],
    lexicalActivations := #[{ values := [("w", .deferred 1)], needs := [("p", 0)] },
      { values := [("w", .atom 0), ("w", .sequenceValue [.deferred (pick .activationValue 3)])],
        needs := [("p", 1), ("q", pick .activationNeed 3)] }],
    zeroArgPropertyCache := [(cacheKey, (.deferred 2, 1)),
      ({ cacheKey with propertyName := "Q" }, (.listValue [.pendingList [(pick .cacheValue 3, 0)]], 1))],
    aliasCells := [(aliasKey, 0), (aliasKey, pick .aliasCell 3)] }

/-- The well-formed state populates every `Inv` clause and holds a deferred position or a pending
    candidate in each result-bearing field. -/
theorem fullState_inv : Inv (fullState none) := invOk_sound (by decide)

/-- Every single fault breaks `Inv`: a deferred position, a pending candidate's position or verdict,
    a need tier entry, a supply or plan cell, a recorded link, an alias cell one past the heap, or a
    collector member that does not precede its collector. -/
theorem fault_not_inv (p : Place) : ¬ Inv (fullState (some p)) := fun h => by
  have hok := (invOk_iff _).2 h
  cases p <;> exact absurd hok (by decide)

/-- Every place, once. -/
def Place.all : List Place :=
  [.readyPosition, .readyVerdict, .expressionTier, .expressionValue, .completedValue, .planCell,
    .callee, .receiver, .collectorOrder, .collectorBound, .appliedCell, .appliedTier, .appliedValue,
    .activationNeed, .activationValue, .cacheValue, .aliasCell]

theorem Place.mem_all (p : Place) : p ∈ Place.all := by cases p <;> decide

-- The compiled reading agrees on the well-formed state and on every fault.
#guard invOk (fullState none) && Place.all.all fun p => !invOk (fullState (some p))

/-! ### Production: the lazy-collection addresses whole runs retain (executed) -/

private def twoDeferred : Result → Bool
  | .listValue [.deferred _, .deferred _] => true
  | _ => false

private def threeCandidates : Result → Bool
  | .pendingList [_, _, _] => true
  | _ => false

private def completedWith (p : Result → Bool) (c : NeedCell) : Bool :=
  match c.state with
  | .completed (.ok (r, _)) => p r
  | _ => false

/-- The named property caches this value and a cell has completed with the same value. -/
private def cachedAndCompleted (name : Ident) (p : Result → Bool) (s : EvalState) : Bool :=
  s.zeroArgPropertyCache.any fun (key, r, _) =>
    key.propertyName == name && p r && s.needs.any (completedWith (· == r))

private def filteredList : Expr :=
  let keep := Expr.algorithmExpr (alg ["n"] [] [] [.comparison (.param "n") [{ op := .gt, operand := .num 1 }]])
  .dotCall (.listLiteral [.num 1, .num 2, .num 3]) "filter" (some [keep])

/-- `Kept = [1, 2, 3].filter{n > 1}` (a stored pending list) and `CountXs(xs) = xs.count` (names
    unused by `fixtures`). -/
def lazyFixtures : List (Ident × Algorithm) :=
  [("Kept", alg [] [] [] [filteredList]),
   ("CountXs", alg ["xs"] [] [] [.dotCall (.param "xs") "count" (some [])])]

def lazyProgram (rows : List Expr) : Expr := CallReferenceGuards.program (fixtures ++ lazyFixtures) rows

/-- Check the public result, the specified retained values and the final heap bounds. -/
def lazyObserves (rows : List Expr) (v : Result) (retains : EvalState → Bool) : Bool :=
  match stateOf (lazyProgram rows) with
  | some (r, s) => r == v && retains s && invOk s
  | none => false

-- `L = [R, R.Arguments]`, counted directly and through `distinct`: its list of two deferred
-- positions, as the completed VALUE of the cell reading `L` and in the cache entry.
#guard lazyObserves [dot (.resolve "L") "count"] (.atom 2) (cachedAndCompleted "L" twoDeferred)
#guard lazyObserves [dot (callF "distinct" [.resolve "L"]) "count"] (.atom 2) (cachedAndCompleted "L" twoDeferred)
-- `Kept.count`: its pending list of three candidates (six addresses), as the completed VALUE of the
-- cell reading `Kept` and in the cache entry.
#guard lazyObserves [.dotCall (.resolve "Kept") "count" (some [])] (.atom 2) (cachedAndCompleted "Kept" threeCandidates)
-- `Kept` read whole: one Ready cell holds the pending list as its payload and as its completed VALUE.
#guard lazyObserves [.resolve "Kept"] (.listValue [.atom 2, .atom 3]) fun s =>
  cachedAndCompleted "Kept" threeCandidates s && s.needs.any fun c =>
    match c.suspension with
    | .ready (r, _) => threeCandidates r && completedWith (· == r) c
    | _ => false
-- A pending list supplied to the parameter `xs` of `CountXs`: the completed VALUE of its argument
-- cell, no cache entry.
#guard lazyObserves [callF "CountXs" [filteredList]] (.atom 2) fun s =>
  s.needs.any (completedWith threeCandidates) && !(s.zeroArgPropertyCache.any fun p => threeCandidates p.2.1)

/-- `invOk` of the final state of `Kept.count` extended by one more Ready payload `r` (`r` receives
    the size of that final heap, the address of the new cell); `none` if the run fails. -/
def keptCountWith (r : Nat → Result) : Option Bool :=
  (stateOf (lazyProgram [.dotCall (.resolve "Kept") "count" (some [])])).map fun (_, s) =>
    invOk ((readyNeed (r s.needs.size, 1)).runState s).2

-- On that real final state, the appended payload's addresses decide `invOk`: the new cell's own
-- address is in range; one past it is not, as a position, a candidate position or a verdict.
#guard keptCountWith (fun n => .listValue [.deferred n]) == some true
#guard keptCountWith (fun n => .sequenceValue [.pendingList [(n, 0), (0, n)]]) == some true
#guard keptCountWith (fun n => .listValue [.deferred (n + 1)]) == some false
#guard keptCountWith (fun n => .sequenceValue [.pendingList [(n + 1, 0)]]) == some false
#guard keptCountWith (fun n => .sequenceValue [.pendingList [(0, n + 1)]]) == some false

/-! ## Axiom audit -/

/-- info: 'KatLang.AddressInvariantGuards.resultOk_iff' depends on axioms: [propext, Quot.sound] -/
#guard_msgs (whitespace := lax) in #print axioms KatLang.AddressInvariantGuards.resultOk_iff

/-- info: 'KatLang.AddressInvariantGuards.invOk_iff' depends on axioms: [propext, Quot.sound] -/
#guard_msgs (whitespace := lax) in #print axioms KatLang.AddressInvariantGuards.invOk_iff

/-- info: 'KatLang.AddressInvariantGuards.fullState_inv' depends on axioms: [propext, Quot.sound] -/
#guard_msgs (whitespace := lax) in #print axioms KatLang.AddressInvariantGuards.fullState_inv

/-- info: 'KatLang.AddressInvariantGuards.fault_not_inv' depends on axioms: [propext, Quot.sound] -/
#guard_msgs (whitespace := lax) in #print axioms KatLang.AddressInvariantGuards.fault_not_inv

end KatLang.AddressInvariantGuards
