import KatLangArityLaws.HeapInsertionInvariant

open KatLang KatLang.CallPlan KatLang.EvaluatorCore

/-!
# The consumer's other requests under the heap insertion (ledger E-18.11, E-33)

`HeapInsertionConsumerExits.consumer_after_bind` composes the consumer `applyBuiltinCountedSequence` with the binder's
body. Its premise `hbodies` asks the consumer's other requests to simulate under the insertion and to keep `P` as
BODIES over the recursive answers. This module proves those bodies over recursive answers that simulate and keep `P`
(`Answers`):

* `evalArgumentViewBuiltin` (`count`, `first`, `last` over an argument view) and `argumentViewCells`: the plan's route
  (`classifyPlanRouteWith`, `NeedPlan.routeOf`), its one sticky supply preparation (`NeedPlan.prepare`) and the
  formation (`NeedSupply.form`). A parameter's cell is transported, a known collector slice keeps its cells, a computed
  spread's items get Ready cells and every other written argument gets a fresh cell. Each new cell is allocated at the
  shifted address.
* `demandNeedRecursive`, the shell `NeedDemand.step`: the completed memo, the cycle refusal, and a suspended cell's
  computation over every suspension. A ready cell returns its value. A view target reads its original cell
  or slice. A written expression evaluates or runs a plan. A collector demands its elements.
  A deferred fold application dispatches over shifted cells.
* The map and filter loops request their ordinary callback calls in order.
* For `reduce`: the initial value's demand (`demandSequenceBuiltinCallItemValue`), the step callback's CALLABLE
  projection (`expectPreparedSequenceBuiltinAlgorithmSuffixArg`) and the fold (`evalReduceCounted`: the empty start,
  the start application, the chain, the last cell's demand; it appends `2 + 2n` cells before that demand,
  `reduce_appends`).

THE DOMAIN. `BodyReach` covers each family required by `ConsumerCalls` and adds an argument view's cells
(`consumerCalls_bodyReach`). These are constructor families, with all arguments allowed except where the consumer
fixes them. `BodyCalls` lists the families the ordinary branches ask of the recursive oracle: the VALUE demand, a cell's written-expression
evaluator, the supply spread, the route classifier's receiver identity and `.Algorithm` route reads, a written route's
callee, normalization and dispatch, an argument view's cells, a cell's CALLABLE projection, and the item demand's
alias target.

THE PREMISES. `P` survives the bodies' own writes (`WriteClosed`: pushes of cells without a callee record and writes
of one cell that keep its suspension and callee record and never return a cell to `suspended`) and bounds the base,
and the plan cell lies below the base. The `.Algorithm` execution premise (`AlgorithmExecutionAt`)
applies only at states reached when the demand marks its cell evaluating and the cell's actual shape successfully
selects that route, and only at cells a demand from `P` reads `suspended` (`AlgorithmExecutionReached`). Execution
reads and records the plan's callee and decodes the link's receiver VALUE. Since `embed` sets the protected plan cell's
callee record, the sides can diverge when execution or link decoding selects the protected plan
(`HeapInsertionConsumerBodiesGuards.algorithm_unrelated`). `HeapInsertionAlgorithmExecution` proves the premise at every
other cell and needs none at the plan cell once it has been demanded.

`answers_bodies` proves `hbodies`. `consumer_after_bodies` is `consumer_after_bind` without that premise, and
`consumer_after_bodies_framed` instantiates `P := Framed base plan` (`writeClosed_framed`);
`HeapInsertionAlgorithmExecution.consumer_after_bodies_demanded` proves the execution premise from conditions on
the reached callee phases for domains where the plan cell has already been demanded. Each body keeps `P` on
completed production exits under its answer premises. The domain-closed `BodyKeeps` with `Framed` can fail when
the domain includes a demand at the protected plan (`HeapInsertionInvariantGuards.bodyKeeps_demand_refuted`).
`BodyObliviousOn` is a separate obligation. The recursive premises
hkeep and hrec remain, on a domain holding the binder's and the bodies' requests.
-/

namespace KatLang.HeapInsertionConsumerBodies

open KatLang.HeapInsertion
open KatLang.PlanAlgorithmBridge (After Simulates KeepsOn embedCell_suspension embedCell_state)
open KatLang.PlanConservativity (Keeps)
open KatLang.HeapInsertionAllocation (embed_size embed_push allocateNeedAs_inserted)
open KatLang.HeapInsertionBinderExits (SimOn Sim Answers sim_pure sim_error sim_pure_eq sim_throw sim_get
  sim_mapM_loop)
open KatLang.HeapInsertionConsumerExits (AnyState)
open KatLang.HeapInsertionInvariant (Framed framed_push framed_of_recorded RecHeapKept)

/-! ## 1. The kit -/

/-- **`P` survives the writes these bodies make themselves**: the push of a cell without a callee record and a write
    of one cell that keeps its suspension and its callee record and never returns a demanded cell to `suspended` (a
    VALUE state `evaluating` or `completed`, a route, a prepared supply, a receiver record). Among these bodies the
    VALUE shell alone writes a cell's state, and it writes only those two states, so a cell that has been demanded
    stays demanded (`HeapInsertionAlgorithmExecution` relies on that for the plan cell;
    `HeapInsertionAlgorithmExecutionGuards.resuspend_undemanded` shows the unrestricted clause fails). -/
structure WriteClosed (P : EvalState → Prop) : Prop where
  push : ∀ s (c : NeedCell), c.callee = none → P s → P { s with needs := s.needs.push c }
  frame : ∀ s a (g : NeedCell → NeedCell), (∀ c, (g c).suspension = c.suspension) →
    (∀ c, (g c).callee = c.callee) → (∀ c : NeedCell, c.state ≠ .suspended → (g c).state ≠ .suspended) → P s →
    P { s with needs := s.needs.modify a g }

/-- The heap insertion's invariant survives them. -/
theorem writeClosed_framed (base plan : Nat) : WriteClosed (Framed base plan) where
  push _ c hc hs := framed_push c hc hs
  frame _ a g hsusp hcal _ hs :=
    framed_of_recorded (W := fun _ => False) hs (RecHeapKept.frame _ _ a g hsusp hcal) (fun h => h)

/-- A production cell at its shifted address on the plan side. -/
theorem embed_cell (ι : Insertion) (s : EvalState) (hb : ι.base ≤ s.needs.size) (a : Nat) :
    (embed ι s).needs[ι.site.addr a]? = (s.needs[a]?).map (embedCell ι a) :=
  embedNeeds_shifted ι s.needs hb a

/-- **A production write at one cell is the plan-side write at its shifted address**, whenever the written cell's
    plan-side image is the image's write. -/
theorem embed_modify (ι : Insertion) (s : EvalState) (hb : ι.base ≤ s.needs.size) (a : Nat)
    (f g : NeedCell → NeedCell) (hfg : ∀ c, embedCell ι a (f c) = g (embedCell ι a c)) :
    embed ι { s with needs := s.needs.modify a f } =
      { embed ι s with needs := (embed ι s).needs.modify (ι.site.addr a) g } := by
  have hb' : ι.base ≤ (s.needs.modify a f).size := by rw [Array.size_modify]; exact hb
  have hn : (embed ι { s with needs := s.needs.modify a f }).needs =
      (embed ι s).needs.modify (ι.site.addr a) g := by
    apply Array.ext_getElem?
    intro j
    have e1 := embedNeeds_getElem? ι (s.needs.modify a f) hb' j
    have e2 := embedNeeds_getElem? ι s.needs hb j
    change (embedNeeds ι (s.needs.modify a f))[j]? = ((embedNeeds ι s.needs).modify (ι.site.addr a) g)[j]?
    rw [e1, Array.getElem?_modify (xs := embedNeeds ι s.needs), e2]
    have haddr : ι.site.addr a = if a < ι.base then a else a + ι.cells.length := rfl
    rw [haddr]
    by_cases h1 : j < ι.base
    · simp only [h1, ↓reduceIte]
      rw [Array.getElem?_modify (xs := s.needs)]
      by_cases hp : a = j
      · subst hp
        simp only [h1, ↓reduceIte]
        cases hc : s.needs[a]? with
        | none => rfl
        | some c => simp only [Option.map_some, hfg c]
      · have : ¬ (if a < ι.base then a else a + ι.cells.length) = j := by split <;> omega
        simp only [hp, this, ↓reduceIte]
    · by_cases h2 : j < ι.base + ι.cells.length
      · have : ¬ (if a < ι.base then a else a + ι.cells.length) = j := by split <;> omega
        simp only [h1, h2, this, ↓reduceIte]
      · simp only [h1, h2, ↓reduceIte]
        rw [Array.getElem?_modify (xs := s.needs)]
        by_cases hp : a = j - ι.cells.length
        · subst hp
          have hj : (if j - ι.cells.length < ι.base then j - ι.cells.length
              else j - ι.cells.length + ι.cells.length) = j := by
            rw [ite_eq_right (by omega)]; omega
          simp only [hj, ↓reduceIte]
          cases hc : s.needs[j - ι.cells.length]? with
          | none => rfl
          | some c => simp only [Option.map_some, hfg c]
        · have : ¬ (if a < ι.base then a else a + ι.cells.length) = j := by split <;> omega
          simp only [hp, this, ↓reduceIte]
  have hL : embed ι { s with needs := s.needs.modify a f } =
      { embed ι s with needs := (embed ι { s with needs := s.needs.modify a f }).needs } := rfl
  rw [hL, hn]


theorem embedCell_setState (ι : Insertion) (a : Nat) (c : NeedCell) (st : NeedState) :
    embedCell ι a { c with state := st } = { embedCell ι a c with state := shiftNeedState ι.site st } := by
  unfold embedCell shiftCell; split <;> rfl

theorem embedCell_setRoute (ι : Insertion) (a : Nat) (c : NeedCell) (r : Option PlanRoute) :
    embedCell ι a { c with route := r } = { embedCell ι a c with route := r } := by
  unfold embedCell shiftCell; split <;> rfl

theorem embedCell_setPlan (ι : Insertion) (a : Nat) (c : NeedCell) (p : NeedPlanSupply) :
    embedCell ι a { c with plan := p } = { embedCell ι a c with plan := shiftPlan ι.site p } := by
  unfold embedCell shiftCell; split <;> rfl

theorem embedCell_route (ι : Insertion) (a : Nat) (c : NeedCell) : (embedCell ι a c).route = c.route := by
  unfold embedCell shiftCell; split <;> rfl

theorem embedCell_plan (ι : Insertion) (a : Nat) (c : NeedCell) :
    (embedCell ι a c).plan = shiftPlan ι.site c.plan := by
  unfold embedCell shiftCell; split <;> rfl

theorem embedCell_invocation (ι : Insertion) (a : Nat) (c : NeedCell) :
    (embedCell ι a c).invocation = c.invocation := by
  unfold embedCell shiftCell; split <;> rfl

section Writes

variable {P : EvalState → Prop} (ι : Insertion) (hw : WriteClosed P) (hb : ∀ s, P s → ι.base ≤ s.needs.size)
include hw hb

/-- **A frame write** (the cell's suspension and callee record kept, a demanded cell kept demanded) at the shifted
    address on the plan side. -/
theorem sim_write (a : Nat) (f g : NeedCell → NeedCell) (hfg : ∀ c, embedCell ι a (f c) = g (embedCell ι a c))
    (hsusp : ∀ c, (f c).suspension = c.suspension) (hcal : ∀ c, (f c).callee = c.callee)
    (hst : ∀ c : NeedCell, c.state ≠ .suspended → (f c).state ≠ .suspended) :
    Sim P ι id (modify fun s => { s with needs := s.needs.modify (ι.site.addr a) g } : EvalM Unit)
      (modify fun s => { s with needs := s.needs.modify a f }) := by
  refine ⟨fun s hs => ?_, fun s hs _ => hw.frame s a f hsusp hcal hst hs⟩
  rw [EvalM.modify_runState, EvalM.modify_runState]
  refine ⟨⟨fun h => (nomatch h), fun h => (nomatch h)⟩, fun _ => ⟨rfl, ?_⟩⟩
  exact (embed_modify ι s (hb s hs) a f g hfg).symm

theorem sim_setState (a : Nat) (st : NeedState) (hst : st ≠ .suspended) :
    Sim P ι id
      (modify fun s =>
          { s with needs := s.needs.modify (ι.site.addr a) (fun cell =>
              { cell with state := shiftNeedState ι.site st }) } : EvalM Unit)
      (modify fun s => { s with needs := s.needs.modify a (fun cell => { cell with state := st }) }) :=
  sim_write ι hw hb a _ _ (fun c => embedCell_setState ι a c st) (fun _ => rfl) (fun _ => rfl) (fun _ _ => hst)

theorem sim_setRoute (a : Nat) (r : PlanRoute) :
    Sim P ι id (NeedPlan.setRoute (ι.site.addr a) r) (NeedPlan.setRoute a r) :=
  sim_write ι hw hb a _ _ (fun c => embedCell_setRoute ι a c (some r)) (fun _ => rfl) (fun _ => rfl) (fun _ h => h)

theorem sim_setSupply (a : Nat) (p : NeedPlanSupply) :
    Sim P ι id (NeedPlan.setSupply (ι.site.addr a) (shiftPlan ι.site p)) (NeedPlan.setSupply a p) :=
  sim_write ι hw hb a _ _ (fun c => embedCell_setPlan ι a c p) (fun _ => rfl) (fun _ => rfl) (fun _ h => h)

omit hw hb in
theorem allocateNeedAs_run (role : NeedInvocationRole) (susp : NeedSuspension) (s : EvalState) :
    (allocateNeedAs role susp).runState s =
      (.ok s.needs.size, { s with needs := s.needs.push { suspension := susp, invocation := role } }) := rfl

/-- **An allocation**: the plan side allocates the shifted suspension at the shifted address of production's fresh
    cell, and `P` survives the push. -/
theorem sim_allocateAs (hplan : ι.plan < ι.base) (role : NeedInvocationRole) (susp : NeedSuspension) :
    Sim P ι ι.site.addr (allocateNeedAs role (shiftSuspension ι.site susp)) (allocateNeedAs role susp) := by
  refine ⟨fun s hs => ?_, fun s hs _ => ?_⟩
  · rw [allocateNeedAs_inserted ι role susp s (hb s hs) hplan, allocateNeedAs_run]
    exact ⟨⟨fun h => (nomatch h), fun h => (nomatch h)⟩, fun _ => ⟨rfl, rfl⟩⟩
  · rw [allocateNeedAs_run]
    exact hw.push s _ rfl hs

theorem sim_allocateNeed (hplan : ι.plan < ι.base) (susp : NeedSuspension) :
    Sim P ι ι.site.addr (allocateNeed (shiftSuspension ι.site susp)) (allocateNeed susp) :=
  sim_allocateAs ι hw hb hplan .supplied susp

theorem sim_readyNeed (hplan : ι.plan < ι.base) (v : CountedResult) :
    Sim P ι ι.site.addr (readyNeed (shiftCounted ι.site v)) (readyNeed v) :=
  sim_allocateAs ι hw hb hplan .supplied (.ready v)

end Writes

/-- `withCtx` on both sides: the same frame around the same error. -/
theorem SimOn.withCtx {α β : Type} {D P : EvalState → Prop} {ι : Insertion} {f : α → β} {mp : EvalM β}
    {mo : EvalM α} (msg : String) (h : SimOn D P ι f mp mo) : SimOn D P ι f (withCtx msg mp) (withCtx msg mo) := by
  unfold KatLang.withCtx
  refine h.attempt.bind (fun r => ?_)
  cases r with
  | ok v => exact sim_pure ι f v
  | error e => exact sim_error ι f _

/-- `withNestedMissingOutput` on both sides. -/
theorem SimOn.nested' {α β : Type} {D P : EvalState → Prop} {ι : Insertion} {f : α → β} {mp : EvalM β}
    {mo : EvalM α} (h : SimOn D P ι f mp mo) :
    SimOn D P ι f (withNestedMissingOutput mp) (withNestedMissingOutput mo) := by
  unfold KatLang.withNestedMissingOutput
  refine h.attempt.bind (fun r => ?_)
  cases r with
  | ok v => exact sim_pure ι f v
  | error e => exact sim_error ι f _

theorem reCount_shift (σ : Site) (r : CountedResult) :
    reCountValueBoundary (shiftCounted σ r) = shiftCounted σ (reCountValueBoundary r) := by
  simp only [reCountValueBoundary, shiftCounted, valueCount_shift]

/-- `reCountValueBoundary <$>` on both sides. -/
theorem SimOn.reCount {D P : EvalState → Prop} {ι : Insertion} {mp mo : EvalM CountedResult}
    (h : SimOn D P ι (shiftCounted ι.site) mp mo) :
    SimOn D P ι (shiftCounted ι.site) (reCountValueBoundary <$> mp) (reCountValueBoundary <$> mo) :=
  h.map (fun r => reCount_shift ι.site r)


/-! ## 2. The bodies that only sequence their recursive requests and allocate -/

section Simple

variable {Q : EvalCall → Prop} {P : EvalState → Prop} (ι : Insertion) {recp reco : EvalRec}
  (hans : Answers Q P ι recp reco)
include hans

/-- **`count`, `first` and `last` over an argument view** (`EvalBody.evalArgumentViewBuiltin`): the view's cells are
    the answer of `argumentViewCells a`, a selected cell's VALUE the answer of its demand. -/
theorem sim_evalArgumentViewBuiltin (b : Builtin) (a : Nat) (hcells : Q (.argumentViewCells a))
    (hd : ∀ c, Q (.demandNeedRecursive c)) :
    Sim P ι (shiftCounted ι.site) (evalStep recp (shiftCall ι.site (.evalArgumentViewBuiltin b a)))
      (evalStep reco (.evalArgumentViewBuiltin b a)) := by
  have hcell : ∀ c, Sim P ι (shiftResult ι.site)
      ((fun cell => Prod.fst <$> recp.demandNeedRecursive cell) (ι.site.addr c))
      ((fun cell => Prod.fst <$> reco.demandNeedRecursive cell) c) := fun c =>
    (hans _ (hd c)).map (kp := Prod.fst) (ko := Prod.fst) (g := shiftResult ι.site) (fun _ => rfl)
  show Sim P ι (shiftCounted ι.site)
    (argumentViewBuiltin (recp.argumentViewCells (ι.site.addr a))
      (fun cell => Prod.fst <$> recp.demandNeedRecursive cell) b)
    (argumentViewBuiltin (reco.argumentViewCells a) (fun cell => Prod.fst <$> reco.demandNeedRecursive cell) b)
  unfold argumentViewBuiltin
  refine (hans _ hcells).bind (fun cells => ?_)
  show Sim P ι (shiftCounted ι.site) (_ : EvalM CountedResult) _
  cases b
  case countBuiltin =>
    exact sim_pure_eq ι (by simp only [shiftRet, shiftSourced, List.length_map]; rfl)
  case firstBuiltin =>
    cases cells with
    | nil => exact sim_error ι _ _
    | cons p rest =>
      exact (hcell p.1).bind (fun v => sim_pure_eq ι (by rw [valueCount_shift]; rfl))
  case lastBuiltin =>
    have hl : (shiftRet ι.site (.argumentViewCells a) cells).getLast? =
        cells.getLast?.map (fun p => (ι.site.addr p.1, p.2)) := by
      simp only [shiftRet, shiftSourced, List.getLast?_map]
    simp only [hl]
    cases cells.getLast? with
    | none => exact sim_error ι _ _
    | some p =>
      exact (hcell p.1).bind (fun v => sim_pure_eq ι
        (by simp only [List.getLast_singleton]; rw [valueCount_shift]; rfl))
  all_goals exact sim_error ι _ _

omit hans in
/-- A fold element is the shifted element. -/
theorem countedItem_shift (σ : Site) (item : CountedResult) :
    countedSequenceCallbackItem (shiftCounted σ item) = shiftCounted σ (countedSequenceCallbackItem item) :=
  reCount_shift σ item

end Simple

section Fold

variable {P : EvalState → Prop} (ι : Insertion) (hw : WriteClosed P) (hb : ∀ s, P s → ι.base ≤ s.needs.size)
  (hplan : ι.plan < ι.base)
include hw hb hplan

/-- **The fold's chain of cells**: per item its Ready element cell and its step application, at the shifted addresses,
    over the shifted accumulator. -/
theorem sim_reduceChain (stepAlg : Algorithm) (ctx : EvalCtx) (env : ValEnv) :
    ∀ (collection : List CountedResult) (acc : Nat),
      Sim P ι ι.site.addr
        (EvalBody.evalReduceCounted.chain stepAlg (shiftCtx ι.site ctx) (shiftValEnv ι.site env) (ι.site.addr acc)
          (collection.map (shiftCounted ι.site)))
        (EvalBody.evalReduceCounted.chain stepAlg ctx env acc collection)
  | [], acc => sim_pure ι _ acc
  | item :: rest, acc => by
    rw [List.map_cons]
    show Sim P ι ι.site.addr
      (readyNeed (countedSequenceCallbackItem (shiftCounted ι.site item)) >>= fun element =>
        allocateNeed (.applied stepAlg [(element, none), (ι.site.addr acc, none)] (shiftCtx ι.site ctx)
          (shiftValEnv ι.site env) "reduce step") >>= fun step =>
            EvalBody.evalReduceCounted.chain stepAlg (shiftCtx ι.site ctx) (shiftValEnv ι.site env) step
              (rest.map (shiftCounted ι.site)))
      (readyNeed (countedSequenceCallbackItem item) >>= fun element =>
        allocateNeed (.applied stepAlg [(element, none), (acc, none)] ctx env "reduce step") >>= fun step =>
          EvalBody.evalReduceCounted.chain stepAlg ctx env step rest)
    rw [countedItem_shift]
    refine (sim_readyNeed ι hw hb hplan (countedSequenceCallbackItem item)).bind (fun element => ?_)
    refine (sim_allocateNeed ι hw hb hplan
      (.applied stepAlg [(element, none), (acc, none)] ctx env "reduce step")).bind (fun step => ?_)
    exact sim_reduceChain stepAlg ctx env rest step

end Fold

section Appends

open KatLang.HeapInsertionAllocation (Appends appends_pure appends_bind appends_allocateNeed appends_congr)

/-- **`reduce`'s chain appends `2n` cells** for `n` items: per item its Ready element and its step application. -/
theorem reduceChain_appends (stepAlg : Algorithm) (ctx : EvalCtx) (env : ValEnv) :
    ∀ (collection : List CountedResult) (acc : Nat),
      Appends (2 * collection.length) (EvalBody.evalReduceCounted.chain stepAlg ctx env acc collection)
  | [], acc => appends_pure acc
  | item :: rest, acc =>
    appends_congr (appends_bind (appends_allocateNeed (.ready (countedSequenceCallbackItem item))) fun element =>
      appends_bind (appends_allocateNeed (.applied stepAlg [(element, none), (acc, none)] ctx env "reduce step"))
        fun step => reduceChain_appends stepAlg ctx env rest step) (by rw [List.length_cons]; omega)

/-- **`reduce` appends `2 + 2n` cells before its one demand**: the empty start, the start application, then the
    chain. -/
theorem reduce_appends (collection : List CountedResult) (stepAlg : Algorithm) (start : NeedSupply.Sourced)
    (ctx : EvalCtx) (env : ValEnv) :
    Appends (2 + 2 * collection.length) (do
      let empty ← readyNeed (Result.sequenceValue [], 0)
      let initial ← allocateNeed
        (.applied (.builtin .reduceBuiltin) [(empty, none), (empty, none), start] ctx env "reduce")
      EvalBody.evalReduceCounted.chain stepAlg ctx env initial collection) :=
  appends_congr (appends_bind (appends_allocateNeed (.ready (Result.sequenceValue [], 0))) fun empty =>
    appends_bind (appends_allocateNeed
      (.applied (.builtin .reduceBuiltin) [(empty, none), (empty, none), start] ctx env "reduce")) fun initial =>
        reduceChain_appends stepAlg ctx env collection initial) (by omega)

end Appends

section Reduce

variable {Q : EvalCall → Prop} {P : EvalState → Prop} (ι : Insertion) {recp reco : EvalRec}
  (hans : Answers Q P ι recp reco) (hw : WriteClosed P) (hb : ∀ s, P s → ι.base ≤ s.needs.size)
  (hplan : ι.plan < ι.base)
include hans hw hb hplan

/-- **`reduce`'s fold** (`EvalBody.evalReduceCounted`): the empty start cell, the start application, the chain, then the
    VALUE demand of the last cell, in the step frame when the collection is not empty. -/
theorem sim_evalReduceCounted (hd : ∀ a, Q (.demandNeedRecursive a)) (collection : List CountedResult)
    (stepAlg : Algorithm) (start : NeedSupply.Sourced) (ctx : EvalCtx) (env : ValEnv) :
    Sim P ι (shiftCounted ι.site)
      (evalStep recp (shiftCall ι.site (.evalReduceCounted collection stepAlg start ctx env)))
      (evalStep reco (.evalReduceCounted collection stepAlg start ctx env)) := by
  show Sim P ι (shiftCounted ι.site)
    (EvalBody.evalReduceCounted recp (collection.map (shiftCounted ι.site)) stepAlg (ι.site.addr start.1, start.2)
      (shiftCtx ι.site ctx) (shiftValEnv ι.site env))
    (EvalBody.evalReduceCounted reco collection stepAlg start ctx env)
  unfold EvalBody.evalReduceCounted
  refine (sim_readyNeed ι hw hb hplan (Result.sequenceValue [], 0)).bind (fun empty => ?_)
  refine (sim_allocateNeed ι hw hb hplan
    (.applied (.builtin .reduceBuiltin) [(empty, none), (empty, none), start] ctx env "reduce")).bind
      (fun initial => ?_)
  refine (sim_reduceChain ι hw hb hplan stepAlg ctx env collection initial).bind (fun last => ?_)
  simp only [List.isEmpty_map]
  by_cases he : collection.isEmpty = true
  · simp only [he, ↓reduceIte]
    exact (hans _ (hd last)).bind (fun r => sim_pure_eq ι (reCount_shift ι.site r))
  · simp only [he]
    exact (SimOn.withCtx _ (hans _ (hd last))).bind (fun r => sim_pure_eq ι (reCount_shift ι.site r))

end Reduce


section Requests

variable {Q : EvalCall → Prop} {P : EvalState → Prop} (ι : Insertion) {recp reco : EvalRec}
  (hans : Answers Q P ι recp reco)
include hans

theorem sim_demandItem_body (hd : ∀ a, Q (.demandNeedRecursive a)) (hproj : ∀ a, Q (.projectNeedCallable a))
    (item : CallableCallItem) (ctx : EvalCtx)
    (halias : ∀ carrier, Q (.resolveAliasValueTarget carrier ctx)) :
    Sim P ι (shiftItem ι.site) (evalStep recp (shiftCall ι.site (.demandSequenceBuiltinCallItemValue item ctx)))
      (evalStep reco (.demandSequenceBuiltinCallItemValue item ctx)) := by
  show Sim P ι (shiftItem ι.site)
    (EvalBody.demandSequenceBuiltinCallItemValue recp (shiftItem ι.site item) (shiftCtx ι.site ctx))
    (EvalBody.demandSequenceBuiltinCallItemValue reco item ctx)
  obtain ⟨address, value?, error?, source?, callable?⟩ := item
  unfold EvalBody.demandSequenceBuiltinCallItemValue
  simp only [shiftItem, Option.isSome_map]
  by_cases hc : (value?.isSome || error?.isSome) = true
  · simp only [hc, ↓reduceIte]
    exact sim_pure_eq ι rfl
  · simp only [hc, Bool.false_eq_true, ↓reduceIte]
    refine (hans _ (hd address)).attempt.bind (fun r => ?_)
    cases r with
    | ok v => exact sim_pure_eq ι rfl
    | error err =>
      dsimp only [Except.map]
      split
      · exact sim_pure_eq ι rfl
      · have hp : Sim P ι (id : Option Algorithm → Option Algorithm)
            (recp.projectNeedCallable (ι.site.addr address)) (reco.projectNeedCallable address) :=
          hans _ (hproj address)
        refine hp.attempt.bind (fun r => ?_)
        cases r with
        | error e => exact sim_pure_eq ι rfl
        | ok named =>
          dsimp only [Except.map, id]
          split
          · have ha : ∀ c : Algorithm, Sim P ι (id : AliasTerminal → AliasTerminal)
                (recp.resolveAliasValueTarget c (shiftCtx ι.site ctx))
                (reco.resolveAliasValueTarget c ctx) := fun c => hans _ (halias c)
            refine (ha _).attempt.bind (fun r => ?_)
            cases r with
            | error e => exact sim_pure_eq ι rfl
            | ok t =>
              dsimp only [Except.map, id]
              split <;> exact sim_pure_eq ι rfl
          · exact sim_pure_eq ι rfl
          · exact sim_pure_eq ι rfl

theorem sim_expectAlgorithm_body (hproj : ∀ a, Q (.projectNeedCallable a))
    (b : Builtin) (ds : List SequenceBuiltinSuffixArgDescriptor) (args : List PreparedSequenceBuiltinSuffixArg)
    (index : Nat) :
    Sim P ι (shiftRet ι.site (.expectPreparedSequenceBuiltinAlgorithmSuffixArg b ds args index))
      (evalStep recp (shiftCall ι.site (.expectPreparedSequenceBuiltinAlgorithmSuffixArg b ds args index)))
      (evalStep reco (.expectPreparedSequenceBuiltinAlgorithmSuffixArg b ds args index)) := by
  show Sim P ι (id : Algorithm → Algorithm)
    (EvalBody.expectPreparedSequenceBuiltinAlgorithmSuffixArg recp b ds (args.map (shiftSuffix ι.site)) index)
    (EvalBody.expectPreparedSequenceBuiltinAlgorithmSuffixArg reco b ds args index)
  unfold EvalBody.expectPreparedSequenceBuiltinAlgorithmSuffixArg expectPreparedSequenceBuiltinSuffixArgAt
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
        by_cases hk : d.kind = .algorithm
        · rw [ite_eq_left hk, ite_eq_left hk]
          cases a with
          | needAlgorithm address =>
            refine (show Sim P ι (id : Option Algorithm → Option Algorithm)
              (recp.projectNeedCallable (ι.site.addr address)) (reco.projectNeedCallable address)
              from hans _ (hproj address)).bind (fun alg => ?_)
            cases alg with
            | some x => exact sim_pure ι id x
            | none => exact sim_error ι _ _
          | value _ => exact sim_error ι _ _
          | wholeNumber _ => exact sim_error ι _ _
          | deferred _ => exact sim_error ι _ _
        · rw [ite_eq_right hk, ite_eq_right hk]
          exact sim_error ι _ _

end Requests

/-! ## 3. A plan's supply: its formation, its sticky preparation, its route -/

/-- The plan-side shape of a production plan's shape: its caller context and value environment shifted. -/
def shiftShape (σ : Site) (shape : NeedPlan.CallShape) : NeedPlan.CallShape :=
  { shape with caller := shiftCtx σ shape.caller, values := shiftValEnv σ shape.values }

theorem callShape?_shift (σ : Site) (e : Expr) (ctx : EvalCtx) (env : ValEnv) :
    NeedPlan.callShape? e (shiftCtx σ ctx) (shiftValEnv σ env) =
      (NeedPlan.callShape? e ctx env).map (shiftShape σ) := by
  unfold NeedPlan.callShape?
  split <;> (try split) <;> rfl

theorem ofSuspension?_shift (σ : Site) (susp : NeedSuspension) :
    NeedPlan.ofSuspension? (shiftSuspension σ susp) = (NeedPlan.ofSuspension? susp).map (shiftShape σ) := by
  cases susp with
  | expression e c v => exact callShape?_shift σ e c v
  | viewTarget src => cases src <;> rfl
  | _ => rfl

theorem shapeAt?_embed (ι : Insertion) (s : EvalState) (hb : ι.base ≤ s.needs.size) (a : Nat) :
    NeedPlan.shapeAt? (embed ι s).needs (ι.site.addr a) = (NeedPlan.shapeAt? s.needs a).map (shiftShape ι.site) := by
  unfold NeedPlan.shapeAt?
  rw [embed_cell ι s hb a]
  cases s.needs[a]? with
  | none => rfl
  | some c =>
    show NeedPlan.ofSuspension? (embedCell ι a c).suspension = _
    rw [embedCell_suspension, ofSuspension?_shift]

theorem effective_shift (σ : Site) (shape : NeedPlan.CallShape) (r : PlanRoute) :
    NeedPlan.effective (shiftShape σ shape) r = shiftShape σ (NeedPlan.effective shape r) := by
  rcases shape with ⟨callee, args, caller, values, form⟩
  cases r <;> (try rfl)
  cases form <;> rfl

theorem ctxMsg_shift (σ : Site) (shape : NeedPlan.CallShape) : (shiftShape σ shape).ctxMsg = shape.ctxMsg := rfl

theorem shiftPlan_prepared (σ : Site) (o : Except Error (List NeedSupply.Sourced)) :
    shiftPlan σ (.prepared o) = .prepared (Except.map (shiftSourced σ) o) := by
  cases o <;> rfl

theorem shiftSourced_append (σ : Site) (xs ys : List NeedSupply.Sourced) :
    shiftSourced σ (xs ++ ys) = shiftSourced σ xs ++ shiftSourced σ ys := List.map_append

section Lift

variable {P : EvalState → Prop} (ι : Insertion)

/-- A stored outcome returned on both sides. -/
theorem sim_liftExcept {α β : Type} (f : α → β) (o : Except Error α) :
    Sim P ι f (liftM (Except.map f o) : EvalM β) (liftM o : EvalM α) := by
  cases o with
  | ok v => exact sim_pure ι f v
  | error e => exact sim_error ι f e

end Lift

section Supply

variable {Q : EvalCall → Prop} {P : EvalState → Prop} (ι : Insertion) {recp reco : EvalRec}
  (hans : Answers Q P ι recp reco) (hw : WriteClosed P) (hb : ∀ s, P s → ι.base ≤ s.needs.size)
  (hplan : ι.plan < ι.base)
include hw hb hplan

/-- **`supplyNeed`**: a parameter's existing cell, shifted, or a fresh cell for the written source at the shifted
    address. -/
theorem sim_supplyNeed (e : Expr) (ctx : EvalCtx) (env : ValEnv) :
    Sim P ι ι.site.addr (supplyNeed e (shiftCtx ι.site ctx) (shiftValEnv ι.site env)) (supplyNeed e ctx env) := by
  unfold supplyNeed
  split
  · rename_i name
    refine (KatLang.HeapInsertionBinderExits.sim_capturedParameterActivation ι name ctx).bind
      (fun act => ?_)
    have hl : lookupAssoc name ((Option.map ParameterActivation.needs (act.map (shiftActivation ι.site))).getD
        (shiftCtx ι.site ctx).needEnv) =
        (lookupAssoc name ((Option.map ParameterActivation.needs act).getD ctx.needEnv)).map ι.site.addr := by
      cases act with
      | none => exact KatLang.HeapInsertionBinderExits.lookupAssoc_shiftNeedEnv ι.site name ctx.needEnv
      | some x => exact KatLang.HeapInsertionBinderExits.lookupAssoc_shiftNeedEnv ι.site name x.needs
    simp only [hl]
    cases lookupAssoc name ((Option.map ParameterActivation.needs act).getD ctx.needEnv) with
    | some address => exact sim_pure ι _ address
    | none => exact sim_allocateNeed ι hw hb hplan (.expression (.param name) ctx env)
  · exact sim_allocateNeed ι hw hb hplan (.expression e ctx env)

omit hw hplan in
/-- A collector cell's slice at the shifted address: the shifted slice. -/
theorem sim_collectorSliceAt (address : Nat) :
    Sim P ι (Option.map (List.map ι.site.addr)) (collectorSliceAt? (ι.site.addr address))
      (collectorSliceAt? address) := by
  unfold collectorSliceAt?
  refine sim_get ι (fun s hs => ?_)
  rw [embed_cell ι s (hb s hs) address]
  cases s.needs[address]? with
  | none => exact (sim_error ι _ _).mono (fun t ht => ht ▸ hs)
  | some c =>
    show SimOn _ P ι _ (match (embedCell ι address c).suspension with
      | .collector slice => pure (some slice) | _ => pure none) _
    rw [embedCell_suspension]
    rcases c with ⟨susp, st, cl, pl, rt, ce, rv, inv⟩
    cases susp with
    | collector slice =>
      exact (sim_pure ι (Option.map (List.map ι.site.addr)) (some slice)).mono (fun t ht => ht ▸ hs)
    | viewTarget src => cases src <;> exact (sim_pure ι (Option.map (List.map ι.site.addr)) none).mono (fun t ht => ht ▸ hs)
    | _ => exact (sim_pure ι (Option.map (List.map ι.site.addr)) none).mono (fun t ht => ht ▸ hs)

omit hw hplan in
/-- The known collector slice a spread operand transports. -/
theorem sim_spreadCollectorSlice (operand : Expr) (ctx : EvalCtx) :
    Sim P ι (Option.map (List.map ι.site.addr)) (spreadCollectorSlice? operand (shiftCtx ι.site ctx))
      (spreadCollectorSlice? operand ctx) := by
  unfold spreadCollectorSlice?
  cases operand with
  | param name =>
    refine (KatLang.HeapInsertionBinderExits.sim_parameterNeedAddress ι name ctx).bind (fun x => ?_)
    cases x with
    | some address => exact sim_collectorSliceAt ι hb address
    | none => exact sim_pure ι _ none
  | _ => exact sim_pure ι _ none

omit hw hplan in
/-- A cell's written source at the shifted address: the same expression. -/
theorem sim_needWrittenSource (address : Nat) :
    Sim P ι id (needWrittenSource? (ι.site.addr address)) (needWrittenSource? address) := by
  unfold needWrittenSource?
  refine sim_get ι (fun s hs => ?_)
  rw [embed_cell ι s (hb s hs) address]
  cases hc : s.needs[address]? with
  | none => exact (sim_pure ι id none).mono (fun t ht => ht ▸ hs)
  | some c =>
    simp only [Option.map_some]
    have hsusp := embedCell_suspension ι address c
    generalize embedCell ι address c = d at hsusp ⊢
    rcases c with ⟨susp, st, cl, pl, rt, ce, rv, inv⟩
    rcases d with ⟨dsusp, dst, dcl, dpl, drt, dce, drv, dinv⟩
    simp only at hsusp
    subst hsusp
    cases susp with
    | expression source caller values => exact (sim_pure ι id (some source)).mono (fun t ht => ht ▸ hs)
    | viewTarget src => cases src <;> exact (sim_pure ι id none).mono (fun t ht => ht ▸ hs)
    | _ => exact (sim_pure ι id none).mono (fun t ht => ht ▸ hs)

include hans

/-- **One slot of a supply**: a parameter's known collector slice (its cells, with their written sources), a computed
    spread (Ready cells for its items, or the cells it transports), or the written argument's cell.
    Only a written spread needs a recursive answer, at this caller and environment. -/
theorem sim_slot_at (ctx : EvalCtx) (env : ValEnv) (e : Expr)
    (hspread : ∀ operand, e = .sequenceSpread operand → Q (.evalSupplySpread e ctx env)) :
    Sim P ι (shiftSourced ι.site)
      (NeedSupply.slot recp.evalSupplySpread (shiftCtx ι.site ctx) (shiftValEnv ι.site env) e)
      (NeedSupply.slot reco.evalSupplySpread ctx env e) := by
  unfold NeedSupply.slot
  split
  · rename_i operand
    refine (sim_spreadCollectorSlice ι hb operand ctx).bind (fun x => ?_)
    cases x with
    | some slice =>
      exact sim_mapM_loop ι (f := fun p : Nat × Option Expr => (ι.site.addr p.1, p.2)) ι.site.addr
        (fun a => do let src ← needWrittenSource? a; pure (a, src))
        (fun a => do let src ← needWrittenSource? a; pure (a, src))
        (fun a => (sim_needWrittenSource ι hb a).bind
          (fun src => sim_pure ι (fun p : Nat × Option Expr => (ι.site.addr p.1, p.2)) (a, src))) slice []
    | none =>
      refine (show Sim P ι (shiftSupply ι.site)
          (recp.evalSupplySpread (.sequenceSpread operand) (shiftCtx ι.site ctx) (shiftValEnv ι.site env))
          (reco.evalSupplySpread (.sequenceSpread operand) ctx env)
        from hans _ (hspread operand rfl)).bind (fun sup => ?_)
      cases sup with
      | items values =>
        show Sim P ι (shiftSourced ι.site) (List.mapM _ (values.map (shiftResult ι.site))) _
        refine sim_mapM_loop ι (shiftResult ι.site) _ _ (fun v => ?_) values []
        rw [valueCount_shift]
        exact (sim_readyNeed ι hw hb hplan (v, v.valueCount)).bind
          (fun c => sim_pure ι (fun p : Nat × Option Expr => (ι.site.addr p.1, p.2)) (c, none))
      | cells cells => exact sim_pure ι (shiftSourced ι.site) cells
  · exact (sim_supplyNeed ι hw hb hplan e ctx env).bind (fun c => sim_pure ι (shiftSourced ι.site) [(c, some e)])

theorem sim_slot (hspread : ∀ e ctx env, Q (.evalSupplySpread e ctx env)) (ctx : EvalCtx) (env : ValEnv) (e : Expr) :
    Sim P ι (shiftSourced ι.site)
      (NeedSupply.slot recp.evalSupplySpread (shiftCtx ι.site ctx) (shiftValEnv ι.site env) e)
      (NeedSupply.slot reco.evalSupplySpread ctx env e) :=
  sim_slot_at ι hans hw hb hplan ctx env e (fun _ _ => hspread e ctx env)

/-- **A supply's formation** (`NeedSupply.form`): its slots in order, requiring only its written spreads in `Q`. -/
theorem sim_form_at (ctx : EvalCtx) (env : ValEnv) :
    ∀ args : OutputBundle, (∀ e, Expr.sequenceSpread e ∈ args → Q (.evalSupplySpread (.sequenceSpread e) ctx env)) →
    Sim P ι (shiftSourced ι.site)
      (NeedSupply.form recp.evalSupplySpread (shiftCtx ι.site ctx) (shiftValEnv ι.site env) args)
      (NeedSupply.form reco.evalSupplySpread ctx env args)
  | [], _ => sim_pure ι _ []
  | e :: rest, hspread => by
    unfold NeedSupply.form
    refine (sim_slot_at ι hans hw hb hplan ctx env e (fun op he => by
      subst e; exact hspread op List.mem_cons_self)).bind (fun head => ?_)
    refine (sim_form_at ctx env rest (fun op h => hspread op (List.mem_cons_of_mem _ h))).bind (fun tail => ?_)
    exact sim_pure_eq ι (shiftSourced_append ι.site head tail).symm

theorem sim_form (hspread : ∀ e ctx env, Q (.evalSupplySpread e ctx env)) (ctx : EvalCtx) (env : ValEnv) :
    ∀ args : OutputBundle, Sim P ι (shiftSourced ι.site)
      (NeedSupply.form recp.evalSupplySpread (shiftCtx ι.site ctx) (shiftValEnv ι.site env) args)
      (NeedSupply.form reco.evalSupplySpread ctx env args) :=
  fun args => sim_form_at ι hans hw hb hplan ctx env args (fun _ _ => hspread _ ctx env)

/-- **THE PLAN'S ONE PREPARATION** (`NeedPlan.prepare`): a recorded outcome read back shifted, a preparation in flight
    refused, and otherwise the supply formed once at the shifted addresses and recorded. -/
theorem sim_prepare (hspread : ∀ e ctx env, Q (.evalSupplySpread e ctx env)) (a : Nat) (shape : NeedPlan.CallShape) :
    Sim P ι (shiftSourced ι.site)
      (NeedPlan.prepare recp.evalSupplySpread (ι.site.addr a) (shiftShape ι.site shape))
      (NeedPlan.prepare reco.evalSupplySpread a shape) := by
  unfold NeedPlan.prepare
  refine sim_get ι (fun s hs => ?_)
  rw [embed_cell ι s (hb s hs) a]
  cases s.needs[a]? with
  | none => exact (sim_error ι _ _).mono (fun t ht => ht ▸ hs)
  | some c =>
    simp only [Option.map_some]
    rw [embedCell_plan]
    refine SimOn.mono ?_ (fun t ht => ht ▸ hs)
    cases c.plan with
    | prepared outcome =>
      rw [shiftPlan_prepared]
      exact sim_liftExcept ι _ outcome
    | preparing => exact sim_error ι _ _
    | unprepared =>
      refine (sim_setSupply ι hw hb a .preparing).bind (fun _ => ?_)
      refine (SimOn.attempt (sim_form ι hans hw hb hplan hspread shape.caller shape.values shape.args)).bind
        (fun outcome => ?_)
      rw [← shiftPlan_prepared]
      refine (sim_setSupply ι hw hb a (.prepared outcome)).bind (fun _ => ?_)
      exact sim_liftExcept ι _ outcome

end Supply

/-! ## 4. A plan's route and its argument view -/

theorem selectDotEdge_shift (σ : Site) (ctx : EvalCtx) (t : Expr) (n : Ident) (o : Option Algorithm) :
    selectDotEdge (shiftCtx σ ctx) t n o = selectDotEdge ctx t n o := rfl

theorem route_embed (ι : Insertion) (s : EvalState) (hb : ι.base ≤ s.needs.size) (a : Nat) :
    ((embed ι s).needs[ι.site.addr a]?).bind NeedCell.route = (s.needs[a]?).bind NeedCell.route := by
  rw [embed_cell ι s hb a]
  cases s.needs[a]? with
  | none => rfl
  | some c => exact embedCell_route ι a c

section Route

variable {Q : EvalCall → Prop} {P : EvalState → Prop} (ι : Insertion) {recp reco : EvalRec}
  (hans : Answers Q P ι recp reco) (hw : WriteClosed P) (hb : ∀ s, P s → ι.base ≤ s.needs.size)

include hans in
/-- **The route classification** (`classifyPlanRouteWith`) of a shifted shape: the same route. Its requests are the
    receiver's identity and the `.Algorithm` intrinsic's route decision, at the shifted caller context. -/
theorem sim_classify (hrecv : ∀ e ctx, Q (.resolveDotReceiver? e ctx))
    (halg : ∀ e ctx, Q (.algorithmIntrinsicRoute e ctx)) (shape : NeedPlan.CallShape) :
    Sim P ι (id : PlanRoute → PlanRoute)
      (classifyPlanRouteWith recp.resolveDotReceiver? recp.algorithmIntrinsicRoute (shiftShape ι.site shape))
      (classifyPlanRouteWith reco.resolveDotReceiver? reco.algorithmIntrinsicRoute shape) := by
  rcases shape with ⟨callee, args, caller, values, form⟩
  unfold classifyPlanRouteWith
  cases form with
  | call =>
    dsimp only [shiftShape]
    split
    · rename_i receiver _ _
      refine (show Sim P ι (id : Bool → Bool) (recp.algorithmIntrinsicRoute receiver (shiftCtx ι.site caller))
          (reco.algorithmIntrinsicRoute receiver caller) from hans _ (halg receiver caller)).bind (fun b => ?_)
      cases b
      · exact sim_pure ι id PlanRoute.call
      · exact sim_pure ι id PlanRoute.algorithm
    · exact sim_pure ι id PlanRoute.call
  | dot receiver name fallback =>
    dsimp only [shiftShape]
    refine (show Sim P ι (id : Option Algorithm → Option Algorithm)
        (recp.resolveDotReceiver? receiver (shiftCtx ι.site caller)) (reco.resolveDotReceiver? receiver caller)
      from hans _ (hrecv receiver caller)).bind (fun o => ?_)
    rw [id_eq, selectDotEdge_shift]
    split
    · exact sim_throw ι id _
    · exact sim_pure ι id PlanRoute.call
    · exact sim_pure ι id _

include hw hb in
/-- **A plan's route** (`NeedPlan.routeOf`) at the shifted address: a recorded route read back, else the shifted
    shape classified and the route recorded once. -/
theorem sim_routeOf {cp co : NeedPlan.CallShape → EvalM PlanRoute}
    (hc : ∀ shape, Sim P ι (id : PlanRoute → PlanRoute) (cp (shiftShape ι.site shape)) (co shape))
    (a : Nat) (shape : NeedPlan.CallShape) :
    Sim P ι (id : PlanRoute → PlanRoute) (NeedPlan.routeOf cp (ι.site.addr a) (shiftShape ι.site shape))
      (NeedPlan.routeOf co a shape) := by
  unfold NeedPlan.routeOf
  refine sim_get ι (fun s hs => ?_)
  rw [embed_cell ι s (hb s hs) a]
  cases s.needs[a]? with
  | none => exact (sim_throw ι id _).mono (fun t ht => ht ▸ hs)
  | some c =>
    simp only [Option.map_some]
    rw [embedCell_route]
    refine SimOn.mono ?_ (fun t ht => ht ▸ hs)
    cases c.route with
    | some r => exact sim_pure ι id r
    | none =>
      refine (hc shape).bind (fun r => ?_)
      refine sim_get ι (fun t ht => ?_)
      rw [route_embed ι t (hb t ht) a]
      refine SimOn.mono ?_ (fun u hu => hu ▸ ht)
      split
      · exact sim_pure ι id _
      · exact (sim_setRoute ι hw hb a r).bind (fun _ => sim_pure ι id r)

variable (hplan : ι.plan < ι.base)
include hans hw hb hplan

/-- **An argument view's cells** (`NeedPlan.viewCells`) at the shifted plan: its route, then its one preparation,
    shifted. -/
theorem sim_viewCells (hspread : ∀ e ctx env, Q (.evalSupplySpread e ctx env))
    {cp co : NeedPlan.CallShape → EvalM PlanRoute}
    (hc : ∀ shape, Sim P ι (id : PlanRoute → PlanRoute) (cp (shiftShape ι.site shape)) (co shape)) (a : Nat) :
    Sim P ι (shiftSourced ι.site) (NeedPlan.viewCells recp.evalSupplySpread cp (ι.site.addr a))
      (NeedPlan.viewCells reco.evalSupplySpread co a) := by
  unfold NeedPlan.viewCells
  refine sim_get ι (fun s hs => ?_)
  rw [shapeAt?_embed ι s (hb s hs) a]
  cases NeedPlan.shapeAt? s.needs a with
  | none => exact (sim_throw ι _ _).mono (fun t ht => ht ▸ hs)
  | some shape =>
    simp only [Option.map_some]
    refine SimOn.mono ?_ (fun t ht => ht ▸ hs)
    refine (sim_routeOf ι hw hb hc a shape).bind (fun r => ?_)
    rw [id_eq, effective_shift]
    split
    · exact sim_throw ι _ _
    · exact sim_prepare ι hans hw hb hplan hspread a (NeedPlan.effective shape r)

/-- **THE `argumentViewCells` BODY**: an argument view's original cells, at the shifted plan, shifted. -/
theorem sim_argumentViewCells_body (hspread : ∀ e ctx env, Q (.evalSupplySpread e ctx env))
    (hrecv : ∀ e ctx, Q (.resolveDotReceiver? e ctx)) (halg : ∀ e ctx, Q (.algorithmIntrinsicRoute e ctx))
    (a : Nat) :
    Sim P ι (shiftRet ι.site (.argumentViewCells a)) (evalStep recp (shiftCall ι.site (.argumentViewCells a)))
      (evalStep reco (.argumentViewCells a)) :=
  sim_viewCells ι hans hw hb hplan hspread (sim_classify ι hans hrecv halg) a

end Route

/-! ## 5. A cell's VALUE demand (`NeedDemand.step`) -/

/-- The requests one VALUE demand step makes over the production plan route: the recursive VALUE driver, a cell's
    written-expression evaluator, the supply spread, the route classifier's two reads, and a written route's callee,
    normalization and dispatch. -/
structure DemandCalls (Q : EvalCall → Prop) : Prop where
  demand : ∀ a, Q (.demandNeedRecursive a)
  supplied : ∀ a e ctx env, Q (.evalSuppliedAt a e ctx env)
  spread : ∀ e ctx env, Q (.evalSupplySpread e ctx env)
  receiver : ∀ e ctx, Q (.resolveDotReceiver? e ctx)
  algorithmRoute : ∀ e ctx, Q (.algorithmIntrinsicRoute e ctx)
  target : ∀ f ctx, Q (.resolveCalleeAlg f ctx)
  normalize : ∀ alg ctx, Q (.needPlanNormalizeCallee alg ctx)
  dispatch : ∀ origin callee cells ctx env name, Q (.evalSuppliedCallCounted origin callee cells ctx env name)

/-- A WRITTEN route: every route but the `.Algorithm` route (whose callee is the plan's callee RECORD) and the
    intrinsic route (no invocation). -/
def WrittenRoute (r : PlanRoute) : Prop := r ≠ .algorithm ∧ r ≠ .intrinsic

theorem calleeAlong_written (route : NeedPlan.Route) (a : Nat) (eff : NeedPlan.CallShape) {r : PlanRoute}
    (hr : WrittenRoute r) : NeedPlan.calleeAlong route a eff r = route.target eff.callee eff.caller := by
  cases r
  · rfl
  · exact absurd rfl hr.1
  · rfl
  · exact absurd rfl hr.2

theorem dispatchNameIn_written (needs : Array NeedCell) (a : Nat) (eff : NeedPlan.CallShape) {r : PlanRoute}
    (hr : WrittenRoute r) : NeedPlan.dispatchNameIn needs a eff r = NeedPlan.writtenDispatchName eff r := by
  cases r
  · rfl
  · exact absurd rfl hr.1
  · rfl
  · rfl

theorem dispatchOriginIn_written (needs : Array NeedCell) (a : Nat) (eff : NeedPlan.CallShape) {r : PlanRoute}
    (hr : WrittenRoute r) : NeedPlan.dispatchOriginIn needs a eff r = .written eff.callee eff.caller := by
  cases r
  · rfl
  · exact absurd rfl hr.1
  · rfl
  · rfl

theorem writtenDispatchName_shift (σ : Site) (eff : NeedPlan.CallShape) (r : PlanRoute) :
    NeedPlan.writtenDispatchName (shiftShape σ eff) r = NeedPlan.writtenDispatchName eff r := by
  rcases eff with ⟨callee, args, caller, values, form⟩
  cases r <;> cases form <;> rfl

/-- The demand shell has marked this cell evaluating and retained its suspension. -/
def EvaluatingSuspension (a : Nat) (susp : NeedSuspension) (s : EvalState) : Prop :=
  ∃ cell, s.needs[a]? = some cell ∧ cell.state = .evaluating ∧ cell.suspension = susp

/-- The production-side entry after route selection for a cell being evaluated. -/
def AlgorithmEntry (P : EvalState → Prop) (reco : EvalRec) (a : Nat) (susp : NeedSuspension)
    (shape : NeedPlan.CallShape) (t : EvalState) : Prop :=
  P t ∧ After (fun s => P s ∧ EvaluatingSuspension a susp s)
    (withCtx shape.ctxMsg (NeedPlan.routeOf reco.planRoute.classify a shape)) .algorithm t

/-- The `.Algorithm` execution premise at the cell `a`: it applies at successful exits of route selection for that
    cell while it is being evaluated. At this boundary execution can read or record the protected plan's callee,
    directly or while decoding the link's receiver VALUE. -/
def AlgorithmExecutionAt (P : EvalState → Prop) (ι : Insertion) (recp reco : EvalRec) (a : Nat) : Prop :=
  ∀ susp shape, NeedPlan.ofSuspension? susp = some shape →
    SimOn (AlgorithmEntry P reco a susp shape)
      P ι (shiftCounted ι.site)
      (NeedPlan.executeAlong recp.planRoute (ι.site.addr a) (shiftShape ι.site shape) .algorithm)
      (NeedPlan.executeAlong reco.planRoute a shape .algorithm)

/-- The `.Algorithm` execution premise at every cell. `HeapInsertionAlgorithmExecution.algorithmExecutionAt_of` proves
    it at every cell other than the plan cell from premises on the answers; a demand of the plan cell needs none of it
    once that cell has been demanded (`HeapInsertionAlgorithmExecution.algorithmExecutionReached_of`). -/
def AlgorithmExecution (P : EvalState → Prop) (ι : Insertion) (recp reco : EvalRec) : Prop :=
  ∀ a, AlgorithmExecutionAt P ι recp reco a

/-- A demand from `P` can compute the cell `a`: some state of `P` holds it `suspended`. -/
def SuspendedIn (P : EvalState → Prop) (a : Nat) : Prop :=
  ∃ s c, P s ∧ s.needs[a]? = some c ∧ c.state = .suspended

/-- The `.Algorithm` execution premise at the cells a demand from `P` computes: the demand body (`NeedDemand.step`)
    reaches a cell's `.Algorithm` branch only after reading it `suspended`. -/
def AlgorithmExecutionReached (P : EvalState → Prop) (ι : Insertion) (recp reco : EvalRec) : Prop :=
  ∀ a, SuspendedIn P a → AlgorithmExecutionAt P ι recp reco a

theorem AlgorithmExecution.reached {P : EvalState → Prop} {ι : Insertion} {recp reco : EvalRec}
    (h : AlgorithmExecution P ι recp reco) : AlgorithmExecutionReached P ι recp reco :=
  fun a _ => h a

section Demand

variable {Q : EvalCall → Prop} {P : EvalState → Prop} (ι : Insertion) {recp reco : EvalRec}
  (hans : Answers Q P ι recp reco) (hw : WriteClosed P) (hb : ∀ s, P s → ι.base ≤ s.needs.size)
  (hplan : ι.plan < ι.base)

theorem sim_dispatchName_written {r : PlanRoute} (hr : WrittenRoute r) (a : Nat) (eff : NeedPlan.CallShape) :
    Sim P ι (id : String → String) (NeedPlan.dispatchName (ι.site.addr a) (shiftShape ι.site eff) r)
      (NeedPlan.dispatchName a eff r) := by
  unfold NeedPlan.dispatchName
  refine sim_get ι (fun s hs => ?_)
  rw [dispatchNameIn_written _ _ _ hr, dispatchNameIn_written _ _ _ hr, writtenDispatchName_shift]
  exact (sim_pure ι id _).mono (fun t ht => ht ▸ hs)

theorem sim_dispatchOrigin_written {r : PlanRoute} (hr : WrittenRoute r) (a : Nat) (eff : NeedPlan.CallShape) :
    Sim P ι (shiftOrigin ι.site) (NeedPlan.dispatchOrigin (ι.site.addr a) (shiftShape ι.site eff) r)
      (NeedPlan.dispatchOrigin a eff r) := by
  unfold NeedPlan.dispatchOrigin
  refine sim_get ι (fun s hs => ?_)
  rw [dispatchOriginIn_written _ _ _ hr, dispatchOriginIn_written _ _ _ hr]
  exact (sim_pure ι (shiftOrigin ι.site) (.written eff.callee eff.caller)).mono (fun t ht => ht ▸ hs)

include hans hw hb hplan

/-- **One execution along a WRITTEN route** (`NeedPlan.executeAlong`, `.call` or `.extension`): the written callee,
    its normalization, the plan's one supply and the one dispatch, each at the shifted context, cells and origin. It
    reads no callee record. -/
theorem sim_executeWritten (dc : DemandCalls Q) {r : PlanRoute} (hr : WrittenRoute r) (a : Nat)
    (shape : NeedPlan.CallShape) :
    Sim P ι (shiftCounted ι.site) (NeedPlan.executeAlong recp.planRoute (ι.site.addr a) (shiftShape ι.site shape) r)
      (NeedPlan.executeAlong reco.planRoute a shape r) := by
  unfold NeedPlan.executeAlong
  dsimp only
  rw [effective_shift, calleeAlong_written _ _ _ hr, calleeAlong_written _ _ _ hr]
  refine (SimOn.withCtx _ (show Sim P ι (id : Algorithm → Algorithm)
      (recp.resolveCalleeAlg (NeedPlan.effective shape r).callee (shiftCtx ι.site (NeedPlan.effective shape r).caller))
      (reco.resolveCalleeAlg (NeedPlan.effective shape r).callee (NeedPlan.effective shape r).caller)
    from hans _ (dc.target _ _))).bind (fun callee => ?_)
  refine (sim_dispatchName_written ι hr a (NeedPlan.effective shape r)).bind (fun name => ?_)
  refine (sim_dispatchOrigin_written ι hr a (NeedPlan.effective shape r)).bind (fun origin => ?_)
  refine (SimOn.withCtx _ ?_).bind (fun result => sim_pure_eq ι (reCount_shift ι.site result))
  refine (show Sim P ι (id : Algorithm → Algorithm)
      (recp.needPlanNormalizeCallee callee (shiftCtx ι.site (NeedPlan.effective shape r).caller))
      (reco.needPlanNormalizeCallee callee (NeedPlan.effective shape r).caller)
    from hans _ (dc.normalize _ _)).bind (fun normal => ?_)
  refine (sim_prepare ι hans hw hb hplan dc.spread a (NeedPlan.effective shape r)).bind (fun cells => ?_)
  exact hans _ (dc.dispatch origin normal cells _ _ name)

/-- **A suspended cell's computation** over the shifted suspension. This includes original-cell view
    projections, ordered slice completion and deferred fold applications.
    `.Algorithm` route's execution is the premise `hexec`. -/
theorem sim_suspendedValue (dc : DemandCalls Q) (a : Nat)
    (hexec : AlgorithmExecutionAt P ι recp reco a) (susp : NeedSuspension) :
    SimOn (fun s => P s ∧ EvaluatingSuspension a susp s) P ι (shiftCounted ι.site)
      (NeedDemand.suspendedValue (recp.evalSuppliedAt (ι.site.addr a)) recp.planRoute recp.demandNeedRecursive
        (ι.site.addr a) (shiftSuspension ι.site susp))
      (NeedDemand.suspendedValue (reco.evalSuppliedAt a) reco.planRoute reco.demandNeedRecursive a susp) := by
  cases susp with
  | ready v =>
    exact (sim_pure ι (shiftCounted ι.site) v).mono (fun _ hs => hs.1)
  | viewTarget src =>
    cases src with
    | cell c => exact (hans _ (dc.demand c)).mono (fun _ hs => hs.1)
    | missing => exact (sim_error ι _ _).mono (fun _ hs => hs.1)
    | collector slice =>
      refine SimOn.mono (D := P) ?_ (fun _ hs => hs.1)
      simp only [shiftSuspension, NeedDemand.suspendedValue]
      refine SimOn.nested' ?_
      unfold NeedDemand.materialize
      exact (sim_mapM_loop ι ι.site.addr (fun a => Prod.fst <$> recp.demandNeedRecursive a)
          (fun a => Prod.fst <$> reco.demandNeedRecursive a)
          (fun c => SimOn.map (hans _ (dc.demand c)) (fun _ => rfl)) slice []).bind
        (fun values => sim_pure_eq ι (KatLang.HeapInsertionConsumerExits.makeCollectionListResult_shift ι.site values))
  | expression e ctx env =>
    unfold NeedDemand.suspendedValue
    simp only [shiftSuspension]
    rw [callShape?_shift]
    cases hshape : NeedPlan.callShape? e ctx env with
    | none => exact (SimOn.reCount (hans _ (dc.supplied a e ctx env))).mono (fun _ hs => hs.1)
    | some shape =>
      simp only [Option.map_some]
      have hroute := SimOn.withCtx shape.ctxMsg
        (sim_routeOf ι hw hb (sim_classify ι hans dc.receiver dc.algorithmRoute) a shape)
      refine (hroute.mono (fun _ hs => hs.1)).bindAfter (fun _ hs => hs) (fun r => ?_)
      cases r with
      | intrinsic => exact (SimOn.reCount (hans _ (dc.supplied a e ctx env))).mono (fun _ hs => hs.1)
      | algorithm => exact hexec (.expression e ctx env) shape hshape
      | call =>
        exact (sim_executeWritten ι hans hw hb hplan dc (r := .call) ⟨nofun, nofun⟩ a shape).mono (fun _ hs => hs.1)
      | extension =>
        exact (sim_executeWritten ι hans hw hb hplan dc (r := .extension) ⟨nofun, nofun⟩ a shape).mono
          (fun _ hs => hs.1)
  | collector slice =>
    refine SimOn.mono (D := P) ?_ (fun _ hs => hs.1)
    unfold NeedDemand.suspendedValue
    refine SimOn.nested' ?_
    unfold NeedDemand.materialize
    exact (sim_mapM_loop ι ι.site.addr (fun a => Prod.fst <$> recp.demandNeedRecursive a)
        (fun a => Prod.fst <$> reco.demandNeedRecursive a)
        (fun c => SimOn.map (hans _ (dc.demand c)) (fun _ => rfl)) slice []).bind
      (fun values => sim_pure_eq ι (KatLang.HeapInsertionConsumerExits.makeCollectionListResult_shift ι.site values))
  | applied callee cells caller values calleeName =>
    exact (SimOn.reCount (SimOn.nested' (hans _ (dc.dispatch .none callee cells caller values calleeName)))).mono
      (fun _ hs => hs.1)

/-- **THE `demandNeedRecursive` BODY** (`NeedDemand.step` over the production route): a completed cell's memo read
    back shifted, a cell being evaluated refused as a cycle, and a suspended cell marked, computed once over its
    shifted suspension and completed with the shifted outcome — at the shifted address. The `.Algorithm` premise is
    asked only at a cell read `suspended` (`AlgorithmExecutionReached`). -/
theorem sim_demandNeedRecursive_body (dc : DemandCalls Q)
    (hexec : AlgorithmExecutionReached P ι recp reco)
    (a : Nat) :
    Sim P ι (shiftRet ι.site (.demandNeedRecursive a)) (evalStep recp (shiftCall ι.site (.demandNeedRecursive a)))
      (evalStep reco (.demandNeedRecursive a)) := by
  show Sim P ι (shiftCounted ι.site)
    (NeedDemand.step (recp.evalSuppliedAt (ι.site.addr a)) recp.planRoute recp.demandNeedRecursive (ι.site.addr a))
    (NeedDemand.step (reco.evalSuppliedAt a) reco.planRoute reco.demandNeedRecursive a)
  unfold NeedDemand.step
  refine sim_get ι (fun s hs => ?_)
  rw [embed_cell ι s (hb s hs) a]
  cases hcell : s.needs[a]? with
  | none => exact (sim_throw ι _ _).mono (fun t ht => ht ▸ hs)
  | some c =>
    simp only [Option.map_some]
    rw [embedCell_state, embedCell_suspension]
    refine SimOn.mono (D := fun t => P t ∧ t = s) ?_ (fun _ ht => ⟨ht ▸ hs, ht⟩)
    cases hst : c.state with
    | completed outcome =>
      cases outcome with
      | ok v => exact (sim_pure ι (shiftCounted ι.site) v).mono (fun _ h => h.1)
      | error e => exact (sim_error ι (shiftCounted ι.site) e).mono (fun _ h => h.1)
    | evaluating => exact (sim_throw ι _ _).mono (fun _ h => h.1)
    | suspended =>
      refine ((sim_setState ι hw hb a .evaluating (fun h => nomatch h)).mono (fun _ h => h.1)).bindAfter
        (fun _ h => h) (fun _ => ?_)
      have hbody := (sim_suspendedValue ι hans hw hb hplan dc a (hexec a ⟨s, c, hs, hcell, hst⟩) c.suspension).mono
        (D' := fun t => P t ∧ After (fun x => P x ∧ x = s)
          (modify fun x => { x with needs := x.needs.modify a (fun cell => { cell with state := .evaluating }) }) () t)
        (fun t ht => by
          rcases ht with ⟨hP, x, ⟨_, rfl⟩, h⟩
          rw [EvalM.modify_runState] at h
          cases h
          exact ⟨hP, { c with state := .evaluating }, by simp [Array.getElem?_modify, hcell], rfl, rfl⟩)
      refine (SimOn.attempt hbody).bind (fun outcome => ?_)
      cases outcome with
      | ok v =>
        exact (sim_setState ι hw hb a (.completed (.ok v)) (fun h => nomatch h)).bind
          (fun _ => sim_pure ι (shiftCounted ι.site) v)
      | error e =>
        exact (sim_setState ι hw hb a (.completed (.error e)) (fun h => nomatch h)).bind
          (fun _ => sim_error ι (shiftCounted ι.site) e)

end Demand
/-- The recursive callback requests of ordinary stages. -/
def CallbackRequests (Q : EvalCall → Prop) : Prop :=
  ∀ f x ctx env role, Q (.evalResolvedCallbackCallCounted f [countedSequenceCallbackItem x] ctx env role)

section Stages
variable {Q : EvalCall → Prop} {P : EvalState → Prop} (ι : Insertion) {recp reco : EvalRec}
    (hans : Answers Q P ι recp reco) (calls : CallbackRequests Q)
include hans calls

theorem sim_callback (f : Algorithm) (x : CountedResult) (ctx : EvalCtx) (env : ValEnv) (role : String) :
    Sim P ι (shiftCounted ι.site)
      (recp.evalSequenceCallbackCallCounted f (shiftCounted ι.site x) (shiftCtx ι.site ctx)
        (shiftValEnv ι.site env) role)
      (reco.evalSequenceCallbackCallCounted f x ctx env role) := by
  unfold EvalRec.evalSequenceCallbackCallCounted
  rw [countedItem_shift]
  exact hans _ (calls f x ctx env role)

theorem sim_map_body (f : Algorithm) (ctx : EvalCtx) (env : ValEnv) (items : List CountedResult) :
    Sim P ι (shiftCounted ι.site)
      (EvalBody.evalMapCounted recp (items.map (shiftCounted ι.site)) f (shiftCtx ι.site ctx) (shiftValEnv ι.site env))
      (EvalBody.evalMapCounted reco items f ctx env) := by
  have loop : Sim P ι (List.map (shiftResult ι.site))
      (EvalBody.evalMapCounted.mapLoop recp f (shiftCtx ι.site ctx) (shiftValEnv ι.site env) (items.map (shiftCounted ι.site)))
      (EvalBody.evalMapCounted.mapLoop reco f ctx env items) := by
    induction items with
    | nil => exact sim_pure ι _ []
    | cons x xs ih =>
      rw [List.map_cons, EvalBody.evalMapCounted.mapLoop, EvalBody.evalMapCounted.mapLoop]
      refine (SimOn.withCtx _ (sim_callback ι hans calls f x ctx env "map transform")).bind (fun v => ?_)
      exact ih.bind (fun ys => sim_pure ι (List.map (shiftResult ι.site)) (v.fst :: ys))
  exact loop.bind (fun ys => sim_pure_eq ι (KatLang.HeapInsertionConsumerExits.makeCollectionListResult_shift ι.site ys))

theorem sim_filter_body (i : Nat) (f : Algorithm) (ctx : EvalCtx) (env : ValEnv) (items : List CountedResult) :
    Sim P ι (shiftCounted ι.site)
      (EvalBody.evalFilterCounted recp i (items.map (shiftCounted ι.site)) f (shiftCtx ι.site ctx) (shiftValEnv ι.site env))
      (EvalBody.evalFilterCounted reco i items f ctx env) := by
  have loop : Sim P ι (List.map (shiftResult ι.site))
      (EvalBody.evalFilterCounted.filterLoop recp f (shiftCtx ι.site ctx) (shiftValEnv ι.site env) i (items.map (shiftCounted ι.site)))
      (EvalBody.evalFilterCounted.filterLoop reco f ctx env i items) := by
    induction items generalizing i with
    | nil => exact sim_pure ι _ []
    | cons x xs ih =>
      rw [List.map_cons, EvalBody.evalFilterCounted.filterLoop, EvalBody.evalFilterCounted.filterLoop]
      have hp : Sim P ι (shiftResult ι.site)
          (recp.evalSequenceCallbackCall f (shiftCounted ι.site x) (shiftCtx ι.site ctx)
            (shiftValEnv ι.site env) "filter predicate")
          (reco.evalSequenceCallbackCall f x ctx env "filter predicate") :=
        (sim_callback ι hans calls f x ctx env "filter predicate").bind (fun r => sim_pure ι _ r.fst)
      simp only [shiftCounted, KatLang.HeapInsertionControls.resultDiagnosticString_shift] at hp ⊢
      refine (SimOn.withCtx _ hp).attempt.bind (fun outcome => ?_)
      cases outcome with
      | error _ => exact sim_error ι _ _
      | ok v =>
        simp only [Except.map, KatLang.HeapInsertionBinderExits.asBool?_shift]
        cases hv : v.asBool? with
        | none =>
          unfold booleanRequiredMessage
          rw [KatLang.HeapInsertionControls.operandDescription_shift]
          exact sim_error ι _ _
        | some b =>
          cases b
          · exact ih (i + 1)
          · exact (ih (i + 1)).bind (fun ys => sim_pure ι (List.map (shiftResult ι.site)) (x.fst :: ys))
  exact loop.bind (fun ys => sim_pure_eq ι (KatLang.HeapInsertionConsumerExits.makeCollectionListResult_shift ι.site ys))

end Stages

/-! ## 6. The bodies behind `consumer_after_bind` -/

/-- The requests the bodies of §2–§5 make of their recursive answers: `DemandCalls`, an argument view's cells, a
    cell's CALLABLE projection, and the item demand's alias target. -/
structure BodyCalls (Q : EvalCall → Prop) : Prop extends DemandCalls Q where
  cells : ∀ a, Q (.argumentViewCells a)
  project : ∀ a, Q (.projectNeedCallable a)
  alias : ∀ carrier ctx, Q (.resolveAliasValueTarget carrier ctx)
  callbacks : CallbackRequests Q

/-- The calls the bodies of this module answer at a consumer of `b` in `ctx`/`env`: the families required by
    `ConsumerCalls`, plus an argument view's cells. -/
inductive BodyReach (b : Builtin) (metadata : SequenceBuiltinMetadata) (ctx : EvalCtx) (env : ValEnv) :
    EvalCall → Prop
  | view (a : Nat) : BodyReach b metadata ctx env (.evalArgumentViewBuiltin b a)
  | demand (a : Nat) : BodyReach b metadata ctx env (.demandNeedRecursive a)
  | cells (a : Nat) : BodyReach b metadata ctx env (.argumentViewCells a)
  | item (hr : b = .reduceBuiltin) (item : CallableCallItem) :
      BodyReach b metadata ctx env (.demandSequenceBuiltinCallItemValue item ctx)
  | map (hr : b = .mapBuiltin) (items : List CountedResult) (f : Algorithm) :
      BodyReach b metadata ctx env (.evalMapCounted items f ctx env)
  | filter (hr : b = .filterBuiltin) (items : List CountedResult) (f : Algorithm) :
      BodyReach b metadata ctx env (.evalFilterCounted 0 items f ctx env)
  | expect (hr : b = .reduceBuiltin ∨ b = .mapBuiltin ∨ b = .filterBuiltin) (controls : List PreparedSequenceBuiltinSuffixArg) :
      BodyReach b metadata ctx env (.expectPreparedSequenceBuiltinAlgorithmSuffixArg b metadata.suffixArgs controls 0)
  | reduce (hr : b = .reduceBuiltin) (collection : List CountedResult) (stepAlg : Algorithm)
      (start : NeedSupply.Sourced) :
      BodyReach b metadata ctx env (.evalReduceCounted collection stepAlg start ctx env)

theorem consumerCalls_bodyReach (b : Builtin) (metadata : SequenceBuiltinMetadata) (ctx : EvalCtx) (env : ValEnv) :
    KatLang.HeapInsertionConsumerExits.ConsumerCalls (BodyReach b metadata ctx env) b metadata ctx env :=
  ⟨BodyReach.view, BodyReach.demand, fun hr => BodyReach.expect (.inr hr), BodyReach.map, BodyReach.filter,
    fun hr => ⟨BodyReach.item hr, BodyReach.expect (.inl hr),
      fun collection stepAlg start => BodyReach.reduce hr collection stepAlg start⟩⟩

/-- **THE BODIES ANSWER** (`hbodies`): over recursive answers that simulate and keep `P` on `BodyCalls`, every call of
    `BodyReach` simulates under the insertion and its production body keeps `P`, for any `P` closed under the
    production writes (`WriteClosed`) that bounds the base, with the plan cell below the base and the `.Algorithm`
    route's execution at the cells a demand computes (`AlgorithmExecutionReached`) as the one remaining premise. -/
theorem answers_bodies {Q : EvalCall → Prop} {P : EvalState → Prop} (ι : Insertion) {recp reco : EvalRec}
    (hans : Answers Q P ι recp reco) (hw : WriteClosed P) (hb : ∀ s, P s → ι.base ≤ s.needs.size)
    (hplan : ι.plan < ι.base) (bc : BodyCalls Q) (hexec : AlgorithmExecutionReached P ι recp reco) (b : Builtin)
    (metadata : SequenceBuiltinMetadata) (ctx : EvalCtx) (env : ValEnv) :
    Answers (BodyReach b metadata ctx env) P ι (evalStep recp) (evalStep reco) := by
  intro c hc
  cases hc with
  | view a => exact sim_evalArgumentViewBuiltin ι hans b a (bc.cells a) bc.demand
  | demand a => exact sim_demandNeedRecursive_body ι hans hw hb hplan bc.toDemandCalls hexec a
  | cells a => exact sim_argumentViewCells_body ι hans hw hb hplan bc.spread bc.receiver bc.algorithmRoute a
  | item _ item =>
    exact sim_demandItem_body ι hans bc.demand bc.project item ctx (fun carrier => bc.alias carrier ctx)
  | expect _ controls => exact sim_expectAlgorithm_body ι hans bc.project b metadata.suffixArgs controls 0
  | map _ items f => exact sim_map_body ι hans bc.callbacks f ctx env items
  | filter _ items f => exact sim_filter_body ι hans bc.callbacks 0 f ctx env items
  | reduce _ collection stepAlg start =>
    exact sim_evalReduceCounted ι hans hw hb hplan bc.demand collection stepAlg start ctx env

/-- The view builtin over the actual bodies of its cell supply and selected VALUE demand. -/
theorem sim_argumentViewBuiltin_over_bodies {Q : EvalCall → Prop} {P : EvalState → Prop} (ι : Insertion)
    {recp reco : EvalRec} (hans : Answers Q P ι recp reco) (hw : WriteClosed P)
    (hb : ∀ s, P s → ι.base ≤ s.needs.size) (hplan : ι.plan < ι.base)
    (dc : DemandCalls Q) (hexec : AlgorithmExecutionReached P ι recp reco) (b : Builtin) (a : Nat) :
    Sim P ι (shiftCounted ι.site)
      (evalStep (evalStep recp) (shiftCall ι.site (.evalArgumentViewBuiltin b a)))
      (evalStep (evalStep reco) (.evalArgumentViewBuiltin b a)) := by
  let Requests : EvalCall → Prop := fun c => c = .argumentViewCells a ∨ ∃ address, c = .demandNeedRecursive address
  have answers : Answers Requests P ι (evalStep recp) (evalStep reco) := by
    rintro c (rfl | ⟨address, rfl⟩)
    · exact sim_argumentViewCells_body ι hans hw hb hplan dc.spread dc.receiver dc.algorithmRoute a
    · exact sim_demandNeedRecursive_body ι hans hw hb hplan dc hexec address
  exact sim_evalArgumentViewBuiltin ι answers b a (.inl rfl) (fun address => .inr ⟨address, rfl⟩)

/-- **`consumer_after_bind` WITHOUT `hbodies`**: the consumer over the binder's body, its other requests answered by
    the bodies of this module. What remains are the recursive premises `hkeep`/`hrec` on a domain holding the binder's
    and the bodies' requests, `WriteClosed P`, and the `.Algorithm` route's execution at the
    cells a demand computes. -/
theorem consumer_after_bodies (ι : Insertion) (Q : EvalCall → Prop) (P : EvalState → Prop) (recp reco : EvalRec)
    (hkeep : ∀ c, Q c → Keeps P (reco c))
    (hrec : ∀ c, Q c → Simulates P (embed ι) (fun o₁ o₂ => o₂ = EvalOutcome.map (shiftRet ι.site c) o₁)
      (recp (shiftCall ι.site c)) (reco c))
    (bc : BodyCalls Q) (hexec : AlgorithmExecutionReached P ι recp reco) (hw : WriteClosed P)
    (b : Builtin) (metadata : SequenceBuiltinMetadata) (args : List ResolvedArgumentAlgorithm) (ctx : EvalCtx)
    (env : ValEnv) (hbinder : KatLang.HeapInsertionBinderExits.BinderCalls Q b metadata args ctx)
    (hplan : ι.plan < ι.base) (hb : ∀ s, P s → ι.base ≤ s.needs.size) :
    SimOn (fun s => P s ∧ KatLang.HeapInsertionBinderExits.ProbeFuel reco b args ι.cells.length s) AnyState ι
      (shiftCounted ι.site)
      (evalStep (evalStep recp) (shiftCall ι.site (.applyBuiltinCountedSequence b metadata args ctx env)))
      (evalStep (evalStep reco) (.applyBuiltinCountedSequence b metadata args ctx env)) :=
  KatLang.HeapInsertionConsumerExits.consumer_after_bind ι Q (BodyReach b metadata ctx env) P recp reco hkeep hrec
    (answers_bodies ι (KatLang.HeapInsertionBinderExits.answers_of hkeep hrec) hw hb hplan bc hexec b metadata ctx env)
    b metadata args ctx env hbinder (consumerCalls_bodyReach b metadata ctx env) hplan hb

/-- The same at the invariant `Framed ι.base ι.plan`: its write closure, base bound and admissibility are
    discharged. -/
theorem consumer_after_bodies_framed (ι : Insertion) (Q : EvalCall → Prop) (recp reco : EvalRec)
    (hkeep : ∀ c, Q c → Keeps (Framed ι.base ι.plan) (reco c))
    (hrec : ∀ c, Q c → Simulates (Framed ι.base ι.plan) (embed ι)
      (fun o₁ o₂ => o₂ = EvalOutcome.map (shiftRet ι.site c) o₁) (recp (shiftCall ι.site c)) (reco c))
    (bc : BodyCalls Q) (hexec : AlgorithmExecution (Framed ι.base ι.plan) ι recp reco)
    (b : Builtin) (metadata : SequenceBuiltinMetadata) (args : List ResolvedArgumentAlgorithm) (ctx : EvalCtx)
    (env : ValEnv) (hbinder : KatLang.HeapInsertionBinderExits.BinderCalls Q b metadata args ctx)
    (hplan : ι.plan < ι.base) :
    SimOn (fun s => Framed ι.base ι.plan s ∧
        KatLang.HeapInsertionBinderExits.ProbeFuel reco b args ι.cells.length s)
      AnyState ι (shiftCounted ι.site)
      (evalStep (evalStep recp) (shiftCall ι.site (.applyBuiltinCountedSequence b metadata args ctx env)))
      (evalStep (evalStep reco) (.applyBuiltinCountedSequence b metadata args ctx env)) :=
  consumer_after_bodies ι Q (Framed ι.base ι.plan) recp reco hkeep hrec bc hexec.reached
    (writeClosed_framed ι.base ι.plan) b metadata args ctx env hbinder hplan (fun _ hs => hs.base_le)

/-- On born entry states the evaluator's own recursive answers discharge the retained-collector probe's fuel
    premise. `BornPass.public_entries_reached` supplies cell birth at public request entries. -/
theorem consumer_after_bodies_born_framed (ι : Insertion) (Q : EvalCall → Prop) (recp reco : EvalRec)
    (hreco : reco = evalUnbounded ∨ ∃ n, reco = evalFuel n)
    (hans : Answers Q (Framed ι.base ι.plan) ι recp reco)
    (bc : BodyCalls Q) (hexec : AlgorithmExecution (Framed ι.base ι.plan) ι recp reco)
    (b : Builtin) (metadata : SequenceBuiltinMetadata) (args : List ResolvedArgumentAlgorithm) (ctx : EvalCtx)
    (env : ValEnv) (hbinder : KatLang.HeapInsertionBinderExits.BinderCalls Q b metadata args ctx)
    (hplan : ι.plan < ι.base) :
    SimOn (fun s => Framed ι.base ι.plan s ∧ KatLang.HeapInsertionProbeSettles.CellsBorn s)
      AnyState ι (shiftCounted ι.site)
      (evalStep (evalStep recp) (shiftCall ι.site (.applyBuiltinCountedSequence b metadata args ctx env)))
      (evalStep (evalStep reco) (.applyBuiltinCountedSequence b metadata args ctx env)) := by
  have h := consumer_after_bodies_framed ι Q recp reco
    (fun c hc => (hans c hc).2) (fun c hc => (hans c hc).1) bc hexec b metadata args ctx env hbinder hplan
  refine h.mono (fun _ hs => ⟨hs.1, ?_⟩)
  rcases hreco with rfl | ⟨n, rfl⟩
  · exact KatLang.HeapInsertionProbeSettles.probeFuel_evalUnbounded hs.2 b args ι.cells.length
  · exact KatLang.HeapInsertionProbeSettles.probeFuel_evalFuel n hs.2 b args ι.cells.length

end KatLang.HeapInsertionConsumerBodies
