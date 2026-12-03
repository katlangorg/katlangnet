import KatLangArityLaws.CanonicalValuesTactic

open KatLang KatLang.AddressInvariant KatLang.EvaluatorCore

/-!
# Q-50 (VAL-03): the helper contracts of the canonical-value invariant

The producers and consumers through which a value is exposed, each proved to keep canonicity:

* **Pure value operations** (§ 1): the item views (`toItems`, `spreadItems`, `projectionItems`,
  `builtinCollectionItems`, the structural pattern views), selection (`select?`), capture
  (`combineOutputSlots`, `selectionResult`), collection (`makeCollectionListResult`,
  `collectSegment`), the spread layers (`openSpreadItems`, `openSupplySpread`,
  `spreadSupplyResult`), the loop and output-row helpers.
* **The state's write points** (§ 2): `allocateNeed` / `readyNeed`, `supplyNeed`,
  `recordParameterActivation`, the captured-parameter read.
* **The recursive total helpers** (§ 3), each by its own induction: lazy-list discovery and
  materialization, positional selection, supply formation, the spread layers over forced values,
  the open-structure navigation and the row readers.
* **The binder** (§ 4): `NeedBinder.bindOne` / `bindSources` and the family dispatcher over any
  capabilities that keep the contract.

A helper that is neither recursive nor special needs no entry here: `cs_tac` unfolds it at its
use.
-/

namespace KatLang.CanonicalValues

/-! ## 1. Pure value operations -/

theorem canon_toItems {r : Result} (h : canon r) : canon r.toItems := by
  cases r with
  | sequenceValue rs => exact canon_seq_items h
  | atom _ => exact canon_singleton h
  | str _ => exact canon_singleton h
  | bool _ => exact canon_singleton h
  | listValue _ => exact canon_singleton h
  | callRef _ => exact canon_singleton h
  | argView _ => exact canon_singleton h
  | deferred _ => exact canon_singleton h
  | pendingList _ => exact canon_singleton h

/-- The one-level view: its one case analysis, which the spread view and the post-binding
collection view share by definition (`canon_spreadItems`, `canon_builtinCollectionItems`). -/
theorem canon_projectionItems {r : Result} (h : canon r) : canon r.projectionItems := by
  cases r with
  | listValue rs => exact canon_list_items h
  | sequenceValue rs => exact canon_seq_items h
  | atom _ => exact canon_singleton h
  | str _ => exact canon_singleton h
  | bool _ => exact canon_singleton h
  | callRef _ => exact canon_singleton h
  | argView _ => exact canon_singleton h
  | deferred _ => exact canon_singleton h
  | pendingList _ => exact canon_singleton h

theorem canon_spreadItems {r : Result} (h : canon r) : canon r.spreadItems := canon_projectionItems h

theorem canon_builtinCollectionItems {r : Result} (h : canon r) : canon (builtinCollectionItems r) :=
  canon_projectionItems h

/-- **SELECTION CHOOSES A VALUE**: a selected position of a canonical receiver is canonical. -/
theorem canon_select {r x : Result} {i : Nat} (e : r.select? i = some x) (h : canon r) : canon x :=
  canon_getElem? (canon_projectionItems h) e

theorem canon_select? {r : Result} (h : canon r) (i : Nat) : canon (r.select? i) :=
  fun _ e => canon_select e h

theorem canon_sequencePatternItems {r : Result} {xs : List Result}
    (e : r.sequencePatternItems? = some xs) (h : canon r) : canon xs := by
  cases r <;> first | (cases e; exact canon_seq_items h) | cases e

theorem canon_listPatternItems {r : Result} {xs : List Result}
    (e : r.listPatternItems? = some xs) (h : canon r) : canon xs := by
  cases r <;> first | (cases e; exact canon_list_items h) | cases e

theorem canon_sequencePatternItems? {r : Result} (h : canon r) : canon r.sequencePatternItems? :=
  fun _ e => canon_sequencePatternItems e h

theorem canon_listPatternItems? {r : Result} (h : canon r) : canon r.listPatternItems? :=
  fun _ e => canon_listPatternItems e h

theorem canon_countedTopLevelValues {p : CountedResult} (h : canon p) : canon (countedTopLevelValues p) := by
  obtain ⟨v, n⟩ := p
  have hv : canon v := h.1
  match n with
  | 0 => exact canon_nil
  | 1 => exact canon_singleton hv
  | Nat.succ (Nat.succ n) => exact canon_toItems hv

/-- **CAPTURE**: the shallow combination of canonical slots is canonical — zero slots are `()`,
    ONE slot is that slot itself, several form one sequence
    (`combineOutputSlots_canonical_of_canonical`). -/
theorem canon_combineOutputSlots {xs : List Result} (h : canon xs) : canon (combineOutputSlots xs) :=
  combineOutputSlots_canonical_of_canonical xs h

theorem canon_selectionResult {xs : List Result} (h : canon xs) : canon (selectionResult xs) :=
  ⟨canon_combineOutputSlots h, trivial⟩

/-- **COLLECTION**: a collection result is a LIST of exactly its items, at every length. -/
theorem canon_makeCollectionListResult {xs : List Result} (h : canon xs) :
    canon (makeCollectionListResult xs) := ⟨canon_list h, trivial⟩

theorem canon_collectSegment {xs : List Result} (h : canon xs) : canon (collectSegment xs) := canon_list h

theorem canon_reCountValueBoundary {p : CountedResult} (h : canon p) : canon (reCountValueBoundary p) :=
  ⟨h.1, trivial⟩

theorem canon_buildEmptySequenceValue (d : Nat) : canon (buildEmptySequenceValue d) := canon_emptySequence

theorem canon_spreadSupplyResult (xs : List Result) : canon (spreadSupplyResult xs) :=
  ⟨canon_normalize _, trivial⟩

theorem canon_reopenSpreadItems (xs : List Result) : canon (reopenSpreadItems xs) :=
  canon_spreadItems (canon_normalize _)

theorem canon_openSpreadItems : ∀ (n : Nat) {v : Result}, canon v → canon (openSpreadItems n v) := by
  intro n
  induction n with
  | zero =>
    intro v h
    cases v <;> first
      | exact canon_error _
      | exact canon_ok (canon_spreadItems h)
  | succ n ih =>
    intro v h
    cases v <;> first
      | exact canon_error _
      | exact ih (canon_normalize _)

theorem canon_openSupplySpread : ∀ (n : Nat) {v : Result}, canon v → canon (openSupplySpread n v) := by
  intro n
  induction n with
  | zero =>
    intro v h
    cases v <;> first
      | exact canon_ok (α := SpreadOpening) (trivial : SpreadOpeningC (.view _))
      | exact canon_ok (α := SpreadOpening) (show SpreadOpeningC (.items _) from canon_spreadItems h)
  | succ n ih =>
    intro v h
    cases v <;> first
      | exact canon_error _
      | exact ih (canon_normalize _)

theorem canon_loopStateResult (xs : List Result) : canon (loopStateResult xs) := canon_normalize _

theorem canon_loopResultCounted (xs : List Result) : canon (loopResultCounted xs) :=
  ⟨canon_normalize _, trivial⟩

theorem canon_loopStepBuiltinRows {p : CountedResult} (h : canon p) : canon (loopStepBuiltinRows p) :=
  canon_singleton h.1

theorem canon_outputRowsItems {e : Expr} {out : CountedResult} (h : canon out) :
    canon (OutputRows.items e out) := by
  unfold OutputRows.items
  split
  · exact canon_countedTopLevelValues h
  · split
    · exact canon_singleton h.1
    · exact canon_countedTopLevelValues h

theorem canon_nextSlots {xs : List Result} (h : canon xs) : canon (WhileRound.nextSlots xs) := by
  unfold WhileRound.nextSlots
  split
  · exact h
  · exact canon_dropLast h

theorem canon_countedSequenceCallbackItem {p : CountedResult} (h : canon p) :
    canon (countedSequenceCallbackItem p) := canon_reCountValueBoundary h

theorem canon_takePrefix {xs : List Result} {count : Int} (h : canon xs) : canon (takePrefix xs count) := by
  intro x m
  unfold takePrefix at m
  split at m
  · cases m
  · exact h x (List.mem_of_mem_take m)

theorem canon_dedupList {xs : List Result} (h : canon xs) : canon (dedupList xs) :=
  canon_sub h (fun y m => KatLang.AddressInvariant.dedupList_go_sub [] xs y m)

theorem canon_map_atom (ns : List Int) : canon (ns.map Result.atom) :=
  canon_map (fun n _ => canon_atom n)

theorem canon_map_ones {xs : List Result} (h : canon xs) : canon (xs.map (fun value => (value, 1))) :=
  canon_map (fun x m => ⟨h x m, trivial⟩)

theorem canon_map_ready {xs : List Result} (h : canon xs) :
    canon (xs.map fun value => (value, Result.valueCount value)) :=
  canon_map (fun x m => ⟨h x m, trivial⟩)

theorem canon_map_fst {xs : List CountedResult} (h : canon xs) : canon (xs.map Prod.fst) :=
  canon_map (fun x m => (h x m).1)

theorem canon_map_deferred (cells : List Nat) : canon (cells.map Result.deferred) :=
  canon_map (fun a _ => canon_deferred a)

/-- The materialization path is a list of numbers. -/
theorem canon_path (visiting : List Nat) :
    canon (visiting.map (fun cell => Result.atom (Int.ofNat cell))) :=
  canon_map (fun _ _ => canon_atom _)

attribute [cs_lemmas] canon_toItems canon_spreadItems canon_projectionItems canon_builtinCollectionItems
  canon_select? canon_sequencePatternItems? canon_listPatternItems? canon_countedTopLevelValues
  canon_combineOutputSlots canon_selectionResult canon_makeCollectionListResult canon_collectSegment
  canon_reCountValueBoundary canon_buildEmptySequenceValue canon_spreadSupplyResult
  canon_reopenSpreadItems canon_openSpreadItems canon_openSupplySpread canon_loopStateResult
  canon_loopResultCounted canon_loopStepBuiltinRows canon_outputRowsItems canon_nextSlots
  canon_countedSequenceCallbackItem canon_takePrefix canon_dedupList canon_map_atom canon_map_ones
  canon_map_ready canon_map_fst canon_map_deferred canon_path

attribute [cs_fwd] canon_select canon_sequencePatternItems canon_listPatternItems

/-! ## 2. The state's write points -/

/-- At the allocation write point the suspension holds canonical values for every invocation role. -/
theorem allocateAs_canon {role : NeedInvocationRole} {susp : NeedSuspension} (hs : canon susp) :
    CSound (allocateNeedAs role susp) (fun a => canon a) := by
  unfold allocateNeedAs; cs_tac

theorem allocate_canon {susp : NeedSuspension} (hs : canon susp) :
    CSound (allocateNeed susp) (fun a => canon a) :=
  allocateAs_canon (role := .supplied) hs

theorem ready_canon {v : CountedResult} (hv : canon v) : CSound (readyNeed v) (fun a => canon a) := by
  unfold readyNeed; cs_tac

/-- **THE ACTIVATION WRITE POINT**: a saved activation's values are a filter of a canonical
    environment. -/
theorem record_canon {names : List Ident} {ctx : EvalCtx} {env : ValEnv} (he : canon env) :
    CSound (recordParameterActivation names ctx env) (fun a => canon a) := by
  unfold recordParameterActivation; cs_tac

/-- A captured parameter's activation is a saved one, so its values are canonical. -/
theorem captured_canon {name : Ident} {ctx : EvalCtx} :
    CSound (capturedParameterActivation? name ctx) (fun a => canon a) := by
  unfold capturedParameterActivation?; cs_tac

theorem supply_canon {source : Expr} {caller : EvalCtx} {values : ValEnv} (hv : canon values) :
    CSound (supplyNeed source caller values) (fun a => canon a) := by
  unfold supplyNeed; cs_tac

theorem parameterContext_canon {name : Ident} {ctx : EvalCtx} {env : ValEnv} (he : canon env) :
    CSound (parameterContext name ctx env) (fun r => canon r) := by
  unfold parameterContext; cs_tac

theorem enterAlgorithmBody_canon {a : Algorithm} {ctx : EvalCtx} {env : ValEnv} (he : canon env) :
    CSound (enterAlgorithmBody a ctx env) (fun r => canon r) := by
  unfold enterAlgorithmBody; cs_tac

attribute [cs_spec] allocate_canon allocateAs_canon ready_canon record_canon captured_canon supply_canon
  parameterContext_canon enterAlgorithmBody_canon

/-! ## 2b. Generic loops -/

theorem CSound.forIn_canon {α β : Type} [Canonical β] [TrivialCanon β] {xs : List α} {init : β}
    {f : α → β → EvalM (ForInStep β)} (hf : ∀ a b, CSound (f a b) (fun r => canon r)) :
    CSound (forIn xs init f) (fun b => canon b) := by
  suffices ∀ (as' : List α) (b : β) (hh : ∃ bs, bs ++ as' = xs),
      CSound (List.forIn'.loop xs (fun a _ b => f a b) as' b hh) (fun b => canon b) from
    this xs init ⟨[], rfl⟩
  intro as'
  induction as' with
  | nil => intro b hh; unfold List.forIn'.loop; exact CSound.pure _ (canon_trivial _)
  | cons a rest ih =>
    intro b hh
    unfold List.forIn'.loop
    refine CSound.bind (hf a b) (fun r _ => ?_)
    cases r with
    | done b' => exact CSound.pure _ (canon_trivial _)
    | yield b' => exact ih b' _

theorem CSound.forM_canon {α : Type} {xs : List α} {f : α → EvalM PUnit}
    (hf : ∀ a, CSound (f a) (fun r => canon r)) : CSound (xs.forM f) (fun r => canon r) := by
  induction xs with
  | nil => unfold List.forM; exact CSound.pure _ trivial
  | cons x rest ih =>
    unfold List.forM
    exact CSound.bind (hf x) (fun _ _ => ih)

theorem CSound.foldlM_canon {α β : Type} [Canonical β] {f : β → α → EvalM β}
    (hf : ∀ b a, canon b → CSound (f b a) (fun r => canon r)) (xs : List α) {init : β}
    (hi : canon init) : CSound (xs.foldlM f init) (fun r => canon r) := by
  induction xs generalizing init with
  | nil => unfold List.foldlM; exact CSound.pure _ hi
  | cons x rest ih =>
    unfold List.foldlM
    exact CSound.bind (hf init x hi) (fun b hb => ih hb)

attribute [cs_spec] CSound.forIn_canon CSound.forM_canon CSound.foldlM_canon

/-! ## 3. Recursive total helpers -/

theorem openNavigateWith_canon {structureOf : Algorithm → EvalM (Algorithm × List OpenAdmission)}
    (hs : ∀ a, CSound (structureOf a) (fun r => canon r))
    {ctx : EvalCtx} {notStatic : Error} {value : Algorithm} {receiverName : String} {steps : List Ident} :
    CSound (openNavigateWith structureOf ctx notStatic value receiverName steps) (fun r => canon r) := by
  induction steps generalizing value receiverName with
  | nil => unfold openNavigateWith; cs_tac
  | cons member rest ih => unfold openNavigateWith; cs_tac

theorem openStructure_canon {fuel : Nat} {ctx : EvalCtx} {a : Algorithm} :
    CSound (openStructure fuel ctx a) (fun r => canon r) := by
  induction fuel generalizing a with
  | zero => simp only [openStructure]; cs_tac
  | succ n ih =>
    have hnav := fun (notStatic : Error) (value : Algorithm) (receiverName : String) (steps : List Ident) =>
      openNavigateWith_canon (structureOf := fun value => openStructure n ctx value) (fun a => ih (a := a))
        (ctx := ctx) (notStatic := notStatic) (value := value) (receiverName := receiverName) (steps := steps)
    simp only [openStructure]; cs_tac

attribute [cs_spec] openStructure_canon

theorem resolveAlgForOpen_canon {e : Expr} {ctx : EvalCtx} :
    CSound (resolveAlgForOpen e ctx) (fun r => canon r) := by
  induction e using resolveAlgForOpen.induct ctx with
  | case7 o n a ih => unfold resolveAlgForOpen; cs_tac
  | _ => unfold resolveAlgForOpen; cs_tac

attribute [cs_spec] resolveAlgForOpen_canon

theorem lookupOpenProperties_canon {a : Algorithm} {name : Ident} {ctx : EvalCtx} :
    CSound (lookupOpenProperties a name ctx) (fun r => canon r) := by
  unfold lookupOpenProperties resolveAllOpens resolveOpen; cs_tac

attribute [cs_spec] lookupOpenProperties_canon

theorem lookupOpenPropertiesInParentChain_canon {sc : ScopeCtx} {name : Ident} {ctx : EvalCtx} :
    CSound (lookupOpenPropertiesInParentChain sc name ctx) (fun r => canon r) := by
  induction sc using lookupOpenPropertiesInParentChain.induct with
  | _ t ih =>
    unfold lookupOpenPropertiesInParentChain
    cases t with
    | mk parent _ _ _ _ _ _ _ => cases parent <;> cs_tac

attribute [cs_spec] lookupOpenPropertiesInParentChain_canon

theorem lookupLexicalPropertyRaw_canon {a : Algorithm} {name : Ident} {ctx : EvalCtx} :
    CSound (lookupLexicalPropertyRaw a name ctx) (fun r => canon r) := by
  unfold lookupLexicalPropertyRaw lookupOpenPropertiesInChain; cs_tac

attribute [cs_spec] lookupLexicalPropertyRaw_canon

theorem aliasStepNavigateWith_canon {structureOf : Algorithm → EvalCtx → EvalM (Option Algorithm)}
    {stepCtx : EvalCtx} (hs : ∀ a, CSound (structureOf a stepCtx) (fun r => canon r)) {notStatic : Error}
    {value : Algorithm} {last : Option ResolvedProperty} {receiverName : String} {steps : List Ident} :
    CSound (aliasStepNavigateWith structureOf stepCtx notStatic value last receiverName steps)
      (fun r => canon r) := by
  induction steps generalizing value last receiverName with
  | nil => unfold aliasStepNavigateWith; cs_tac
  | cons member rest ih => unfold aliasStepNavigateWith; cs_tac

attribute [cs_spec] aliasStepNavigateWith_canon

theorem collectSingleAtomicNumbers_canon {b : Builtin} {index : Nat} {items : List Result} :
    CSound (collectSingleAtomicNumbers b index items) (fun r => canon r) := by
  induction items generalizing index with
  | nil => unfold collectSingleAtomicNumbers; cs_tac
  | cons i rest ih => unfold collectSingleAtomicNumbers; cs_tac

theorem minLoop_canon {numbers : List Int} {current : Int} :
    CSound (evalMinCounted.minLoop numbers current) (fun r => canon r) := by
  induction numbers generalizing current with
  | nil => unfold evalMinCounted.minLoop; cs_tac
  | cons n rest ih => unfold evalMinCounted.minLoop; cs_tac

theorem maxLoop_canon {numbers : List Int} {current : Int} :
    CSound (evalMaxCounted.maxLoop numbers current) (fun r => canon r) := by
  induction numbers generalizing current with
  | nil => unfold evalMaxCounted.maxLoop; cs_tac
  | cons n rest ih => unfold evalMaxCounted.maxLoop; cs_tac

attribute [cs_spec] collectSingleAtomicNumbers_canon minLoop_canon maxLoop_canon

/-! ### Selection -/

/-- The ONE ordered selection loop: canonical selector demands and canonical position reads give
    canonical selected values. The readers `selectWith`, `selectViewWith` and `selectPositionsWith`
    are its specializations. -/
theorem selectMany_canon {α : Type} {demand : α → EvalM Result} {atIndex : Nat → EvalM Result}
    (hd : ∀ a, CSound (demand a) (fun r => canon r))
    (ha : ∀ n, CSound (atIndex n) (fun r => canon r)) {selectors : List α} :
    CSound (selectMany demand atIndex selectors) (fun xs => canon xs) := by
  induction selectors with
  | nil => unfold selectMany; cs_tac
  | cons c rest ih => unfold selectMany selectorIndex; cs_tac

theorem selectWith_canon {α : Type} {demand : α → EvalM Result} {receiver : Result}
    (hd : ∀ a, CSound (demand a) (fun r => canon r)) (hr : canon receiver) {cells : List α} :
    CSound (selectWith demand receiver cells) (fun xs => canon xs) :=
  selectMany_canon hd (fun _ => by unfold selectAt; cs_tac)

theorem selectViewWith_canon {α : Type} {demand : α → EvalM Result}
    {cellsOf : EvalM (List NeedSupply.Sourced)} {demandCell : Nat → EvalM Result}
    (hd : ∀ a, CSound (demand a) (fun r => canon r))
    (hc : CSound cellsOf (fun xs => canon xs))
    (hdc : ∀ a, CSound (demandCell a) (fun r => canon r)) {selectors : List α} :
    CSound (selectViewWith demand cellsOf demandCell selectors) (fun xs => canon xs) :=
  selectMany_canon hd (fun _ => by cs_tac)

theorem formLeftToRight_canon {form : Expr → EvalM (List Result)}
    (hf : ∀ e, CSound (form e) (fun xs => canon xs)) {rows : List Expr} :
    CSound (OutputRows.formLeftToRight form rows) (fun xs => canon xs) := by
  induction rows with
  | nil => unfold OutputRows.formLeftToRight; cs_tac
  | cons e rest ih => unfold OutputRows.formLeftToRight; cs_tac

theorem discover_canon {form : Expr → EvalM (List Result)}
    (hf : ∀ e, CSound (form e) (fun xs => canon xs)) {rows : List Expr} :
    CSound (WhileRound.discover form rows) (fun r => canon r) := by
  induction rows with
  | nil => unfold WhileRound.discover; cs_tac
  | cons e rest ih => unfold WhileRound.discover; cs_tac

attribute [cs_spec] selectWith_canon selectViewWith_canon formLeftToRight_canon discover_canon

/-! ### Lazy collections (issue #204): positions discovered, read and opened -/

theorem forcePosition_canon {demand : Nat → EvalM CountedResult} {value : Result}
    (hd : ∀ a, CSound (demand a) (fun r => canon r)) (hv : canon value) :
    CSound (forcePosition demand value) (fun r => canon r) := by
  unfold forcePosition; cs_tac

attribute [cs_spec] forcePosition_canon

theorem lazyDiscover_canon {demand : Nat → EvalM CountedResult} {visit : Nat → EvalM Result}
    (hd : ∀ a, CSound (demand a) (fun r => canon r))
    (hv : ∀ cell, CSound (visit cell) (fun r => canon r)) {limit : Option Nat}
    {candidates : List (Nat × Nat)} :
    CSound (LazyList.discover demand visit limit candidates) (fun rs => canon rs) := by
  induction candidates generalizing limit with
  | nil => unfold LazyList.discover; cs_tac
  | cons c rest ih =>
    obtain ⟨cell, verdictCell⟩ := c
    unfold LazyList.discover LazyList.verdict; cs_tac

attribute [cs_spec] lazyDiscover_canon

theorem selectPositionsWith_canon {α : Type} {demand : α → EvalM Result}
    {positionAt : Nat → EvalM (Option Result)} {read : Result → EvalM Result}
    (hd : ∀ a, CSound (demand a) (fun r => canon r))
    (hp : ∀ n, CSound (positionAt n) (fun r => canon r))
    (hr : ∀ item, canon item → CSound (read item) (fun r => canon r)) {cells : List α} :
    CSound (selectPositionsWith demand positionAt read cells) (fun xs => canon xs) :=
  selectMany_canon hd (fun _ => by cs_tac)

attribute [cs_spec] selectPositionsWith_canon

/-- **SPREAD OPENS A VALUE**: the written stars of a spread peeled over levels read on demand —
    the value the last star opens is canonical. -/
theorem peelSpreadLayers_canon {force : Result → EvalM Result}
    (hf : ∀ v, canon v → CSound (force v) (fun r => canon r)) :
    ∀ (n : Nat) {value : Result}, canon value →
      CSound (peelSpreadLayers force n value) (fun r => canon r) := by
  intro n
  induction n with
  | zero => intro value hv; unfold peelSpreadLayers; cs_tac
  | succ n ih => intro value hv; unfold peelSpreadLayers; cs_tac

theorem peelSpreadLayers_app {force : Result → EvalM Result} {n : Nat} {value : Result}
    (hf : ∀ v, canon v → CSound (force v) (fun r => canon r)) (hv : canon value) :
    CSound (peelSpreadLayers force n value) (fun r => canon r) := peelSpreadLayers_canon hf n hv

attribute [cs_spec] peelSpreadLayers_app

/-! ### Supply formation -/

theorem form_canon {spread : NeedSupply.SpreadEval} {ctx : EvalCtx} {env : ValEnv}
    (hs : ∀ e ctx env, canon env → CSound (spread e ctx env) (fun r => canon r)) (he : canon env)
    {args : OutputBundle} : CSound (NeedSupply.form spread ctx env args) (fun xs => canon xs) := by
  induction args with
  | nil => unfold NeedSupply.form; cs_tac
  | cons e rest ih => unfold NeedSupply.form NeedSupply.slot; cs_tac

attribute [cs_spec] form_canon

/-! ## 4. Callback records and the binder -/

/-- The plan route's contract: every phase keeps the invariant, and the dispatch and the spread
    return canonical values from a canonical value environment. -/
structure RouteC (route : NeedPlan.Route) : Prop where
  target : ∀ e ctx, CSound (route.target e ctx) (fun r => canon r)
  normalize : ∀ a ctx, CSound (route.normalize a ctx) (fun r => canon r)
  dispatch : ∀ origin callee cells ctx env name, canon env →
    CSound (route.dispatch origin callee cells ctx env name) (fun r => canon r)
  spread : ∀ e ctx env, canon env → CSound (route.spread e ctx env) (fun r => canon r)
  classify : ∀ shape, CSound (route.classify shape) (fun r => canon r)
  project : ∀ a, CSound (route.project a) (fun r => canon r)

theorem RouteC.target_app {route : NeedPlan.Route} (hr : RouteC route) {e : Expr} {ctx : EvalCtx} :
    CSound (route.target e ctx) (fun r => canon r) := hr.target e ctx
theorem RouteC.normalize_app {route : NeedPlan.Route} (hr : RouteC route) {a : Algorithm} {ctx : EvalCtx} :
    CSound (route.normalize a ctx) (fun r => canon r) := hr.normalize a ctx
theorem RouteC.dispatch_app {route : NeedPlan.Route} (hr : RouteC route) {origin : CalleeOrigin}
    {callee : Algorithm} {cells : List NeedSupply.Sourced} {ctx : EvalCtx} {env : ValEnv} {name : String}
    (he : canon env) : CSound (route.dispatch origin callee cells ctx env name) (fun r => canon r) :=
  hr.dispatch origin callee cells ctx env name he
theorem RouteC.spread_app {route : NeedPlan.Route} (hr : RouteC route) {e : Expr} {ctx : EvalCtx}
    {env : ValEnv} (he : canon env) : CSound (route.spread e ctx env) (fun r => canon r) :=
  hr.spread e ctx env he
theorem RouteC.classify_app {route : NeedPlan.Route} (hr : RouteC route) {shape : NeedPlan.CallShape} :
    CSound (route.classify shape) (fun r => canon r) := hr.classify shape
theorem RouteC.project_app {route : NeedPlan.Route} (hr : RouteC route) {a : Nat} :
    CSound (route.project a) (fun r => canon r) := hr.project a

attribute [cs_spec] RouteC.target_app RouteC.normalize_app RouteC.dispatch_app RouteC.spread_app
  RouteC.classify_app RouteC.project_app

/-- The binder's capability contract: VALUE, list-position and whole-value reads return canonical
    results; allocation stores a canonical suspension. -/
structure CapsC (caps : NeedCapabilities EvalM) : Prop where
  value : ∀ a, CSound (caps.value a) (fun r => canon r)
  callable : ∀ a, CSound (caps.callable a) (fun r => canon r)
  positions : ∀ a, CSound (caps.positions a) (fun r => canon r)
  whole : ∀ a, CSound (caps.whole a) (fun r => canon r)
  allocate : ∀ susp, canon susp → CSound (caps.allocate susp) (fun a => canon a)
  reference : ∀ a, CSound (caps.reference a) (fun r => canon r)

theorem CapsC.value_app {caps : NeedCapabilities EvalM} (hc : CapsC caps) {a : Nat} :
    CSound (caps.value a) (fun r => canon r) := hc.value a
theorem CapsC.callable_app {caps : NeedCapabilities EvalM} (hc : CapsC caps) {a : Nat} :
    CSound (caps.callable a) (fun r => canon r) := hc.callable a
theorem CapsC.positions_app {caps : NeedCapabilities EvalM} (hc : CapsC caps) {a : Nat} :
    CSound (caps.positions a) (fun r => canon r) := hc.positions a
theorem CapsC.whole_app {caps : NeedCapabilities EvalM} (hc : CapsC caps) {a : Nat} :
    CSound (caps.whole a) (fun r => canon r) := hc.whole a
theorem CapsC.allocate_app {caps : NeedCapabilities EvalM} (hc : CapsC caps) {susp : NeedSuspension}
    (hs : canon susp) : CSound (caps.allocate susp) (fun a => canon a) := hc.allocate susp hs
theorem CapsC.reference_app {caps : NeedCapabilities EvalM} (hc : CapsC caps) {a : Nat} :
    CSound (caps.reference a) (fun r => canon r) := hc.reference a
theorem CapsC.structuralRead_app {caps : NeedCapabilities EvalM} (hc : CapsC caps) {pattern : NeedPattern}
    {a : Nat} : CSound (NeedBinder.structuralRead caps pattern a) (fun r => canon r) := by
  cases pattern <;> first | exact hc.value a | exact hc.positions a

attribute [cs_spec] CapsC.value_app CapsC.callable_app CapsC.positions_app CapsC.whole_app
  CapsC.allocate_app CapsC.reference_app CapsC.structuralRead_app

/-- NEED-04's data-anchor check demands cells and compares; it stores nothing. -/
theorem checkAnchor_canon {caps : NeedCapabilities EvalM} (hc : CapsC caps) {name : Ident}
    {anchor : CountedResult} {family : Bool} {cells : List Nat} :
    CSound (NeedBinder.checkAnchor caps name anchor family cells) (fun r => canon r) := by
  induction cells with
  | nil => unfold NeedBinder.checkAnchor; cs_tac
  | cons c rest ih => unfold NeedBinder.checkAnchor; cs_tac

attribute [cs_spec] checkAnchor_canon

theorem bindName_canon {caps : NeedCapabilities EvalM} (hc : CapsC caps) {name : Ident} {address : Nat}
    {repeated : List Ident} {bound : NeedBindState} {family : Bool} :
    CSound (NeedBinder.bindName caps name address repeated bound family) (fun r => canon r) := by
  unfold NeedBinder.bindName NeedBinder.repeatedMismatch; cs_tac

attribute [cs_spec] bindName_canon

/-- **THE BINDER.** A structural pattern opens ONLY its own kind and allocates one Ready cell per
    opened item of a canonical value: every such payload is canonical, at every nesting depth. -/
theorem binder_canon (caps : NeedCapabilities EvalM) (hc : CapsC caps) (repeated : List Ident)
    (family : Bool) :
    (∀ pattern address bound,
      CSound (NeedBinder.bindOne caps pattern address repeated bound family) (fun r => canon r)) ∧
    (∀ patterns sources current,
      CSound (NeedBinder.bindSources caps patterns sources repeated current family) (fun r => canon r)) := by
  refine NeedBinder.bindOne.mutual_induct
    (motive_1 := fun pattern address bound =>
      CSound (NeedBinder.bindOne caps pattern address repeated bound family) (fun r => canon r))
    (motive_2 := fun patterns sources current =>
      CSound (NeedBinder.bindSources caps patterns sources repeated current family) (fun r => canon r))
    ?_ ?_ ?_ ?_ ?_ ?_ ?_ ?_
  · intro address bound name collecting
    simp only [NeedBinder.bindOne]
    cs_tac
  · intro address bound name
    simp only [NeedBinder.bindOne]
    cs_tac
  · intro address bound literal
    simp only [NeedBinder.bindOne]
    cs_tac
  · intro address bound ps ih
    simp only [NeedBinder.bindOne, NeedBinder.cardinalityGate]
    cs_tac
  · intro address bound ps ih
    simp only [NeedBinder.bindOne, NeedBinder.cardinalityGate]
    cs_tac
  · intro address bound ps ih
    simp only [NeedBinder.bindOne, NeedBinder.cardinalityGate]
    cs_tac
  · intro sources current
    simp only [NeedBinder.bindSources]
    cs_tac
  · intro sources current pattern rest ih1 ih2
    simp only [NeedBinder.bindSources, NeedBinder.sourceAddress]
    cs_tac

theorem bindSources_canon {caps : NeedCapabilities EvalM} (hc : CapsC caps) {patterns : List NeedPattern}
    {sources : List (NeedSource Nat)} {repeated : List Ident} {current : NeedBindState} {family : Bool} :
    CSound (NeedBinder.bindSources caps patterns sources repeated current family) (fun r => canon r) :=
  (binder_canon caps hc repeated family).2 patterns sources current

attribute [cs_spec] bindSources_canon

theorem bindPatterns_canon {caps : NeedCapabilities EvalM} (hc : CapsC caps) {patterns : List NeedPattern}
    {cells : List Nat} {family : Bool} :
    CSound (NeedBinder.bindPatterns caps patterns cells family) (fun r => canon r) := by
  unfold NeedBinder.bindPatterns NeedBinder.bindLevel NeedBinder.cardinalityGate; cs_tac

attribute [cs_spec] bindPatterns_canon

theorem chooseBranch_canon {β : Type} [Canonical β] {caps : NeedCapabilities EvalM} (hc : CapsC caps)
    {cells : List Nat} {calleeName : String} {activate : CondBranch → NeedEnv → EvalM β}
    (ha : ∀ branch bindings, CSound (activate branch bindings) (fun r => canon r))
    {branches : List CondBranch} :
    CSound (NeedBinder.chooseBranch caps cells calleeName activate branches) (fun r => canon r) := by
  induction branches with
  | nil => unfold NeedBinder.chooseBranch; cs_tac
  | cons b rest ih => unfold NeedBinder.chooseBranch; cs_tac

attribute [cs_spec] chooseBranch_canon

/-- The binder channels' contract: VALUE returns a canonical result, CALLABLE keeps the invariant. -/
structure ChannelsC (channels : NeedChannels) : Prop where
  value : ∀ a, CSound (channels.value a) (fun r => canon r)
  callable : ∀ a, CSound (channels.callable a) (fun r => canon r)

theorem ChannelsC.value_app {channels : NeedChannels} (hc : ChannelsC channels) {a : Nat} :
    CSound (channels.value a) (fun r => canon r) := hc.value a
theorem ChannelsC.callable_app {channels : NeedChannels} (hc : ChannelsC channels) {a : Nat} :
    CSound (channels.callable a) (fun r => canon r) := hc.callable a

attribute [cs_spec] ChannelsC.value_app ChannelsC.callable_app

/-! ## 5. Environments, plan shapes and unpacked views -/

theorem canon_shadow {env : ValEnv} (h : canon env) (names : List Ident) : canon (ValEnv.shadow env names) :=
  canon_filter h _

theorem canon_lookupAssoc {env : ValEnv} {x : Ident} {r : Result} (e : lookupAssoc x env = some r)
    (h : canon env) : canon r := by
  obtain ⟨k, m⟩ := KatLang.HeapAddressValidity.lookup_mem x env r e
  exact (h (k, r) m).2

theorem canon_lookupAssoc? {env : ValEnv} (h : canon env) (x : Ident) : canon (lookupAssoc x env) :=
  fun _ e => canon_lookupAssoc e h

theorem canon_effective_values {shape : NeedPlan.CallShape} (r : PlanRoute) (h : canon shape.values) :
    canon (NeedPlan.effective shape r).values := by
  unfold NeedPlan.effective
  split
  · split <;> exact h
  · exact h

theorem canon_callShape_values {e : Expr} {caller : EvalCtx} {values : ValEnv} {shape : NeedPlan.CallShape}
    (hs : NeedPlan.callShape? e caller values = some shape) (h : canon values) : canon shape.values := by
  unfold NeedPlan.callShape? at hs
  split at hs <;> (try split at hs) <;> first | (cases hs; exact h) | cases hs

theorem canon_ofSuspension_values {susp : NeedSuspension} {shape : NeedPlan.CallShape}
    (hs : NeedPlan.ofSuspension? susp = some shape) (h : SuspC susp) : canon shape.values := by
  cases susp with
  | expression e caller values => exact canon_callShape_values hs h
  | collector _ => cases hs
  | ready _ => cases hs
  | applied _ _ _ _ _ => cases hs

theorem canon_shapeAt_values {h : Array NeedCell} {a : Nat} {shape : NeedPlan.CallShape}
    (hs : NeedPlan.shapeAt? h a = some shape) (v : CellsC h) : canon shape.values := by
  unfold NeedPlan.shapeAt? at hs
  split at hs
  · rename_i cell hc
    exact canon_ofSuspension_values hs (v a cell hc).susp
  · cases hs

theorem canon_callbackSlot (slot : ResolvedArgumentAlgorithm) : canon (LazyList.callbackSlot slot) := by
  unfold LazyList.callbackSlot
  split <;> exact trivial

/-- What a source of a pattern level holds, over values. -/
def SourceC : NeedSource Result → Prop
  | .cell c => canon c
  | .collector slice => canon slice
  | .missing => True

theorem needSourceAt_canon {cells : List Result} (h : canon cells) (collector? : Option Nat)
    (extra index : Nat) : SourceC (needSourceAt collector? extra cells index) := by
  unfold needSourceAt
  split
  · exact canon_take (canon_drop h _) _
  · split
    · rename_i cell hcell
      exact canon_getElem? h hcell
    · trivial

/-- WHAT AN UNPACKED ARGUMENT VIEW BINDS ITS TARGETS FROM (issue #207): one position as a deferred
    item, or a collector's slice of them as ONE LIST — canonical at every slice length. -/
theorem canon_viewTargetValues (targets : List NeedPattern) (positions : List Nat) :
    canon (viewTargetValues targets positions) := by
  intro x m
  unfold viewTargetValues needLevelSources at m
  obtain ⟨source, ms, hx⟩ := List.mem_filterMap.mp m
  obtain ⟨i, _, rfl⟩ := List.mem_map.mp ms
  have hsrc := needSourceAt_canon (canon_map_deferred positions)
    (List.findIdx? NeedPattern.isCollecting targets)
    ((positions.map Result.deferred).length + 1 - targets.length) i
  cases hs : needSourceAt (List.findIdx? NeedPattern.isCollecting targets)
      ((positions.map Result.deferred).length + 1 - targets.length) (positions.map Result.deferred) i with
  | cell item =>
    rw [hs] at hx hsrc
    cases hx
    exact ⟨hsrc, trivial⟩
  | collector slice =>
    rw [hs] at hx hsrc
    cases hx
    exact ⟨canon_list hsrc, trivial⟩
  | missing =>
    rw [hs] at hx
    cases hx

theorem canon_getElem?_opt {α : Type} [Canonical α] {xs : List α} (h : canon xs) (i : Nat) : canon (xs[i]?) :=
  fun _ e => canon_getElem? h e

/-- Collection-builtin call items hold no value until a builtin demands one. -/
theorem canon_collectItems (args : List ResolvedArgumentAlgorithm) :
    canon (collectSequenceCallableCallItems args) := by
  intro item m
  unfold collectSequenceCallableCallItems at m
  obtain ⟨x, _, rfl⟩ := List.mem_map.mp m
  exact canon_none

theorem canon_collectItems_head {args : List ResolvedArgumentAlgorithm} {item : CallableCallItem}
    {rest : List CallableCallItem} (e : collectSequenceCallableCallItems args = item :: rest) : canon item :=
  canon_head (e ▸ canon_collectItems args)

theorem canon_collectItems_tail {args : List ResolvedArgumentAlgorithm} {item : CallableCallItem}
    {rest : List CallableCallItem} (e : collectSequenceCallableCallItems args = item :: rest) : canon rest :=
  canon_tail (e ▸ canon_collectItems args)

theorem suffixC_callbackSlot (slot : ResolvedArgumentAlgorithm) : SuffixC (LazyList.callbackSlot slot) :=
  canon_callbackSlot slot

theorem canon_of_eq_list {r : Result} {xs : List Result} (e : r = Result.listValue xs) (h : canon r) :
    canon xs := canon_list_items (e ▸ h)

theorem canon_of_eq_seq {r : Result} {xs : List Result} (e : r = Result.sequenceValue xs) (h : canon r) :
    canon xs := canon_seq_items (e ▸ h)

/-- A canonical sequence never has exactly one item. -/
theorem canon_seq_length_of_eq {r : Result} {xs : List Result} (e : r = Result.sequenceValue xs)
    (h : canon r) : xs.length ≠ 1 := canon_seq_length (e ▸ h)

/-- **A SEQUENCE REBUILT AT ITS ORIGINAL LENGTH IS CANONICAL** (materialization): canonical
    items, as many as a canonical sequence had, form a canonical sequence. -/
theorem materialized_sequence_canon {xs ys : List Result} (hl : ys.length = xs.length)
    (hne : xs.length ≠ 1) (h : canon ys) : canon (Result.sequenceValue ys) :=
  canon_seq (hl ▸ hne) h

theorem canon_zipIdx_entry {α : Type} [Canonical α] {xs : List α} {entry : α × Nat}
    (m : entry ∈ xs.zipIdx) (h : canon xs) : canon entry.1 :=
  h _ (KatLang.AddressInvariant.mem_zipIdx_fst xs 0 entry m)

theorem canon_eq_cons_head {α : Type} [Canonical α] {xs ys : List α} {y : α} (e : xs = y :: ys)
    (h : canon xs) : canon y := canon_head (e ▸ h)

theorem canon_eq_cons_tail {α : Type} [Canonical α] {xs ys : List α} {y : α} (e : xs = y :: ys)
    (h : canon xs) : canon ys := canon_tail (e ▸ h)

theorem canon_drop_eq_cons_head {α : Type} [Canonical α] {xs ys : List α} {y : α} {n : Nat}
    (e : List.drop n xs = y :: ys) (h : canon xs) : canon y := canon_head (e ▸ canon_drop h n)

theorem canon_drop_eq_cons_tail {α : Type} [Canonical α] {xs ys : List α} {y : α} {n : Nat}
    (e : List.drop n xs = y :: ys) (h : canon xs) : canon ys := canon_tail (e ▸ canon_drop h n)

theorem canon_of_getLast? {α : Type} [Canonical α] {xs : List α} {x : α} (e : xs.getLast? = some x)
    (h : canon xs) : canon x := canon_getLast? h e

theorem canon_of_head? {α : Type} [Canonical α] {xs : List α} {x : α} (e : xs.head? = some x)
    (h : canon xs) : canon x := canon_head? h e

theorem canon_of_getElem? {α : Type} [Canonical α] {xs : List α} {x : α} {i : Nat} (e : xs[i]? = some x)
    (h : canon xs) : canon x := canon_getElem? h e

attribute [cs_lemmas] suffixC_callbackSlot materialized_sequence_canon
attribute [cs_fwd] canon_of_eq_list canon_of_eq_seq canon_seq_length_of_eq canon_zipIdx_entry
  canon_eq_cons_head canon_eq_cons_tail canon_drop_eq_cons_head canon_drop_eq_cons_tail
  canon_of_getLast? canon_of_head? canon_of_getElem?
attribute [cs_lemmas] canon_getElem?_opt canon_collectItems
attribute [cs_fwd] canon_collectItems_head canon_collectItems_tail
attribute [cs_lemmas] canon_shadow canon_lookupAssoc? canon_effective_values canon_callbackSlot
  canon_viewTargetValues
attribute [cs_fwd] canon_lookupAssoc canon_callShape_values canon_shapeAt_values canon_ofSuspension_values

end KatLang.CanonicalValues
