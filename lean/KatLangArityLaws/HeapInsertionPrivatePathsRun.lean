import KatLangArityLaws.HeapInsertionPrivatePathsAt
import KatLangArityLaws.HeapInsertionPrivatePathsBridge

open KatLang KatLang.CallPlan KatLang.EvaluatorCore KatLang.HeapInsertion KatLang.HeapInsertionPrivatePaths
open KatLang.HeapInsertionPrivatePathsBody KatLang.HeapInsertionPrivatePathsAt
open KatLang.AddressInvariant (Inv RV Mentions CellV CRV ActV)
open KatLang.RecursiveMapWholeRead (matAlloc matSusp pathValue suppliedArg markEvaluating markCompleted
  materializeVia_lazy_run materializationPath_pathValue)

/-!
# Private paths along production runs (E-18.11)

`HeapInsertionPrivatePaths.matAlloc_private` shows that the path cell `materializeVia` allocates is private at its
BIRTH. This module follows a born path along the actual production evaluator (`evalUnbounded`, on both sides of the
insertion) through its USES, and discharges the materializer's own recursion.

* § 1–2 THE CALLS OF A BORN APPLICATION. Its VALUE demand runs the demand shell on the suspended application
  (`step_suspended_run`: the evaluating mark, the suspension, the stored outcome). The suspension is the DISPATCH
  of the internal materializer over the source and path cells (`dispatchCall`), which is production's ARM
  (`production_dispatch`: equal runs from every state).
* § 3–5 Tools: a state write on a cell that no record names is the plan side's write at the shifted address
  (`embedPaths_writeState`), the record's completion with its own numbers is the plan side's completion with the
  translated numbers (`embedPaths_completePath`), a reply over production's bodies is the production calls' reply
  (`replyAt_production`), the demand shell's exit (`replyAt_finish`), and the production read of a Ready cell
  (`readyRead_production`).
* § 6 THE USES ALONG PRODUCTION. The arm reads its path argument FIRST (`arm_run`). At a recorded path cell that
  read is proved, so the application's reply follows from the reply of the rest of its arm
  (`application_of_rest`). For an application `materializeVia` has just allocated, its demand on both sides is
  related once the rest is, from the state where both sides have ENTERED it (its own evaluating mark, the only
  write) and READ its path: production's numbers, their translation on the plan side (`born_demand_of_rest`). A
  source that is no bare position is then read too (`rest_of_tail`).
* § 7–8 THE CHAIN. `Nested` packages the obligations of a born application's demand at its birth state;
  `viaWith`, `positionWith`, `discoverWith` and `tailWith` are the materializer's steps over a `Nested`, and
  `Nested.born` discharges one level with § 6. The steps reach their computations by `Step.congr`, never by a
  tactic cast, so `needs` reduces definitionally at every depth, over symbolic values too
  (`HeapInsertionPrivatePathsRepliesGuards.DepthOne`). `Nested.prod k` discharges the first `k` nesting levels, the
  applications born at accepted candidates of NESTED DISCOVERIES included. `materializeVia_production_at`,
  `born_production_at` and `materialized_production_chain` leave only FOREIGN replies: the VALUE demands of
  positions and verdict cells of the materialized values (`demandReq`: each of a live cell that no record names),
  the source of a born application whose value is a bare position (`sourceReq`), and births deeper than `k`.
  Records born at the top level (`materializeVia` with its default empty path: evaluator equality, `atoms`,
  `contains`, `distinct`, the run result, the binder's whole read) need no translation of their contents
  (`embedPaths_eq_embed_of_empty`).
* SUPPLYING THE CONDITIONAL BRIDGE. State-local replies are the bridge's contract shapes
  (`insertedPathsAt_of_replyAt`, `pathSim_of_replyAt`). `algorithm_core_bridge_of_replies` is
  `HeapInsertionPrivatePathsBridge.algorithm_core_bridge_paths` with the frame of the flight as its record domain
  and its two contracts as replies of the receiver read and the tail; its other premises are the former bridge's.
  The replies are premises. For each materialization they reach, the chain leaves foreign replies and births
  beyond its chosen depth. The low-level guard supplies an unrecorded path to a dispatch with no such birth.
  Public admission rejects the corresponding host program because it embeds `materializedBuiltin`.
* § 9 `production_born_run`: production's demand of a born application, exactly — the evaluating mark, the path
  read as its first request, then the rest, nested and re-counted, stored at the application.
* § 10 `private_at_uses`: `matAlloc_private`'s description holds at birth, at the entry of the observing demand,
  after the path read and at the Ready source exit for a non-deferred source (`BornPrivate`).

The foreign replies along a whole run must still keep the records private (their demanded cells unrecorded,
their values naming no record, the records' cells untouched). `HeapInsertionPrivatePathsRunGuards` observes
this at every call entry of concrete runs. `HeapInsertionPrivatePathsReplies` states this as a run history
carried through the replies (`ReplyIn`, `Tracked`), the bridge in every written form included, and reduces each
foreign reply to a privacy premise given E-24 (viii)'s pass. `HeapInsertionPrivatePathsCallers` relates
evaluator equality, `atoms`, `contains`, `distinct` and the run result over this chain. Their foreign replies
and the binder's whole read remain open. `HeapInsertionPrivatePathsForeign` reduces a reached VALUE demand to its
suspension's body and carries the run history through this chain (`NestedT.prod`, `born_tracked_at`).
-/

namespace KatLang.HeapInsertionPrivatePathsRun

/-! ## 1. The three calls of a born application -/

/-- The dispatch a born application's VALUE demand makes: the internal materializer over its source and path
    cells, as `materializeVia` stores it (`matSusp`). -/
abbrev dispatchCall (source path : Nat) : EvalCall :=
  .evalSuppliedCallCounted .none (.builtin .materializedBuiltin) [(source, none), (path, none)] EvalCtx.empty []
    "materialized value"

/-- The materializer arm the dispatch runs. -/
abbrev applicationCall (source path : Nat) : EvalCall :=
  .applyBuiltinCounted .materializedBuiltin [suppliedArg source none, suppliedArg path none] EvalCtx.empty []

/-- A supplied argument's VALUE read, as the arm makes it. -/
abbrev argumentCall (a : Nat) : EvalCall := .evalArgumentValueCounted (suppliedArg a none) EvalCtx.empty []

theorem shiftCall_dispatch (σ : Site) (source path : Nat) :
    shiftCall σ (dispatchCall source path) = dispatchCall (σ.addr source) (σ.addr path) := rfl

theorem shiftCall_application (σ : Site) (source path : Nat) :
    shiftCall σ (applicationCall source path) = applicationCall (σ.addr source) (σ.addr path) := rfl

theorem shiftCall_argument (σ : Site) (a : Nat) : shiftCall σ (argumentCall a) = argumentCall (σ.addr a) := rfl

theorem matSusp_eq (source path : Nat) :
    matSusp source path =
      .applied (.builtin .materializedBuiltin) [(source, none), (path, none)] EvalCtx.empty [] "materialized value" :=
  rfl

/-- The dispatch's body is the arm, for every recursive answer. -/
theorem evalStep_dispatch (rec : EvalRec) (source path : Nat) :
    evalStep rec (dispatchCall source path) = rec (applicationCall source path) := rfl

/-- **Production's dispatch IS production's arm**, for every entry state, completed or not. -/
theorem production_dispatch (source path : Nat) (s : EvalState) :
    (evalUnbounded (dispatchCall source path)).runState s =
      (evalUnbounded (applicationCall source path)).runState s := by
  rw [production_eq_step_or_entry]
  show (if ((evalUnbounded (applicationCall source path)).runState s).1.isIncomplete then _ else _) = _
  split
  · next h =>
    exact (production_incomplete_state _ s (fun hc => hc (Except.isIncomplete_eq_true h))).symm
  · rfl

/-! ## 2. The VALUE demand shell of a suspended cell, exactly -/

/-- The demand shell's exit for the outcome of its suspension at cell `a`: an incomplete outcome propagates with its
    state; any other outcome is stored at `a` and returned. -/
def finishAt (a : Nat) (r : Except Error CountedResult × EvalState) : Except Error CountedResult × EvalState :=
  if r.1.isIncomplete then (.error .fuelExhausted, r.2) else (r.1, markCompleted r.2 a r.1)

/-- **The demand shell on a suspended cell**, for every evaluator, route and recursive demand: mark the cell
    evaluating, run its suspension, store the outcome. -/
theorem step_suspended_run (ev : Expr → EvalCtx → ValEnv → EvalM CountedResult) (route : NeedPlan.Route)
    (demand : Nat → EvalM CountedResult) (a : Nat) (s : EvalState) (cell : NeedCell)
    (hcell : s.needs[a]? = some cell) (hstate : cell.state = .suspended) :
    (NeedDemand.step ev route demand a).runState s =
      finishAt a ((NeedDemand.suspendedValue ev route demand a cell.suspension).runState (markEvaluating s a)) := by
  unfold NeedDemand.step
  rw [EvalM.bind_runState]
  simp only [get_run, hcell, hstate]
  rw [EvalM.bind_runState]
  simp only [modify_run]
  rw [EvalM.bind_runState, evalAttempt_run]
  unfold finishAt markEvaluating
  rcases (NeedDemand.suspendedValue ev route demand a cell.suspension).runState
      { s with needs := s.needs.modify a (fun cell => { cell with state := .evaluating }) } with ⟨o, t⟩
  dsimp only
  cases hi : o.isIncomplete
  · simp only [Bool.false_eq_true, ↓reduceIte]
    rw [EvalM.bind_runState]
    simp only [modify_run]
    cases o <;> rfl
  · rfl

/-! ## 3. State writes on a cell that no record names -/

/-- A write of one cell's VALUE state, the only write of the demand shell. -/
def writeState (t : EvalState) (a : Nat) (st : NeedState) : EvalState :=
  { t with needs := t.needs.modify a (fun c => { c with state := st }) }

theorem markEvaluating_eq (t : EvalState) (a : Nat) : markEvaluating t a = writeState t a .evaluating := rfl

theorem markCompleted_eq (t : EvalState) (a : Nat) (o : Except Error CountedResult) :
    markCompleted t a o = writeState t a (.completed o) := rfl

theorem writeState_size (t : EvalState) (a : Nat) (st : NeedState) :
    (writeState t a st).needs.size = t.needs.size := Array.size_modify

theorem writeState_get_ne (t : EvalState) {a i : Nat} (st : NeedState) (h : a ≠ i) :
    (writeState t a st).needs[i]? = t.needs[i]? := by
  unfold writeState
  rw [Array.getElem?_modify, ite_eq_right h]

theorem writeState_get_self (t : EvalState) (a : Nat) (st : NeedState) :
    (writeState t a st).needs[a]? = (t.needs[a]?).map (fun c => { c with state := st }) := by
  unfold writeState
  rw [Array.getElem?_modify, ite_eq_left rfl]

theorem recordAt?_none_of_noRecord {S : List PathCell} {a : Nat} (h : NoRecord S a) : recordAt? S a = none := by
  rw [recordAt?, List.find?_eq_none]
  intro r hr
  simp only [beq_iff_eq]
  exact h r hr

theorem frame_writeState {base plan : Nat} {t : EvalState} (a : Nat) (st : NeedState) (hf : Frame base plan t) :
    Frame base plan (writeState t a st) := by
  obtain ⟨h1, h2, h3⟩ := hf
  refine ⟨h1, by rw [writeState_size]; exact h2, ?_⟩
  by_cases hp : a = plan
  · subst hp
    rw [writeState_get_self]
    cases hc : t.needs[a]? with
    | none => rfl
    | some c => rw [hc] at h3; exact h3
  · rw [writeState_get_ne t st hp]; exact h3

theorem pathCells_writeState {S : List PathCell} {t : EvalState} {a : Nat} (st : NeedState) (hno : NoRecord S a)
    (h : PathCells S t) : PathCells S (writeState t a st) := by
  intro r hr
  obtain ⟨c, hc, rest⟩ := h r hr
  exact ⟨c, by rw [writeState_get_ne t st (fun e => hno r hr e.symm), hc], rest⟩

theorem pathsFrame_writeState {ι : Insertion} {S : List PathCell} {t : EvalState} {a : Nat} (st : NeedState)
    (hno : NoRecord S a) (h : PathsFrame ι S t) : PathsFrame ι S (writeState t a st) :=
  ⟨frame_writeState a st h.1, pathCells_writeState st hno h.2⟩

/-- **A state write on a cell no record names is the plan side's state write at its shifted address**, the state
    shifted. -/
theorem embedPaths_writeState (ι : Insertion) (S : List PathCell) (t : EvalState) (a : Nat) (st : NeedState)
    (hb : ι.base ≤ t.needs.size) (hno : NoRecord S a) :
    embedPaths ι S (writeState t a st) = writeState (embedPaths ι S t) (ι.site.addr a) (shiftNeedState ι.site st) := by
  unfold writeState
  apply embedPaths_modify ι S t hb a
  intro c _
  rw [retargetAt_of_none (recordAt?_none_of_noRecord hno), retargetAt_of_none (recordAt?_none_of_noRecord hno)]
  unfold embedCell
  split <;> rfl

/-- **Completing a recorded path cell with its own numbers is the plan side's completion with the translated
    numbers** (the write `pathRead_production` performs on both sides). -/
theorem embedPaths_completePath (ι : Insertion) (S : List PathCell) (t : EvalState) (r : PathCell)
    (hb : ι.base ≤ t.needs.size) (hS : PathCells S t) (hr : r ∈ S) :
    embedPaths ι S (markCompleted t r.cell (.ok (pathValue r.visiting, 1))) =
      markCompleted (embedPaths ι S t) (ι.site.addr r.cell) (.ok (pathValue (r.visiting.map ι.site.addr), 1)) := by
  unfold markCompleted
  apply embedPaths_modify ι S t hb r.cell
  intro c _
  rw [retargetAt_of_mem hS hr, retargetAt_of_mem hS hr]
  unfold embedCell
  split <;> simp [retargetCell, retargetState, shiftCell, shiftNeedState, shiftExcept, shiftCounted,
    shiftResult_pathValue]

/-! ## 4. Recursive replies: production, equal runs, the value maps -/

section Replies

variable {ι : Insertion}

theorem isIncomplete_iff {α : Type} (o : Except Error α) : o.isIncomplete = true ↔ o = .error .fuelExhausted :=
  ⟨Except.isIncomplete_eq_true, fun h => by rw [h]; rfl⟩

/-- **A reply over the production bodies is the production calls' reply.** -/
theorem replyAt_production {c c' : EvalCall} {f : c.Ret → c'.Ret} {K : c.Ret → Domain} {S : List PathCell}
    {s : EvalState} (h : ReplyAt ι f (evalStep evalUnbounded c') (evalStep evalUnbounded c) K S s) :
    ReplyAt ι f (evalUnbounded c') (evalUnbounded c) K S s := by
  obtain ⟨hiff, hrun⟩ := h
  unfold ReplyAt
  rw [production_eq_step_or_entry c, production_eq_step_or_entry c']
  by_cases hc : ((evalStep evalUnbounded c).runState s).1 = .error .fuelExhausted
  · have hcp := hiff.2 hc
    rw [ite_eq_left ((isIncomplete_iff _).2 hc), ite_eq_left ((isIncomplete_iff _).2 hcp)]
    exact ⟨⟨fun _ => rfl, fun _ => rfl⟩, fun hne => absurd rfl hne⟩
  · have hcp : ¬ ((evalStep evalUnbounded c').runState (embedPaths ι S s)).1 = .error .fuelExhausted :=
      fun h => hc (hiff.1 h)
    rw [ite_eq_right (fun h => hc ((isIncomplete_iff _).1 h)), ite_eq_right (fun h => hcp ((isIncomplete_iff _).1 h))]
    exact ⟨hiff, hrun⟩

/-- Two computations with the same runs from two entries of one heap size have the same reply. -/
theorem replyAt_congr_runs {α β : Type} {f : α → β} {mp mp' : EvalM β} {mo mo' : EvalM α} {K : α → Domain}
    {S : List PathCell} {s s' : EvalState} (ho : mo.runState s = mo'.runState s')
    (hp : mp.runState (embedPaths ι S s) = mp'.runState (embedPaths ι S s'))
    (hz : s.needs.size = s'.needs.size) (h : ReplyAt ι f mp' mo' K S s') : ReplyAt ι f mp mo K S s := by
  unfold ReplyAt at h ⊢
  rw [ho, hp, hz]
  exact h

/-- A recursive reply, as a request leaf of its own. -/
def asStep {α β : Type} (f : α → β) (mp : EvalM β) (mo : EvalM α) : Step ι f mp mo :=
  { needs := ReplyAt ι f mp mo, sound := fun _ _ _ h => h }

theorem ReplyAt.frame_next {α β : Type} {f : α → β} {mp : EvalM β} {mo : EvalM α} {K : α → Domain}
    {S : List PathCell} {s : EvalState} (h : ReplyAt ι f mp mo K S s) :
    ReplyAt ι f mp mo (fun a R t => PathsFrame ι R t ∧ K a R t) S s := by
  refine ⟨h.1, fun hn => ?_⟩
  obtain ⟨R, hg, hz, hf, eq, hk⟩ := h.2 hn
  exact ⟨R, hg, hz, hf, eq, fun a ha => ⟨hf, hk a ha⟩⟩

theorem replyAt_map {α β γ δ : Type} {f : α → β} {g : γ → δ} {mp : EvalM β} {mo : EvalM α}
    (kp : β → δ) (ko : α → γ) (eq : ∀ a, kp (f a) = g (ko a)) {K : γ → Domain} {S : List PathCell}
    {s : EvalState} (h : ReplyAt ι f mp mo (fun a => K (ko a)) S s) :
    ReplyAt ι g (kp <$> mp) (ko <$> mo) K S s :=
  ((asStep f mp mo).map kp ko eq).sound K S s (ReplyAt.frame_next h)

theorem replyAt_nested {α β : Type} {f : α → β} {mp : EvalM β} {mo : EvalM α} {K : α → Domain}
    {S : List PathCell} {s : EvalState} (h : ReplyAt ι f mp mo K S s) :
    ReplyAt ι f (withNestedMissingOutput mp) (withNestedMissingOutput mo) K S s :=
  (asStep f mp mo).nested.sound K S s h

/-- **The demand shell's exit, related.** When both sides' demand runs are the shell over a suspension at a cell no
    record names, a reply of the two suspensions from the entered state whose continuation holds at the cell's
    completion gives the reply of the two demands. -/
theorem replyAt_finish (a : Nat) {mp mo Ip Io : EvalM CountedResult} {K : CountedResult → Domain}
    {S : List PathCell} {t : EvalState} (ha : a < t.needs.size) (hno : NoRecord S a)
    (ho : mo.runState t = finishAt a (Io.runState (markEvaluating t a)))
    (hp : mp.runState (embedPaths ι S t) = finishAt (ι.site.addr a) (Ip.runState (embedPaths ι S (markEvaluating t a))))
    (h : ReplyAt ι (shiftCounted ι.site) Ip Io (fun out R u => K out R (markCompleted u a (.ok out))) S
      (markEvaluating t a)) :
    ReplyAt ι (shiftCounted ι.site) mp mo K S t := by
  obtain ⟨hiff, hrun⟩ := h
  unfold ReplyAt
  rw [ho, hp]
  rcases hIo : Io.runState (markEvaluating t a) with ⟨o, u⟩
  rcases hIp : Ip.runState (embedPaths ι S (markEvaluating t a)) with ⟨op, up⟩
  rw [hIo, hIp] at hiff
  rw [hIo, hIp] at hrun
  simp only at hiff hrun
  unfold finishAt
  by_cases hc : o = .error .fuelExhausted
  · have hcp := hiff.2 hc
    subst hc hcp
    exact ⟨⟨fun _ => rfl, fun _ => rfl⟩, fun hne => absurd rfl hne⟩
  · have hcp : ¬ op = .error .fuelExhausted := fun h => hc (hiff.1 h)
    obtain ⟨R, hg, hz, hf, heq, hk⟩ := hrun hc
    injection heq with ho' hu'
    subst ho' hu'
    have hsz : (markEvaluating t a).needs.size = t.needs.size := writeState_size t a _
    have hnoR : NoRecord R a := hg.unrecorded (by rw [hsz]; exact ha) hno
    have hbu : ι.base ≤ u.needs.size := hf.1.2.1
    simp only [show o.isIncomplete = false from HeapInsertionBinderExits.isIncomplete_eq_false hc,
      show (Except.map (shiftCounted ι.site) o).isIncomplete = false from
        HeapInsertionBinderExits.isIncomplete_eq_false hcp, Bool.false_eq_true, ↓reduceIte]
    refine ⟨⟨fun h => absurd h hcp, fun h => absurd h hc⟩, fun _ => ⟨R, by rw [← hsz]; exact hg, ?_, ?_, ?_, ?_⟩⟩
    · rw [markCompleted_eq, writeState_size]; rw [← hsz]; exact hz
    · rw [markCompleted_eq]; exact pathsFrame_writeState _ hnoR hf
    · rw [markCompleted_eq, markCompleted_eq, embedPaths_writeState ι R u a _ hbu hnoR]
      simp only [shiftNeedState, PlanAlgorithmBridge.shiftExcept_eq_map]
    · intro v hv
      subst hv
      exact hk v rfl

end Replies

/-! ## 5. The production reads of Ready cells -/

/-- **A Ready cell's production read** (VALUE demand and supplied-argument read): a suspended Ready cell holding no
    deferred item answers its payload and is completed with it. Any address, any heap. -/
theorem readyRead_production (x : EvalState) (a : Nat) (c : NeedCell) (v : CountedResult)
    (hc : x.needs[a]? = some c) (hs : c.suspension = .ready v) (hst : c.state = .suspended)
    (hv : ∀ d, v.1 ≠ .deferred d) :
    (evalUnbounded (.demandNeedRecursive a)).runState x = (.ok v, markCompleted x a (.ok v)) ∧
      (evalUnbounded (argumentCall a)).runState x = (.ok v, markCompleted x a (.ok v)) := by
  have hbody : (evalStep evalUnbounded (.demandNeedRecursive a)).runState x = (.ok v, markCompleted x a (.ok v)) := by
    rw [evalStep_demandNeedRecursive, step_suspended_run _ _ _ a x c hc hst, hs]
    rcases v with ⟨w, n⟩
    have hp : (NeedDemand.suspendedValue (EvalRec.evalSuppliedAt evalUnbounded a) (EvalRec.planRoute evalUnbounded)
        (EvalRec.demandNeedRecursive evalUnbounded) a (.ready (w, n))).runState (markEvaluating x a) =
        (.ok (w, n), markEvaluating x a) := by
      cases w <;> first | exact absurd rfl (hv _) | rfl
    rw [hp]
    unfold finishAt
    simp only [Except.isIncomplete, Bool.false_eq_true, ↓reduceIte]
    rw [markCompleted_markEvaluating]
  have hdemand : (evalUnbounded (.demandNeedRecursive a)).runState x = (.ok v, markCompleted x a (.ok v)) := by
    rw [production_eq_step_or_entry, hbody]
    rfl
  refine ⟨hdemand, ?_⟩
  rw [production_eq_step_or_entry]
  have harg : (evalStep evalUnbounded (argumentCall a)).runState x = (.ok v, markCompleted x a (.ok v)) := by
    rw [evalStep_argumentValue evalUnbounded (suppliedArg a none) a rfl EvalCtx.empty []]
    exact hdemand
  rw [harg]
  rfl

/-! ## 6. A recorded application along production: its path read, then the rest -/

/-- The arm after its path read: the source read, then the tail on the decoded path. -/
def restArm (rec : EvalRec) (source : Nat) (vis : List Nat) : EvalM CountedResult :=
  (Prod.fst <$> rec (argumentCall source)) >>= materializedTail rec.demandNeedRecursive vis

/-- The entry state of the rest of a born application's arm: the application entered, its path read. -/
def afterPath (t : EvalState) (n : Nat) (vis : List Nat) : EvalState :=
  markCompleted (markEvaluating t (n + 2)) (n + 1) (.ok (pathValue vis, 1))

/-- The entry state of the tail: also the (Ready, non-deferred) source read. -/
def afterSource (t : EvalState) (n : Nat) (w : Result) (vis : List Nat) : EvalState :=
  markCompleted (afterPath t n vis) n (.ok (w, Result.valueCount w))

/-- The obligation after the tail of the application at `a`: the caller's own, at the re-counted value, in the state
    where the demand shell has stored it. -/
def completeK (a : Nat) (K : CountedResult → Domain) : CountedResult → Domain :=
  fun out R u => K (reCountValueBoundary out) R (markCompleted u a (.ok (reCountValueBoundary out)))

theorem nested_bind_run {α β : Type} (m : EvalM α) (k : α → EvalM β) (s s' : EvalState) (a : α)
    (h : m.runState s = (.ok a, s')) :
    (withNestedMissingOutput (m >>= k)).runState s = (withNestedMissingOutput (k a)).runState s' := by
  rw [FiniteLoop.nested_run, FiniteLoop.nested_run, EvalM.bind_runState, h]

/-- **The arm, once its path read answers.** For every recursive answer: when the read of the path argument answers
    the path `vis`, the arm is the rest on `vis` from the read's exit; nothing runs before that read. -/
theorem arm_run (rec : EvalRec) (source path : Nat) (vis : List Nat) (x x' : EvalState) (k : Nat)
    (h : (rec (argumentCall path)).runState x = (.ok (pathValue vis, k), x')) :
    (evalStep rec (applicationCall source path)).runState x =
      (withNestedMissingOutput (restArm rec source vis)).runState x' := by
  rw [materialized_arm_tail, nested_bind_run _ _ x x' (pathValue vis) (by rw [map_run, h])]
  rw [materializationPath_pathValue]
  rfl

/-- **A RECORDED APPLICATION ALONG PRODUCTION.** At a recorded path cell, production's arm (on both sides) reads the
    path argument first, and that read is proved: production's numbers, and their translation on the plan side. A
    reply of the rest from the read's exit is then the reply of the whole application. -/
theorem application_of_rest (ι : Insertion) (source : Nat) (r : PathCell) (S : List PathCell) (x : EvalState)
    (K : CountedResult → Domain) (hf : PathsFrame ι S x) (hr : r ∈ S)
    (hrest : ReplyAt ι (shiftCounted ι.site)
      (restArm evalUnbounded (ι.site.addr source) (r.visiting.map ι.site.addr))
      (restArm evalUnbounded source r.visiting) K S (markCompleted x r.cell (.ok (pathValue r.visiting, 1)))) :
    ReplyAt ι (shiftCounted ι.site) (evalUnbounded (applicationCall (ι.site.addr source) (ι.site.addr r.cell)))
      (evalUnbounded (applicationCall source r.cell)) K S x := by
  apply replyAt_production
  obtain ⟨-, -, ho, hp⟩ := pathRead_production ι S x r hf.1.2.1 hf.2 hr none EvalCtx.empty []
  change (evalUnbounded (argumentCall (ι.site.addr r.cell))).runState _ = _ at hp
  change (evalUnbounded (argumentCall r.cell)).runState _ = _ at ho
  exact replyAt_congr_runs (arm_run _ _ _ _ _ _ _ ho) (arm_run _ _ _ _ _ _ _ hp)
    (by rw [markCompleted_eq, writeState_size]) (replyAt_nested hrest)

/-- The three cells `materializeVia` allocates. -/
theorem matAlloc_cells (s : EvalState) (w : Result) (vis : List Nat) :
    (matAlloc s w vis).needs[s.needs.size]? = some { suspension := .ready (w, Result.valueCount w) } ∧
      (matAlloc s w vis).needs[s.needs.size + 1]? = some { suspension := .ready (pathValue vis, 1) } ∧
      (matAlloc s w vis).needs[s.needs.size + 2]? = some { suspension := matSusp s.needs.size (s.needs.size + 1) } := by
  refine ⟨?_, ?_, ?_⟩ <;> rw [matAlloc_needs]
  · rw [Array.getElem?_push, Array.size_push, Array.size_push, ite_eq_right (by omega), Array.getElem?_push,
      Array.size_push, ite_eq_right (by omega), Array.getElem?_push, ite_eq_left rfl]
  · rw [Array.getElem?_push, Array.size_push, Array.size_push, ite_eq_right (by omega), Array.getElem?_push,
      Array.size_push, ite_eq_left rfl]
  · rw [Array.getElem?_push, Array.size_push, Array.size_push, ite_eq_left rfl]

/-- Every record of a framed heap lies below it, so the three cells `materializeVia` allocates are no record of the
    earlier ones; the new record names the path cell only. -/
theorem born_noRecord {S : List PathCell} {s : EvalState} (hS : PathCells S s) (vis : List Nat) {i : Nat}
    (hi : s.needs.size ≤ i) (hne : i ≠ s.needs.size + 1) : NoRecord (S ++ [⟨s.needs.size + 1, vis⟩]) i := by
  intro r hr e
  rcases List.mem_append.1 hr with hr | hr
  · have := hS.lt hr; omega
  · rw [List.mem_singleton.1 hr] at e; exact hne e.symm

/-- **A BORN APPLICATION ALONG PRODUCTION.** From a production state with records `S` and its plan-side state, the
    VALUE demand of the application `materializeVia` has just allocated — on the plan side at its shifted address,
    over the shifted source and the TRANSLATED path, the new path cell recorded — is related whenever the rest of its
    arm is, from the state where both sides have ENTERED the application (its own evaluating mark: the only write)
    and READ its path (its first request, proved: production's numbers, their translation on the plan side). The
    caller's obligation `K` holds at the completed application (`completeK`). -/
theorem born_demand_of_rest (ι : Insertion) (S : List PathCell) (s : EvalState) (w : Result) (vis : List Nat)
    (K : CountedResult → Domain) (hf : PathsFrame ι S s)
    (hrest : ReplyAt ι (shiftCounted ι.site)
      (restArm evalUnbounded (ι.site.addr s.needs.size) (vis.map ι.site.addr))
      (restArm evalUnbounded s.needs.size vis) (completeK (s.needs.size + 2) K) (S ++ [⟨s.needs.size + 1, vis⟩])
      (afterPath (matAlloc s w vis) s.needs.size vis)) :
    ReplyAt ι (shiftCounted ι.site) (EvalRec.demandNeedRecursive evalUnbounded (ι.site.addr (s.needs.size + 2)))
      (EvalRec.demandNeedRecursive evalUnbounded (s.needs.size + 2)) K (S ++ [⟨s.needs.size + 1, vis⟩])
      (matAlloc s w vis) := by
  have hb : ι.base ≤ s.needs.size := hf.1.2.1
  have htsize : (matAlloc s w vis).needs.size = s.needs.size + 3 := matAlloc_size s w vis
  have hbt : ι.base ≤ (matAlloc s w vis).needs.size := by omega
  have hfS : PathsFrame ι (S ++ [⟨s.needs.size + 1, vis⟩]) (matAlloc s w vis) :=
    ⟨frame_matAlloc w vis hf.1, pathCells_matAlloc w vis hf.2⟩
  have hnoApp : NoRecord (S ++ [⟨s.needs.size + 1, vis⟩]) (s.needs.size + 2) :=
    born_noRecord hf.2 vis (by omega) (by omega)
  obtain ⟨-, -, happ⟩ := matAlloc_cells s w vis
  have hmem : (⟨s.needs.size + 1, vis⟩ : PathCell) ∈ S ++ [⟨s.needs.size + 1, vis⟩] :=
    List.mem_append_right _ (List.mem_singleton_self _)
  have hf1 := pathsFrame_writeState (t := matAlloc s w vis) .evaluating hnoApp hfS
  -- the application, from the entered state: its path read, then the rest
  have happl := application_of_rest ι s.needs.size ⟨s.needs.size + 1, vis⟩ _ _ (completeK (s.needs.size + 2) K)
    hf1 hmem hrest
  -- the dispatch is the application, on both sides
  have hdisp : ReplyAt ι (shiftCounted ι.site)
      (evalUnbounded (dispatchCall (ι.site.addr s.needs.size) (ι.site.addr (s.needs.size + 1))))
      (evalUnbounded (dispatchCall s.needs.size (s.needs.size + 1))) (completeK (s.needs.size + 2) K)
      (S ++ [⟨s.needs.size + 1, vis⟩]) (markEvaluating (matAlloc s w vis) (s.needs.size + 2)) :=
    replyAt_congr_runs (production_dispatch _ _ _) (production_dispatch _ _ _) rfl happl
  -- the suspension's value: the dispatch, nested and re-counted
  have hI := replyAt_map (f := shiftCounted ι.site) (g := shiftCounted ι.site) reCountValueBoundary
    reCountValueBoundary (fun a => reCount_shift ι.site a)
    (K := fun out R u => K out R (markCompleted u (s.needs.size + 2) (.ok out))) (replyAt_nested hdisp)
  apply replyAt_production
  refine replyAt_finish (s.needs.size + 2) (by omega) hnoApp ?_ ?_ hI
  · rw [evalStep_demandNeedRecursive, step_suspended_run _ _ _ _ _ _ happ rfl]
    rfl
  · have hcell : (embedPaths ι (S ++ [⟨s.needs.size + 1, vis⟩]) (matAlloc s w vis)).needs[ι.site.addr (s.needs.size + 2)]? =
        some (embedCell ι (s.needs.size + 2) { suspension := matSusp s.needs.size (s.needs.size + 1) }) := by
      rw [embedPaths_shifted ι _ _ hbt, happ, Option.map_some,
        retargetAt_of_none (recordAt?_none_of_noRecord hnoApp)]
    rw [evalStep_demandNeedRecursive,
      step_suspended_run _ _ _ _ _ _ hcell (by rw [PlanAlgorithmBridge.embedCell_state]; rfl),
      PlanAlgorithmBridge.embedCell_suspension, markEvaluating_eq, markEvaluating_eq,
      embedPaths_writeState ι _ _ _ _ hbt hnoApp]
    rfl

/-- **The source read of a born application, for a source that is no bare position.** Its Ready source cell answers
    the value on both sides (shifted on the plan side) and is completed; the rest of the arm is then the tail from
    `afterSource`. -/
theorem rest_of_tail (ι : Insertion) (S : List PathCell) (s : EvalState) (w : Result) (vis : List Nat)
    (K : CountedResult → Domain) (hf : PathsFrame ι S s) (hnd : ∀ c, w ≠ .deferred c)
    (htail : ReplyAt ι (shiftCounted ι.site)
      (materializedTail (EvalRec.demandNeedRecursive evalUnbounded) (vis.map ι.site.addr) (shiftResult ι.site w))
      (materializedTail (EvalRec.demandNeedRecursive evalUnbounded) vis w) K (S ++ [⟨s.needs.size + 1, vis⟩])
      (afterSource (matAlloc s w vis) s.needs.size w vis)) :
    ReplyAt ι (shiftCounted ι.site) (restArm evalUnbounded (ι.site.addr s.needs.size) (vis.map ι.site.addr))
      (restArm evalUnbounded s.needs.size vis) K (S ++ [⟨s.needs.size + 1, vis⟩])
      (afterPath (matAlloc s w vis) s.needs.size vis) := by
  have hb : ι.base ≤ s.needs.size := hf.1.2.1
  have htsize : (matAlloc s w vis).needs.size = s.needs.size + 3 := matAlloc_size s w vis
  have hnoSrc : NoRecord (S ++ [⟨s.needs.size + 1, vis⟩]) s.needs.size := born_noRecord hf.2 vis (Nat.le_refl _) (by omega)
  obtain ⟨hsrc, -, -⟩ := matAlloc_cells s w vis
  have hsrc2 : (afterPath (matAlloc s w vis) s.needs.size vis).needs[s.needs.size]? =
      some { suspension := .ready (w, Result.valueCount w) } := by
    unfold afterPath
    rw [markCompleted_eq, writeState_get_ne _ _ (by omega), markEvaluating_eq, writeState_get_ne _ _ (by omega), hsrc]
  have hsz2 : ι.base ≤ (afterPath (matAlloc s w vis) s.needs.size vis).needs.size := by
    unfold afterPath; rw [markCompleted_eq, writeState_size, markEvaluating_eq, writeState_size]; omega
  have hshiftnd : ∀ d, shiftResult ι.site w ≠ .deferred d := by
    intro d h
    cases w with
    | deferred c => exact hnd c rfl
    | _ => simp [shiftResult] at h
  -- production: the source read, then the tail
  obtain ⟨-, ho⟩ := readyRead_production _ s.needs.size _ (w, Result.valueCount w) hsrc2 rfl rfl hnd
  -- the plan side: the shifted source cell, completed with the shifted value
  have hcell : (embedPaths ι (S ++ [⟨s.needs.size + 1, vis⟩])
        (afterPath (matAlloc s w vis) s.needs.size vis)).needs[ι.site.addr s.needs.size]? =
      some (embedCell ι s.needs.size { suspension := .ready (w, Result.valueCount w) }) := by
    rw [embedPaths_shifted ι _ _ hsz2, hsrc2, Option.map_some, retargetAt_of_none (recordAt?_none_of_noRecord hnoSrc)]
  obtain ⟨-, hp⟩ := readyRead_production _ (ι.site.addr s.needs.size) _ (shiftResult ι.site w, Result.valueCount w) hcell
    (by rw [PlanAlgorithmBridge.embedCell_suspension]; rfl) (by rw [PlanAlgorithmBridge.embedCell_state]; rfl) hshiftnd
  refine replyAt_congr_runs (s' := afterSource (matAlloc s w vis) s.needs.size w vis) ?_ ?_ ?_ htail
  · unfold restArm
    rw [EvalM.bind_runState, map_run, ho]
    rfl
  · unfold restArm
    rw [EvalM.bind_runState, map_run, hp]
    unfold afterSource
    rw [markCompleted_eq, markCompleted_eq, embedPaths_writeState ι _ _ _ _ hsz2 hnoSrc]
    rfl
  · unfold afterSource; rw [markCompleted_eq, writeState_size]

/-! ## 7. The chain: every nested application discharged by production itself -/

section Chain

variable {ι : Insertion}

/-- A cell's VALUE demand at its actual entry, as a recursive request: a live cell that no record names. -/
def demandReq (recp reco : EvalRec) (a : Nat) :
    Step ι (shiftCounted ι.site) (recp.demandNeedRecursive (ι.site.addr a)) (reco.demandNeedRecursive a) :=
  request (fun S s => PathsFrame ι S s ∧ a < s.needs.size ∧ NoRecord S a) _ _

/-- **The VALUE demand of an application `materializeVia` has just allocated**: its obligations at the birth state
    (`needs n w vis`, for the source value `w` and the path `vis` born at heap size `n`) and their soundness. -/
structure Nested (ι : Insertion) (recp reco : EvalRec) where
  needs : Nat → Result → List Nat → (CountedResult → Domain) → Domain
  sound : ∀ (s : EvalState) (w : Result) (vis : List Nat) (K : CountedResult → Domain) (S : List PathCell),
    w.isLazy = true → PathsFrame ι S s →
    needs s.needs.size w vis K (S ++ [⟨s.needs.size + 1, vis⟩]) (matAlloc s w vis) →
    ReplyAt ι (shiftCounted ι.site) (recp.demandNeedRecursive (ι.site.addr (s.needs.size + 2)))
      (reco.demandNeedRecursive (s.needs.size + 2)) K (S ++ [⟨s.needs.size + 1, vis⟩]) (matAlloc s w vis)

/-- No discharge: the nested demand's reply is itself the obligation (`HeapInsertionPrivatePathsAt.via`). -/
def Nested.opaque (recp reco : EvalRec) : Nested ι recp reco where
  needs n _ _ K S t := ReplyAt ι (shiftCounted ι.site) (recp.demandNeedRecursive (ι.site.addr (n + 2)))
    (reco.demandNeedRecursive (n + 2)) K S t
  sound _ _ _ _ _ _ _ h := h

/-- `materializeVia`: a concrete value allocates nothing; a lazy one allocates source, path and application on both
    sides (the plan side over the shifted value and the TRANSLATED path, which records the fresh path cell) and asks
    `N` for the application's VALUE demand at the birth state. -/
def viaWith (recp reco : EvalRec) (N : Nested ι recp reco) (w : Result) (vis : List Nat) :
    Step ι (shiftResult ι.site)
      (materializeVia recp.demandNeedRecursive (shiftResult ι.site w) (vis.map ι.site.addr))
      (materializeVia reco.demandNeedRecursive w vis) where
  needs K S s := PathsFrame ι S s ∧ (w.isLazy = false → K w S s) ∧
    (w.isLazy = true →
      N.needs s.needs.size w vis (fun out => K out.1) (S ++ [⟨s.needs.size + 1, vis⟩]) (matAlloc s w vis))
  sound K S s h := by
    obtain ⟨hf, hc, hN⟩ := h
    cases lazyVal : w.isLazy with
    | false =>
      rw [LazyCollections.materializeVia_concrete _ _ _ lazyVal,
        LazyCollections.materializeVia_concrete _ _ _ (by rw [isLazy_shift]; exact lazyVal)]
      exact (unchanged (f := shiftResult ι.site) w (shiftResult ι.site w) rfl).sound K S s ⟨hf, hc lazyVal⟩
    | true =>
      have hb := hf.1.2.1
      have size := embedPaths_size ι S s hb
      have addr : (embedPaths ι S s).needs.size + 2 = ι.site.addr (s.needs.size + 2) := by
        rw [ι.site.addr_ge (show ι.base ≤ s.needs.size + 2 by omega), size]
        show s.needs.size + ι.cells.length + 2 = s.needs.size + 2 + ι.cells.length
        omega
      obtain ⟨hi, hr⟩ := replyAt_map (f := shiftCounted ι.site) (g := shiftResult ι.site) Prod.fst Prod.fst
        (fun _ => rfl) (K := K) (N.sound s w vis (fun out => K out.1) S lazyVal hf (hN lazyVal))
      unfold ReplyAt
      rw [materializeVia_lazy_run _ _ _ _ lazyVal,
        materializeVia_lazy_run _ _ _ _ (by rw [isLazy_shift]; exact lazyVal),
        matAlloc_inserted ι S s w vis hb hf.1.1 hf.2, addr]
      refine ⟨hi, fun hn => ?_⟩
      obtain ⟨R, hg, hz, rest⟩ := hr hn
      have hsize : s.needs.size ≤ (matAlloc s w vis).needs.size := by rw [matAlloc_size]; omega
      exact ⟨R, (Grows.single _ (by simp : s.needs.size ≤ s.needs.size + 1)).trans hg hsize,
        Nat.le_trans hsize hz, rest⟩

/-- One position of a materialization: the cycle check on the translated path, a fresh deferred position read and
    its value materialized on the extended path, or a value materialized on the same path. -/
def positionWith (recp reco : EvalRec) (N : Nested ι recp reco) (vis : List Nat) (x : Result) :
    Step ι (shiftResult ι.site)
      (materializePosition recp.demandNeedRecursive (vis.map ι.site.addr) (shiftResult ι.site x))
      (materializePosition reco.demandNeedRecursive vis x) := by
  cases x with
  | deferred a =>
    cases hc : vis.contains a with
    | true =>
      exact (failure (ι := ι) (f := shiftResult ι.site) Error.demandCycle).congr
        (by simp only [shiftResult, materializePosition, contains_map_addr, hc, ↓reduceIte])
        (by simp only [materializePosition, hc, ↓reduceIte])
    | false =>
      exact Step.congr
        (mp := forcePosition recp.demandNeedRecursive (.deferred (ι.site.addr a)) >>= fun w =>
          materializeVia recp.demandNeedRecursive w ((a :: vis).map ι.site.addr))
        (mo := forcePosition reco.demandNeedRecursive (.deferred a) >>= fun w =>
          materializeVia reco.demandNeedRecursive w (a :: vis))
        (((demandReq (ι := ι) recp reco a).map Prod.fst Prod.fst (g := shiftResult ι.site)
          (fun _ => rfl)).nested.bind (fun w => viaWith recp reco N w (a :: vis)))
        (materializePosition_fresh_inserted ι.site recp.demandNeedRecursive reco.demandNeedRecursive vis a hc).2
        (materializePosition_fresh_inserted ι.site recp.demandNeedRecursive reco.demandNeedRecursive vis a hc).1
  | atom _ | str _ | bool _ | callRef _ | argView _ | listValue _ | sequenceValue _ | pendingList _ =>
    exact viaWith recp reco N _ vis

def positionsLoopWith (recp reco : EvalRec) (N : Nested ι recp reco) (vis : List Nat) :
    (xs acc : List Result) → Step ι (List.map (shiftResult ι.site))
      (List.mapM.loop (materializePosition recp.demandNeedRecursive (vis.map ι.site.addr))
        (xs.map (shiftResult ι.site)) (acc.map (shiftResult ι.site)))
      (List.mapM.loop (materializePosition reco.demandNeedRecursive vis) xs acc)
  | [], acc => unchanged acc.reverse _ (List.map_reverse ..).symm
  | x :: rest, acc =>
    (positionWith recp reco N vis x).bind (fun w => positionsLoopWith recp reco N vis rest (w :: acc))

def verdictStep (r : Result) : Step ι id (LazyList.verdict (shiftResult ι.site r)) (LazyList.verdict r) :=
  Step.congr (mp := LazyList.verdict r) (mo := LazyList.verdict r)
    (by
      unfold LazyList.verdict
      cases r.asBool? with
      | none => exact failure _
      | some b => exact unchanged b b rfl)
    (HeapInsertionBinderExits.verdict_shift ι.site r) rfl

/-- Position discovery of a pending list: each verdict cell demanded (a request), each ACCEPTED position materialized
    on the path — a NESTED DISCOVERY when the position's value is itself lazy. -/
def discoverWith (recp reco : EvalRec) (N : Nested ι recp reco) (vis : List Nat) :
    (cs : List (Nat × Nat)) → Step ι (List.map (shiftResult ι.site))
      (LazyList.discover recp.demandNeedRecursive
        (fun a => materializePosition recp.demandNeedRecursive (vis.map ι.site.addr) (.deferred a))
        none (shiftCandidates ι.site cs))
      (LazyList.discover reco.demandNeedRecursive
        (fun a => materializePosition reco.demandNeedRecursive vis (.deferred a)) none cs)
  | [] => unchanged [] [] rfl
  | (a, v) :: rest => by
    change Step ι _ (LazyList.discover _ _ none ((ι.site.addr a, ι.site.addr v) :: shiftCandidates ι.site rest)) _
    refine (demandReq (ι := ι) recp reco v).bind (fun reply => ?_)
    refine (verdictStep (ι := ι) reply.1).bind (fun accept => ?_)
    cases accept with
    | false => exact discoverWith recp reco N vis rest
    | true =>
      refine (positionWith (ι := ι) recp reco N vis (.deferred a)).bind (fun item => ?_)
      exact (discoverWith recp reco N vis rest).bind (fun tail => unchanged (item :: tail) _ rfl)

/-- The arm's tail on the decoded path: a list's positions, a pending list's discovery, a sequence's items. -/
def tailWith (recp reco : EvalRec) (N : Nested ι recp reco) (vis : List Nat) (v : Result) :
    Step ι (shiftCounted ι.site)
      (materializedTail recp.demandNeedRecursive (vis.map ι.site.addr) (shiftResult ι.site v))
      (materializedTail reco.demandNeedRecursive vis v) := by
  cases v with
  | listValue xs =>
    refine Step.congr (mp := materializedTail recp.demandNeedRecursive (vis.map ι.site.addr)
      (.listValue (xs.map (shiftResult ι.site)))) ?_ (by rw [shiftResult_listValue]) rfl
    exact (positionsLoopWith (ι := ι) recp reco N vis xs []).bind (fun ys =>
      unchanged (f := shiftCounted ι.site) (Result.listValue ys, 1)
        (Result.listValue (ys.map (shiftResult ι.site)), 1) (by rw [shiftCounted, shiftResult_listValue]))
  | sequenceValue xs =>
    refine Step.congr (mp := materializedTail recp.demandNeedRecursive (vis.map ι.site.addr)
      (.sequenceValue (xs.map (shiftResult ι.site)))) ?_ (by rw [shiftResult_sequenceValue]) rfl
    exact (positionsLoopWith (ι := ι) recp reco N vis xs []).bind (fun ys =>
      unchanged (f := shiftCounted ι.site) (Result.sequenceValue ys, Result.valueCount (.sequenceValue ys))
        (Result.sequenceValue (ys.map (shiftResult ι.site)),
          Result.valueCount (.sequenceValue (ys.map (shiftResult ι.site))))
        (by rw [shiftCounted, shiftResult_sequenceValue, ← shiftResult_sequenceValue, valueCount_shift]))
  | pendingList cs =>
    exact (discoverWith (ι := ι) recp reco N vis cs).bind (fun ys =>
      unchanged (f := shiftCounted ι.site) (Result.listValue ys, 1)
        (Result.listValue (ys.map (shiftResult ι.site)), 1) (by rw [shiftCounted, shiftResult_listValue]))
  | atom _ | str _ | bool _ | callRef _ | argView _ | deferred _ =>
    exact unchanged _ _ (by simp [shiftCounted, shiftResult, Result.valueCount])

/-- The source read of an application as a recursive request: a live cell that no record names. -/
def sourceReq (a : Nat) :
    Step ι (shiftCounted ι.site) (evalUnbounded (argumentCall (ι.site.addr a))) (evalUnbounded (argumentCall a)) :=
  request (fun S s => PathsFrame ι S s ∧ a < s.needs.size ∧ NoRecord S a) _ _

/-- The rest of an arm after its path read, its source read a request: the form for a recorded application whose
    source is read elsewhere, and for a born application whose source is a bare position. -/
def restStep (N : Nested ι evalUnbounded evalUnbounded) (a : Nat) (vis : List Nat) :
    Step ι (shiftCounted ι.site) (restArm evalUnbounded (ι.site.addr a) (vis.map ι.site.addr))
      (restArm evalUnbounded a vis) :=
  ((sourceReq a).map Prod.fst Prod.fst (g := shiftResult ι.site) (fun _ => rfl)).bind
    (tailWith evalUnbounded evalUnbounded N vis)

/-- A value that is a bare position (`Result.deferred`). -/
def isBareDeferred : Result → Bool
  | .deferred _ => true
  | _ => false

/-- **ONE LEVEL OF THE CHAIN, DISCHARGED.** Production's VALUE demand of a born application whose nested
    applications are handled by `N`: entry, path read and (for a source that is no bare position) source read are
    proved; what remains are the obligations of its tail at `afterSource` (or of the source request and tail at
    `afterPath`). -/
def Nested.born (N : Nested ι evalUnbounded evalUnbounded) : Nested ι evalUnbounded evalUnbounded where
  needs n w vis K S t :=
    if isBareDeferred w then (restStep N n vis).needs (completeK (n + 2) K) S (afterPath t n vis)
    else (tailWith evalUnbounded evalUnbounded N vis w).needs (completeK (n + 2) K) S (afterSource t n w vis)
  sound s w vis K S _ hf h := by
    apply born_demand_of_rest ι S s w vis K hf
    cases hd : isBareDeferred w
    · rw [hd] at h
      simp only [Bool.false_eq_true, ↓reduceIte] at h
      refine rest_of_tail ι S s w vis _ hf ?_ ((tailWith _ _ N vis w).sound _ _ _ h)
      intro c hc
      subst hc
      simp [isBareDeferred] at hd
    · rw [hd] at h
      simp only [↓reduceIte] at h
      exact (restStep N _ vis).sound _ _ _ h

/-- **THE CHAIN UNROLLED TO DEPTH `k`**: the nested applications of the first `k` nesting levels discharged by
    production itself, the deeper ones requests. -/
def Nested.prod : Nat → Nested ι evalUnbounded evalUnbounded
  | 0 => Nested.opaque evalUnbounded evalUnbounded
  | Nat.succ k => Nested.born (Nested.prod k)

/-- `materializeVia` along production, unrolled to depth `k`. -/
def materializeViaChain (k : Nat) (w : Result) (vis : List Nat) :
    Step ι (shiftResult ι.site)
      (materializeVia (EvalRec.demandNeedRecursive evalUnbounded) (shiftResult ι.site w) (vis.map ι.site.addr))
      (materializeVia (EvalRec.demandNeedRecursive evalUnbounded) w vis) :=
  viaWith evalUnbounded evalUnbounded (Nested.prod k) w vis

/-! ## 8. The chain's theorems -/

/-- **MATERIALIZATION ALONG PRODUCTION.** For every depth `k`, production's `materializeVia` from a production state
    with records `S` and its plan-side state is related once the chain's obligations hold at that entry: every
    application `materializeVia` allocates up to nesting depth `k` — at the top, at a fresh position, at an accepted
    candidate of a NESTED DISCOVERY — is entered and reads its own recorded path first, then its Ready source,
    all proved; the remaining obligations are the FOREIGN replies its tails request (the VALUE demands of positions
    and verdict cells of the materialized values, each of a live cell that no record names), the source read of an
    application whose value is a bare position, and the applications born deeper than `k`. -/
theorem materializeVia_production_at (k : Nat) (w : Result) (vis : List Nat) (K : Result → Domain)
    (S : List PathCell) (s : EvalState) (h : (materializeViaChain (ι := ι) k w vis).needs K S s) :
    ReplyAt ι (shiftResult ι.site)
      (materializeVia (EvalRec.demandNeedRecursive evalUnbounded) (shiftResult ι.site w) (vis.map ι.site.addr))
      (materializeVia (EvalRec.demandNeedRecursive evalUnbounded) w vis) K S s :=
  (materializeViaChain k w vis).sound K S s h

/-- **A BORN APPLICATION'S DEMAND ALONG PRODUCTION**, at depth `k + 1`: from its birth state, given only the
    obligations of its tail (`Nested.born`). -/
theorem born_production_at (k : Nat) (s : EvalState) (w : Result) (vis : List Nat) (K : CountedResult → Domain)
    (S : List PathCell) (hlazy : w.isLazy = true) (hf : PathsFrame ι S s)
    (h : (Nested.prod (ι := ι) (k + 1)).needs s.needs.size w vis K (S ++ [⟨s.needs.size + 1, vis⟩]) (matAlloc s w vis)) :
    ReplyAt ι (shiftCounted ι.site) (EvalRec.demandNeedRecursive evalUnbounded (ι.site.addr (s.needs.size + 2)))
      (EvalRec.demandNeedRecursive evalUnbounded (s.needs.size + 2)) K (S ++ [⟨s.needs.size + 1, vis⟩])
      (matAlloc s w vis) :=
  (Nested.prod (k + 1)).sound s w vis K S hlazy hf h

/-- **`HeapInsertionPrivatePathsAt.materialized_production_at` WITH THE CHAIN.** At a recorded path cell, production's
    application on both sides: the path read proved, the source read a request, and the nested applications of its
    tail discharged to depth `k`. -/
theorem materialized_production_chain (k : Nat) (source : Nat) (r : PathCell) (S : List PathCell) (s : EvalState)
    (hf : PathsFrame ι S s) (hr : r ∈ S)
    (reads : (restStep (Nested.prod (ι := ι) k) source r.visiting).needs (fun _ _ _ => True) S
      (markCompleted s r.cell (.ok (pathValue r.visiting, 1)))) :
    PathSim (fun R t => R = S ∧ t = s) (PathsFrame ι) ι (shiftCounted ι.site)
      (evalUnbounded (shiftCall ι.site (applicationCall source r.cell))) (evalUnbounded (applicationCall source r.cell)) := by
  have h := application_of_rest ι source r S s _ hf hr ((restStep _ source r.visiting).sound _ _ _ reads)
  intro R t ⟨eqR, eqT⟩
  subst R t
  refine ⟨h.1, fun hn => ?_⟩
  obtain ⟨T, hg, hz, hf', eq, _⟩ := h.2 hn
  exact ⟨T, hg, hz, hf', eq⟩

/-! ### Supplying the conditional bridge: the contract shapes -/

/-- **Replies on a domain are the bridge's contract** (`HeapInsertionPrivatePathsBridge.InsertedPathsAt`) over that
    domain, with the records' frame as the exit domain. -/
theorem insertedPathsAt_of_replyAt {α : Type} {D : List PathCell → EvalState → Prop} {ρ : Site → α → α}
    {mp mo : EvalM α} (h : ∀ S s, D S s → ReplyAt ι (ρ ι.site) mp mo (fun _ _ _ => True) S s) :
    HeapInsertionPrivatePathsBridge.InsertedPathsAt D (PathsFrame ι) ι ρ mp mo := by
  intro S s hs
  obtain ⟨hiff, hrun⟩ := h S s hs
  refine ⟨hiff, fun hn => ?_⟩
  obtain ⟨R, hg, -, hf, eq, -⟩ := hrun hn
  exact ⟨R, hg, hf, by rw [eq, PlanAlgorithmBridge.shiftExcept_eq_map]⟩

/-- **Replies on a domain are a simulation over private paths** (`HeapInsertionPrivatePathsBody.PathSim`), the form
    a per-body pass composes. -/
theorem pathSim_of_replyAt {α β : Type} {D : List PathCell → EvalState → Prop} {f : α → β}
    {mp : EvalM β} {mo : EvalM α} (h : ∀ S s, D S s → ReplyAt ι f mp mo (fun _ _ _ => True) S s) :
    PathSim D (PathsFrame ι) ι f mp mo := by
  intro S s hs
  obtain ⟨hiff, hrun⟩ := h S s hs
  refine ⟨hiff, fun hn => ?_⟩
  obtain ⟨R, hg, hz, hf, eq, -⟩ := hrun hn
  exact ⟨R, hg, hz, hf, eq⟩

/-- Every top-level materialization of the evaluator (equality, `atoms`, `contains`, `distinct`, the run result, the
    binder's whole read: `materializeVia` with its default empty path) records an EMPTY path, which no insertion
    translates: over such records the relation is ordinary insertion (`embedPaths` is `embed`). Only applications
    born inside an arm, at a position it reads, carry numbers. -/
theorem embedPaths_eq_embed_of_empty (ι : Insertion) (S : List PathCell) (s : EvalState) (hS : PathCells S s)
    (hempty : ∀ r ∈ S, r.visiting = []) : embedPaths ι S s = embed ι s :=
  embedPaths_eq_embed_of_unmoved ι S s hS (fun r hr x hx => by rw [hempty r hr] at hx; cases hx)

end Chain

section Bridge

open KatLang.PlanAlgorithmBridge KatLang.PlanRouteBridge

/-- **THE CONDITIONAL BRIDGE FROM STATE-LOCAL REPLIES.** `HeapInsertionPrivatePathsBridge.algorithm_core_bridge_paths`
    with the frame of the flight as its record domain and its two contracts in the form this module delivers: the
    receiver read's reply from every entry of `E` (no record yet), and the tail's reply from every admissible tail
    entry whose records the frame holds. Every other premise is the former bridge's, unchanged; nothing is assumed
    about host inputs beyond the replies themselves. Final records have addresses at or above the flight's
    heap size and hold their paths. An allocation history requires the bridge's separate history premises. -/
theorem algorithm_core_bridge_of_replies (E : EvalState → Prop) (a : Nat) (shape : NeedPlan.CallShape)
    (receiver fallback : Expr) (x : EvalState) (ca : NeedCell)
    (hedge : shape.callee = .dotMember receiver "Algorithm" fallback none) (hnp : ∀ p, receiver ≠ .param p)
    (ha : x.needs[a]? = some ca) (hshape : NeedPlan.ofSuspension? ca.suspension = some shape)
    (hroute : ca.route = some .algorithm) (hnone : ca.callee = none)
    (hinv : Inv x) (hE : E x)
    (rread : ∀ s, E s → ReplyAt (planInsertion x.needs.size a shape.callee shape.caller shape.values .evaluating)
      (shiftResult ⟨x.needs.size, 2⟩) (invocationReceiverValue receiver shape.caller shape.values)
      (invocationReceiverValue receiver shape.caller shape.values) (fun _ _ _ => True) [] s)
    (kread : KeepsOn E (Unrecorded a) (invocationReceiverValue receiver shape.caller shape.values))
    (hentry : ∀ v t, After E (invocationReceiverValue receiver shape.caller shape.values) v t → PlanCallees t)
    (rtail : ∀ v S t, After E (invocationReceiverValue receiver shape.caller shape.values) v t →
      PathsFrame (planInsertion x.needs.size a shape.callee shape.caller shape.values .evaluating) S t →
      ReplyAt (planInsertion x.needs.size a shape.callee shape.caller shape.values
          (.completed (receiverMemo ⟨x.needs.size, 2⟩ (.ok v))))
        (shiftCounted ⟨x.needs.size, 2⟩)
        (algorithmOfValue (shiftResult ⟨x.needs.size, 2⟩ v) (some shape.args) shape.caller shape.values)
        (algorithmOfValue v (some shape.args) shape.caller shape.values) (fun _ _ _ => True) S t)
    (ktail : ∀ v, KeepsOn (After E (invocationReceiverValue receiver shape.caller shape.values) v) (Unrecorded a)
      (algorithmOfValue v (some shape.args) shape.caller shape.values))
    (hcomp : ProductionCompletes
      (algorithmProduction shape.ctxMsg receiver shape.args shape.caller shape.values) x) :
    ∃ S, Grows x.needs.size [] S ∧
      PathsFrame (planInsertion x.needs.size a shape.callee shape.caller shape.values .evaluating) S
        ((algorithmProduction shape.ctxMsg receiver shape.args shape.caller shape.values).runState x).2 ∧
      BridgedPaths (finalInsertion x a shape receiver) S
        ((ordinaryCall productionPlanRoute a shape .algorithm).runState x)
        ((algorithmProduction shape.ctxMsg receiver shape.args shape.caller shape.values).runState x) :=
  HeapInsertionPrivatePathsBridge.algorithm_core_bridge_paths E
    (PathsFrame (planInsertion x.needs.size a shape.callee shape.caller shape.values .evaluating))
    (fun _ _ h => h.2) a shape receiver fallback x ca hedge hnp ha hshape hroute hnone hinv hE
    (insertedPathsAt_of_replyAt (fun S s h => by obtain ⟨rfl, hs⟩ := h; exact rread s hs))
    kread hentry
    (fun v => insertedPathsAt_of_replyAt (fun S t h => rtail v S t h.1 h.2))
    ktail hcomp

end Bridge

/-! ## 9. The uses of a born path along the actual production run -/

/-- **WHICH DEMAND OBSERVES A BORN PATH, along the actual production run.** Production's VALUE demand of the
    application `materializeVia` has just allocated is, exactly: its own evaluating mark (the only write), the read of
    its path argument — its FIRST request, answered with the recorded numbers, completing the path cell — and then the
    rest of the arm (the source read and the tail), nested twice and re-counted, stored at the application. An
    incomplete rest leaves the demand incomplete at its entry state. Any heap, any source value, any path. -/
theorem production_born_run (s : EvalState) (w : Result) (vis : List Nat) :
    (evalUnbounded (.demandNeedRecursive (s.needs.size + 2))).runState (matAlloc s w vis) =
      (let r := (reCountValueBoundary <$> withNestedMissingOutput (withNestedMissingOutput
        (restArm evalUnbounded s.needs.size vis))).runState (afterPath (matAlloc s w vis) s.needs.size vis)
       if r.1.isIncomplete then (.error .fuelExhausted, matAlloc s w vis)
       else (r.1, markCompleted r.2 (s.needs.size + 2) r.1)) := by
  obtain ⟨-, hpath, happ⟩ := matAlloc_cells s w vis
  have hpath1 : (markEvaluating (matAlloc s w vis) (s.needs.size + 2)).needs[s.needs.size + 1]? =
      some { suspension := .ready (pathValue vis, 1) } := by
    rw [markEvaluating_eq, writeState_get_ne _ _ (by omega), hpath]
  obtain ⟨-, hread⟩ := readyRead_production _ _ _ (pathValue vis, 1) hpath1 rfl rfl (fun d h => by cases h)
  have harm := arm_run evalUnbounded s.needs.size (s.needs.size + 1) vis _ _ 1 hread
  have hdisp : (evalUnbounded (dispatchCall s.needs.size (s.needs.size + 1))).runState
      (markEvaluating (matAlloc s w vis) (s.needs.size + 2)) =
      if ((withNestedMissingOutput (restArm evalUnbounded s.needs.size vis)).runState
          (afterPath (matAlloc s w vis) s.needs.size vis)).1.isIncomplete
      then (.error .fuelExhausted, markEvaluating (matAlloc s w vis) (s.needs.size + 2))
      else (withNestedMissingOutput (restArm evalUnbounded s.needs.size vis)).runState
          (afterPath (matAlloc s w vis) s.needs.size vis) := by
    rw [production_dispatch, production_eq_step_or_entry, harm]
    rfl
  have hbody : (evalStep evalUnbounded (.demandNeedRecursive (s.needs.size + 2))).runState (matAlloc s w vis) =
      finishAt (s.needs.size + 2) ((reCountValueBoundary <$> withNestedMissingOutput
        (evalUnbounded (dispatchCall s.needs.size (s.needs.size + 1)))).runState
          (markEvaluating (matAlloc s w vis) (s.needs.size + 2))) := by
    rw [evalStep_demandNeedRecursive, step_suspended_run _ _ _ _ _ _ happ rfl]
    rfl
  rw [production_eq_step_or_entry, hbody, map_run,
    FiniteLoop.nested_run (m := evalUnbounded (dispatchCall s.needs.size (s.needs.size + 1))), hdisp,
    map_run (m := withNestedMissingOutput (withNestedMissingOutput (restArm evalUnbounded s.needs.size vis))),
    FiniteLoop.nested_run (m := withNestedMissingOutput (restArm evalUnbounded s.needs.size vis))]
  generalize (withNestedMissingOutput (restArm evalUnbounded s.needs.size vis)).runState
    (afterPath (matAlloc s w vis) s.needs.size vis) = X
  rcases X with ⟨o, u⟩
  cases o with
  | ok a => rfl
  | error e =>
    by_cases he : e = .fuelExhausted
    · subst he; rfl
    · have hn : e.nestMissingOutput ≠ .fuelExhausted := FiniteLoop.nest_ne_fuel e he
      have hi : (Except.error e : Except Error CountedResult).isIncomplete = false :=
        HeapInsertionBinderExits.isIncomplete_eq_false (fun h => he (by injection h))
      have hi' : (Except.error e.nestMissingOutput : Except Error CountedResult).isIncomplete = false :=
        HeapInsertionBinderExits.isIncomplete_eq_false (fun h => hn (by injection h))
      simp only [hi, hi', Bool.false_eq_true, ↓reduceIte, finishAt]

/-! ## 10. Private at its uses -/

/-- `matAlloc_private`'s description of a state `u` around the triple born at heap size `s.needs.size` over the
    source `w`: every cell but the application names only addresses of the heap that ends with the source cell (so
    none names the path cell), the application is the internal materializer over source and path in VALUE state
    `st`, and every activation, cached value and alias cell names only such addresses. -/
def BornPrivate (s : EvalState) (w : Result) (u : EvalState) (st : NeedState) : Prop :=
  (∀ i c, u.needs[i]? = some c → i ≠ s.needs.size + 2 →
      CellV (s.needs.push { suspension := .ready (w, Result.valueCount w) }) c) ∧
    u.needs[s.needs.size + 2]? = some { suspension := matSusp s.needs.size (s.needs.size + 1), state := st } ∧
    (∀ (i : Nat) (act : ParameterActivation), u.lexicalActivations[i]? = some act →
      ActV (s.needs.push { suspension := .ready (w, Result.valueCount w) }) act) ∧
    (∀ p ∈ u.zeroArgPropertyCache, CRV (s.needs.push { suspension := .ready (w, Result.valueCount w) }) p.2) ∧
    (∀ p ∈ u.aliasCells, p.2 < s.needs.size + 1)

theorem cellV_withState {h : Array NeedCell} {c : NeedCell} (hc : CellV h c) {st : NeedState}
    (hs : AddressInvariant.StateV h st) : CellV h { c with state := st } :=
  ⟨hc.susp, hs, hc.plan, hc.callee, hc.receiver⟩

/-- A state write keeps the description, at any cell but the application (with a described state), and at the
    application (with its new state). -/
theorem BornPrivate.write {s : EvalState} {w : Result} {u : EvalState} {st : NeedState} (h : BornPrivate s w u st)
    (a : Nat) (st' : NeedState)
    (hs : a ≠ s.needs.size + 2 → AddressInvariant.StateV (s.needs.push { suspension := .ready (w, Result.valueCount w) }) st') :
    BornPrivate s w (writeState u a st') (if a = s.needs.size + 2 then st' else st) := by
  obtain ⟨hc, happ, hact, hcache, halias⟩ := h
  refine ⟨?_, ?_, hact, hcache, halias⟩
  · intro i c hi hne
    by_cases hia : a = i
    · subst hia
      rw [writeState_get_self] at hi
      cases hu : u.needs[a]? with
      | none => rw [hu] at hi; cases hi
      | some c0 =>
        rw [hu, Option.map_some, Option.some.injEq] at hi
        subst hi
        exact cellV_withState (hc a c0 hu hne) (hs hne)
    · rw [writeState_get_ne u st' hia] at hi
      exact hc i c hi hne
  · by_cases hia : a = s.needs.size + 2
    · subst hia
      rw [writeState_get_self, happ, Option.map_some, ite_eq_left rfl]
    · rw [writeState_get_ne u st' hia, happ, ite_eq_right hia]

/-- **PRIVATE AT ITS USES** (`matAlloc_private`, extended along `production_born_run`). From a state with the
    whole-evaluator address invariant and a source inside its heap, the description holds at birth, at the ENTRY of
    the observing demand (the application evaluating: where the path read starts), after the path READ (the path
    cell completed with its own numbers) and at `afterSource`. The latter state is the actual tail entry for
    a non-deferred source (`rest_of_tail`). A bare deferred source can itself issue another demand. -/
theorem private_at_uses (s : EvalState) (w : Result) (vis : List Nat) (hinv : Inv s) (hv : RV s.needs w) :
    BornPrivate s w (matAlloc s w vis) .suspended ∧
      BornPrivate s w (markEvaluating (matAlloc s w vis) (s.needs.size + 2)) .evaluating ∧
      BornPrivate s w (afterPath (matAlloc s w vis) s.needs.size vis) .evaluating ∧
      BornPrivate s w (afterSource (matAlloc s w vis) s.needs.size w vis) .evaluating := by
  obtain ⟨hc, happ, -, hact, hcache, halias⟩ := matAlloc_private s w vis hinv hv
  have g : s.needs.size ≤ (s.needs.push ({ suspension := .ready (w, Result.valueCount w) } : NeedCell)).size := by
    rw [Array.size_push]; omega
  have h0 : BornPrivate s w (matAlloc s w vis) .suspended := ⟨hc, happ, hact, hcache, halias⟩
  have h1 := h0.write (s.needs.size + 2) .evaluating (fun h => absurd rfl h)
  rw [ite_eq_left rfl] at h1
  have h2 := h1.write (s.needs.size + 1) (.completed (.ok (pathValue vis, 1)))
    (fun _ => fun a m => absurd m (pathValue_mentions vis a))
  rw [ite_eq_right (by omega)] at h2
  have h3 := h2.write s.needs.size (.completed (.ok (w, Result.valueCount w))) (fun _ => RV.mono g hv)
  rw [ite_eq_right (by omega)] at h3
  exact ⟨h0, h1, h2, h3⟩

end KatLang.HeapInsertionPrivatePathsRun
