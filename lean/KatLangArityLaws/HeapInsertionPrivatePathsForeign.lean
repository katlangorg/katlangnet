import KatLangArityLaws.HeapInsertionPrivatePathsReplies
import KatLangArityLaws.HeapInsertionPrivatePathsConsumer

open KatLang KatLang.CallPlan KatLang.EvaluatorCore KatLang.HeapInsertion KatLang.HeapInsertionPrivatePaths
open KatLang.HeapInsertionPrivatePathsBody KatLang.HeapInsertionPrivatePathsAt KatLang.HeapInsertionPrivatePathsRun
open KatLang.HeapInsertionPrivatePathsReplies
open KatLang.AddressInvariant (Inv RV Mentions)
open KatLang.RecursiveMapWholeRead (matAlloc matSusp pathValue suppliedArg markEvaluating markCompleted
  materializeVia_lazy_run)

/-!
# Private paths at the foreign replies the chain reaches (E-18.11)

`HeapInsertionPrivatePathsReplies` reduces each FOREIGN reply of the materializer chain (`demandReq`, `sourceReq`) to
three residual hypotheses: it adds no record, its exit keeps the records `Hidden`, its answer names no record. This
module states those facts for the replies the chain actually reaches, lets a reply give birth to records when every
birth is an allocation of the run history, and carries the history through `Nested.prod`.

* § 1 ONLY TRACKED BIRTHS. `recordsOf` lists the records a history's allocation events give birth to. A run history
  holds exactly those records (`history_records_eq`), and every allocation event of it carries
  `RunHistory.allocate`'s premises (`history_allocation_premises`). Between a history and an extension of it, the
  records grow by exactly the extension's allocations, each with those premises (`tracked_births`).
* § 2 TRACKED REPLIES (`TrackedReply`): from EVERY run history that reaches the entry, the reply ends in an
  extension of that history. So the prior events are preserved, the exit's records are hidden and hold their
  installed triples, and the only births are the extension's allocations (`TrackedReply.births`). The former residual
  (no new record) is the birth-free case (`trackedReply_of_residual`). E-24 (viii)'s pass adds its invariant and the
  answer's validity at every exit, births included (`trackedReply_sound`, `demand_trackedReply_sound`).
* § 3 THE VALUE DEMAND SHELL AT A REACHED CELL, over `embedPaths`. For a live cell that no record names
  (`NoRecord`) and that is no record's application (`NoApplication`), from every run history: a completed cell answers
  its memo, hidden by `Hidden` (`demand_completed_tracked`); an evaluating cell is the cycle
  (`demand_evaluating_tracked`); a suspended cell enters, runs its suspension's body and completes
  (`demand_suspended_tracked`), and the body of a Ready value is the value, again hidden by `Hidden`
  (`demand_ready_tracked`). The body of a Ready BARE POSITION is that position's own VALUE demand
  (`demand_position_tracked`). Every other suspension's body (an expression, a collector, a deferred application) is
  the exact outstanding FOREIGN BODY. `DemandOwes` collects what each case still owes, and `demand_reached_tracked`
  discharges the rest. `NoApplication` cannot be dropped: `Hidden` lets an application's memo name its own path
  (`HeapInsertionPrivatePathsForeignGuards.memo_names_record`).
* § 4 THE SOURCE READ. A supplied argument's VALUE read is one production level over its cell's VALUE demand
  (`source_of_demand`). At a born application whose source is a bare position, `sourceReq` is that position's VALUE
  demand from the state where the source cell is evaluating (`sourceReq_born_position`).
* § 5 THE PLAIN LEAVES. A tracked reply discharges the corresponding leaf of the untracked chain
  (`demandReq_needs_of_tracked`, `sourceReq_needs_of_tracked`). With fixed paths at their exits, tracked VALUE replies
  also supply the binder's VALUE answers in `consumer_after_bind_paths_of_tracked_demands`. It applies the landed
  `consumer_after_bind_paths` composition for `contains` and `distinct`, whose `DemandsUnrecorded` premise still
  governs the consumer's recursive demand bodies.
* § 6 THE TRACKED CHAIN. `StepIn X` is the step kit whose replies keep the exit domain `X`; a continuation's
  obligations are asked only at exits in `X`, so a leaf may use `X` at its own entry. `NestedT` is a born
  application's VALUE demand over `Tracked entry prior`, sound from a tracked state BEFORE the birth whose allocation
  has `RunHistory.allocate`'s premises: the allocation is an event of the history it is handed. `NestedT.prod` mirrors
  `Nested.prod`: the first `k` nesting levels are discharged by production, their allocations, entries, path and
  source reads and completions all events of the history; a deeper birth owes a tracked reply with a private answer
  from its birth state (`NestedT.opaque`). So `materializeVia` along production keeps the history
  (`materializeVia_tracked_at`), and so
  does a born application's demand (`born_tracked_at`). What remains is the foreign leaves (`demandReqT`,
  `sourceReqT`), each from an entry in the tracked domain and with a private answer, and the births deeper than `k`.
* § 7 A PRODUCTION RECEIVER AND TAIL BRIDGE: the `.Algorithm` bridge on a comparison receiver over the tracked domain
  (`algorithm_core_bridge_comparison_tracked`). The receiver read is the tracked comparison receiver
  (`comparisonReceiverT`), whose births (the top-level materializations of `==` and `!=` and the nested births up to
  depth `k`) are events of the history; the refused tail keeps every history (`refused_tail_tracked`). `kread` and
  `hentry` use the comparison bridge's shared frame and `PlanCallees` lemmas. The final records have
  their history from the flight, are hidden and keep their installed triples.

The heap order alone still gives no privacy (`HeapInsertionPrivatePathsRepliesGuards.TrackedBirth.extension_unhides`):
every step of a tracked reply keeps the records hidden by its own proof.
-/

namespace KatLang.HeapInsertionPrivatePathsForeign

/-! ## 1. Only tracked births -/

/-- The record an event gives birth to. -/
def recordOf : RunEvent → List PathCell
  | .allocate before _ visiting => [⟨before.needs.size + 1, visiting⟩]
  | .step => []

/-- The records a list of events gives birth to, oldest first (the events are in reverse execution order). -/
def recordsOf : List RunEvent → List PathCell
  | [] => []
  | e :: es => recordsOf es ++ recordOf e

theorem recordsOf_append (more past : List RunEvent) :
    recordsOf (more ++ past) = recordsOf past ++ recordsOf more := by
  induction more with
  | nil => simp only [List.nil_append, recordsOf, List.append_nil]
  | cons e more ih => simp only [List.cons_append, recordsOf, ih, List.append_assoc]

/-- **A run history holds exactly the records its allocations give birth to.** -/
theorem history_records_eq {entry : EvalState} {events : List RunEvent} {S : List PathCell} {s : EvalState}
    (h : RunHistory entry events S s) : S = recordsOf events := by
  induction h with
  | start => rfl
  | allocate past v visiting _ _ _ _ ih => rw [ih]; rfl
  | step past _ _ ih => rw [ih]; simp only [recordsOf, recordOf, List.append_nil]

/-- **Every allocation event of a run history carries `RunHistory.allocate`'s premises**. The pre-allocation
    state has E-5's invariant and the source is lazy, address-valid and private in that history's earlier records. -/
theorem history_allocation_premises {entry : EvalState} {events : List RunEvent} {S : List PathCell}
    {s : EvalState} (h : RunHistory entry events S s) {before : EvalState} {v : Result} {visiting : List Nat}
    (hm : RunEvent.allocate before v visiting ∈ events) :
    v.isLazy = true ∧ Inv before ∧ RV before.needs v ∧
      ∃ later earlier, events = later ++ .allocate before v visiting :: earlier ∧
        RunHistory entry earlier (recordsOf earlier) before ∧ ValuePrivate (recordsOf earlier) v := by
  induction h with
  | start => exact absurd hm List.not_mem_nil
  | allocate past w vis lazyValue inv valid privateSource ih =>
    rcases List.mem_cons.1 hm with e | hm
    · injection e with e1 e2 e3
      subst e1 e2 e3
      have hrecords := history_records_eq past
      exact ⟨lazyValue, inv, valid, [], _, rfl, hrecords ▸ past, hrecords ▸ privateSource⟩
    · obtain ⟨hl, hi, hv, later, earlier, he, hh, hp⟩ := ih hm
      exact ⟨hl, hi, hv, _ :: later, earlier, congrArg (_ :: ·) he, hh, hp⟩
  | step past _ _ ih =>
    rcases List.mem_cons.1 hm with e | hm
    · cases e
    · obtain ⟨hl, hi, hv, later, earlier, he, hh, hp⟩ := ih hm
      exact ⟨hl, hi, hv, .step :: later, earlier, congrArg (.step :: ·) he, hh, hp⟩

theorem mem_recordsOf {r : PathCell} {events : List RunEvent} (h : r ∈ recordsOf events) :
    ∃ before v, RunEvent.allocate before v r.visiting ∈ events ∧ r.cell = before.needs.size + 1 := by
  induction events with
  | nil => exact absurd h List.not_mem_nil
  | cons e es ih =>
    rcases List.mem_append.1 h with h | h
    · obtain ⟨b, v, hm, hc⟩ := ih h
      exact ⟨b, v, List.mem_cons_of_mem _ hm, hc⟩
    · cases e with
      | allocate before v visiting =>
        obtain rfl := List.mem_singleton.1 h
        exact ⟨before, v, List.mem_cons_self, rfl⟩
      | step => exact absurd h List.not_mem_nil

/-- **ONLY TRACKED BIRTHS.** Between a run history at `s` with records `S` and an extension of it at `t` with records
    `R`, the records grow by exactly those the new events give birth to, each by its own allocation event, with that
    allocation's premises. -/
theorem tracked_births {entry : EvalState} {past more : List RunEvent} {S R : List PathCell} {s t : EvalState}
    (hs : RunHistory entry past S s) (ht : RunHistory entry (more ++ past) R t) :
    R = S ++ recordsOf more ∧ ∀ r ∈ recordsOf more, ∃ before v, RunEvent.allocate before v r.visiting ∈ more ∧
      r.cell = before.needs.size + 1 ∧ v.isLazy = true ∧ Inv before ∧ RV before.needs v ∧
        ∃ later earlier, more ++ past = later ++ .allocate before v r.visiting :: earlier ∧
          RunHistory entry earlier (recordsOf earlier) before ∧ ValuePrivate (recordsOf earlier) v := by
  refine ⟨by rw [history_records_eq ht, history_records_eq hs, recordsOf_append], fun r hr => ?_⟩
  obtain ⟨before, v, hm, hc⟩ := mem_recordsOf hr
  exact ⟨before, v, hm, hc, history_allocation_premises ht (List.mem_append_left _ hm)⟩

/-! ## 2. Replies that extend every incoming history -/

section TrackedReplies

variable {ι : Insertion} {entry : EvalState}

/-- **A TRACKED REPLY.** From every run history from `entry` that reaches the entry `(S, s)`, the reply's completed
    exits extend THAT history (`Tracked entry past`). -/
def TrackedReply {α β : Type} (entry : EvalState) (ι : Insertion) (f : α → β) (mp : EvalM β) (mo : EvalM α)
    (K : α → Domain) (S : List PathCell) (s : EvalState) : Prop :=
  ∀ past, RunHistory entry past S s → ReplyIn (Tracked entry past) ι f mp mo K S s

theorem TrackedReply.tracked {α β : Type} {prior : List RunEvent} {f : α → β} {mp : EvalM β} {mo : EvalM α}
    {K : α → Domain} {S : List PathCell} {s : EvalState} (h : TrackedReply entry ι f mp mo K S s)
    (htr : Tracked entry prior S s) : ReplyIn (Tracked entry prior) ι f mp mo K S s :=
  replyIn_extends_history htr h

theorem TrackedReply.replyAt {α β : Type} {past : List RunEvent} {f : α → β} {mp : EvalM β} {mo : EvalM α}
    {K : α → Domain} {S : List PathCell} {s : EvalState} (h : TrackedReply entry ι f mp mo K S s)
    (hp : RunHistory entry past S s) : ReplyAt ι f mp mo K S s :=
  (h past hp).replyAt

/-- **AT EVERY COMPLETED EXIT OF A TRACKED REPLY** the history is extended, the old and new records are hidden and
    installed, and each new birth has its allocation premises. A successful answer meets the continuation. -/
theorem TrackedReply.births {α β : Type} {past : List RunEvent} {f : α → β} {mp : EvalM β} {mo : EvalM α}
    {K : α → Domain} {S : List PathCell} {s : EvalState} (h : TrackedReply entry ι f mp mo K S s)
    (hp : RunHistory entry past S s) (hn : (mo.runState s).1 ≠ .incomplete) :
    ∃ R more, RunHistory entry (more ++ past) R (mo.runState s).2 ∧ R = S ++ recordsOf more ∧
      Hidden R (mo.runState s).2 ∧ (∀ r ∈ R, Installed (mo.runState s).2 r) ∧
      (∀ r ∈ recordsOf more, ∃ before v,
        RunEvent.allocate before v r.visiting ∈ more ∧ r.cell = before.needs.size + 1 ∧ v.isLazy = true ∧
          Inv before ∧ RV before.needs v ∧ ∃ later earlier,
            more ++ past = later ++ .allocate before v r.visiting :: earlier ∧
              RunHistory entry earlier (recordsOf earlier) before ∧ ValuePrivate (recordsOf earlier) v) ∧
      ∀ a, (mo.runState s).1 = .ok a → K a R (mo.runState s).2 := by
  obtain ⟨R, -, -, -, ⟨more, ht⟩, -, hk⟩ := (h past hp).2 hn
  obtain ⟨hR, hb⟩ := tracked_births hp ht
  exact ⟨R, more, ht, hR, ht.hidden, ht.installed, hb, hk⟩

/-- **THE FORMER RESIDUAL IS A TRACKED REPLY WITHOUT BIRTHS** (`replyIn_tracked_of_sound`, from every history). -/
theorem trackedReply_of_residual {f : CountedResult → CountedResult} {mp mo : EvalM CountedResult}
    {pre : Array NeedCell → Prop} {K : CountedResult → Domain} {S : List PathCell} {s : EvalState}
    (hsound : VerdictProvenance.SoundOver VerdictProvenance.Inv pre mo (fun r h => VerdictProvenance.CRV h r))
    (hinv : VerdictProvenance.Inv s) (hpre : pre s.needs)
    (h : ReplyIn (fun R t => R = S ∧ Hidden R t) ι f mp mo (fun v R t => ValuePrivate R v.1 ∧ K v R t) S s) :
    TrackedReply entry ι f mp mo
      (fun v R t => VerdictProvenance.Inv t ∧ RV t.needs v.1 ∧ ValuePrivate R v.1 ∧ K v R t) S s :=
  fun _ hp => replyIn_tracked_of_sound hsound hinv hpre ⟨[], hp⟩ h

/-- **E-24 (viii)'s pass over a tracked reply, births included.** A production computation the pass covers adds its
    invariant and the answer's validity at every successful exit. -/
theorem trackedReply_sound {f : CountedResult → CountedResult} {mp mo : EvalM CountedResult}
    {pre : Array NeedCell → Prop} {K : CountedResult → Domain} {S : List PathCell} {s : EvalState}
    (hsound : VerdictProvenance.SoundOver VerdictProvenance.Inv pre mo (fun r h => VerdictProvenance.CRV h r))
    (hinv : VerdictProvenance.Inv s) (hpre : pre s.needs)
    (h : TrackedReply entry ι f mp mo (fun v R t => ValuePrivate R v.1 ∧ K v R t) S s) :
    TrackedReply entry ι f mp mo
      (fun v R t => VerdictProvenance.Inv t ∧ RV t.needs v.1 ∧ ValuePrivate R v.1 ∧ K v R t) S s := by
  intro past hp
  obtain ⟨hinvT, -, hpost⟩ := hsound s hinv hpre
  obtain ⟨hiff, hrun⟩ := h past hp
  refine ⟨hiff, fun hn => ?_⟩
  obtain ⟨R, hg, hz, hf, hx, heq, hk⟩ := hrun hn
  exact ⟨R, hg, hz, hf, hx, heq, fun v hv => ⟨hinvT, rv_of_vp (hpost v hv), (hk v hv).1, (hk v hv).2⟩⟩

/-- The pass at a cell's VALUE demand: the continuation that `Tracked.allocate` needs to materialize the answer. -/
theorem demand_trackedReply_sound (a : Nat) {K : CountedResult → Domain} {S : List PathCell} {s : EvalState}
    (hinv : VerdictProvenance.Inv s)
    (h : TrackedReply entry ι (shiftCounted ι.site) (EvalRec.demandNeedRecursive evalUnbounded (ι.site.addr a))
      (EvalRec.demandNeedRecursive evalUnbounded a) (fun v R t => ValuePrivate R v.1 ∧ K v R t) S s) :
    TrackedReply entry ι (shiftCounted ι.site) (EvalRec.demandNeedRecursive evalUnbounded (ι.site.addr a))
      (EvalRec.demandNeedRecursive evalUnbounded a)
      (fun v R t => VerdictProvenance.Inv t ∧ RV t.needs v.1 ∧ ValuePrivate R v.1 ∧ K v R t) S s :=
  trackedReply_sound (pre := fun _ => True) (VerdictProvenance.production_sound_all (.demandNeedRecursive a)) hinv
    trivial h

/-- A reply whose two runs are known exactly. -/
theorem replyIn_exact {α β : Type} {X : Domain} {f : α → β} {mp : EvalM β} {mo : EvalM α} {K : α → Domain}
    {S : List PathCell} {s : EvalState} (o : EvalOutcome α) (R : List PathCell) (t : EvalState)
    (ho : mo.runState s = (o, t)) (hp : mp.runState (embedPaths ι S s) = (EvalOutcome.map f o, embedPaths ι R t))
    (hg : Grows s.needs.size S R) (hz : s.needs.size ≤ t.needs.size) (hf : PathsFrame ι R t) (hx : X R t)
    (hk : ∀ a, o = .ok a → K a R t) : ReplyIn X ι f mp mo K S s := by
  unfold ReplyIn
  rw [ho, hp]
  refine ⟨?_, fun _ => ⟨R, hg, hz, hf, hx, rfl, hk⟩⟩
  cases o with
  | ok a => exact ⟨nofun, nofun⟩
  | error e => exact HeapInsertionBinderExits.error_fuel_iff (α := β) (β := α) e
  | incomplete => exact ⟨fun _ => rfl, fun _ => rfl⟩

end TrackedReplies

/-! ## 3. The VALUE demand shell at a reached cell -/

/-- A cell that is no record's APPLICATION (the cell after its path). `Hidden` lets only that cell name the path. -/
def NoApplication (S : List PathCell) (a : Nat) : Prop := ∀ r ∈ S, a ≠ r.cell + 1

theorem hidden_cell {S : List PathCell} {t : EvalState} (h : Hidden S t) {a : Nat} {c : NeedCell}
    (hc : t.needs[a]? = some c) (hno : NoApplication S a) : ∀ r ∈ S, ¬ CellNames r.cell c :=
  fun r hr hn => hno r hr ((h r hr).1 a c hc hn)

/-- A hidden state's memo at a cell that is no application names no record. -/
theorem hidden_completed_private {S : List PathCell} {t : EvalState} (h : Hidden S t) {a : Nat} {c : NeedCell}
    (hc : t.needs[a]? = some c) (hno : NoApplication S a) {v : CountedResult}
    (hst : c.state = .completed (.ok v)) : ValuePrivate S v.1 :=
  fun r hr m => hidden_cell h hc hno r hr (Or.inr (Or.inl (by rw [hst]; exact m)))

/-- A hidden state's Ready value at a cell that is no application names no record. -/
theorem hidden_ready_private {S : List PathCell} {t : EvalState} (h : Hidden S t) {a : Nat} {c : NeedCell}
    (hc : t.needs[a]? = some c) (hno : NoApplication S a) {v : CountedResult}
    (hsusp : c.suspension = .ready v) : ValuePrivate S v.1 :=
  fun r hr m => hidden_cell h hc hno r hr (Or.inl (by rw [hsusp]; exact m))

section Shell

variable {ι : Insertion} {entry : EvalState}

/-- A cell that no record names, on the plan side: its embedded cell at the shifted address. -/
theorem embedPaths_cell {S : List PathCell} {s : EvalState} (hb : ι.base ≤ s.needs.size) {a : Nat} {c : NeedCell}
    (hc : s.needs[a]? = some c) (hno : NoRecord S a) :
    (embedPaths ι S s).needs[ι.site.addr a]? = some (embedCell ι a c) := by
  rw [embedPaths_shifted ι S s hb, hc, Option.map_some, retargetAt_of_none (recordAt?_none_of_noRecord hno)]

/-- The body a suspended cell's VALUE demand runs on its suspension, along production. -/
abbrev bodyAt (a : Nat) (susp : NeedSuspension) : EvalM CountedResult :=
  NeedDemand.suspendedValue (EvalRec.evalSuppliedAt evalUnbounded a) (EvalRec.planRoute evalUnbounded)
    (EvalRec.demandNeedRecursive evalUnbounded) a susp

/-- **A COMPLETED CELL** answers its memo on both sides and changes nothing. -/
theorem demand_completed_tracked {a : Nat} {c : NeedCell} {o : Except Error CountedResult}
    {K : CountedResult → Domain} {S : List PathCell} {s : EvalState} (hf : PathsFrame ι S s)
    (hc : s.needs[a]? = some c) (hst : c.state = .completed o) (hno : NoRecord S a)
    (hpriv : ∀ v, o = .ok v → ValuePrivate S v.1) (hk : ∀ v, o = .ok v → K v S s) :
    TrackedReply entry ι (shiftCounted ι.site) (EvalRec.demandNeedRecursive evalUnbounded (ι.site.addr a))
      (EvalRec.demandNeedRecursive evalUnbounded a) (fun v R t => ValuePrivate R v.1 ∧ K v R t) S s := by
  intro past hp
  have hb : ι.base ≤ s.needs.size := hf.1.2.1
  refine replyIn_production (c := .demandNeedRecursive a) (c' := .demandNeedRecursive (ι.site.addr a)) ?_
  refine replyIn_exact (.ofExcept o) S s ?_ ?_ (Grows.refl _ _) (Nat.le_refl _) hf ⟨[], hp⟩
    (fun v hv => ⟨hpriv v (EvalOutcome.ofExcept_eq_ok.1 hv), hk v (EvalOutcome.ofExcept_eq_ok.1 hv)⟩)
  · rw [evalStep_demandNeedRecursive]
    exact NeedControl.Memo.completed_sticky _ _ _ a s c o hc hst
  · rw [evalStep_demandNeedRecursive, NeedControl.Memo.completed_sticky _ _ _ _ _ (embedCell ι a c)
      (shiftExcept (shiftCounted ι.site) o) (embedPaths_cell hb hc hno)
      (by rw [PlanAlgorithmBridge.embedCell_state, hst]; rfl), PlanAlgorithmBridge.shiftExcept_eq_map, HeapInsertionPrivatePathsRun.map_ofExcept]

/-- **AN EVALUATING CELL** is the cycle on both sides and changes nothing. -/
theorem demand_evaluating_tracked {a : Nat} {c : NeedCell} {K : CountedResult → Domain} {S : List PathCell}
    {s : EvalState} (hf : PathsFrame ι S s) (hc : s.needs[a]? = some c) (hst : c.state = .evaluating)
    (hno : NoRecord S a) :
    TrackedReply entry ι (shiftCounted ι.site) (EvalRec.demandNeedRecursive evalUnbounded (ι.site.addr a))
      (EvalRec.demandNeedRecursive evalUnbounded a) K S s := by
  intro past hp
  have hb : ι.base ≤ s.needs.size := hf.1.2.1
  refine replyIn_production (c := .demandNeedRecursive a) (c' := .demandNeedRecursive (ι.site.addr a)) ?_
  refine replyIn_exact (.error .demandCycle) S s ?_ ?_ (Grows.refl _ _) (Nat.le_refl _) hf ⟨[], hp⟩ nofun
  · rw [evalStep_demandNeedRecursive]
    exact NeedControl.Production.evaluating_cycle _ _ _ a s c hc hst
  · rw [evalStep_demandNeedRecursive]
    exact NeedControl.Production.evaluating_cycle _ _ _ _ _ (embedCell ι a c) (embedPaths_cell hb hc hno)
      (by rw [PlanAlgorithmBridge.embedCell_state, hst]; rfl)

/-- **A SUSPENDED CELL**: entering it (its evaluating mark) is a step of the history; then its demand is a tracked
    reply whenever its suspension's body is one from the entered state, with an answer that names no record: the
    completion writes that answer. This is the shell; the body is the reply's only foreign part. -/
theorem demand_suspended_tracked {a : Nat} {c : NeedCell} {K : CountedResult → Domain} {S : List PathCell}
    {s : EvalState} (hf : PathsFrame ι S s) (hc : s.needs[a]? = some c) (hst : c.state = .suspended)
    (hno : NoRecord S a)
    (hbody : TrackedReply entry ι (shiftCounted ι.site) (bodyAt (ι.site.addr a) (shiftSuspension ι.site c.suspension))
      (bodyAt a c.suspension) (fun v R u => ValuePrivate R v.1 ∧ K v R (markCompleted u a (.ok v))) S
      (markEvaluating s a)) :
    TrackedReply entry ι (shiftCounted ι.site) (EvalRec.demandNeedRecursive evalUnbounded (ι.site.addr a))
      (EvalRec.demandNeedRecursive evalUnbounded a) (fun v R t => ValuePrivate R v.1 ∧ K v R t) S s := by
  intro past hp
  have hb : ι.base ≤ s.needs.size := hf.1.2.1
  have ha : a < s.needs.size := HeapKeeps.lt_of_get hc
  have hp1 : RunHistory entry (.step :: past) S (markEvaluating s a) :=
    hp.step (heapExt_writeState s a .evaluating) (hp.hidden.write a .evaluating (fun _ _ => stateNames_evaluating _))
  have hI := (hbody _ hp1).weaken (X' := Tracked entry past)
    (fun R t ⟨more, h⟩ => ⟨more ++ [.step], by simpa only [List.append_assoc, List.singleton_append] using h⟩)
    (K' := fun v R u => ValuePrivate R v.1 ∧ (ValuePrivate R v.1 ∧ K v R (markCompleted u a (.ok v))))
    (fun _ _ _ h => ⟨h.1, h.1, h.2⟩)
  refine replyIn_production (c := .demandNeedRecursive a) (c' := .demandNeedRecursive (ι.site.addr a)) ?_
  refine replyIn_finish a (fun v R _ => ValuePrivate R v.1) ha hno
    (fun R u o hx hv => tracked_complete a o hx hv) ?_ ?_ hI
  · rw [evalStep_demandNeedRecursive]
    exact step_suspended_run _ _ _ a s c hc hst
  · rw [evalStep_demandNeedRecursive, step_suspended_run _ _ _ _ _ (embedCell ι a c) (embedPaths_cell hb hc hno)
      (by rw [PlanAlgorithmBridge.embedCell_state, hst]; rfl), PlanAlgorithmBridge.embedCell_suspension,
      markEvaluating_eq, markEvaluating_eq, embedPaths_writeState ι S s a _ hb hno]
    rfl

/-- **THE BODY OF A READY VALUE** (no bare position) is that value, on both sides, at the state it is run from. -/
theorem body_ready_tracked {a : Nat} {v : CountedResult} (hnd : ∀ p, v.1 ≠ .deferred p)
    {K : CountedResult → Domain} {S : List PathCell} {u : EvalState} (hf : PathsFrame ι S u)
    (hpriv : ValuePrivate S v.1) (hk : K v S u) :
    TrackedReply entry ι (shiftCounted ι.site) (bodyAt (ι.site.addr a) (shiftSuspension ι.site (.ready v)))
      (bodyAt a (.ready v)) (fun w R t => ValuePrivate R w.1 ∧ K w R t) S u := by
  intro past hp
  obtain ⟨r, n⟩ := v
  have ho : (bodyAt a (.ready (r, n))).runState u = (.ok (r, n), u) := by
    cases r <;> first | exact absurd rfl (hnd _) | rfl
  have hp' : (bodyAt (ι.site.addr a) (shiftSuspension ι.site (.ready (r, n)))).runState (embedPaths ι S u) =
      (EvalOutcome.map (shiftCounted ι.site) (.ok (r, n)), embedPaths ι S u) := by
    cases r <;> first | exact absurd rfl (hnd _) | rfl
  exact replyIn_exact (.ok (r, n)) S u ho hp' (Grows.refl _ _) (Nat.le_refl _) hf ⟨[], hp⟩
    (fun w e => by cases e; exact ⟨hpriv, hk⟩)

/-- **THE BODY OF A READY BARE POSITION IS THAT POSITION'S VALUE DEMAND**, on both sides. -/
theorem body_position_eq (σ : Site) (a p n : Nat) :
    bodyAt (σ.addr a) (shiftSuspension σ (.ready (.deferred p, n))) =
        EvalRec.demandNeedRecursive evalUnbounded (σ.addr p) ∧
      bodyAt a (.ready (.deferred p, n)) = EvalRec.demandNeedRecursive evalUnbounded p :=
  ⟨rfl, rfl⟩

/-- **A SUSPENDED READY VALUE**: entered, answered from its own payload (hidden by `Hidden` at a cell that is no
    application), completed. -/
theorem demand_ready_tracked {a : Nat} {c : NeedCell} {v : CountedResult} {K : CountedResult → Domain}
    {S : List PathCell} {s : EvalState} (hf : PathsFrame ι S s) (hc : s.needs[a]? = some c)
    (hst : c.state = .suspended) (hsusp : c.suspension = .ready v) (hnd : ∀ p, v.1 ≠ .deferred p)
    (hno : NoRecord S a) (happ : NoApplication S a)
    (hk : K v S (markCompleted (markEvaluating s a) a (.ok v))) :
    TrackedReply entry ι (shiftCounted ι.site) (EvalRec.demandNeedRecursive evalUnbounded (ι.site.addr a))
      (EvalRec.demandNeedRecursive evalUnbounded a) (fun v R t => ValuePrivate R v.1 ∧ K v R t) S s := by
  intro past hp
  refine demand_suspended_tracked hf hc hst hno ?_ past hp
  rw [hsusp]
  exact body_ready_tracked hnd (pathsFrame_writeState .evaluating hno hf)
    (hidden_ready_private hp.hidden hc happ hsusp) hk

/-- **A SUSPENDED READY BARE POSITION**: its demand is the shell over that position's own VALUE demand, from the state
    where the cell is evaluating. -/
theorem demand_position_tracked {a p n : Nat} {c : NeedCell} {K : CountedResult → Domain} {S : List PathCell}
    {s : EvalState} (hf : PathsFrame ι S s) (hc : s.needs[a]? = some c) (hst : c.state = .suspended)
    (hsusp : c.suspension = .ready (.deferred p, n)) (hno : NoRecord S a)
    (hpos : TrackedReply entry ι (shiftCounted ι.site) (EvalRec.demandNeedRecursive evalUnbounded (ι.site.addr p))
      (EvalRec.demandNeedRecursive evalUnbounded p)
      (fun w R u => ValuePrivate R w.1 ∧ K w R (markCompleted u a (.ok w))) S (markEvaluating s a)) :
    TrackedReply entry ι (shiftCounted ι.site) (EvalRec.demandNeedRecursive evalUnbounded (ι.site.addr a))
      (EvalRec.demandNeedRecursive evalUnbounded a) (fun v R t => ValuePrivate R v.1 ∧ K v R t) S s :=
  demand_suspended_tracked hf hc hst hno (by rw [hsusp]; exact hpos)

/-- **WHAT A REACHED VALUE DEMAND STILL OWES**, by the cell's state and suspension: a completed or Ready cell only the
    caller's continuation at the exit; an evaluating cell nothing; a Ready bare position that position's own tracked
    VALUE demand from the entered state; every other suspension its FOREIGN BODY, tracked, from the entered state. -/
def DemandOwes (entry : EvalState) (ι : Insertion) (a : Nat) (c : NeedCell) (K : CountedResult → Domain)
    (S : List PathCell) (s : EvalState) : Prop :=
  match c.state with
  | .completed o => ∀ v, o = .ok v → K v S s
  | .evaluating => True
  | .suspended =>
    match c.suspension with
    | .ready (.deferred p, _) =>
      TrackedReply entry ι (shiftCounted ι.site) (EvalRec.demandNeedRecursive evalUnbounded (ι.site.addr p))
        (EvalRec.demandNeedRecursive evalUnbounded p)
        (fun w R u => ValuePrivate R w.1 ∧ K w R (markCompleted u a (.ok w))) S (markEvaluating s a)
    | .ready v => K v S (markCompleted (markEvaluating s a) a (.ok v))
    | susp =>
      TrackedReply entry ι (shiftCounted ι.site) (bodyAt (ι.site.addr a) (shiftSuspension ι.site susp))
        (bodyAt a susp) (fun w R u => ValuePrivate R w.1 ∧ K w R (markCompleted u a (.ok w))) S
        (markEvaluating s a)

/-- **THE VALUE DEMAND AT A REACHED CELL.** A live cell that no record names and that is no record's application,
    from every run history: the demand preserves the history, hides the records at every exit, gives birth only by
    the history's allocations and answers a value that names no record, once `DemandOwes` holds. The completed,
    evaluating and Ready cases are proved here; a Ready bare position reduces to that position's demand, and every
    other suspension to its body. -/
theorem demand_reached_tracked {a : Nat} {c : NeedCell} {K : CountedResult → Domain} {S : List PathCell}
    {s : EvalState} (hf : PathsFrame ι S s) (hc : s.needs[a]? = some c) (hno : NoRecord S a)
    (happ : NoApplication S a) (howes : DemandOwes entry ι a c K S s) :
    TrackedReply entry ι (shiftCounted ι.site) (EvalRec.demandNeedRecursive evalUnbounded (ι.site.addr a))
      (EvalRec.demandNeedRecursive evalUnbounded a) (fun v R t => ValuePrivate R v.1 ∧ K v R t) S s := by
  intro past hp
  unfold DemandOwes at howes
  cases hst : c.state with
  | completed o =>
    rw [hst] at howes
    exact demand_completed_tracked hf hc hst hno
      (fun v hv => hidden_completed_private hp.hidden hc happ (hv ▸ hst)) howes past hp
  | evaluating => exact demand_evaluating_tracked hf hc hst hno past hp
  | suspended =>
    rw [hst] at howes
    cases hsusp : c.suspension with
    | ready v =>
      rw [hsusp] at howes
      obtain ⟨r, n⟩ := v
      cases r with
      | deferred p => exact demand_position_tracked hf hc hst hsusp hno howes past hp
      | _ => exact demand_ready_tracked hf hc hst hsusp nofun hno happ howes past hp
    | expression e ctx env =>
      rw [hsusp] at howes
      exact demand_suspended_tracked hf hc hst hno (by rw [hsusp]; exact howes) past hp
    | collector slice =>
      rw [hsusp] at howes
      exact demand_suspended_tracked hf hc hst hno (by rw [hsusp]; exact howes) past hp
    | applied callee cells caller values name =>
      rw [hsusp] at howes
      exact demand_suspended_tracked hf hc hst hno (by rw [hsusp]; exact howes) past hp

end Shell

/-! ## 4. The source read -/

section Source

variable {ι : Insertion} {entry : EvalState}

/-- **A supplied argument's VALUE read is its cell's VALUE demand**, one production level up, on both sides. -/
theorem source_of_demand {a : Nat} {K : CountedResult → Domain} {S : List PathCell} {s : EvalState}
    (h : TrackedReply entry ι (shiftCounted ι.site) (EvalRec.demandNeedRecursive evalUnbounded (ι.site.addr a))
      (EvalRec.demandNeedRecursive evalUnbounded a) K S s) :
    TrackedReply entry ι (shiftCounted ι.site) (evalUnbounded (argumentCall (ι.site.addr a)))
      (evalUnbounded (argumentCall a)) K S s := by
  intro past hp
  refine replyIn_production (c := argumentCall a) (c' := argumentCall (ι.site.addr a)) ?_
  rw [evalStep_argumentValue evalUnbounded (suppliedArg a none) a rfl,
    evalStep_argumentValue evalUnbounded (suppliedArg (ι.site.addr a) none) (ι.site.addr a) rfl]
  exact h past hp

/-- **A SOURCE THAT IS A READY BARE POSITION**: its read is the shell over that position's own VALUE demand, from the
    state where the source cell is evaluating. -/
theorem source_position_tracked {n p k : Nat} {c : NeedCell} {K : CountedResult → Domain} {S : List PathCell}
    {t : EvalState} (hf : PathsFrame ι S t) (hc : t.needs[n]? = some c) (hst : c.state = .suspended)
    (hsusp : c.suspension = .ready (.deferred p, k)) (hno : NoRecord S n)
    (hpos : TrackedReply entry ι (shiftCounted ι.site) (EvalRec.demandNeedRecursive evalUnbounded (ι.site.addr p))
      (EvalRec.demandNeedRecursive evalUnbounded p)
      (fun w R u => ValuePrivate R w.1 ∧ K w R (markCompleted u n (.ok w))) S (markEvaluating t n)) :
    TrackedReply entry ι (shiftCounted ι.site) (evalUnbounded (argumentCall (ι.site.addr n)))
      (evalUnbounded (argumentCall n)) (fun w R u => ValuePrivate R w.1 ∧ K w R u) S t :=
  source_of_demand (demand_position_tracked hf hc hst hsusp hno hpos)

/-- The source cell of a born application, after its entry and path read: still the suspended Ready source. -/
theorem afterPath_source (s : EvalState) (w : Result) (vis : List Nat) :
    (afterPath (matAlloc s w vis) s.needs.size vis).needs[s.needs.size]? =
      some { suspension := .ready (w, Result.valueCount w) } := by
  obtain ⟨hsrc, -, -⟩ := matAlloc_cells s w vis
  unfold afterPath
  rw [markCompleted_eq, writeState_get_ne _ _ (by omega), markEvaluating_eq, writeState_get_ne _ _ (by omega), hsrc]

/-- **THE `sourceReq` OF A BORN APPLICATION WHOSE SOURCE IS A BARE POSITION** (the request `Nested.born` makes at
    `afterPath`): that position's own VALUE demand, from the state where the source cell is evaluating. -/
theorem sourceReq_born_position {S : List PathCell} {s : EvalState} {p : Nat} {vis : List Nat}
    {K : CountedResult → Domain} (hS : PathCells S s)
    (hf : PathsFrame ι (S ++ [⟨s.needs.size + 1, vis⟩]) (afterPath (matAlloc s (.deferred p) vis) s.needs.size vis))
    (hpos : TrackedReply entry ι (shiftCounted ι.site) (EvalRec.demandNeedRecursive evalUnbounded (ι.site.addr p))
      (EvalRec.demandNeedRecursive evalUnbounded p)
      (fun w R u => ValuePrivate R w.1 ∧ K w R (markCompleted u s.needs.size (.ok w)))
      (S ++ [⟨s.needs.size + 1, vis⟩])
      (markEvaluating (afterPath (matAlloc s (.deferred p) vis) s.needs.size vis) s.needs.size)) :
    TrackedReply entry ι (shiftCounted ι.site) (evalUnbounded (argumentCall (ι.site.addr s.needs.size)))
      (evalUnbounded (argumentCall s.needs.size)) (fun w R u => ValuePrivate R w.1 ∧ K w R u)
      (S ++ [⟨s.needs.size + 1, vis⟩]) (afterPath (matAlloc s (.deferred p) vis) s.needs.size vis) :=
  source_position_tracked hf (afterPath_source s (.deferred p) vis) rfl rfl
    (born_noRecord hS vis (Nat.le_refl _) (by omega)) hpos

end Source

/-! ## 5. The leaves of the untracked chain -/

section PlainLeaves

variable {ι : Insertion} {entry : EvalState} {prior : List RunEvent}

/-- **A tracked VALUE demand discharges the chain's `demandReq` leaf** at a tracked entry: the leaf of `Nested.prod`, of
    the five callers (`HeapInsertionPrivatePathsCallers`) and of `contains`/`distinct` at their entries. -/
theorem demandReq_needs_of_tracked {a : Nat} {K : CountedResult → Domain} {S : List PathCell} {s : EvalState}
    (hf : PathsFrame ι S s) (ha : a < s.needs.size) (hno : NoRecord S a) (htr : Tracked entry prior S s)
    (h : TrackedReply entry ι (shiftCounted ι.site) (EvalRec.demandNeedRecursive evalUnbounded (ι.site.addr a))
      (EvalRec.demandNeedRecursive evalUnbounded a) K S s) :
    (demandReq (ι := ι) evalUnbounded evalUnbounded a).needs K S s :=
  ⟨⟨hf, ha, hno⟩, (h.tracked htr).replyAt⟩

/-- **A tracked source read discharges the chain's `sourceReq` leaf** at a tracked entry. -/
theorem sourceReq_needs_of_tracked {a : Nat} {K : CountedResult → Domain} {S : List PathCell} {s : EvalState}
    (hf : PathsFrame ι S s) (ha : a < s.needs.size) (hno : NoRecord S a) (htr : Tracked entry prior S s)
    (h : TrackedReply entry ι (shiftCounted ι.site) (evalUnbounded (argumentCall (ι.site.addr a)))
      (evalUnbounded (argumentCall a)) K S s) :
    (sourceReq (ι := ι) a).needs K S s :=
  ⟨⟨hf, ha, hno⟩, (h.tracked htr).replyAt⟩

/-- The landed binder and consumer composition takes its production VALUE answers from tracked replies.
    The binder uses the ordinary embedding, so the replies run from an empty local history and their exit records
    must have fixed paths. The consumer's separate demand-body premise still handles materializations with moved
    paths. -/
theorem consumer_after_bind_paths_of_tracked_demands (ι : Insertion) {Q : EvalCall → Prop}
    {P : EvalState → Prop}
    (hother : HeapInsertionBinderExits.Answers (fun c => Q c ∧ ∀ a, c ≠ .demandNeedRecursive a)
      P ι evalUnbounded evalUnbounded)
    (hdemand : ∀ a, Q (.demandNeedRecursive a) → ∀ s, P s →
      ReplyIn (fun R t => Tracked s [] R t ∧ HeapInsertionPrivatePathsConsumer.FixedRecords ι R ∧ P t)
        ι (shiftCounted ι.site) (EvalRec.demandNeedRecursive evalUnbounded (ι.site.addr a))
        (EvalRec.demandNeedRecursive evalUnbounded a) (fun v R _ => ValuePrivate R v.1) [] s)
    (hshrink : HeapInsertionPrivatePathsConsumer.NoShrink Q P evalUnbounded)
    (hbody : DemandsUnrecorded ι (evalStep evalUnbounded) (evalStep evalUnbounded))
    {G : Domain} (hG : Stable ι G) {S : List PathCell}
    (hfixed : HeapInsertionPrivatePathsConsumer.FixedRecords ι S) (hPG : ∀ s, P s → G S s)
    (b : Builtin) (hb : b = .containsBuiltin ∨ b = .distinctBuiltin) (metadata : SequenceBuiltinMetadata)
    (args : List ResolvedArgumentAlgorithm) (ctx : EvalCtx) (env : ValEnv)
    (hbinder : HeapInsertionBinderExits.BinderCalls Q b metadata args ctx)
    (hcells : ∀ a, Q (.argumentViewCells a)) :
    PathSim (fun R s => R = S ∧ P s) G ι (shiftCounted ι.site)
      (evalStep (evalStep evalUnbounded) (shiftCall ι.site (.applyBuiltinCountedSequence b metadata args ctx env)))
      (evalStep (evalStep evalUnbounded) (.applyBuiltinCountedSequence b metadata args ctx env)) := by
  have hans : HeapInsertionBinderExits.Answers Q P ι evalUnbounded evalUnbounded := by
    intro c hc
    by_cases h : ∃ a, c = .demandNeedRecursive a
    · obtain ⟨a, rfl⟩ := h
      constructor
      · intro s hs
        obtain ⟨hiff, hout⟩ := hdemand a hc s hs
        rw [embedPaths_nil] at hiff
        refine ⟨hiff, fun hn => ?_⟩
        obtain ⟨R, _, _, hf, ⟨_, hfix, _⟩, heq, _⟩ := hout hn
        rw [embedPaths_nil, HeapInsertionPrivatePathsConsumer.embedPaths_eq_embed_of_fixed hf.2 hfix] at heq
        exact ⟨congrArg Prod.fst heq, congrArg Prod.snd heq⟩
      · intro s hs hn
        obtain ⟨_, _, _, _, ⟨_, _, hp⟩, _, _⟩ := (hdemand a hc s hs).2 hn
        exact hp
    · exact hother c ⟨hc, fun a he => h ⟨a, he⟩⟩
  exact HeapInsertionPrivatePathsConsumer.consumer_after_bind_paths ι hans hshrink hbody hG hfixed hPG
    b hb metadata args ctx env hbinder hcells

end PlainLeaves

/-! ## 6. Steps with an exit domain, and the tracked chain -/

/-- **A STEP WITH AN EXIT DOMAIN.** `HeapInsertionPrivatePathsAt.Step` whose soundness, from an entry in `X`, is a reply
    whose every completed exit lies in `X` (`ReplyIn X`). A continuation's obligations are asked only at exits in `X`
    (`StepIn.bind`), so a leaf's obligation may use `X` at its own entry. -/
structure StepIn {α β : Type} (X : Domain) (ι : Insertion) (f : α → β) (mp : EvalM β) (mo : EvalM α) where
  needs : (α → Domain) → Domain
  sound : ∀ K S s, X S s → needs K S s → ReplyIn X ι f mp mo K S s

namespace StepIn

variable {X : Domain} {ι : Insertion} {α β γ δ : Type} {f : α → β} {g : γ → δ}

def unchanged (a : α) (b : β) (eq : b = f a) : StepIn X ι f (pure b) (pure a) where
  needs K S s := PathsFrame ι S s ∧ K a S s
  sound K S s hx h := by
    subst b
    exact ⟨⟨nofun, nofun⟩, fun _ => ⟨S, Grows.refl _ _, Nat.le_refl _, h.1, hx, rfl,
      fun _ e => by cases e; exact h.2⟩⟩

def failure (e : Error) : StepIn X ι f (EvalM.error e) (EvalM.error e) where
  needs _ := PathsFrame ι
  sound _ S _ hx h := ⟨HeapInsertionBinderExits.error_fuel_iff e,
    fun _ => ⟨S, Grows.refl _ _, Nat.le_refl _, h, hx, rfl, fun _ => nofun⟩⟩

/-- A recursive leaf with an entry condition and a postcondition on its answer. -/
def request (valid : Domain) (post : α → Domain) (mp : EvalM β) (mo : EvalM α) : StepIn X ι f mp mo where
  needs K S s := valid S s ∧ ReplyIn X ι f mp mo (fun a R t => post a R t ∧ K a R t) S s
  sound _ _ _ _ h := h.2.weaken (fun _ _ hx => hx) (fun _ _ _ hk => hk.2)

/-- A recursive reply as a leaf of its own. -/
def ask (f : α → β) (mp : EvalM β) (mo : EvalM α) : StepIn X ι f mp mo :=
  { needs := ReplyIn X ι f mp mo, sound := fun _ _ _ _ h => h }

def bind {mp : EvalM β} {mo : EvalM α} {kp : β → EvalM δ} {ko : α → EvalM γ}
    (m : StepIn X ι f mp mo) (k : ∀ a, StepIn X ι g (kp (f a)) (ko a)) : StepIn X ι g (mp >>= kp) (mo >>= ko) where
  needs K := m.needs (fun a R t => X R t → (k a).needs K R t)
  sound K S s hx pre := by
    obtain ⟨hi, hr⟩ := m.sound _ S s hx pre
    unfold ReplyIn
    rw [EvalM.bind_runState, EvalM.bind_runState]
    rcases ho : mo.runState s with ⟨o, t⟩
    rcases hp : mp.runState (embedPaths ι S s) with ⟨p, u⟩
    rw [ho, hp] at hi hr
    simp only at hi hr
    cases o with
    | error e =>
      obtain ⟨R, hg, hz, hf, hx', heq, _⟩ := hr nofun
      injection heq with he₁ he₂
      subst p u
      exact ⟨HeapInsertionBinderExits.error_fuel_iff e, fun _ => ⟨R, hg, hz, hf, hx', rfl, fun _ => nofun⟩⟩
    | incomplete =>
      obtain rfl := hi.2 rfl
      exact ⟨⟨fun _ => rfl, fun _ => rfl⟩, fun h => absurd rfl h⟩
    | ok a =>
      obtain ⟨R, hg, hz, _, hx', heq, hk⟩ := hr nofun
      injection heq with he₁ he₂
      subst p u
      obtain ⟨hi₂, hr₂⟩ := (k a).sound K R t hx' (hk a rfl hx')
      refine ⟨hi₂, fun hn => ?_⟩
      obtain ⟨T, hg₂, hz₂, rest⟩ := hr₂ hn
      exact ⟨T, hg.trans hg₂ hz, Nat.le_trans hz hz₂, rest⟩

def map {mp : EvalM β} {mo : EvalM α} (m : StepIn X ι f mp mo)
    (kp : β → δ) (ko : α → γ) (eq : ∀ a, kp (f a) = g (ko a)) :
    StepIn X ι g (kp <$> mp) (ko <$> mo) :=
  m.bind (fun a => unchanged (ko a) _ (eq a))

def nested {mp : EvalM β} {mo : EvalM α} (m : StepIn X ι f mp mo) :
    StepIn X ι f (withNestedMissingOutput mp) (withNestedMissingOutput mo) where
  needs := m.needs
  sound K S s hx h := replyIn_nested (m.sound K S s hx h)

/-- Transport a checked step across run definitions without changing how its premises reduce. -/
def congr {mp mp' : EvalM β} {mo mo' : EvalM α} (m : StepIn X ι f mp mo) (hp : mp' = mp) (ho : mo' = mo) :
    StepIn X ι f mp' mo' where
  needs := m.needs
  sound K S s hx h := hp ▸ ho ▸ m.sound K S s hx h

/-- A step over the production evaluator's bodies is a step of the production calls. -/
def production {c c' : EvalCall} {f : c.Ret → c'.Ret}
    (m : StepIn X ι f (evalStep evalUnbounded c') (evalStep evalUnbounded c)) :
    StepIn X ι f (evalUnbounded c') (evalUnbounded c) where
  needs := m.needs
  sound K S s hx h := replyIn_production (m.sound K S s hx h)

end StepIn

section Chain

variable {ι : Insertion} {entry : EvalState} {prior : List RunEvent}

/-- **The VALUE demand of an application `materializeVia` has just allocated, over the tracked domain**: its
    obligations at the birth state, and their soundness from a tracked state BEFORE the birth whose allocation has
    `RunHistory.allocate`'s premises (E-5's invariant, a valid lazy source value that names no record). -/
structure NestedT (entry : EvalState) (prior : List RunEvent) (ι : Insertion) where
  needs : Nat → Result → List Nat → (CountedResult → Domain) → Domain
  sound : ∀ (s : EvalState) (w : Result) (vis : List Nat) (K : CountedResult → Domain) (S : List PathCell),
    w.isLazy = true → PathsFrame ι S s → Tracked entry prior S s → Inv s → RV s.needs w → ValuePrivate S w →
    needs s.needs.size w vis K (S ++ [⟨s.needs.size + 1, vis⟩]) (matAlloc s w vis) →
    ReplyIn (Tracked entry prior) ι (shiftCounted ι.site)
      (EvalRec.demandNeedRecursive evalUnbounded (ι.site.addr (s.needs.size + 2)))
      (EvalRec.demandNeedRecursive evalUnbounded (s.needs.size + 2)) K (S ++ [⟨s.needs.size + 1, vis⟩])
      (matAlloc s w vis)

/-- **A DEEPER BIRTH**: the application's demand is itself the obligation, a tracked reply from the birth state.
    Its allocation is an event of the history it is handed. -/
def NestedT.opaque : NestedT entry prior ι where
  needs n _ _ K S t := TrackedReply entry ι (shiftCounted ι.site)
    (EvalRec.demandNeedRecursive evalUnbounded (ι.site.addr (n + 2))) (EvalRec.demandNeedRecursive evalUnbounded (n + 2))
    (fun v R u => ValuePrivate R v.1 ∧ K v R u) S t
  sound _ w vis _ _ lazy _ htr hinv hw hpriv h :=
    (h.tracked (htr.allocate w vis lazy hinv hw hpriv)).weaken (fun _ _ hx => hx) (fun _ _ _ hk => hk.2)

/-- A cell's VALUE demand at its actual entry, over the tracked domain. -/
def demandReqT (a : Nat) : StepIn (Tracked entry prior) ι (shiftCounted ι.site)
    (EvalRec.demandNeedRecursive evalUnbounded (ι.site.addr a)) (EvalRec.demandNeedRecursive evalUnbounded a) :=
  StepIn.request (fun S s => PathsFrame ι S s ∧ a < s.needs.size ∧ NoRecord S a)
    (fun v R _ => ValuePrivate R v.1) _ _

/-- The source read of an application, over the tracked domain. -/
def sourceReqT (a : Nat) : StepIn (Tracked entry prior) ι (shiftCounted ι.site)
    (evalUnbounded (argumentCall (ι.site.addr a))) (evalUnbounded (argumentCall a)) :=
  StepIn.request (fun S s => PathsFrame ι S s ∧ a < s.needs.size ∧ NoRecord S a)
    (fun v R _ => ValuePrivate R v.1) _ _

/-- **`materializeVia` over the tracked domain** (`HeapInsertionPrivatePathsRun.viaWith`): a lazy value's allocation
    is an `allocate` event of the history, so it asks for that event's premises at the allocation state. -/
def viaT (N : NestedT entry prior ι) (w : Result) (vis : List Nat) :
    StepIn (Tracked entry prior) ι (shiftResult ι.site)
      (materializeVia (EvalRec.demandNeedRecursive evalUnbounded) (shiftResult ι.site w) (vis.map ι.site.addr))
      (materializeVia (EvalRec.demandNeedRecursive evalUnbounded) w vis) where
  needs K S s := PathsFrame ι S s ∧ (w.isLazy = false → K w S s) ∧
    (w.isLazy = true → Inv s ∧ RV s.needs w ∧ ValuePrivate S w ∧
      N.needs s.needs.size w vis (fun out => K out.1) (S ++ [⟨s.needs.size + 1, vis⟩]) (matAlloc s w vis))
  sound K S s hx h := by
    obtain ⟨hf, hc, hN⟩ := h
    cases lazyVal : w.isLazy with
    | false =>
      rw [LazyCollections.materializeVia_concrete _ _ _ lazyVal,
        LazyCollections.materializeVia_concrete _ _ _ (by rw [isLazy_shift]; exact lazyVal)]
      exact (StepIn.unchanged (X := Tracked entry prior) (f := shiftResult ι.site) w (shiftResult ι.site w) rfl).sound
        K S s hx ⟨hf, hc lazyVal⟩
    | true =>
      obtain ⟨hinv, hw, hpriv, hN⟩ := hN lazyVal
      have hb := hf.1.2.1
      have size := embedPaths_size ι S s hb
      have addr : (embedPaths ι S s).needs.size + 2 = ι.site.addr (s.needs.size + 2) := by
        rw [ι.site.addr_ge (show ι.base ≤ s.needs.size + 2 by omega), size]
        show s.needs.size + ι.cells.length + 2 = s.needs.size + 2 + ι.cells.length
        omega
      obtain ⟨hi, hr⟩ := replyIn_map (f := shiftCounted ι.site) (g := shiftResult ι.site) Prod.fst Prod.fst
        (fun _ => rfl) (K := K) (N.sound s w vis (fun out => K out.1) S lazyVal hf hx hinv hw hpriv hN)
      unfold ReplyIn
      rw [materializeVia_lazy_run _ _ _ _ lazyVal,
        materializeVia_lazy_run _ _ _ _ (by rw [isLazy_shift]; exact lazyVal),
        matAlloc_inserted ι S s w vis hb hf.1.1 hf.2, addr]
      refine ⟨hi, fun hn => ?_⟩
      obtain ⟨R, hg, hz, rest⟩ := hr hn
      have hsize : s.needs.size ≤ (matAlloc s w vis).needs.size := by rw [matAlloc_size]; omega
      exact ⟨R, (Grows.single _ (by simp : s.needs.size ≤ s.needs.size + 1)).trans hg hsize,
        Nat.le_trans hsize hz, rest⟩

/-- One position of a materialization over the tracked domain (`HeapInsertionPrivatePathsRun.positionWith`). -/
def positionT (N : NestedT entry prior ι) (vis : List Nat) (x : Result) :
    StepIn (Tracked entry prior) ι (shiftResult ι.site)
      (materializePosition (EvalRec.demandNeedRecursive evalUnbounded) (vis.map ι.site.addr) (shiftResult ι.site x))
      (materializePosition (EvalRec.demandNeedRecursive evalUnbounded) vis x) := by
  cases x with
  | deferred a =>
    cases hc : vis.contains a with
    | true =>
      exact (StepIn.failure (X := Tracked entry prior) (ι := ι) (f := shiftResult ι.site) Error.demandCycle).congr
        (by simp only [shiftResult, materializePosition, contains_map_addr, hc, ↓reduceIte])
        (by simp only [materializePosition, hc, ↓reduceIte])
    | false =>
      exact StepIn.congr
        (mp := forcePosition (EvalRec.demandNeedRecursive evalUnbounded) (.deferred (ι.site.addr a)) >>= fun w =>
          materializeVia (EvalRec.demandNeedRecursive evalUnbounded) w ((a :: vis).map ι.site.addr))
        (mo := forcePosition (EvalRec.demandNeedRecursive evalUnbounded) (.deferred a) >>= fun w =>
          materializeVia (EvalRec.demandNeedRecursive evalUnbounded) w (a :: vis))
        (((demandReqT (entry := entry) (prior := prior) (ι := ι) a).map Prod.fst Prod.fst (g := shiftResult ι.site)
          (fun _ => rfl)).nested.bind (fun w => viaT N w (a :: vis)))
        (materializePosition_fresh_inserted ι.site (EvalRec.demandNeedRecursive evalUnbounded)
          (EvalRec.demandNeedRecursive evalUnbounded) vis a hc).2
        (materializePosition_fresh_inserted ι.site (EvalRec.demandNeedRecursive evalUnbounded)
          (EvalRec.demandNeedRecursive evalUnbounded) vis a hc).1
  | atom _ | str _ | bool _ | callRef _ | argView _ | listValue _ | sequenceValue _ | pendingList _ =>
    exact viaT N _ vis

def positionsLoopT (N : NestedT entry prior ι) (vis : List Nat) :
    (xs acc : List Result) → StepIn (Tracked entry prior) ι (List.map (shiftResult ι.site))
      (List.mapM.loop (materializePosition (EvalRec.demandNeedRecursive evalUnbounded) (vis.map ι.site.addr))
        (xs.map (shiftResult ι.site)) (acc.map (shiftResult ι.site)))
      (List.mapM.loop (materializePosition (EvalRec.demandNeedRecursive evalUnbounded) vis) xs acc)
  | [], acc => StepIn.unchanged acc.reverse _ (List.map_reverse ..).symm
  | x :: rest, acc => (positionT N vis x).bind (fun w => positionsLoopT N vis rest (w :: acc))

def verdictStepT (r : Result) :
    StepIn (Tracked entry prior) ι id (LazyList.verdict (shiftResult ι.site r)) (LazyList.verdict r) :=
  StepIn.congr (mp := LazyList.verdict r) (mo := LazyList.verdict r)
    (by
      unfold LazyList.verdict
      cases r.asBool? with
      | none => exact StepIn.failure _
      | some b => exact StepIn.unchanged b b rfl)
    (HeapInsertionBinderExits.verdict_shift ι.site r) rfl

/-- Position discovery over the tracked domain (`HeapInsertionPrivatePathsRun.discoverWith`). -/
def discoverT (N : NestedT entry prior ι) (vis : List Nat) :
    (cs : List (Nat × Nat)) → StepIn (Tracked entry prior) ι (List.map (shiftResult ι.site))
      (LazyList.discover (EvalRec.demandNeedRecursive evalUnbounded)
        (fun a => materializePosition (EvalRec.demandNeedRecursive evalUnbounded) (vis.map ι.site.addr) (.deferred a))
        none (shiftCandidates ι.site cs))
      (LazyList.discover (EvalRec.demandNeedRecursive evalUnbounded)
        (fun a => materializePosition (EvalRec.demandNeedRecursive evalUnbounded) vis (.deferred a)) none cs)
  | [] => StepIn.unchanged [] [] rfl
  | (a, v) :: rest => by
    change StepIn _ ι _ (LazyList.discover _ _ none ((ι.site.addr a, ι.site.addr v) :: shiftCandidates ι.site rest)) _
    refine (demandReqT (entry := entry) (prior := prior) (ι := ι) v).bind (fun reply => ?_)
    refine (verdictStepT (entry := entry) (prior := prior) (ι := ι) reply.1).bind (fun accept => ?_)
    cases accept with
    | false => exact discoverT N vis rest
    | true =>
      refine (positionT N vis (.deferred a)).bind (fun item => ?_)
      exact (discoverT N vis rest).bind (fun tail => StepIn.unchanged (item :: tail) _ rfl)

/-- The arm's tail over the tracked domain (`HeapInsertionPrivatePathsRun.tailWith`). -/
def tailT (N : NestedT entry prior ι) (vis : List Nat) (v : Result) :
    StepIn (Tracked entry prior) ι (shiftCounted ι.site)
      (materializedTail (EvalRec.demandNeedRecursive evalUnbounded) (vis.map ι.site.addr) (shiftResult ι.site v))
      (materializedTail (EvalRec.demandNeedRecursive evalUnbounded) vis v) := by
  cases v with
  | listValue xs =>
    refine StepIn.congr (mp := materializedTail (EvalRec.demandNeedRecursive evalUnbounded) (vis.map ι.site.addr)
      (.listValue (xs.map (shiftResult ι.site)))) ?_ (by rw [shiftResult_listValue]) rfl
    exact (positionsLoopT N vis xs []).bind (fun ys =>
      StepIn.unchanged (f := shiftCounted ι.site) (Result.listValue ys, 1)
        (Result.listValue (ys.map (shiftResult ι.site)), 1) (by rw [shiftCounted, shiftResult_listValue]))
  | sequenceValue xs =>
    refine StepIn.congr (mp := materializedTail (EvalRec.demandNeedRecursive evalUnbounded) (vis.map ι.site.addr)
      (.sequenceValue (xs.map (shiftResult ι.site)))) ?_ (by rw [shiftResult_sequenceValue]) rfl
    exact (positionsLoopT N vis xs []).bind (fun ys =>
      StepIn.unchanged (f := shiftCounted ι.site) (Result.sequenceValue ys, Result.valueCount (.sequenceValue ys))
        (Result.sequenceValue (ys.map (shiftResult ι.site)),
          Result.valueCount (.sequenceValue (ys.map (shiftResult ι.site))))
        (by rw [shiftCounted, shiftResult_sequenceValue, ← shiftResult_sequenceValue, valueCount_shift]))
  | pendingList cs =>
    exact (discoverT N vis cs).bind (fun ys =>
      StepIn.unchanged (f := shiftCounted ι.site) (Result.listValue ys, 1)
        (Result.listValue (ys.map (shiftResult ι.site)), 1) (by rw [shiftCounted, shiftResult_listValue]))
  | atom _ | str _ | bool _ | callRef _ | argView _ | deferred _ =>
    exact StepIn.unchanged _ _ (by simp [shiftCounted, shiftResult, Result.valueCount])

/-- The rest of an arm after its path read over the tracked domain (`HeapInsertionPrivatePathsRun.restStep`). -/
def restStepT (N : NestedT entry prior ι) (a : Nat) (vis : List Nat) :
    StepIn (Tracked entry prior) ι (shiftCounted ι.site) (restArm evalUnbounded (ι.site.addr a) (vis.map ι.site.addr))
      (restArm evalUnbounded a vis) :=
  ((sourceReqT a).map Prod.fst Prod.fst (g := shiftResult ι.site) (fun _ => rfl)).bind (tailT N vis)

/-- **ONE LEVEL OF THE TRACKED CHAIN, DISCHARGED** (`HeapInsertionPrivatePathsRun.Nested.born`): the allocation, the
    application's entry, its path read and (for a source that is no bare position) its source read are events of
    the history; its completion writes a value that names no record (`completeKT`). -/
def NestedT.born (N : NestedT entry prior ι) : NestedT entry prior ι where
  needs n w vis K S t :=
    if isBareDeferred w then (restStepT N n vis).needs (completeKT (n + 2) K) S (afterPath t n vis)
    else (tailT N vis w).needs (completeKT (n + 2) K) S (afterSource t n w vis)
  sound s w vis K S lazy hf htr hinv hw hpriv h := by
    have h0 := htr.allocate w vis lazy hinv hw hpriv
    have h1 := tracked_afterPath h0 s.needs.size vis
    apply born_demand_ofIn _ ι S s w vis K (fun out R _ => ValuePrivate R out.1) hf
      (fun R u o hX hv => tracked_complete _ o hX hv)
    cases hd : isBareDeferred w
    · rw [hd] at h
      simp only [Bool.false_eq_true, ↓reduceIte] at h
      refine rest_of_tailIn _ ι S s w vis _ hf ?_
        ((tailT N vis w).sound _ _ _ (tracked_afterSource h1 w (valuePrivate_born hpriv hw vis)) h)
      intro c hc
      subst hc
      simp [isBareDeferred] at hd
    · rw [hd] at h
      simp only [↓reduceIte] at h
      exact (restStepT N _ vis).sound _ _ _ h1 h

/-- **THE TRACKED CHAIN UNROLLED TO DEPTH `k`**: births of the first `k` nesting levels are events of the history,
    discharged by production itself; a deeper birth's demand is a tracked reply from its (tracked) birth state. -/
def NestedT.prod : Nat → NestedT entry prior ι
  | 0 => NestedT.opaque
  | Nat.succ k => NestedT.born (NestedT.prod k)

/-- `materializeVia` along production over the tracked domain, unrolled to depth `k`. -/
def materializeViaT (k : Nat) (w : Result) (vis : List Nat) :
    StepIn (Tracked entry prior) ι (shiftResult ι.site)
      (materializeVia (EvalRec.demandNeedRecursive evalUnbounded) (shiftResult ι.site w) (vis.map ι.site.addr))
      (materializeVia (EvalRec.demandNeedRecursive evalUnbounded) w vis) :=
  viaT (NestedT.prod k) w vis

/-- **MATERIALIZATION ALONG PRODUCTION KEEPS THE HISTORY.** From a tracked state, once the tracked chain's obligations
    hold: every record born up to nesting depth `k` is an allocation event of the history (with its premises), every
    completed exit extends the history, and the records stay hidden. The remaining obligations are the foreign
    replies (`demandReqT`, `sourceReqT`), each from an entry in the tracked domain, and the deeper births. -/
theorem materializeVia_tracked_at (k : Nat) (w : Result) (vis : List Nat) (K : Result → Domain) (S : List PathCell)
    (s : EvalState) (hx : Tracked entry prior S s)
    (h : (materializeViaT (entry := entry) (prior := prior) (ι := ι) k w vis).needs K S s) :
    ReplyIn (Tracked entry prior) ι (shiftResult ι.site)
      (materializeVia (EvalRec.demandNeedRecursive evalUnbounded) (shiftResult ι.site w) (vis.map ι.site.addr))
      (materializeVia (EvalRec.demandNeedRecursive evalUnbounded) w vis) K S s :=
  (materializeViaT k w vis).sound K S s hx h

/-- **A BORN APPLICATION'S DEMAND KEEPS THE HISTORY**, at depth `k + 1`, from the tracked state before its birth. -/
theorem born_tracked_at (k : Nat) (s : EvalState) (w : Result) (vis : List Nat) (K : CountedResult → Domain)
    (S : List PathCell) (hlazy : w.isLazy = true) (hf : PathsFrame ι S s) (htr : Tracked entry prior S s)
    (hinv : Inv s) (hw : RV s.needs w) (hpriv : ValuePrivate S w)
    (h : (NestedT.prod (entry := entry) (prior := prior) (ι := ι) (k + 1)).needs s.needs.size w vis K
      (S ++ [⟨s.needs.size + 1, vis⟩]) (matAlloc s w vis)) :
    ReplyIn (Tracked entry prior) ι (shiftCounted ι.site)
      (EvalRec.demandNeedRecursive evalUnbounded (ι.site.addr (s.needs.size + 2)))
      (EvalRec.demandNeedRecursive evalUnbounded (s.needs.size + 2)) K (S ++ [⟨s.needs.size + 1, vis⟩])
      (matAlloc s w vis) :=
  (NestedT.prod (k + 1)).sound s w vis K S hlazy hf htr hinv hw hpriv h

end Chain

/-! ## 7. A production receiver and tail bridge over the tracked domain: the comparison receiver -/

section Comparison

open KatLang.HeapInsertionPrivatePathsCallers (Const const_canonical applyComparison_const applyComparison_shift
  resolveDotReceiver_comparison NotCallRef notCallRef_shift algorithmOfValue_refused_run
  algorithmRequiresCallReferenceMessage_shift ktail_refused comparison_receiver_refused keeps_unrecorded_of_paths_read)
open KatLang.PlanAlgorithmBridge (After KeepsOn Unrecorded PlanCallees planInsertion receiverMemo algorithmProduction
  finalInsertion)
open KatLang.VerdictProvenance (HoldsAt)

variable {ι : Insertion} {entry : EvalState} {prior : List RunEvent}

/-- A state-blind computation run on both sides, over the tracked domain. -/
def constStepT {α : Type} {m : EvalM α} {o : EvalOutcome α} (hm : Const m o) :
    StepIn (Tracked entry prior) ι id m m where
  needs K S s := PathsFrame ι S s ∧ ∀ a, o = .ok a → K a S s
  sound K S s hx h := replyIn_exact o S s (hm s) (by rw [hm (embedPaths ι S s)]; cases o <;> rfl) (Grows.refl _ _)
    (Nat.le_refl _) h.1 hx h.2

/-- One comparison of a link, on the shifted operands. -/
def applyStepT (op : ComparisonOp) (l r : Expr) (a b : Result) :
    StepIn (Tracked entry prior) ι id (applyComparison op l r (shiftResult ι.site a) (shiftResult ι.site b))
      (applyComparison op l r a b) :=
  (constStepT (const_canonical (applyComparison_const op l r a b))).congr (applyComparison_shift op l r ι.site a b)
    rfl

/-- A top-level materialization along the tracked chain (the EMPTY path). -/
def topViaT (N : NestedT entry prior ι) (w : Result) :
    StepIn (Tracked entry prior) ι (shiftResult ι.site)
      (materializeVia (EvalRec.demandNeedRecursive evalUnbounded) (shiftResult ι.site w))
      (materializeVia (EvalRec.demandNeedRecursive evalUnbounded) w) :=
  viaT N w []

/-- **EVALUATOR EQUALITY, one link, over the tracked domain** (`HeapInsertionPrivatePathsCallers.linksCons` along
    production): the operand's value is a foreign leaf; for `==` and `!=` both values are materialized along the
    tracked chain, whose top-level births are events of the history. -/
def linksConsT (N : NestedT entry prior ι) (pe : Expr) (prev : Result) (holds : Bool) (op : ComparisonOp)
    (operand : Expr) (rest : List ComparisonLink) (ctxp ctxo : EvalCtx) (envp envo : ValEnv)
    (restStep : ∀ v b, StepIn (Tracked entry prior) ι (shiftCounted ι.site)
      (evalUnbounded (.evalComparisonLinksCounted operand (shiftResult ι.site v) b rest ctxp envp))
      (evalUnbounded (.evalComparisonLinksCounted operand v b rest ctxo envo))) :
    StepIn (Tracked entry prior) ι (shiftCounted ι.site)
      (EvalBody.evalComparisonLinksCounted evalUnbounded pe (shiftResult ι.site prev) holds (⟨op, operand⟩ :: rest)
        ctxp envp)
      (EvalBody.evalComparisonLinksCounted evalUnbounded pe prev holds (⟨op, operand⟩ :: rest) ctxo envo) := by
  have head : StepIn (Tracked entry prior) ι (shiftResult ι.site) (EvalRec.eval evalUnbounded operand ctxp envp)
      (EvalRec.eval evalUnbounded operand ctxo envo) :=
    (StepIn.ask (shiftCounted ι.site) (evalUnbounded (.evalCounted operand ctxp envp))
      (evalUnbounded (.evalCounted operand ctxo envo))).map Prod.fst Prod.fst (fun _ => rfl)
  unfold EvalBody.evalComparisonLinksCounted
  refine head.bind (fun next => ?_)
  have finish : ∀ l r, StepIn (Tracked entry prior) ι (shiftCounted ι.site)
      (applyComparison op pe operand (shiftResult ι.site l) (shiftResult ι.site r) >>= fun linkHolds =>
        EvalRec.evalComparisonLinksCounted evalUnbounded operand (shiftResult ι.site r) (holds && linkHolds) rest
          ctxp envp)
      (applyComparison op pe operand l r >>= fun linkHolds =>
        EvalRec.evalComparisonLinksCounted evalUnbounded operand r (holds && linkHolds) rest ctxo envo) :=
    fun l r => (applyStepT op pe operand l r).bind (fun b => restStep r (holds && b))
  have whole : StepIn (Tracked entry prior) ι (shiftCounted ι.site)
      (materializeVia (EvalRec.demandNeedRecursive evalUnbounded) (shiftResult ι.site prev) >>= fun left =>
        materializeVia (EvalRec.demandNeedRecursive evalUnbounded) (shiftResult ι.site next) >>= fun right =>
          applyComparison op pe operand left right >>= fun linkHolds =>
            EvalRec.evalComparisonLinksCounted evalUnbounded operand right (holds && linkHolds) rest ctxp envp)
      (materializeVia (EvalRec.demandNeedRecursive evalUnbounded) prev >>= fun left =>
        materializeVia (EvalRec.demandNeedRecursive evalUnbounded) next >>= fun right =>
          applyComparison op pe operand left right >>= fun linkHolds =>
            EvalRec.evalComparisonLinksCounted evalUnbounded operand right (holds && linkHolds) rest ctxo envo) :=
    (topViaT N prev).bind fun left => (topViaT N next).bind fun right => finish left right
  cases op
  case eq => exact whole
  case ne => exact whole
  all_goals exact finish prev next

/-- A comparison chain over the tracked domain: its first operand's value, a foreign leaf, then its links. -/
def comparisonCountedT (first : Expr) (links : List ComparisonLink) (ctxp ctxo : EvalCtx) (envp envo : ValEnv)
    (linksStep : ∀ v, StepIn (Tracked entry prior) ι (shiftCounted ι.site)
      (evalUnbounded (.evalComparisonLinksCounted first (shiftResult ι.site v) true links ctxp envp))
      (evalUnbounded (.evalComparisonLinksCounted first v true links ctxo envo))) :
    StepIn (Tracked entry prior) ι (shiftCounted ι.site) (EvalBody.evalComparisonCounted evalUnbounded first links ctxp envp)
      (EvalBody.evalComparisonCounted evalUnbounded first links ctxo envo) :=
  ((StepIn.ask (shiftCounted ι.site) (evalUnbounded (.evalCounted first ctxp envp))
    (evalUnbounded (.evalCounted first ctxo envo))).map Prod.fst Prod.fst (fun _ => rfl)).bind linksStep

/-- A comparison chain's links along production over the tracked domain (`HeapInsertionPrivatePathsCallers.prodLinks`). -/
def prodLinksT (k : Nat) (ctxp ctxo : EvalCtx) (envp envo : ValEnv) :
    (links : List ComparisonLink) → (pe : Expr) → (prev : Result) → (holds : Bool) →
    StepIn (Tracked entry prior) ι (shiftCounted ι.site)
      (evalUnbounded (.evalComparisonLinksCounted pe (shiftResult ι.site prev) holds links ctxp envp))
      (evalUnbounded (.evalComparisonLinksCounted pe prev holds links ctxo envo))
  | [], pe, prev, holds =>
    StepIn.production (c := .evalComparisonLinksCounted pe prev holds [] ctxo envo)
      (c' := .evalComparisonLinksCounted pe (shiftResult ι.site prev) holds [] ctxp envp)
      (StepIn.unchanged (f := shiftCounted ι.site) (Result.bool holds, 1) (Result.bool holds, 1) rfl)
  | ⟨op, operand⟩ :: rest, pe, prev, holds =>
    StepIn.production (c := .evalComparisonLinksCounted pe prev holds (⟨op, operand⟩ :: rest) ctxo envo)
      (c' := .evalComparisonLinksCounted pe (shiftResult ι.site prev) holds (⟨op, operand⟩ :: rest) ctxp envp)
      (linksConsT (NestedT.prod k) pe prev holds op operand rest ctxp ctxo envp envo
        (fun v b => prodLinksT k ctxp ctxo envp envo rest operand v b))

/-- A comparison expression along production over the tracked domain. -/
def prodComparisonT (k : Nat) (first : Expr) (links : List ComparisonLink) (ctxp ctxo : EvalCtx)
    (envp envo : ValEnv) :
    StepIn (Tracked entry prior) ι (shiftCounted ι.site) (evalUnbounded (.evalCounted (.comparison first links) ctxp envp))
      (evalUnbounded (.evalCounted (.comparison first links) ctxo envo)) :=
  StepIn.production (c := .evalCounted (.comparison first links) ctxo envo)
    (c' := .evalCounted (.comparison first links) ctxp envp)
    (StepIn.nested (StepIn.production (c := .evalComparisonCounted first links ctxo envo)
      (c' := .evalComparisonCounted first links ctxp envp)
      (comparisonCountedT first links ctxp ctxo envp envo
        (fun v => prodLinksT k ctxp ctxo envp envo links first v true))))

/-- **The `.Algorithm` receiver read of a comparison over the tracked domain**
    (`HeapInsertionPrivatePathsCallers.comparisonReceiver`). -/
def comparisonReceiverT (k : Nat) (first : Expr) (links : List ComparisonLink) (ctx : EvalCtx) (env : ValEnv) :
    StepIn (Tracked entry prior) ι (shiftResult ι.site) (invocationReceiverValue (.comparison first links) ctx env)
      (invocationReceiverValue (.comparison first links) ctx env) :=
  (constStepT (resolveDotReceiver_comparison first links ctx)).bind fun found =>
    match found with
    | none => StepIn.nested ((prodComparisonT k first links ctx ctx env env).map Prod.fst Prod.fst (fun _ => rfl))
    | some t => StepIn.ask (shiftResult ι.site)
        (evalUnbounded (.referenceReceiverValue (.comparison first links) t ctx env))
        (evalUnbounded (.referenceReceiverValue (.comparison first links) t ctx env))

/-- **A REFUSED TAIL KEEPS EVERY HISTORY**: `.Algorithm` rejects a value that is no call reference at the state it
    started from, on both sides, under the records it started with. -/
theorem refused_tail_tracked {past : List RunEvent} {v : Result} (hv : NotCallRef v) (argsOpt : Option OutputBundle)
    (ctx : EvalCtx) (env : ValEnv) {K : CountedResult → Domain} {S : List PathCell} {t : EvalState}
    (hf : PathsFrame ι S t) (hp : RunHistory entry past S t) :
    ReplyIn (Tracked entry past) ι (shiftCounted ι.site) (algorithmOfValue (shiftResult ι.site v) argsOpt ctx env)
      (algorithmOfValue v argsOpt ctx env) K S t :=
  replyIn_exact (.error (.typeMismatch (algorithmRequiresCallReferenceMessage v))) S t
    (algorithmOfValue_refused_run hv argsOpt ctx env t)
    (by rw [algorithmOfValue_refused_run (notCallRef_shift ι.site hv), algorithmRequiresCallReferenceMessage_shift]; rfl)
    (Grows.refl _ _) (Nat.le_refl _) hf ⟨[], hp⟩ nofun

/-- **THE `.Algorithm` BRIDGE ON A COMPARISON RECEIVER, OVER THE TRACKED DOMAIN.**
    `HeapInsertionPrivatePathsReplies.algorithm_core_bridge_tracked` at `(a == b).Algorithm(…)`: the receiver read is
    the tracked comparison receiver from the flight, whose births (the top-level materializations of `==` and `!=`
    and every nested birth up to depth `k`) are events of the history; the tail refuses the Boolean on both sides and
    keeps every history. `kread` and `hentry` are derived as in
    `HeapInsertionPrivatePathsCallers.algorithm_core_bridge_paths_comparison_at`: the read's exit frame and the
    flight's `PlanCallees`. The final records have their run history from the flight (every record born by its own
    allocation, with its premises and its installed source), are hidden, and keep their installed triples. What
    remains is the receiver's tracked obligations: its operand values and the chain's foreign leaves, each from an
    entry in the tracked domain, and births deeper than `k`. -/
theorem algorithm_core_bridge_comparison_tracked (k : Nat) (a : Nat) (shape : NeedPlan.CallShape) (first : Expr)
    (links : List ComparisonLink) (fallback : Expr) (x : EvalState) (ca : NeedCell)
    (hedge : shape.callee = .dotMember (.comparison first links) "Algorithm" fallback none)
    (ha : x.needs[a]? = some ca) (hshape : NeedPlan.ofSuspension? ca.suspension = some shape)
    (hroute : ca.route = some .algorithm) (hnone : ca.callee = none)
    (hinv : Inv x) (hplans : PlanCallees x)
    (hneeds : (comparisonReceiverT (entry := x) (prior := [])
      (ι := planInsertion x.needs.size a shape.callee shape.caller shape.values .evaluating) k first links
      shape.caller shape.values).needs (fun _ _ _ => True) [] x)
    (hcomp : ProductionCompletes
      (algorithmProduction shape.ctxMsg (.comparison first links) shape.args shape.caller shape.values) x) :
    ∃ S more, Grows x.needs.size [] S ∧
      ((ordinaryCall productionPlanRoute a shape .algorithm).runState x).1 =
        shiftOutcome (shiftCounted (finalInsertion x a shape (.comparison first links)).site)
          ((algorithmProduction shape.ctxMsg (.comparison first links) shape.args shape.caller shape.values).runState
            x).1 ∧
      InsertedPaths (finalInsertion x a shape (.comparison first links)) S
        ((ordinaryCall productionPlanRoute a shape .algorithm).runState x).2
        ((algorithmProduction shape.ctxMsg (.comparison first links) shape.args shape.caller shape.values).runState
          x).2 ∧
      RunHistory x more S
        ((algorithmProduction shape.ctxMsg (.comparison first links) shape.args shape.caller shape.values).runState
          x).2 ∧
      Hidden S
        ((algorithmProduction shape.ctxMsg (.comparison first links) shape.args shape.caller shape.values).runState
          x).2 ∧
      (∀ r ∈ S, Installed
        ((algorithmProduction shape.ctxMsg (.comparison first links) shape.args shape.caller shape.values).runState
          x).2 r) ∧
      ∀ r ∈ S, ∃ before v, RunEvent.allocate before v r.visiting ∈ more ∧
        r.cell = before.needs.size + 1 ∧ v.isLazy = true ∧ Inv before ∧ RV before.needs v ∧
        HoldsAt ((algorithmProduction shape.ctxMsg (.comparison first links) shape.args shape.caller
          shape.values).runState x).2.needs before.needs.size (.ready (v, Result.valueCount v)) := by
  have rread : ∀ s, s = x → ReplyIn (Tracked x [])
      (planInsertion x.needs.size a shape.callee shape.caller shape.values .evaluating)
      (shiftResult ⟨x.needs.size, 2⟩) (invocationReceiverValue (.comparison first links) shape.caller shape.values)
      (invocationReceiverValue (.comparison first links) shape.caller shape.values) (fun _ _ _ => True) [] s := by
    intro s hs
    rw [hs]
    exact (comparisonReceiverT k first links shape.caller shape.values).sound _ [] x (tracked_start x) hneeds
  have read := insertedPathsAt_of_replyAt (D := fun S s => S = [] ∧ s = x) (by
    rintro _ s ⟨rfl, hs⟩
    exact (rread s hs).replyAt)
  have kread := keeps_unrecorded_of_paths_read read
  have refused : ∀ v t, After (· = x) (invocationReceiverValue (.comparison first links) shape.caller shape.values)
      v t → NotCallRef v :=
    fun _ _ ⟨s, _, hrun⟩ => comparison_receiver_refused first links shape.caller shape.values s _ _ hrun
  exact algorithm_core_bridge_tracked (· = x) a shape (.comparison first links) fallback x ca hedge
    (fun _ h => Expr.noConfusion h) ha hshape hroute hnone hinv rfl rread kread
    (HeapInsertionInvariant.tail_entries_planCallees _ _ _ (by rintro _ rfl; exact hplans))
    (fun v _ t _ hA hf hp => refused_tail_tracked (refused v t hA) _ _ _ hf hp)
    (fun v => ktail_refused kread v (refused v) _ _ _) hcomp

end Comparison

end KatLang.HeapInsertionPrivatePathsForeign
