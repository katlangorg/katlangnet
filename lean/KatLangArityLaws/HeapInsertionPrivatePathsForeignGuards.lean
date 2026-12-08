import KatLangArityLaws.HeapInsertionPrivatePathsForeign
import KatLangArityLaws.HeapInsertionPrivatePathsRepliesGuards

open KatLang KatLang.CallPlan KatLang.EvaluatorCore KatLang.HeapInsertion
open KatLang.HeapInsertionPrivatePaths KatLang.HeapInsertionPrivatePathsBody KatLang.HeapInsertionPrivatePathsAt
open KatLang.HeapInsertionPrivatePathsRun KatLang.HeapInsertionPrivatePathsReplies
open KatLang.HeapInsertionPrivatePathsForeign
open KatLang.HeapInsertionPrivatePathsGuards (ins readyCell)
open KatLang.HeapInsertionPrivatePathsRunGuards.CycleBorn (before value)
open KatLang.HeapInsertionPrivatePathsRepliesGuards.DepthOne (frame_before frame_after naming)
open KatLang.HeapInsertionPrivatePathsRepliesGuards.TrackedBirth (inv_before rv_value tracked_birth birth_hidden)
open KatLang.AddressInvariant (Mentions)
open KatLang.RecursiveMapWholeRead (matAlloc markEvaluating)

/-!
# Checks: private paths at the foreign replies the chain reaches (E-18.11)

`HeapInsertionPrivatePathsForeign` states the residual facts of the materializer chain's foreign replies at the
cells it reaches, and carries the run history through `Nested.prod`. These checks exercise it in the kernel.

* § 1 THE DEMAND SHELL. On the birth state of `HeapInsertionPrivatePathsRunGuards.CycleBorn` (record `⟨5, [1]⟩`), the
  VALUE demand of the unrelated Ready cell 2 is a tracked reply with a private answer, with every premise decided
  (`ready_cell_tracked`); with the birth's history it is a reply over the tracked domain (`ready_cell_in_history`), and
  it discharges the untracked chain's `demandReq` leaf (`ready_cell_leaf`). On a heap whose cell 2 holds the bare
  position 1, the demand of 2 is the shell over the demand of 1, both arms proved (`position_cell_tracked`).
  The Ready demand of 2 also discharges the `sourceReqT` of a born application with a bare source (`born_source_leaf`).
* § 2 FAILING CONTROL: `NoApplication` CANNOT BE DROPPED. `Hidden` lets a record's application name its own path
  (`hidden_write_application`). A history step that stores the bare position 5 as the memo of the application 6 keeps
  the record hidden (`memo_state_hidden`, `memo_state_history`). Every other premise of `demand_reached_tracked` holds
  at cell 6 (`memo_premises`), yet its demand answers the position 5 (`memo_demand_run`), so no tracked reply with a
  private answer exists there (`memo_names_record`).
* § 3 THE TRACKED CHAIN AT DEPTH 1. `NestedT.prod 1`'s obligations at the `CycleBorn` birth are the frame at the
  tail's entry (`cycle_needsT`, by `Iff.rfl`), so `born_tracked_at 0` gives the born demand over the tracked domain
  from the state BEFORE the birth, the allocation an event of the history (`born_cycle_trackedT`). A deeper birth's
  obligation is a tracked reply with a private answer (`depth_zero_needs`). FAILING CONTROL: a source naming the
  record asks the tracked chain's VALUE leaf for a cell no record names, which is false (`named_record_refusedT`).
* § 4 Axiom audit.
-/

namespace KatLang.HeapInsertionPrivatePathsForeignGuards

/-! ## 1. The demand shell -/

/-- The birth state of `CycleBorn` and its record. -/
abbrev born : EvalState := matAlloc before value [1]
abbrev rec5 : List PathCell := [⟨5, [1]⟩]

theorem frame_born : PathsFrame ins rec5 born :=
  ⟨by decide, fun _ hr => List.mem_singleton.1 hr ▸ ⟨_, rfl, rfl, Or.inl rfl⟩⟩

/-- **THE READY ARM, every premise decided.** Cell 2 (Ready `99`) of the birth state: live, no record, no record's
    application; its demand enters, answers its payload and completes, keeping every history, with a private
    answer. -/
theorem ready_cell_tracked :
    TrackedReply before ins (shiftCounted ins.site) (EvalRec.demandNeedRecursive evalUnbounded (ins.site.addr 2))
      (EvalRec.demandNeedRecursive evalUnbounded 2) (fun v R _ => ValuePrivate R v.1 ∧ True) rec5 born :=
  demand_ready_tracked frame_born rfl rfl rfl nofun (by unfold NoRecord; decide) (by unfold NoApplication; decide)
    trivial

/-- With the birth's own history (the allocation an event of it): a reply over the tracked domain. -/
theorem ready_cell_in_history :
    ReplyIn (Tracked before []) ins (shiftCounted ins.site)
      (EvalRec.demandNeedRecursive evalUnbounded (ins.site.addr 2)) (EvalRec.demandNeedRecursive evalUnbounded 2)
      (fun v R _ => ValuePrivate R v.1 ∧ True) rec5 born :=
  ready_cell_tracked.tracked tracked_birth

/-- **The untracked chain's `demandReq` leaf, discharged** by the tracked reply at a tracked entry. -/
theorem ready_cell_leaf :
    (demandReq (ι := ins) evalUnbounded evalUnbounded 2).needs (fun v R _ => ValuePrivate R v.1 ∧ True) rec5 born :=
  demandReq_needs_of_tracked frame_born (by decide) (by unfold NoRecord; decide) tracked_birth ready_cell_tracked

/-- A heap whose cell 2 is the bare position 1 (Ready `9`). -/
abbrev posHeap : EvalState := { needs := #[readyCell (.atom 0), readyCell (.atom 9), readyCell (.deferred 1)] }

theorem frame_pos : PathsFrame ins [] posHeap := ⟨by decide, fun _ h => nomatch h⟩

theorem frame_pos_entered : PathsFrame ins [] (markEvaluating posHeap 2) := ⟨by decide, fun _ h => nomatch h⟩

/-- **THE BARE-POSITION ARM OVER THE READY ARM.** The demand of cell 2 is the shell over the demand of position 1,
    from the state where 2 is evaluating; that demand is the Ready arm. Both proved, no premise left. -/
theorem position_cell_tracked :
    TrackedReply posHeap ins (shiftCounted ins.site) (EvalRec.demandNeedRecursive evalUnbounded (ins.site.addr 2))
      (EvalRec.demandNeedRecursive evalUnbounded 2) (fun v R _ => ValuePrivate R v.1 ∧ True) [] posHeap :=
  demand_position_tracked frame_pos rfl rfl rfl nofun
    (demand_ready_tracked frame_pos_entered rfl rfl rfl nofun nofun nofun trivial)

/-- The born application with a bare source reaches a production `sourceReqT` leaf, discharged by the Ready
    demand of cell 2 after entering the source. -/
theorem born_source_leaf :
    (sourceReqT (entry := before) (prior := []) (ι := ins) 4).needs (fun _ _ _ => True) rec5
      (afterPath (matAlloc before (.deferred 2) [1]) 4 [1]) := by
  let t := afterPath (matAlloc before (.deferred 2) [1]) 4 [1]
  have hf : PathsFrame ins rec5 t :=
    ⟨by decide, fun _ hr => List.mem_singleton.1 hr ▸ ⟨_, rfl, rfl, Or.inr rfl⟩⟩
  have hno : NoRecord rec5 4 := by unfold NoRecord; decide
  have hval : AddressInvariant.RV before.needs (.deferred 2) := by
    intro a ha
    cases ha
    decide
  have htr := (tracked_start before).allocate (.deferred 2) [1] rfl inv_before hval (fun _ h => nomatch h)
  have hp := tracked_afterPath htr 4 [1]
  have hreply : TrackedReply before ins (shiftCounted ins.site) (evalUnbounded (argumentCall (ins.site.addr 4)))
      (evalUnbounded (argumentCall 4)) (fun v R _ => ValuePrivate R v.1 ∧ True) rec5 t :=
    sourceReq_born_position (s := before) (S := []) (vis := [1]) (fun _ h => nomatch h) hf
      (demand_ready_tracked (pathsFrame_writeState .evaluating hno hf) rfl rfl rfl nofun
        (by unfold NoRecord; decide) (by unfold NoApplication; decide) trivial)
  exact ⟨⟨hf, by decide, hno⟩, hreply.tracked hp⟩

/-! ## 2. Failing control: `NoApplication` cannot be dropped -/

/-- `Hidden` lets a record's APPLICATION name its path: a state write keeps the records hidden when every record its
    state names has the written cell as its application. -/
theorem hidden_write_application {S : List PathCell} {t : EvalState} (h : Hidden S t) (a : Nat) (st : NeedState)
    (hst : ∀ r ∈ S, StateNames r.cell st → a = r.cell + 1) : Hidden S (writeState t a st) := by
  intro r hr
  obtain ⟨hc, hact, hcache, halias⟩ := h r hr
  refine ⟨?_, hact, hcache, halias⟩
  intro i c hi hn
  by_cases hia : a = i
  · subst hia
    rw [writeState_get_self] at hi
    cases hu : t.needs[a]? with
    | none => rw [hu] at hi; cases hi
    | some c0 =>
      rw [hu, Option.map_some, Option.some.injEq] at hi
      subst hi
      rcases hn with hn | hn | hn | hn | hn
      · exact hc a c0 hu (Or.inl hn)
      · exact hst r hr hn
      · exact hc a c0 hu (Or.inr (Or.inr (Or.inl hn)))
      · exact hc a c0 hu (Or.inr (Or.inr (Or.inr (Or.inl hn))))
      · exact hc a c0 hu (Or.inr (Or.inr (Or.inr (Or.inr hn))))
  · rw [writeState_get_ne t st hia] at hi
    exact hc i c hi hn

/-- The birth state with the bare position 5 (the record's path) stored as the memo of the application 6. -/
abbrev memo : EvalState := writeState born 6 (.completed (.ok (.deferred 5, 1)))

/-- The record stays hidden: only its application names it. -/
theorem memo_state_hidden : Hidden rec5 memo :=
  hidden_write_application birth_hidden 6 _ (fun r hr _ => by obtain rfl := List.mem_singleton.1 hr; rfl)

/-- The memo state is reached by a run history from `before`: the allocation, then that write. -/
theorem memo_state_history : RunHistory before [.step, .allocate before value [1]] rec5 memo :=
  (RunHistory.start.allocate value [1] rfl inv_before rv_value (fun _ h => nomatch h)).step
    (heapExt_writeState _ _ _) memo_state_hidden

/-- **Every other premise of `demand_reached_tracked` holds at cell 6**: the frame, a live cell that no record names,
    and what the completed case owes (nothing, under the trivial continuation). Only `NoApplication` fails. -/
theorem memo_premises :
    PathsFrame ins rec5 memo ∧ NoRecord rec5 6 ∧ ¬ NoApplication rec5 6 ∧
      ∃ c, memo.needs[6]? = some c ∧ DemandOwes before ins 6 c (fun _ _ _ => True) rec5 memo :=
  ⟨⟨by decide, fun _ hr => List.mem_singleton.1 hr ▸ ⟨_, rfl, rfl, Or.inl rfl⟩⟩, by unfold NoRecord; decide,
    fun h => h ⟨5, [1]⟩ (List.mem_singleton_self _) rfl, ⟨_, rfl, fun _ _ => trivial⟩⟩

/-- The demand of cell 6 answers its memo, the position 5. -/
theorem memo_demand_run :
    (EvalRec.demandNeedRecursive evalUnbounded 6).runState memo = (.ok (.deferred 5, 1), memo) := by
  have hs : (evalStep evalUnbounded (.demandNeedRecursive 6)).runState memo = (.ok (.deferred 5, 1), memo) := by
    rw [evalStep_demandNeedRecursive]
    exact NeedControl.Memo.completed_sticky _ _ _ 6 memo _ _ rfl rfl
  show (evalUnbounded (.demandNeedRecursive 6)).runState memo = _
  rw [production_eq_step_or_entry, hs]
  rfl

/-- **FAILING CONTROL.** Without `NoApplication` the shell's conclusion fails: from the memo state's history the
    demand of cell 6 completes with an answer that names the record, so no tracked reply with a private answer
    exists there. -/
theorem memo_names_record :
    ¬ TrackedReply before ins (shiftCounted ins.site) (EvalRec.demandNeedRecursive evalUnbounded (ins.site.addr 6))
      (EvalRec.demandNeedRecursive evalUnbounded 6) (fun v R _ => ValuePrivate R v.1 ∧ True) rec5 memo := by
  intro h
  obtain ⟨R, ⟨N, hR, -⟩, -, -, -, -, hk⟩ := (h _ memo_state_history).2 (by rw [memo_demand_run]; intro e; cases e)
  have hmem : (⟨5, [1]⟩ : PathCell) ∈ R := hR ▸ List.mem_append_left _ (List.mem_singleton_self _)
  exact (hk (.deferred 5, 1) (by rw [memo_demand_run])).1 _ hmem (Mentions.deferred 5)

/-! ## 3. The tracked chain at depth 1 -/

/-- **The tracked chain's obligations at depth 1 reduce** to the records' frame at the tail's entry, as for the
    untracked chain (`HeapInsertionPrivatePathsRepliesGuards.DepthOne.cycle_needs`). -/
theorem cycle_needsT (K : CountedResult → Domain) :
    (NestedT.prod (entry := before) (prior := []) (ι := ins) 1).needs before.needs.size value [1] K rec5 born ↔
      PathsFrame ins rec5 (afterSource born 4 value [1]) :=
  Iff.rfl

/-- **A TRACKED REPLY AT DEPTH 1, THROUGH THE GENERIC CHAIN.** `born_tracked_at 0` from the state BEFORE the birth:
    the allocation is an event of the history from `before`, and the born demand keeps that history. -/
theorem born_cycle_trackedT : ReplyIn (Tracked before []) ins (shiftCounted ins.site)
    (EvalRec.demandNeedRecursive evalUnbounded (ins.site.addr 6)) (EvalRec.demandNeedRecursive evalUnbounded 6)
    (fun _ _ _ => True) rec5 born :=
  born_tracked_at 0 before value [1] _ [] rfl frame_before (tracked_start before) inv_before rv_value
    (fun _ h => nomatch h) ((cycle_needsT _).2 frame_after)

/-- A deeper birth's obligation is a tracked reply from its birth state. -/
theorem depth_zero_needs {ι : Insertion} {entry : EvalState} {prior : List RunEvent} (n : Nat) (w : Result)
    (vis : List Nat) (K : CountedResult → Domain) (S : List PathCell) (t : EvalState) :
    (NestedT.prod (entry := entry) (prior := prior) (ι := ι) 0).needs n w vis K S t ↔
      TrackedReply entry ι (shiftCounted ι.site) (EvalRec.demandNeedRecursive evalUnbounded (ι.site.addr (n + 2)))
        (EvalRec.demandNeedRecursive evalUnbounded (n + 2)) (fun v R u => ValuePrivate R v.1 ∧ K v R u) S t :=
  Iff.rfl

/-- **FAILING CONTROL.** A source that names the record: the tracked chain's depth-1 obligations reduce to its VALUE
    leaf for cell 5, which asks that no record names it: false. -/
theorem named_record_refusedT (K : CountedResult → Domain) :
    ¬ (NestedT.prod (entry := before) (prior := []) (ι := ins) 1).needs before.needs.size naming [1] K rec5
      (matAlloc before naming [1]) :=
  fun h => h.1.2.2 ⟨5, [1]⟩ (List.mem_singleton_self _) rfl

/-! ## 4. Axiom audit -/

/-- info: 'KatLang.HeapInsertionPrivatePathsForeign.tracked_births' depends on axioms: [propext] -/
#guard_msgs (whitespace := lax) in #print axioms KatLang.HeapInsertionPrivatePathsForeign.tracked_births

/-- info: 'KatLang.HeapInsertionPrivatePathsForeign.TrackedReply.births' depends on axioms: [propext, Classical.choice, Quot.sound] -/
#guard_msgs (whitespace := lax) in #print axioms KatLang.HeapInsertionPrivatePathsForeign.TrackedReply.births

/-- info: 'KatLang.HeapInsertionPrivatePathsForeign.demand_reached_tracked' depends on axioms: [propext, Classical.choice, Quot.sound] -/
#guard_msgs (whitespace := lax) in #print axioms KatLang.HeapInsertionPrivatePathsForeign.demand_reached_tracked

/-- info: 'KatLang.HeapInsertionPrivatePathsForeign.sourceReq_born_position' depends on axioms: [propext, Classical.choice, Quot.sound] -/
#guard_msgs (whitespace := lax) in #print axioms KatLang.HeapInsertionPrivatePathsForeign.sourceReq_born_position

/-- info: 'KatLang.HeapInsertionPrivatePathsForeign.demandReq_needs_of_tracked' depends on axioms: [propext, Classical.choice, Quot.sound] -/
#guard_msgs (whitespace := lax) in #print axioms KatLang.HeapInsertionPrivatePathsForeign.demandReq_needs_of_tracked

/-- info: 'KatLang.HeapInsertionPrivatePathsForeign.consumer_after_bind_paths_of_tracked_demands' depends on axioms: [propext, Classical.choice, Quot.sound] -/
#guard_msgs (whitespace := lax) in #print axioms KatLang.HeapInsertionPrivatePathsForeign.consumer_after_bind_paths_of_tracked_demands

/-- info: 'KatLang.HeapInsertionPrivatePathsForeign.materializeVia_tracked_at' depends on axioms: [propext, Classical.choice, Quot.sound] -/
#guard_msgs (whitespace := lax) in #print axioms KatLang.HeapInsertionPrivatePathsForeign.materializeVia_tracked_at

/-- info: 'KatLang.HeapInsertionPrivatePathsForeign.born_tracked_at' depends on axioms: [propext, Classical.choice, Quot.sound] -/
#guard_msgs (whitespace := lax) in #print axioms KatLang.HeapInsertionPrivatePathsForeign.born_tracked_at

/-- info: 'KatLang.HeapInsertionPrivatePathsForeign.algorithm_core_bridge_comparison_tracked' depends on axioms: [propext, Classical.choice, Quot.sound] -/
#guard_msgs (whitespace := lax) in #print axioms KatLang.HeapInsertionPrivatePathsForeign.algorithm_core_bridge_comparison_tracked

/-- info: 'KatLang.HeapInsertionPrivatePathsForeignGuards.position_cell_tracked' depends on axioms: [propext, Classical.choice, Quot.sound] -/
#guard_msgs (whitespace := lax) in #print axioms KatLang.HeapInsertionPrivatePathsForeignGuards.position_cell_tracked

/-- info: 'KatLang.HeapInsertionPrivatePathsForeignGuards.born_source_leaf' depends on axioms: [propext, Classical.choice, Quot.sound] -/
#guard_msgs (whitespace := lax) in #print axioms KatLang.HeapInsertionPrivatePathsForeignGuards.born_source_leaf

/-- info: 'KatLang.HeapInsertionPrivatePathsForeignGuards.memo_names_record' depends on axioms: [propext, Classical.choice, Quot.sound] -/
#guard_msgs (whitespace := lax) in #print axioms KatLang.HeapInsertionPrivatePathsForeignGuards.memo_names_record

/-- info: 'KatLang.HeapInsertionPrivatePathsForeignGuards.born_cycle_trackedT' depends on axioms: [propext, Classical.choice, Quot.sound] -/
#guard_msgs (whitespace := lax) in #print axioms KatLang.HeapInsertionPrivatePathsForeignGuards.born_cycle_trackedT

end KatLang.HeapInsertionPrivatePathsForeignGuards
