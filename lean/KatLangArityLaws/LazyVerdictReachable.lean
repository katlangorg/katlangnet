import KatLangArityLaws.VerdictProvenanceProduction
import KatLangArityLaws.ValidationFrame
import KatLangArityLaws.HeapInsertionPrivatePathsRun

open KatLang KatLang.EvaluatorCore KatLang.VerdictProvenance
open KatLang.HeapAddressValidity (ValidCtx ValidSourced)
open KatLang.AddressInvariant (entry_ctx_valid)
open KatLang.FiniteLoopSurface (OkSat okSat_call)
open KatLang.RecursiveMapWholeRead (markEvaluating markCompleted)
open KatLang.HeapInsertionPrivatePathsRun (finishAt step_suspended_run)

/-!
# Reachable lazy-list verdict cells and their producing steps (ledger E-24 (viii))

`LazyStepVerdicts` proves THE VERDICT LAW for one step: a completed `keptBuiltin` or `takenBuiltin` step is a
Boolean at count one. `LazyStepVerdictsGuards` observes, on four public runs, which application produced each
`filter` marker (the producer census). This module lifts both to every state REACHABLE from `EvalState.empty`,
over the whole-evaluator invariant of `VerdictProvenance*.lean` (the E-5 address invariant with two more clauses
and the suspension-preserving heap order `HeapExt`):

* PROVENANCE. In every reachable state, every verdict address of every pending-list candidate in every stored value
  — a Ready payload, a completed VALUE, a captured value environment, a saved activation, a property-cache entry —
  is a WELL-FORMED VERDICT CELL (`WFVerdict`): the cell holds the `keptBuiltin` or `takenBuiltin` application that a
  stage allocated for it, in one of the three census forms. Over KNOWN POSITIONS the marker is a Ready source index,
  the offset that same cell and the source the Ready empty pending list; over a PENDING LIST the source is the Ready
  list of the source candidates, the offset the candidate's Ready index and the marker the source candidate's own
  verdict cell (well-formed again); a `take` verdict holds a Ready positive limit and its own source verdict
  (well-formed again). The same holds of every pending list a successful operation returns from a reachable state,
  a VALUE demand and a collection binding included (`Reachable.inv`, `reachable_cell_values`,
  `reachable_demand_value`, `reachable_bound_candidates`, `wfVerdict_producer`).
* DEMAND. In every reachable state every completed VALUE of a verdict cell is a Boolean at count one
  (`reachable_memo`), and every successful VALUE demand of a verdict cell returns a Boolean at count one
  (`demand_verdict`). A suspended verdict cell's demand runs its PRODUCING STEP — the builtin application of its
  formed supply, `.applyBuiltinCounted b (suppliedArgs cells) caller values`, from the state with the cell marked
  `evaluating` — returns exactly that step's result and stores it (`demand_suspended_step`); a completed one returns
  its memo with nothing changed (`demand_completed_verdict`). In both cases `reachable_demand_producer` identifies
  the captured application and supplies an entry state in which that address held the suspended application.
  Running its builtin from that state with the address marked evaluating returns the observed Boolean and count.
* PUBLIC OUTPUT. A public run (`runResultM`) from a reachable state ends in a reachable state
  (`Reachable.public`), and a returned value keeps the provenance clause in the final heap (`public_verdicts`); for
  `runResultWithState` the final heap's verdict memos, its stored pending lists and the returned value are covered,
  and every later successful demand of a verdict address from it returns a Boolean at count one
  (`runResultWithState_verdicts`, `runResultWithState_reachable`, `runResultWithState_stored_demand`).
* THE ALLOCATION LAWS. `HeapInsertionPendingStages`' exact allocation counts are steps of the heap order
  (`appends_heapExt`), and read with the stage contracts they say that a lazy `filter`, a positive `take` and a `map`
  over a pending list complete from every state and append exactly `1 + 2n`, `2 + 2n` and `n` cells. Given the
  invariant and valid stage inputs, they preserve it and return candidates naming well-formed verdict cells (`filterCandidates_verdicts`, `takeCandidates_verdicts`,
  `mapCandidates_verdicts`).

PREMISES. `Reachable` closes `EvalState.empty` under production operations whose inputs satisfy their call
contract (`CallPre`) in the current heap — the condition every operation the evaluator itself issues meets
(`VerdictProvenanceBodies.evalStep_sound`). The premise is necessary: on a host-built state holding a forged pending
list whose verdict cell holds a number, the VALUE demand of that verdict address succeeds with the number
(`LazyVerdictReachableGuards`). The producer census over ALL kept applications of a heap is not a reachable-run
property for host-built trees: an internal step written as a callee allocates a `keptBuiltin` application over
cells no stage arranged (the guards show one over two cells, through `reduce`, in the production run of the
identified tree); the provenance clause constrains the verdict cells pending lists name, and the memo clause every
verdict application. The public run no longer starts such a run: both admission checks refuse a tree that holds an
internal pipeline step (`internalOperationViolation?`), but `Reachable` does not
go through admission.
-/

namespace KatLang.LazyVerdictReachable

/-! ## 1. Reachable states -/

/-- **REACHABLE STATES**: the closure of the empty state under production operations whose inputs satisfy their
    call contract in the current heap. The operation and its inputs may be chosen independently at each step. -/
inductive Reachable : EvalState → Prop
  | empty : Reachable EvalState.empty
  | step {s : EvalState} (c : EvalCall) : Reachable s → CallPre c s.needs →
      Reachable ((evalUnbounded c).runState s).2

/-- **EVERY REACHABLE STATE SATISFIES THE VERDICT INVARIANT.** -/
theorem Reachable.inv {s : EvalState} (h : Reachable s) : Inv s := by
  induction h with
  | empty => exact empty_inv
  | step c _ pc ih => exact (production_sound_all c _ ih pc).1

/-! ## 2. Provenance -/

/-- The resolved arguments a deferred application's VALUE demand passes to a builtin callee
    (`EvalBody.evalSuppliedCallCounted`). -/
def suppliedArgs (cells : List NeedSupply.Sourced) : List ResolvedArgumentAlgorithm :=
  cells.map DotFunnel.sourcedArgument

/-- **THE PRODUCER OF A WELL-FORMED VERDICT CELL**: the cell holds a verdict step applied to a formed supply. Its
    VALUE demand runs that step (`demand_suspended_step`). -/
theorem wfVerdict_producer {h : Array NeedCell} {a : Nat} (v : WFVerdict h a) :
    ∃ b cells caller values name, VerdictBuiltin b ∧ HoldsAt h a (.applied (.builtin b) cells caller values name) := by
  cases v with
  | known ha _ _ => exact ⟨_, _, _, _, _, .inl rfl, ha⟩
  | pendingKept ha _ _ _ _ => exact ⟨_, _, _, _, _, .inl rfl, ha⟩
  | taken ha _ _ _ _ _ _ => exact ⟨_, _, _, _, _, .inr rfl, ha⟩

/-- The verdict cells a value names are well-formed: every candidate of a pending list at any depth of sequence and
    list values. -/
theorem RV.verdicts {h : Array NeedCell} {r : Result} (v : RV h r) {x : Nat} (m : VerdictMention r x) :
    WFVerdict h x := v.2 x m

/-- A pending list's candidates, at the top. -/
theorem RV.candidate {h : Array NeedCell} {cs : List (Nat × Nat)} (v : RV h (.pendingList cs)) {c : Nat × Nat}
    (m : c ∈ cs) : c.1 < h.size ∧ WFVerdict h c.2 := RV.pendingList_iff.1 v c m

/-- **PROVENANCE OF THE STORED VALUES.** In a reachable state, the Ready payload and the completed VALUE of every
    cell name only well-formed verdict cells. -/
theorem reachable_cell_values {s : EvalState} (hs : Reachable s) {a : Nat} {c : NeedCell}
    (hc : s.needs[a]? = some c) :
    (∀ v, c.suspension = .ready v → RV s.needs v.1) ∧
    (∀ v, c.state = .completed (.ok v) → RV s.needs v.1) := by
  have vc := (hs.inv).cells a c hc
  refine ⟨fun v e => ?_, fun v e => ?_⟩
  · have := vc.susp
    rw [e] at this
    exact this
  · have := vc.state
    rw [e] at this
    exact this

/-- **THE VERDICT MEMO.** In a reachable state, every completed VALUE of a verdict cell is a Boolean at count
    one. -/
theorem reachable_memo {s : EvalState} (hs : Reachable s) {a : Nat} {c : NeedCell} (hc : s.needs[a]? = some c)
    (hv : VerdictSusp c.suspension) {r : CountedResult} (e : c.state = .completed (.ok r)) : VerdictValue r :=
  (((hs.inv).cells a c hc).memo hv r e).1

/-- **PROVENANCE OF A DEMANDED VALUE.** From a reachable state, a successful VALUE demand of ANY cell returns a value
    naming only well-formed verdict cells of the heap it leaves, which is reachable again. -/
theorem reachable_demand_value {s : EvalState} (hs : Reachable s) (a : Nat) {r : CountedResult} {t : EvalState}
    (hr : (demandNeedRecursive a).runState s = (.ok r, t)) : RV t.needs r.1 ∧ Reachable t := by
  have hp := production_sound_all (.demandNeedRecursive a) s hs.inv trivial
  have ht : ((evalUnbounded (.demandNeedRecursive a)).runState s).2 = t := by
    show ((demandNeedRecursive a).runState s).2 = t
    rw [hr]
  refine ⟨?_, ht ▸ Reachable.step (.demandNeedRecursive a) hs trivial⟩
  have := hp.2.2 r (by show ((demandNeedRecursive a).runState s).1 = _; rw [hr])
  rw [show ((evalUnbounded (.demandNeedRecursive a)).runState s).2.needs = t.needs from by rw [ht]] at this
  exact this

/-- **PROVENANCE AT THE COLLECTION BINDING.** From a reachable state, the pending candidates the binder of a lazy
    stage returns name well-formed verdict cells. -/
theorem reachable_bound_candidates {s : EvalState} (hs : Reachable s) (b : Builtin) (metadata : SequenceBuiltinMetadata)
    (args : List ResolvedArgumentAlgorithm) (ctx : EvalCtx)
    (hpre : CallPre (.bindSequenceBuiltinArguments b metadata args ctx) s.needs)
    {cs : List (Nat × Nat)} {controls : List PreparedSequenceBuiltinSuffixArg} {t : EvalState}
    (hr : (evalUnbounded (.bindSequenceBuiltinArguments b metadata args ctx)).runState s =
      (.ok (.pendingCandidates cs controls), t)) :
    CandV t.needs cs := by
  have hp := production_sound_all (.bindSequenceBuiltinArguments b metadata args ctx) s hs.inv hpre
  rw [hr] at hp
  exact hp.2.2 _ rfl |>.1

/-! ## 3. Demand -/

/-- The production dispatch of a verdict application's formed supply IS its producing step, for every entry state,
    completed or not. -/
theorem production_dispatch_step (b : Builtin) (cells : List NeedSupply.Sourced) (caller : EvalCtx) (values : ValEnv)
    (name : String) (s : EvalState) :
    (evalUnbounded (.evalSuppliedCallCounted .none (.builtin b) cells caller values name)).runState s =
      (evalUnbounded (.applyBuiltinCounted b (suppliedArgs cells) caller values)).runState s := by
  exact congrArg (fun m => EvalM.runState m s) (DotFunnel.supplied_builtin_production .none b cells caller values name)

/-- THE VERDICT LAW of a producing step, at production (`LazyStepVerdicts`). -/
theorem producing_step_verdict {b : Builtin} (hb : VerdictBuiltin b) (args : List ResolvedArgumentAlgorithm)
    (ctx : EvalCtx) (env : ValEnv) : OkSat VerdictValue (evalUnbounded (.applyBuiltinCounted b args ctx env)) := by
  rcases hb with rfl | rfl
  · exact KatLang.LazyStepVerdicts.kept_verdict_production args ctx env
  · exact KatLang.LazyStepVerdicts.taken_verdict_production args ctx env

/-- The value boundary is the identity on a verdict. -/
theorem reCount_verdict {x : CountedResult} (hx : VerdictValue x) : reCountValueBoundary x = x := by
  obtain ⟨b, rfl⟩ := hx
  rfl

/-- A deferred application's suspended computation is the route's dispatch of its formed supply, at the value
    boundary. -/
theorem suspendedValue_applied (ev : Expr → EvalCtx → ValEnv → EvalM CountedResult) (route : NeedPlan.Route)
    (demand : Nat → EvalM CountedResult) (a : Nat) (callee : Algorithm) (cells : List NeedSupply.Sourced)
    (caller : EvalCtx) (values : ValEnv) (name : String) :
    NeedDemand.suspendedValue ev route demand a (.applied callee cells caller values name) =
      reCountValueBoundary <$> withNestedMissingOutput (route.dispatch .none callee cells caller values name) := rfl

/-- **A SUSPENDED VERDICT CELL'S DEMAND IS ITS PRODUCING STEP.** A successful production VALUE demand of a
    suspended cell holding the application of a verdict step to a formed supply returns exactly the successful
    result of that step — the builtin application of the supplied cells, run from the state with the cell marked
    `evaluating` — and stores it as the cell's memo; that result is a Boolean at count one. -/
theorem demand_suspended_step {a : Nat} {s : EvalState} {c : NeedCell} (hc : s.needs[a]? = some c)
    (hs : c.state = .suspended) {b : Builtin} {cells : List NeedSupply.Sourced} {caller : EvalCtx}
    {values : ValEnv} {name : String} (hsusp : c.suspension = .applied (.builtin b) cells caller values name)
    (hb : VerdictBuiltin b) {r : CountedResult} {t : EvalState}
    (hr : (demandNeedRecursive a).runState s = (.ok r, t)) :
    VerdictValue r ∧ ∃ t₁, (evalUnbounded (.applyBuiltinCounted b (suppliedArgs cells) caller values)).runState
        (markEvaluating s a) = (.ok r, t₁) ∧ t = markCompleted t₁ a (.ok r) := by
  have hcomp : ProductionCompletes (evalUnbounded (.demandNeedRecursive a)) s := by
    unfold ProductionCompletes
    show ((demandNeedRecursive a).runState s).1 ≠ _
    rw [hr]
    nofun
  have hstep : (NeedDemand.step (EvalRec.evalSuppliedAt evalUnbounded a) (EvalRec.planRoute evalUnbounded)
      (EvalRec.demandNeedRecursive evalUnbounded) a).runState s = (.ok r, t) :=
    (production_unfolds (.demandNeedRecursive a) s hcomp).trans hr
  rw [step_suspended_run _ _ _ a s c hc hs, hsusp, suspendedValue_applied,
    KatLang.CallPlan.map_run, KatLang.FiniteLoop.nested_run] at hstep
  have hdisp : ((EvalRec.planRoute evalUnbounded).dispatch .none (.builtin b) cells caller values name).runState
      (markEvaluating s a) =
      (evalUnbounded (.applyBuiltinCounted b (suppliedArgs cells) caller values)).runState (markEvaluating s a) :=
    production_dispatch_step b cells caller values name (markEvaluating s a)
  rw [hdisp] at hstep
  rcases hx : (evalUnbounded (.applyBuiltinCounted b (suppliedArgs cells) caller values)).runState
      (markEvaluating s a) with ⟨o, t₁⟩
  rw [hx] at hstep
  cases o with
  | error e =>
    exfalso
    simp only [finishAt] at hstep
    cases hstep
  | ok x =>
    have hvx : VerdictValue x := producing_step_verdict hb _ _ _ _ x t₁ hx
    simp only [finishAt] at hstep
    injection hstep with h1 h2
    injection h1 with h1
    rw [reCount_verdict hvx] at h1
    subst h1
    rw [reCount_verdict hvx] at h2
    exact ⟨hvx, t₁, rfl, h2.symm⟩
  | incomplete =>
    exfalso
    simp only [finishAt] at hstep
    cases hstep

/-- A COMPLETED verdict cell's demand returns its memo with nothing changed: in a state satisfying the invariant, a
    Boolean at count one. -/
theorem demand_completed_verdict {s : EvalState} (vs : Inv s) {a : Nat} {c : NeedCell} (hc : s.needs[a]? = some c)
    (hv : VerdictSusp c.suspension) {o : Except Error CountedResult} (hs : c.state = .completed o)
    {r : CountedResult} {t : EvalState} (hr : (demandNeedRecursive a).runState s = (.ok r, t)) :
    VerdictValue r ∧ o = .ok r ∧ t = s := by
  have hcomp : ProductionCompletes (evalUnbounded (.demandNeedRecursive a)) s := by
    unfold ProductionCompletes
    show ((demandNeedRecursive a).runState s).1 ≠ _
    rw [hr]
    nofun
  have hstep : (NeedDemand.step (EvalRec.evalSuppliedAt evalUnbounded a) (EvalRec.planRoute evalUnbounded)
      (EvalRec.demandNeedRecursive evalUnbounded) a).runState s = (.ok r, t) :=
    (production_unfolds (.demandNeedRecursive a) s hcomp).trans hr
  rw [KatLang.NeedControl.Memo.completed_sticky _ _ _ a s c o hc hs] at hstep
  obtain ⟨h1, rfl⟩ := Prod.mk.inj hstep
  obtain rfl := EvalOutcome.ofExcept_eq_ok.1 h1
  exact ⟨((vs.cells a c hc).memo hv r hs).1, rfl, rfl⟩

/-- The shape of a verdict suspension. -/
theorem verdictSusp_shape {susp : NeedSuspension} (hv : VerdictSusp susp) :
    ∃ b cells caller values name, VerdictBuiltin b ∧ susp = .applied (.builtin b) cells caller values name := by
  cases susp with
  | applied callee cells caller values name =>
    cases callee with
    | builtin b => exact ⟨b, cells, caller, values, name, hv, rfl⟩
    | _ => exact False.elim hv
  | _ => exact False.elim hv

/-- Fresh evaluation and memo rereads give the same witness for the applied builtin. -/
theorem demand_verdict_origin {s : EvalState} (vs : Inv s) {a : Nat} {c : NeedCell}
    (hc : s.needs[a]? = some c) {b cells ctx env name} (hb : VerdictBuiltin b)
    (app : c.suspension = .applied (.builtin b) cells ctx env name) {r : CountedResult} {t : EvalState}
    (run : (demandNeedRecursive a).runState s = (.ok r, t)) :
    VerdictValue r ∧ MemoOrigin t.needs a (.applied (.builtin b) cells ctx env name) r := by
  have verdict : VerdictSusp c.suspension := by rw [app]; exact hb
  cases state : c.state with
  | suspended =>
    obtain ⟨bool, after, step, done⟩ := demand_suspended_step hc state app hb run
    subst t
    exact ⟨bool, s, c, after, hc, app, state, step, HeapExt.modify _ a _ (fun _ _ => rfl)⟩
  | completed o =>
    obtain ⟨_, rfl, rfl⟩ := demand_completed_verdict vs hc verdict state run
    exact app ▸ (vs.cells a c hc).memo verdict r state
  | evaluating =>
    exfalso
    have complete : ProductionCompletes (evalUnbounded (.demandNeedRecursive a)) s := by
      change ((demandNeedRecursive a).runState s).1 ≠ _
      rw [run]
      nofun
    have body : (NeedDemand.step (EvalRec.evalSuppliedAt evalUnbounded a) (EvalRec.planRoute evalUnbounded)
        (EvalRec.demandNeedRecursive evalUnbounded) a).runState s = (.ok r, t) :=
      (production_unfolds (.demandNeedRecursive a) s complete).trans run
    rw [NeedControl.Production.evaluating_cycle _ _ _ a s c hc state] at body
    cases body

/-- Every successful VALUE demand of a verdict cell returns a Boolean at count one. -/
theorem demand_verdict {s : EvalState} (vs : Inv s) {a : Nat} (hv : VerdictAt s.needs a) {r : CountedResult}
    {t : EvalState} (hr : (demandNeedRecursive a).runState s = (.ok r, t)) : VerdictValue r := by
  obtain ⟨c, hc, hv⟩ := hv
  obtain ⟨b, cells, ctx, env, name, hb, app⟩ := verdictSusp_shape hv
  exact (demand_verdict_origin vs hc hb app hr).1

/-- **A REACHED PENDING LIST'S VERDICT, DEMANDED.** In a reachable state, every successful VALUE demand of the verdict
    cell of a candidate of a pending list the state stores, or that a successful operation returned, is a Boolean at
    count one — its producing step's result. -/
theorem reachable_candidate_demand {s : EvalState} (hs : Reachable s) {cs : List (Nat × Nat)}
    (hcs : RV s.needs (.pendingList cs)) {c : Nat × Nat} (m : c ∈ cs) {r : CountedResult} {t : EvalState}
    (hr : (demandNeedRecursive c.2).runState s = (.ok r, t)) : VerdictValue r :=
  demand_verdict hs.inv (RV.candidate hcs m).2.verdictAt hr

/-- For a verdict mentioned at any depth, a successful demand identifies the builtin, its
    captured arguments and the production run that returned the observed Boolean and count.
    A cache hit uses the witness kept at the original VALUE write. -/
theorem reachable_demand_producer {s t : EvalState} (hs : Reachable s) {v : Result} (valid : RV s.needs v)
    {a : Nat} (mentioned : VerdictMention v a) {r : CountedResult}
    (run : (demandNeedRecursive a).runState s = (.ok r, t)) :
    ∃ b cells ctx env name, VerdictBuiltin b ∧ HoldsAt s.needs a (.applied (.builtin b) cells ctx env name) ∧
      VerdictValue r ∧ MemoOrigin t.needs a (.applied (.builtin b) cells ctx env name) r := by
  obtain ⟨b, cells, ctx, env, name, hb, c, hc, app⟩ := wfVerdict_producer (RV.verdicts valid mentioned)
  refine ⟨b, cells, ctx, env, name, hb, ⟨c, hc, app⟩, ?_⟩
  exact demand_verdict_origin hs.inv hc hb app run

/-! ## 4. Public output -/

/-- One production root call followed by the run-result boundary keeps the invariant and returns a value naming
    well-formed verdict cells. -/
theorem export_after_verdicts (m : EvalM Result) (hm : SoundOver Inv (fun _ => True) m (fun r h => RV h r))
    (s : EvalState) (hs : Inv s) :
    Inv ((m >>= exportRunValue).runState s).2 ∧
    ∀ r, ((m >>= exportRunValue).runState s).1 = .ok r → RV ((m >>= exportRunValue).runState s).2.needs r := by
  obtain ⟨hv, -, hr⟩ := hm s hs trivial
  rw [EvalM.bind_runState]
  rcases hrun : m.runState s with ⟨o, t⟩
  rw [hrun] at hv hr
  cases o with
  | error err => exact ⟨hv, fun r h => by cases h⟩
  | ok v =>
    simp only
    rw [KatLang.ValidationFrame.exportRunValue_runState]
    refine ⟨hv, fun r h => ?_⟩
    by_cases hc : v.containsCallRef
    · simp [hc] at h
    · simp [hc] at h; subst h; exact hr v rfl
  | incomplete => exact ⟨hv, fun r h => by cases h⟩

/-- A root with a missing input (Q-42) runs its earlier rows by one production call: the state it leaves satisfies
    the invariant. -/
theorem missingRootInputs_verdicts (wired : Algorithm) (rootRows : RootRowInputs) (s : EvalState) (hs : Inv s) :
    Inv ((missingRootInputsWith
      (fun root => EvalRec.evalAlgOutputCountedCore evalUnbounded root { callStack := [preludeAlg] } [])
      wired rootRows : EvalM Result).runState s).2 := by
  unfold missingRootInputsWith
  generalize rootRowGate? wired rootRows = gate
  rcases gate with _ | ⟨earlier, names⟩
  · exact hs
  · cases earlier with
    | nil => exact hs
    | cons row rest =>
      simp only []
      rw [EvalM.bind_runState]
      have hcall := (production_sound_all
        (.evalAlgOutputCountedCore (Algorithm.withOutput (row :: rest) wired) { callStack := [preludeAlg] } []))
        s hs ⟨entry_ctx_valid _, VEV.nil⟩
      unfold EvalRec.evalAlgOutputCountedCore
      rcases hrun : (evalUnbounded
        (.evalAlgOutputCountedCore (Algorithm.withOutput (row :: rest) wired) { callStack := [preludeAlg] } [])).runState s
        with ⟨o, t⟩
      rw [hrun] at hcall
      cases o <;> exact hcall.1

/-- **THE PUBLIC RUN KEEPS THE VERDICT INVARIANT**, from every entry state satisfying it, for every root-row input
    facts: the final state satisfies it and a returned value names well-formed verdict cells of the final heap. -/
theorem public_verdicts (e : Expr) (rootRows : RootRowInputs) (s : EvalState) (hs : Inv s) :
    Inv ((runResultM e rootRows).runState s).2 ∧
    ∀ r, ((runResultM e rootRows).runState s).1 = .ok r → RV ((runResultM e rootRows).runState s).2.needs r := by
  rw [PublicRunBridge.runResultM_is_production, KatLang.ValidationFrame.runResultWith_split_pure]
  generalize (identifyPropertyExpr e).run' 0 = e'
  cases KatLang.ValidationFrame.admitReceived e with
  | error err => exact ⟨hs, fun r h => by cases h⟩
  | ok u =>
    cases u
    dsimp only
    unfold PublicRunBridge.rootRun
    cases e' with
    | algorithmExpr a =>
      dsimp only
      split
      · exact export_after_verdicts _ (production_entry_runValue _) _ hs
      · exact ⟨missingRootInputs_verdicts _ rootRows _ hs,
          fun r h => absurd h (PublicRunBridge.missingRootInputsWith_never_ok _ _ rootRows _ r)⟩
    | _ => exact export_after_verdicts _ (production_entry_runValue _) _ hs


/-- The run-result boundary keeps the state of the root call it follows. -/
theorem export_state (m : EvalM Result) (s : EvalState) :
    ((m >>= exportRunValue).runState s).2 = (m.runState s).2 := by
  rw [EvalM.bind_runState]
  rcases m.runState s with ⟨o, t⟩
  cases o with
  | error err => rfl
  | ok v =>
    simp only
    rw [KatLang.ValidationFrame.exportRunValue_runState]
  | incomplete => rfl

/-- A root with a missing input ends in its entry state or in the state of its one production call. -/
theorem missingRootInputs_reachable (wired : Algorithm) (rootRows : RootRowInputs) {s : EvalState}
    (hs : Reachable s) :
    Reachable ((missingRootInputsWith
      (fun root => EvalRec.evalAlgOutputCountedCore evalUnbounded root { callStack := [preludeAlg] } [])
      wired rootRows : EvalM Result).runState s).2 := by
  unfold missingRootInputsWith
  generalize rootRowGate? wired rootRows = gate
  rcases gate with _ | ⟨earlier, names⟩
  · exact hs
  · cases earlier with
    | nil => exact hs
    | cons row rest =>
      simp only []
      rw [EvalM.bind_runState]
      have hstep := Reachable.step
        (.evalAlgOutputCountedCore (Algorithm.withOutput (row :: rest) wired) { callStack := [preludeAlg] } []) hs
        ⟨entry_ctx_valid _, VEV.nil⟩
      unfold EvalRec.evalAlgOutputCountedCore
      rcases hrun : (evalUnbounded
        (.evalAlgOutputCountedCore (Algorithm.withOutput (row :: rest) wired) { callStack := [preludeAlg] } [])).runState s
        with ⟨o, t⟩
      rw [hrun] at hstep
      cases o <;> exact hstep

/-- **A PUBLIC RUN FROM A REACHABLE STATE ENDS IN A REACHABLE STATE**: its validation keeps the state, and its root
    is one production call (the run value, or the earlier rows of a root with a missing input). -/
theorem Reachable.public {s : EvalState} (hs : Reachable s) (e : Expr) (rootRows : RootRowInputs) :
    Reachable ((runResultM e rootRows).runState s).2 := by
  rw [PublicRunBridge.runResultM_is_production, KatLang.ValidationFrame.runResultWith_split_pure]
  generalize (identifyPropertyExpr e).run' 0 = e'
  cases KatLang.ValidationFrame.admitReceived e with
  | error err => exact hs
  | ok u =>
    cases u
    dsimp only
    unfold PublicRunBridge.rootRun
    cases e' with
    | algorithmExpr a =>
      dsimp only
      split
      · rw [export_state]
        exact Reachable.step (.evalRunValue _ { callStack := [preludeAlg] } []) hs ⟨entry_ctx_valid _, VEV.nil⟩
      · exact missingRootInputs_reachable _ rootRows hs
    | _ =>
      rw [export_state]
      exact Reachable.step (.evalRunValue _ { callStack := [preludeAlg] } []) hs ⟨entry_ctx_valid _, VEV.nil⟩

/-- **THE PUBLIC RUN'S FINAL STATE, READ WHOLE** (`runResultWithState`, from `EvalState.empty`): it satisfies the
    verdict invariant — every completed verdict memo a Boolean at count one, every stored pending list naming
    well-formed verdict cells — and the returned value names well-formed verdict cells of the final heap. -/
theorem runResultWithState_verdicts {e : Expr} {rootRows : RootRowInputs} {v : Result} {t : EvalState}
    (h : runResultWithState e rootRows = .ok (v, t)) : Inv t ∧ RV t.needs v := by
  have hp := public_verdicts e rootRows EvalState.empty empty_inv
  unfold runResultWithState EvalM.run at h
  rcases hr : (runResultM e rootRows).runState EvalState.empty with ⟨o, t'⟩
  rw [hr] at hp h
  cases o with
  | error err => cases h
  | ok v' =>
    have hv : v' = v ∧ t' = t := by
      simp only [EvalOutcome.map] at h
      injection h with h
      exact ⟨congrArg Prod.fst h, congrArg Prod.snd h⟩
    obtain ⟨rfl, rfl⟩ := hv
    exact ⟨hp.1, hp.2 v' rfl⟩
  | incomplete => cases h

/-- The final state of a public run read whole (`runResultWithState`) is REACHABLE: every reachable-state theorem
    above applies to it. -/
theorem runResultWithState_reachable {e : Expr} {rootRows : RootRowInputs} {v : Result} {t : EvalState}
    (h : runResultWithState e rootRows = .ok (v, t)) : Reachable t := by
  have hp := Reachable.public Reachable.empty e rootRows
  unfold runResultWithState EvalM.run at h
  rcases hr : (runResultM e rootRows).runState EvalState.empty with ⟨o, t'⟩
  rw [hr] at hp h
  cases o with
  | error err => cases h
  | ok v' =>
    have ht : t' = t := by
      simp only [EvalOutcome.map] at h
      injection h with h
      exact congrArg Prod.snd h
    exact ht ▸ hp
  | incomplete => cases h

/-- Every completed verdict memo of the final heap of a public run is a Boolean at count one. -/
theorem runResultWithState_memo {e : Expr} {rootRows : RootRowInputs} {v : Result} {t : EvalState}
    (h : runResultWithState e rootRows = .ok (v, t)) {a : Nat} {c : NeedCell} (hc : t.needs[a]? = some c)
    (hv : VerdictSusp c.suspension) {r : CountedResult} (e : c.state = .completed (.ok r)) : VerdictValue r :=
  (((runResultWithState_verdicts h).1.cells a c hc).memo hv r e).1

/-- After a public run, every successful VALUE demand of a verdict cell is a Boolean at count one. -/
theorem runResultWithState_demand {e : Expr} {rootRows : RootRowInputs} {v : Result} {t : EvalState}
    (h : runResultWithState e rootRows = .ok (v, t)) {a : Nat} (hv : VerdictAt t.needs a) {r : CountedResult}
    {u : EvalState} (hr : (demandNeedRecursive a).runState t = (.ok r, u)) : VerdictValue r :=
  demand_verdict (runResultWithState_verdicts h).1 hv hr

/-- A public run may expose a concrete output while its heap retains pending lists. For any
    verdict mentioned by a stored Ready value or successful VALUE memo, identify the exact
    producer behind a later successful demand, including a cache hit. -/
theorem runResultWithState_stored_demand {e : Expr} {rows : RootRowInputs} {out v : Result} {s t : EvalState}
    (publicRun : runResultWithState e rows = .ok (out, s)) {i a : Nat} {cell : NeedCell} {n : Nat}
    (hc : s.needs[i]? = some cell)
    (stored : cell.suspension = .ready (v, n) ∨ cell.state = .completed (.ok (v, n)))
    (mentioned : VerdictMention v a) {r : CountedResult} (demand : (demandNeedRecursive a).runState s = (.ok r, t)) :
    ∃ b cells ctx env name, VerdictBuiltin b ∧ HoldsAt s.needs a (.applied (.builtin b) cells ctx env name) ∧
      VerdictValue r ∧ MemoOrigin t.needs a (.applied (.builtin b) cells ctx env name) r := by
  have reached := runResultWithState_reachable publicRun
  have values := reachable_cell_values reached hc
  exact reachable_demand_producer reached (stored.elim (values.1 _) (values.2 _)) mentioned demand

/-! ## 5. The stages' allocation laws, read with the verdict invariant -/

open KatLang.HeapInsertionPendingStages (Appends filterCandidates_appends takeCandidates_appends
  mapCandidates_appends)

/-- An allocation law of `HeapInsertionPendingStages` is a step of the heap order: appending cells keeps every
    existing cell, suspension included. -/
theorem appends_heapExt {α : Type} {k : Nat} {m : EvalM α} (hm : Appends k m) (s : EvalState) :
    ∃ v cells, cells.size = k ∧ m.runState s = (.ok v, { s with needs := s.needs ++ cells }) ∧
      HeapExt s.needs (s.needs ++ cells) := by
  obtain ⟨v, cells, hk, hrun⟩ := hm s
  exact ⟨v, cells, hk, hrun, HeapExt.append _ _⟩

/-- A stage's allocation law and its verdict contract, at one state: the stage completes, appends exactly `k` cells,
    keeps the invariant, and its value names only well-formed verdict cells of the new heap. -/
theorem appends_verdicts {k : Nat} {m : EvalM Result} (hm : Appends k m) {P : Array NeedCell → Prop}
    (hP : HMono P) (hspec : SoundI P m (fun r h => RV h r)) (s : EvalState) (vs : Inv s) (ps : P s.needs) :
    ∃ v cells, cells.size = k ∧ m.runState s = (.ok v, { s with needs := s.needs ++ cells }) ∧
      Inv { s with needs := s.needs ++ cells } ∧ RV (s.needs ++ cells) v := by
  obtain ⟨v, cells, hk, hrun⟩ := hm s
  obtain ⟨hinv, -, hres⟩ := hspec hP s vs ps
  rw [hrun] at hinv hres
  exact ⟨v, cells, hk, hrun, hinv, hres v rfl⟩

/-- **`filter` over a pending list** (`filterCandidates_appends`, `filterCandidates_spec`): from a state satisfying the
    invariant, over candidates naming well-formed verdict cells, the stage appends exactly `1 + 2n` cells and returns a
    pending list each of whose verdict cells is a well-formed verdict cell — the fresh `keptBuiltin` application in
    the pending form. -/
theorem filterCandidates_verdicts (predicate : Nat × Option Expr) (caller : EvalCtx) (values : ValEnv)
    (cs : List (Nat × Nat)) (s : EvalState) (vs : Inv s)
    (hreq : CandV s.needs cs ∧ predicate.1 < s.needs.size ∧ ValidCtx s.needs caller ∧ VEV s.needs values) :
    ∃ v cells, cells.size = 1 + 2 * cs.length ∧
      (LazyList.filterCandidates predicate caller values cs).runState s = (.ok v, { s with needs := s.needs ++ cells }) ∧
      Inv { s with needs := s.needs ++ cells } ∧ RV (s.needs ++ cells) v :=
  appends_verdicts (filterCandidates_appends predicate caller values cs)
    (fun _ _ g v => ⟨CandV.mono g v.1, Nat.lt_of_lt_of_le v.2.1 g.le, ValidCtx.mono g.le v.2.2.1, VEV.mono g v.2.2.2⟩)
    (filterCandidates_spec (fun _ ph => ph)) s vs hreq

/-- **A positive `take` over a pending list** (`takeCandidates_appends`, `takeCandidates_spec`): the stage appends
    exactly `2 + 2n` cells and returns a pending list of well-formed verdict cells — the fresh `takenBuiltin`
    applications. -/
theorem takeCandidates_verdicts (count : Int) (hc : 0 < count) (cs : List (Nat × Nat)) (s : EvalState) (vs : Inv s)
    (hreq : CandV s.needs cs) :
    ∃ v cells, cells.size = 2 + 2 * cs.length ∧
      (LazyList.takeCandidates count cs).runState s = (.ok v, { s with needs := s.needs ++ cells }) ∧
      Inv { s with needs := s.needs ++ cells } ∧ RV (s.needs ++ cells) v := by
  have hk : (if count ≤ 0 then 0 else 2 + 2 * cs.length) = 2 + 2 * cs.length := by
    rw [ite_eq_right_iff]
    intro h
    omega
  have hm := takeCandidates_appends count cs
  rw [hk] at hm
  exact appends_verdicts hm (fun _ _ g v => CandV.mono g v) (takeCandidates_spec (fun _ ph => ph)) s vs hreq

/-- **`map` over a pending list** (`mapCandidates_appends`, `mapCandidates_spec`): the stage appends exactly `n`
    position cells and its candidates keep their well-formed source verdict cells. -/
theorem mapCandidates_verdicts (mapper : Nat × Option Expr) (caller : EvalCtx) (values : ValEnv)
    (cs : List (Nat × Nat)) (s : EvalState) (vs : Inv s)
    (hreq : CandV s.needs cs ∧ mapper.1 < s.needs.size ∧ ValidCtx s.needs caller ∧ VEV s.needs values) :
    ∃ v cells, cells.size = cs.length ∧
      (LazyList.mapCandidates mapper caller values cs).runState s = (.ok v, { s with needs := s.needs ++ cells }) ∧
      Inv { s with needs := s.needs ++ cells } ∧ RV (s.needs ++ cells) v :=
  appends_verdicts (mapCandidates_appends mapper caller values cs)
    (fun _ _ g v => ⟨CandV.mono g v.1, Nat.lt_of_lt_of_le v.2.1 g.le, ValidCtx.mono g.le v.2.2.1, VEV.mono g v.2.2.2⟩)
    (mapCandidates_spec (fun _ ph => ph)) s vs hreq

end KatLang.LazyVerdictReachable
