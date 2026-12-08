import KatLangArityLaws.HeapInsertionPrivatePathsCallers
import KatLangArityLaws.HeapInsertionConsumerBodies

open KatLang KatLang.CallPlan KatLang.EvaluatorCore KatLang.HeapInsertion KatLang.HeapInsertionPrivatePaths
open KatLang.HeapInsertionPrivatePathsBody

/-!
# A collection builtin's binder and consumer over private paths (ledger E-18.11, E-33)

`HeapInsertionConsumerExits.consumer_after_bind` composes the consumer `applyBuiltinCountedSequence` with the binder's
body over the record-free relation `embed`. When the consumer materializes a value whose position holds a lazy
value, the materializer's NESTED path names that position as data, and the final states are no longer related by
`embed` (`HeapInsertionConsumerExitsGuards`, "the limit of the plain relation"). This module composes the same two
fragments over `embedPaths`, so that the records born under the consumer are carried to its exit.

* § 1 FIXED ENTRY RECORDS. `FixedRecords ι S`: the site keeps every number of every record of `S`. This holds for no
  record, for EMPTY paths (every top-level materialization's) and for paths below the base (`fixedRecords_of_below`).
  There `embedPaths` IS `embed` (`embedPaths_eq_embed_of_fixed`). `Grown P n` adds a lower bound on the heap size, and
  `NoShrink Q P reco` states that the answers do not shrink the heap. The production evaluator meets it from E-5's
  invariant (`noShrink_production`). With it, `Answers` holds from every size bound (`answers_grown`).
  `pathSim_of_simOn_fixed` lifts a record-free simulation that holds from every size bound to a simulation over
  `embedPaths` with the same fixed records.
* § 2 THE BINDER (`binder_pathSim`): `HeapInsertionBinderExits.sim_body`, lifted, for a builtin that does not probe for
  a retained collector. The argument view's read (`view_pathSim`): `HeapInsertionConsumerBodies.sim_evalArgumentViewBuiltin`,
  lifted.
* § 3 THE COMPOSITION (`consumer_after_bind_paths`, `contains` and `distinct`). One evaluator step more than the
  consumer's body, as in `consumer_after_bind`: the binder request is answered by the binder BODY and the consumer's
  VALUE demands by the demand BODIES. The binder proof keeps the entry record list. On the ordinary
  alternative the consumer materializes every item (and `contains` its searched value) at the top level, and the
  demand of each fresh application is a body over `embedPaths`, whose records grow. Its premises:
  - FRAME: `Stable ι G` with `P s → G S₀ s` (so `P` implies the insertion `Frame` and the entry records' paths), and
    `FixedRecords ι S₀`;
  - ADMISSIBILITY: `Stable ι G` itself: `G` survives every growth of the records from its heap size that keeps the
    frame, the three cells of each materialization included. The record-free admissibility witness's domain is not
    stable (`HeapInsertionPrivatePathsConsumerGuards.not_stable_inadmissible`);
  - ANSWERS: `Answers Q P ι recp reco` relates the replies by `embed` and preserves `P`. `NoShrink Q P reco`
    bounds the production heap on completed replies. The call domain `Q` covers `BinderCalls`, including all VALUE
    demands, and all argument-view cell reads. `DemandsUnrecorded ι (evalStep recp) (evalStep reco)` relates the
    VALUE demand bodies by `embedPaths` from any `PathsFrame` where the demand address is unrecorded. This supplies
    the simulation and record growth for demands of fresh materializer applications.
  `consumer_after_bind_paths_framed` is the instance at `P := Framed ι.base ι.plan`, no entry record and
  `G := PathsFrame ι`.
* § 4 THE BINDER'S REPLY AT ITS ACTUAL ENTRY (`replyAt_of_simOn_fixed`, `binder_replyAt`, `binder_replyAt_production`):
  the same lift into `HeapInsertionPrivatePathsAt.ReplyAt`. That is the binder leaf (`asStep`) of the state-local
  `HeapInsertionPrivatePathsCallers.containsStep` and `distinctStep`, which this module leaves unchanged.

WHAT STAYS OPEN. `DemandsUnrecorded` over the demand BODIES is a uniform premise. A `PathsFrame` can expose a recorded
cell as data through an unrecorded demand address (`HeapInsertionPrivatePathsBridgeGuards.leakDiffers` shows the
leak in the dispatch body). Production needs a reply contract restricted to private paths. The demand shell over
`embedPaths` (the record-free one is
`HeapInsertionConsumerBodies.sim_demandNeedRecursive_body`) is not proved here.
`HeapInsertionPrivatePathsForeign.demand_reached_tracked` proves it state-locally at a reached cell that is no record
and no record's application, with the suspension's body as its premise.
`consumer_after_bind_paths_of_tracked_demands` in that module supplies the binder's VALUE answers from tracked
replies with fixed exit paths and uses the composition here with its separate demand-body premise. The binder lift
requires entry records the site does not move. A binder entered with a moved record needs the binder's body over `embedPaths`.
The other builtins' consumers over `embedPaths` with born records are not composed here. The binder's production
premises (`Answers` over the production evaluator on its request domain) are the record-free pass's.
`HeapInsertionPrivatePathsConsumerGuards` runs the composition on a nested heap: the binder's exit is related by
`embed`, and the consumer's exit by `embedPaths` with a nonempty moved path at base 1.
-/

namespace KatLang.HeapInsertionPrivatePathsConsumer

open KatLang.HeapInsertionBinderExits (SimOn Answers BinderCalls sim_body)
open KatLang.HeapInsertionPrivatePathsAt (Domain ReplyAt)
open KatLang.HeapInsertionInvariant (Framed)

/-! ## 1. Fixed entry records, and answers that do not shrink the heap -/

/-- **The site moves no number of the records `S`.** -/
def FixedRecords (ι : Insertion) (S : List PathCell) : Prop := ∀ r ∈ S, ∀ x ∈ r.visiting, ι.site.addr x = x

instance (ι : Insertion) (S : List PathCell) : Decidable (FixedRecords ι S) :=
  inferInstanceAs (Decidable (∀ r ∈ S, ∀ x ∈ r.visiting, ι.site.addr x = x))

theorem fixedRecords_nil (ι : Insertion) : FixedRecords ι [] := fun _ h => nomatch h

/-- Paths below the insertion base are fixed. Every top-level record's EMPTY path is. -/
theorem fixedRecords_of_below {ι : Insertion} {S : List PathCell} (h : ∀ r ∈ S, ∀ x ∈ r.visiting, x < ι.base) :
    FixedRecords ι S := fun r hr x hx => ι.site.addr_lt (h r hr x hx)

/-- **Over fixed records the plan-side state with records is the record-free one.** -/
theorem embedPaths_eq_embed_of_fixed {ι : Insertion} {S : List PathCell} {s : EvalState} (hS : PathCells S s)
    (hfixed : FixedRecords ι S) : embedPaths ι S s = embed ι s :=
  embedPaths_eq_embed_of_unmoved ι S s hS hfixed

/-- A state of `P` whose heap has at least `n` cells. -/
def Grown (P : EvalState → Prop) (n : Nat) : EvalState → Prop := fun s => P s ∧ n ≤ s.needs.size

/-- **The recursive answers do not shrink the heap**: on every completed run of a call of `Q` from a state of `P`. -/
def NoShrink (Q : EvalCall → Prop) (P : EvalState → Prop) (reco : EvalRec) : Prop :=
  ∀ c, Q c → ∀ s, P s → ((reco c).runState s).1 ≠ .error .fuelExhausted →
    s.needs.size ≤ ((reco c).runState s).2.needs.size

/-- **The production evaluator does not shrink the heap** on its requests from E-5's invariant with each call's
    precondition (`AddressInvariant.production_sound_all`). -/
theorem noShrink_production {Q : EvalCall → Prop} {P : EvalState → Prop}
    (hP : ∀ c, Q c → ∀ s, P s → AddressInvariant.Inv s ∧ AddressInvariant.CallPre c s.needs) :
    NoShrink Q P evalUnbounded := fun c hc s hs _ =>
  (AddressInvariant.production_sound_all c s (hP c hc s hs).1 (hP c hc s hs).2).2.1

/-- Answers that do not shrink the heap answer from every size bound. -/
theorem answers_grown {Q : EvalCall → Prop} {P : EvalState → Prop} {ι : Insertion} {recp reco : EvalRec}
    (hans : Answers Q P ι recp reco) (hshrink : NoShrink Q P reco) (n : Nat) :
    Answers Q (Grown P n) ι recp reco := fun c hc =>
  ⟨fun s hs => (hans c hc).1 s hs.1,
    fun s hs hne => ⟨(hans c hc).2 s hs.1 hne, Nat.le_trans hs.2 (hshrink c hc s hs.1 hne)⟩⟩

/-- **A record-free simulation over fixed records.** A simulation over `embed` that holds from every size bound
    relates the plan side's run from `embedPaths ι S₀ s` to production's with the same records. The site must
    move none of their numbers, and the entry and exit states must hold them. The simulation appends no record. -/
theorem pathSim_of_simOn_fixed {α β : Type} {D P : EvalState → Prop} {ι : Insertion} {f : α → β}
    {mp : EvalM β} {mo : EvalM α} {S₀ : List PathCell}
    (h : ∀ n, SimOn (Grown D n) (Grown P n) ι f mp mo) (hfixed : FixedRecords ι S₀)
    (hD : ∀ s, D s → PathCells S₀ s) (hP : ∀ s, P s → PathCells S₀ s) :
    PathSim (fun S s => S = S₀ ∧ D s) (fun S s => S = S₀ ∧ P s) ι f mp mo := by
  intro S s hs
  obtain ⟨hS, hs⟩ := hs
  subst hS
  rw [embedPaths_eq_embed_of_fixed (hD s hs) hfixed]
  obtain ⟨hiff, hrun⟩ := (h s.needs.size).1 s ⟨hs, Nat.le_refl _⟩
  refine ⟨hiff, fun hne => ?_⟩
  obtain ⟨ho, ht⟩ := hrun hne
  obtain ⟨hP', hz⟩ := (h s.needs.size).2 s ⟨hs, Nat.le_refl _⟩ hne
  refine ⟨_, Grows.refl _ _, hz, ⟨rfl, hP'⟩, ?_⟩
  rw [embedPaths_eq_embed_of_fixed (hP _ hP') hfixed]
  exact Prod.ext ho ht

/-! ## 2. The binder, and the argument view's read, over fixed records -/

section Lifted

variable (ι : Insertion) {Q : EvalCall → Prop} {P : EvalState → Prop} {recp reco : EvalRec}
  (hans : Answers Q P ι recp reco) (hshrink : NoShrink Q P reco) {S₀ : List PathCell}
  (hfixed : FixedRecords ι S₀) (hrec : ∀ s, P s → PathCells S₀ s)
include hans hshrink hfixed hrec

/-- **THE BINDER'S BODY OVER FIXED ENTRY RECORDS** (`HeapInsertionBinderExits.sim_body`, lifted), for a builtin that
    does not probe for a retained collector: the plan side's binder body on the shifted call answers production's
    binding shifted, completion agreeing in both directions, and ends in `embedPaths` of production's exit with the
    entry record list unchanged. -/
theorem binder_pathSim (hb : ∀ s, P s → ι.base ≤ s.needs.size) (b : Builtin)
    (hprobe : b.readsRetainedCollector = false) (metadata : SequenceBuiltinMetadata)
    (args : List ResolvedArgumentAlgorithm) (ctx : EvalCtx) (env : ValEnv)
    (hcalls : BinderCalls Q b metadata args ctx env) :
    PathSim (fun S s => S = S₀ ∧ P s) (fun S s => S = S₀ ∧ P s) ι (shiftBound ι.site)
      (evalStep recp (shiftCall ι.site (.bindSequenceBuiltinArguments b metadata args ctx env)))
      (evalStep reco (.bindSequenceBuiltinArguments b metadata args ctx env)) :=
  pathSim_of_simOn_fixed (fun n =>
    (sim_body ι (answers_grown hans hshrink n) (fun s hs => hb s hs.1) b metadata args ctx env hcalls
      (fun h => absurd (h.symm.trans hprobe) Bool.noConfusion)).mono
      (fun _ hs => ⟨hs, fun _ _ _ _ h => absurd (h.symm.trans hprobe) Bool.noConfusion⟩)) hfixed hrec hrec

/-- **The argument view's read over fixed entry records** (`HeapInsertionConsumerBodies.sim_evalArgumentViewBuiltin`,
    lifted). -/
theorem view_pathSim (b : Builtin) (a : Nat) (hcells : Q (.argumentViewCells a))
    (hd : ∀ c, Q (.demandNeedRecursive c)) :
    PathSim (fun S s => S = S₀ ∧ P s) (fun S s => S = S₀ ∧ P s) ι (shiftCounted ι.site)
      (evalStep recp (shiftCall ι.site (.evalArgumentViewBuiltin b a))) (evalStep reco (.evalArgumentViewBuiltin b a)) :=
  pathSim_of_simOn_fixed (fun n => KatLang.HeapInsertionConsumerBodies.sim_evalArgumentViewBuiltin ι
    (answers_grown hans hshrink n) b a hcells hd) hfixed hrec hrec

end Lifted

/-! ## 3. The composition: the binder's body, the consumer, and the materializer's records -/

/-- **`contains` AND `distinct` OVER THE BINDER'S BODY, WITH PRIVATE PATHS.** One evaluator step more than the
    consumer's body. The binder request is answered by the binder BODY over the recursive answers (`binder_pathSim`).
    The argument view's read is answered by its body (`view_pathSim`). The consumer's VALUE demands are answered by the
    demand BODIES over `embedPaths` (`hdem`). From a state of `P` with the fixed entry records `S₀`, the plan side's two
    steps on the shifted call answer production's value shifted, completion agreeing in both directions. On
    completion `PathSim` gives an exit in `G` with records grown from the entry heap size. The consumer's outer
    materializations extend the records, and `hdem` supplies record growth for their recursive demands. This exit
    contract is existential in the final records. Allocation provenance requires a separate contract.

    FRAME: `Stable.frame`, `P s → G S₀ s` and `FixedRecords ι S₀`. ADMISSIBILITY: `Stable.step`. ANSWERS:
    `Answers Q P ι recp reco` over `embed` and `NoShrink Q P reco` on production replies, with `Q` covering
    `BinderCalls` and all argument-view cell reads. `DemandsUnrecorded ι (evalStep recp) (evalStep reco)`
    over `embedPaths` for the VALUE demand bodies. -/
theorem consumer_after_bind_paths (ι : Insertion) {Q : EvalCall → Prop} {P : EvalState → Prop}
    {recp reco : EvalRec} (hans : Answers Q P ι recp reco) (hshrink : NoShrink Q P reco)
    (hdem : DemandsUnrecorded ι (evalStep recp) (evalStep reco))
    {G : List PathCell → EvalState → Prop} (hG : Stable ι G)
    {S₀ : List PathCell} (hfixed : FixedRecords ι S₀) (hPG : ∀ s, P s → G S₀ s)
    (b : Builtin) (hb : b = .containsBuiltin ∨ b = .distinctBuiltin) (metadata : SequenceBuiltinMetadata)
    (args : List ResolvedArgumentAlgorithm) (ctx : EvalCtx) (env : ValEnv)
    (hbinder : BinderCalls Q b metadata args ctx env) (hcells : ∀ a, Q (.argumentViewCells a)) :
    PathSim (fun S s => S = S₀ ∧ P s) G ι (shiftCounted ι.site)
      (evalStep (evalStep recp) (shiftCall ι.site (.applyBuiltinCountedSequence b metadata args ctx env)))
      (evalStep (evalStep reco) (.applyBuiltinCountedSequence b metadata args ctx env)) := by
  have hrec : ∀ s, P s → PathCells S₀ s := fun s hs => (hG.frame S₀ s (hPG s hs)).2
  have hbase : ∀ s, P s → ι.base ≤ s.needs.size := fun s hs => (hG.frame S₀ s (hPG s hs)).1.2.1
  have hprobe : b.readsRetainedCollector = false := by rcases hb with rfl | rfl <;> rfl
  have hbind := binder_pathSim ι hans hshrink hfixed hrec hbase b hprobe metadata args ctx env hbinder
  have hexit : ∀ S s, (S = S₀ ∧ P s) → G S s := fun S s h => h.1 ▸ hPG s h.2
  have herr : ∀ e, PathSim G G ι (shiftCounted ι.site) (EvalM.error e : EvalM CountedResult) (EvalM.error e) :=
    fun e => pathSim_error (fun _ _ h => h) ι _ e
  show PathSim _ G ι _ (EvalBody.applyBuiltinCountedSequence (evalStep recp) b metadata
    (args.map (shiftArgument ι.site)) (shiftCtx ι.site ctx) (shiftValEnv ι.site env))
    (EvalBody.applyBuiltinCountedSequence (evalStep reco) b metadata args ctx env)
  unfold EvalBody.applyBuiltinCountedSequence
  refine hbind.bindFrom (Q := fun _ _ _ => True) (fun _ _ _ _ _ _ => trivial) (fun r S₁ s₁ _ _ => ?_) hexit
  have hdom : ∀ S s, ((S = S₀ ∧ P s) ∧ Grows s₁.needs.size S₁ S ∧ s₁.needs.size ≤ s.needs.size) → G S s :=
    fun S s h => hexit S s h.1
  cases r with
  | argumentView a =>
    exact (view_pathSim ι hans hshrink hfixed hrec b a (hcells a) hbinder.2.1).mono (fun _ _ h => h.1) hexit
  | retainedSlice slice controls =>
    rcases hb with rfl | rfl
    all_goals
      simp only [shiftBound]
      exact (herr _).mono hdom (fun _ _ h => h)
  | pendingCandidates cs controls =>
    rcases hb with rfl | rfl
    all_goals
      simp only [shiftBound, List.length_map]
      exact (herr _).mono hdom (fun _ _ h => h)
  | ordinary input controls =>
    refine PathSim.mono (D := G) (G := G) ?_ hdom (fun _ _ h => h)
    rcases hb with rfl | rfl
    · simp only [shiftBound]
      refine (HeapInsertionPrivatePathsCallers.pathSim_expectValue _ _ controls 0).bind (fun searched => ?_)
      refine (HeapInsertionPrivatePathsCallers.pathSim_materializeItems hdem hG input.items).bind (fun items => ?_)
      refine (HeapInsertionPrivatePathsCallers.pathSim_materialize hdem hG searched).bind (fun x => ?_)
      exact pathSim_pure_eq (fun _ _ h => h) ι
        (by simp only [List.any_map, Function.comp_def, HeapInsertionConsumerExits.beq_shift]; rfl)
    · simp only [shiftBound]
      refine (HeapInsertionPrivatePathsCallers.pathSim_materializeItems hdem hG input.items).bind (fun items => ?_)
      exact pathSim_pure_eq (fun _ _ h => h) ι
        (by rw [HeapInsertionConsumerExits.dedupList_map_shift, HeapInsertionConsumerExits.makeCollectionListResult_shift])

/-- **The same at the invariant `Framed ι.base ι.plan`, from no entry record, into `PathsFrame ι`.** -/
theorem consumer_after_bind_paths_framed (ι : Insertion) {Q : EvalCall → Prop} {recp reco : EvalRec}
    (hans : Answers Q (Framed ι.base ι.plan) ι recp reco) (hshrink : NoShrink Q (Framed ι.base ι.plan) reco)
    (hdem : DemandsUnrecorded ι (evalStep recp) (evalStep reco))
    (b : Builtin) (hb : b = .containsBuiltin ∨ b = .distinctBuiltin) (metadata : SequenceBuiltinMetadata)
    (args : List ResolvedArgumentAlgorithm) (ctx : EvalCtx) (env : ValEnv)
    (hbinder : BinderCalls Q b metadata args ctx env) (hcells : ∀ a, Q (.argumentViewCells a)) :
    PathSim (fun S s => S = [] ∧ Framed ι.base ι.plan s) (PathsFrame ι) ι (shiftCounted ι.site)
      (evalStep (evalStep recp) (shiftCall ι.site (.applyBuiltinCountedSequence b metadata args ctx env)))
      (evalStep (evalStep reco) (.applyBuiltinCountedSequence b metadata args ctx env)) :=
  consumer_after_bind_paths ι hans hshrink hdem (stable_pathsFrame ι) (fixedRecords_nil ι)
    (fun _ hs => ⟨hs.frame, fun _ h => nomatch h⟩) b hb metadata args ctx env hbinder hcells

/-! ## 4. The binder's reply at its actual entry -/

/-- **A record-free simulation is a state-local reply over fixed records.** At one entry state of `D` whose fixed
    records the state holds, with `P` implying the frame and the records, the reply holds for every continuation
    obligation `K` that holds at the exit with the same records. -/
theorem replyAt_of_simOn_fixed {α β : Type} {D P : EvalState → Prop} {ι : Insertion} {f : α → β}
    {mp : EvalM β} {mo : EvalM α} (h : ∀ n, SimOn (Grown D n) (Grown P n) ι f mp mo)
    {S : List PathCell} (hfixed : FixedRecords ι S) (hP : ∀ s, P s → PathsFrame ι S s)
    {K : α → Domain} {s : EvalState} (hs : D s) (hentry : PathCells S s)
    (hnext : ∀ a t, mo.runState s = (.ok a, t) → K a S t) : ReplyAt ι f mp mo K S s := by
  obtain ⟨hiff, hrun⟩ := pathSim_of_simOn_fixed (D := fun t => D t ∧ PathCells S t)
    (fun n => (h n).mono (fun t ht => ⟨ht.1.1, ht.2⟩)) hfixed (fun _ ht => ht.2) (fun t ht => (hP t ht).2)
    S s ⟨rfl, hs, hentry⟩
  unfold ReplyAt
  dsimp only
  refine ⟨hiff, fun hne => ?_⟩
  obtain ⟨R, hg, hz, ⟨hR, hPt⟩, heq⟩ := hrun hne
  subst hR
  exact ⟨R, hg, hz, hP _ hPt, heq, fun a ha => hnext a _ (Prod.ext ha rfl)⟩

/-- **The binder's reply from the binder's fragment** (`binder_pathSim` at one entry): the binder leaf (`asStep`) of
    `HeapInsertionPrivatePathsCallers.containsStep` and `distinctStep` over `evalStep` of the recursive answers. -/
theorem binder_replyAt (ι : Insertion) {Q : EvalCall → Prop} {P : EvalState → Prop} {recp reco : EvalRec}
    (hans : Answers Q P ι recp reco) (hshrink : NoShrink Q P reco) {S : List PathCell}
    (hfixed : FixedRecords ι S) (hP : ∀ s, P s → PathsFrame ι S s) (b : Builtin)
    (hprobe : b.readsRetainedCollector = false) (metadata : SequenceBuiltinMetadata)
    (args : List ResolvedArgumentAlgorithm) (ctx : EvalCtx) (env : ValEnv)
    (hcalls : BinderCalls Q b metadata args ctx env) {K : BoundSequenceBuiltinArguments → Domain} {s : EvalState}
    (hs : P s)
    (hnext : ∀ r t, (evalStep reco (.bindSequenceBuiltinArguments b metadata args ctx env)).runState s = (.ok r, t) →
      K r S t) :
    ReplyAt ι (shiftBound ι.site) (evalStep recp (shiftCall ι.site (.bindSequenceBuiltinArguments b metadata args ctx env)))
      (evalStep reco (.bindSequenceBuiltinArguments b metadata args ctx env)) K S s :=
  replyAt_of_simOn_fixed (D := P) (P := P) (fun n =>
    (sim_body ι (answers_grown hans hshrink n) (fun t ht => (hP t ht.1).1.2.1) b metadata args ctx env hcalls
      (fun h => absurd (h.symm.trans hprobe) Bool.noConfusion)).mono
      (fun _ ht => ⟨ht, fun _ _ _ _ h => absurd (h.symm.trans hprobe) Bool.noConfusion⟩)) hfixed hP hs (hP s hs).2 hnext

/-- **The binder's reply along production**: the binder leaf of `HeapInsertionPrivatePathsCallers.contains_production_at`
    and `distinct_production_at`, from the binder's fragment over the production evaluator. Its `Answers` and
    `NoShrink` premises over the production evaluator on the binder's request domain remain premises. -/
theorem binder_replyAt_production (ι : Insertion) {Q : EvalCall → Prop} {P : EvalState → Prop}
    (hans : Answers Q P ι evalUnbounded evalUnbounded) (hshrink : NoShrink Q P evalUnbounded)
    {S : List PathCell} (hfixed : FixedRecords ι S) (hP : ∀ s, P s → PathsFrame ι S s) (b : Builtin)
    (hprobe : b.readsRetainedCollector = false) (metadata : SequenceBuiltinMetadata)
    (args : List ResolvedArgumentAlgorithm) (ctx : EvalCtx) (env : ValEnv)
    (hcalls : BinderCalls Q b metadata args ctx env) {K : BoundSequenceBuiltinArguments → Domain} {s : EvalState}
    (hs : P s)
    (hnext : ∀ r t, (evalStep evalUnbounded (.bindSequenceBuiltinArguments b metadata args ctx env)).runState s =
      (.ok r, t) → K r S t) :
    ReplyAt ι (shiftBound ι.site) (evalUnbounded (shiftCall ι.site (.bindSequenceBuiltinArguments b metadata args ctx env)))
      (evalUnbounded (.bindSequenceBuiltinArguments b metadata args ctx env)) K S s :=
  HeapInsertionPrivatePathsRun.replyAt_production
    (binder_replyAt ι hans hshrink hfixed hP b hprobe metadata args ctx env hcalls hs hnext)

end KatLang.HeapInsertionPrivatePathsConsumer
