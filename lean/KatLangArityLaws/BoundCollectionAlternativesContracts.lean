import KatLangArityLaws.BoundCollectionAlternatives
import KatLangArityLaws.AddressInvariantBodies
import KatLangArityLaws.CanonicalValuesBodies
import KatLangArityLaws.EvaluatorCacheLaws
import KatLangArityLaws.EvaluatorPublications
import KatLangArityLaws.PlanActiveCells
import KatLangArityLaws.FiniteLoopSurface

/-!
# Collection-consumer contracts over arbitrary former binding answers (E-33)

The former binding answer may be any former record, a contradictory one included. § 1: each theorem assumes the
same contract for this recursive request as for the other requests in the corresponding body law, the former
address contract (`ProductBoundV`) and canonicality (`ProductCanon`) included, and runs the same procedure over
the frozen consumer as the body law runs over the current one. § 2 transports the whole-step address and
canonicality laws to EVERY former oracle that keeps the former contracts, through the unrestricted step
correspondence (`productStep_eq`) with the sum type's step as it stood until 2026-12-05
(`HandBuiltCallbackStages.historicalEvalStep`). That step keeps both laws (`historicalStep_sound`,
`historicalStep_canon`): its frozen consumer, which is the product consumer over the oracle's own binding answers
(`productApply_eq`), by `productApply_sound` and `productApply_canon`, every other body by `evalStep_sound` and
`evalStep_canon`. § 3 states the finite-loop `count` laws in their former form, over a former record with three
`none` fields, and derives them from the current ones, whose premise is the ordinary alternative.
-/

namespace KatLang.BoundCollectionAlternatives

open CallPlan EvaluatorCore
variable (rec : EvalRec) (bind : ProductBindOracle) (b : Builtin) (metadata : SequenceBuiltinMetadata)
    (args : List ResolvedArgumentAlgorithm) (ctx : EvalCtx) (env : ValEnv)

/-! ## 1. The frozen consumer -/

section
open EvaluatorDialogue

/-- The first request returns a former record. Its continuation can be replayed with that answer and the exit
    state of the request, including when the record is contradictory. -/
theorem productApply_bind_then_resume :
    productApplyBuiltinCountedSequence rec bind b metadata args ctx env =
      (bind b metadata args ctx env >>= fun r =>
        productApplyBuiltinCountedSequence rec (fun _ _ _ _ _ => pure r) b metadata args ctx env) := by
  simp only [productApplyBuiltinCountedSequence, EvalM.pure_bind]

/-- The sum type's consumer (as it stood until 2026-12-05,
    `HandBuiltCallbackStages.historicalApplyBuiltinCountedSequence`) resumes the same continuation with the former
    record of its binding reply. -/
theorem apply_bind_then_resume :
    HandBuiltCallbackStages.historicalApplyBuiltinCountedSequence rec b metadata args ctx env =
      (rec.bindSequenceBuiltinArguments b metadata args ctx env >>= fun r =>
        productApplyBuiltinCountedSequence rec (fun _ _ _ _ _ => pure (toProduct r)) b metadata args ctx env) := by
  rw [← productApply_translate, productApply_bind_then_resume, translateBind, map_bind_left]

/-- The rest of the ordered requests form an ordinary evaluator dialogue for every former answer. -/
noncomputable def productApply_resume_sequential (r : ProductBoundSequenceBuiltinArguments) :
    Sequential (fun oracle =>
      productApplyBuiltinCountedSequence oracle (fun _ _ _ _ _ => pure r) b metadata args ctx env) := by
  simp only [productApplyBuiltinCountedSequence, EvalM.pure_bind]
  dialogue

end

section
open AddressInvariant HeapAddressValidity

private theorem productBoundV_it_mono :
    PMono (fun (r : ProductBoundSequenceBuiltinArguments) h => ProductBoundV h r ∧ CRLV h r.iterationItems) := by
  intro r h h' g v
  exact ⟨ProductBoundV.mono g v.1, CRLV.mono g v.2⟩

set_option maxHeartbeats 2000000 in
theorem productApply_sound (hrec : RecSound rec)
    (hbind : SoundI (CallPre (.bindSequenceBuiltinArguments b metadata args ctx env))
      (bind b metadata args ctx env) (fun r h => ProductBoundV h r)) :
    SoundI (CallPre (.applyBuiltinCountedSequence b metadata args ctx env))
      (productApplyBuiltinCountedSequence rec bind b metadata args ctx env)
      (CallPost (.applyBuiltinCountedSequence b metadata args ctx env)) := by
  unfold productApplyBuiltinCountedSequence
  refine SoundI.bind (SoundI.post hbind (fun r h _ v => ⟨v, ProductBoundV.iteration v⟩) (callPre_mono _))
    productBoundV_it_mono ?_
  intro r
  unfold ProductBoundV ProductBoundSequenceBuiltinArguments.iterationItems
  ht_tac
  all_goals
    intro heap facts
    split_ands
    first
    | solve_by_elim
    | apply And.intro
      · solve_by_elim
      · ht_leaf

end

section
open CanonicalValues

set_option maxHeartbeats 4000000 in
theorem productApply_canon (hrec : RecCanon rec)
    (hpre : CallPreC (.applyBuiltinCountedSequence b metadata args ctx env))
    (hbind : CSound (bind b metadata args ctx env) ProductCanon) :
    CSound (productApplyBuiltinCountedSequence rec bind b metadata args ctx env)
      (CallPostC (.applyBuiltinCountedSequence b metadata args ctx env)) := by
  unfold productApplyBuiltinCountedSequence
  refine CSound.bind hbind ?_
  intro r hr
  obtain ⟨hi, hs⟩ := hr
  have hit : canon r.iterationItems := (productCanon_iterationItems r).symm ▸ hi
  unfold ProductBoundSequenceBuiltinArguments.iterationItems at hit ⊢
  cs_tac

end

section
open EvaluatorCacheLaws

set_option maxHeartbeats 2000000 in
theorem productApply_pres {R : EvalState → EvalState → Prop} [StateRel R] [WriteFrame R]
    (hrec : ∀ c, Preserves R (rec c)) (hbind : Preserves R (bind b metadata args ctx env)) :
    Preserves R (productApplyBuiltinCountedSequence rec bind b metadata args ctx env) := by
  unfold productApplyBuiltinCountedSequence
  refine pres_bind hbind (fun r => ?_)
  pres_tac

end

section
open EvaluatorDiscipline

set_option maxHeartbeats 2000000 in
theorem productApply_disciplined (hrec : ∀ c, Disciplined (rec c))
    (hbind : Disciplined (bind b metadata args ctx env)) :
    Disciplined (productApplyBuiltinCountedSequence rec bind b metadata args ctx env) := by
  unfold productApplyBuiltinCountedSequence
  refine Disciplined.bind hbind (fun r => ?_)
  disc_tac

end

section
open MemoLinks

set_option maxHeartbeats 2000000 in
theorem productApply_linkDisc (hrec : ∀ c, LinkDisc (rec c))
    (hbind : LinkDisc (bind b metadata args ctx env)) :
    LinkDisc (productApplyBuiltinCountedSequence rec bind b metadata args ctx env) := by
  unfold productApplyBuiltinCountedSequence
  refine LinkDisc.bind hbind (fun r => ?_)
  link_tac

end

section
open ActiveCells

set_option maxHeartbeats 2000000 in
theorem productApply_actDisc (hrec : ∀ c, ActDisc (rec c))
    (hbind : ActDisc (bind b metadata args ctx env)) :
    ActDisc (productApplyBuiltinCountedSequence rec bind b metadata args ctx env) := by
  unfold productApplyBuiltinCountedSequence
  refine ActDisc.bind hbind (fun r => ?_)
  act_tac

end

section
open Publications

set_option maxHeartbeats 2000000 in
theorem productApply_pubDisc (hrec : ∀ c, PubDisc (rec c)) (hres : ResSusp rec)
    (hbind : PubDisc (bind b metadata args ctx env)) :
    PubDisc (productApplyBuiltinCountedSequence rec bind b metadata args ctx env) := by
  unfold productApplyBuiltinCountedSequence
  refine PubDisc.bind hbind (fun r => ?_)
  pub_tac

end

/-! ## 2. The whole step over every former oracle -/

section
open AddressInvariant HeapAddressValidity

/-- The former whole-step address contract of a former oracle: every request keeps its call contract over the
    erased oracle, and every binding answer keeps the former address contract (`ProductBoundV`), which gives the
    current one of its precedence (`productBoundV_ofProduct`). -/
def ProductRecSound (o : ProductOracle) : Prop :=
  RecSound o.erased ∧ ∀ b metadata args ctx env,
    SoundI (CallPre (.bindSequenceBuiltinArguments b metadata args ctx env)) (o.bind b metadata args ctx env)
      (fun r h => ProductBoundV h r)

/-- A translated oracle keeps the former contract exactly when the current oracle keeps the current one. -/
theorem productRecSound_translate (rec : EvalRec) : ProductRecSound (translate rec) ↔ RecSound rec := by
  constructor
  · intro h
    rw [← translate_erased rec]
    exact h.1
  · intro h
    refine ⟨by rw [translate_erased]; exact h, fun b metadata args ctx env => ?_⟩
    exact SoundI.map toProduct (h (.bindSequenceBuiltinArguments b metadata args ctx env))
      (fun x hh v => (productBoundV_toProduct hh x).2 v)

/-- The sum type's step as it stood until 2026-12-05 keeps the address contract over the erased oracle of every
    former oracle that keeps the former contracts: its frozen consumer is the product consumer over the oracle's
    own binding answers (`productApply_eq`, `productApply_sound`), and every other body is the current one
    (`HandBuiltCallbackStages.historicalEvalStep_other`, `evalStep_sound`). -/
theorem historicalStep_sound (o : ProductOracle) (h : ProductRecSound o) :
    RecSound (HandBuiltCallbackStages.historicalEvalStep o.erased) := by
  intro c
  by_cases hc : ∃ b metadata args ctx env, c = .applyBuiltinCountedSequence b metadata args ctx env
  · obtain ⟨b, metadata, args, ctx, env, rfl⟩ := hc
    show SoundI _ (HandBuiltCallbackStages.historicalApplyBuiltinCountedSequence o.erased b metadata args ctx env) _
    rw [← productApply_eq o.erased o.bind (fun _ _ _ _ _ => rfl)]
    exact productApply_sound o.erased o.bind b metadata args ctx env h.1 (h.2 b metadata args ctx env)
  · rw [HandBuiltCallbackStages.historicalEvalStep_other o.erased c
      (fun b metadata args ctx env he => hc ⟨b, metadata, args, ctx, env, he⟩)]
    exact evalStep_sound _ h.1 c

/-- THE WHOLE-STEP ADDRESS LAW OVER EVERY FORMER ORACLE: the former step keeps the former contract. -/
theorem productStep_sound (o : ProductOracle) (h : ProductRecSound o) : ProductRecSound (productStep o) := by
  rw [productStep_eq]
  exact (productRecSound_translate _).2 (historicalStep_sound o h)

end

section
open CanonicalValues

/-- The former whole-step canonicality of a former oracle: every request keeps its call canonicality over the
    erased oracle, and every binding answer keeps the former canonicality (`ProductCanon`). -/
def ProductRecCanon (o : ProductOracle) : Prop :=
  RecCanon o.erased ∧ ∀ b metadata args ctx env,
    CallPreC (.bindSequenceBuiltinArguments b metadata args ctx env) →
      CSound (o.bind b metadata args ctx env) ProductCanon

theorem productRecCanon_translate (rec : EvalRec) : ProductRecCanon (translate rec) ↔ RecCanon rec := by
  constructor
  · intro h
    rw [← translate_erased rec]
    exact h.1
  · intro h
    refine ⟨by rw [translate_erased]; exact h, fun b metadata args ctx env hpre => ?_⟩
    exact CSound.map toProduct (h (.bindSequenceBuiltinArguments b metadata args ctx env) hpre)
      (fun x c => (productCanon_toProduct x).2 c)

/-- The sum type's step as it stood until 2026-12-05 keeps call canonicality over the erased oracle of every
    former oracle that keeps the former canonicality (`productApply_canon` for its frozen consumer,
    `evalStep_canon` for every other body). -/
theorem historicalStep_canon (o : ProductOracle) (h : ProductRecCanon o) :
    RecCanon (HandBuiltCallbackStages.historicalEvalStep o.erased) := by
  intro c hpre
  by_cases hc : ∃ b metadata args ctx env, c = .applyBuiltinCountedSequence b metadata args ctx env
  · obtain ⟨b, metadata, args, ctx, env, rfl⟩ := hc
    show CSound (HandBuiltCallbackStages.historicalApplyBuiltinCountedSequence o.erased b metadata args ctx env) _
    rw [← productApply_eq o.erased o.bind (fun _ _ _ _ _ => rfl)]
    exact productApply_canon o.erased o.bind b metadata args ctx env h.1 hpre (h.2 b metadata args ctx env hpre)
  · rw [HandBuiltCallbackStages.historicalEvalStep_other o.erased c
      (fun b metadata args ctx env he => hc ⟨b, metadata, args, ctx, env, he⟩)]
    exact evalStep_canon _ h.1 c hpre

/-- THE WHOLE-STEP CANONICALITY LAW OVER EVERY FORMER ORACLE. -/
theorem productStep_canon (o : ProductOracle) (h : ProductRecCanon o) : ProductRecCanon (productStep o) := by
  rw [productStep_eq]
  exact (productRecCanon_translate _).2 (historicalStep_canon o h)

end

/-! ## 3. The former premise of the finite-loop `count` laws -/

section
open FiniteLoop

/-- `FiniteLoopSurface.count_application_value` in its FORMER form: the binding answer is a former record
    (`toProduct` of the production answer, as the former producer returns it: `productBind_eq`) whose view,
    slice and pending list are all `none`. Such a record is the ordinary alternative's, so the current
    theorem gives it. -/
theorem count_application_value_former (args : List ResolvedArgumentAlgorithm) (ctx : EvalCtx) (env : ValEnv)
    (s t : EvalState) (bound : ProductBoundSequenceBuiltinArguments)
    (hb : (toProduct <$> evalUnbounded (.bindSequenceBuiltinArguments .countBuiltin {} args ctx env)).runState s =
      (.ok bound, t)) (hv : bound.view? = none) (hs : bound.slice? = none) (hp : bound.pending? = none) :
    (applyBuiltinCountedResolved .countBuiltin args ctx env).runState s =
      (.ok (.atom (Int.ofNat bound.preparedInput.items.length), 1), t) := by
  obtain ⟨x, hx, rfl⟩ := map_runState_ok_inv hb
  cases x with
  | ordinary input controls =>
    exact FiniteLoopSurface.count_application_value args ctx env s t input controls hx
  | argumentView _ => simp [toProduct] at hv
  | retainedSlice _ _ => simp [toProduct] at hs
  | pendingCandidates _ _ => simp [toProduct] at hp

/-- `FiniteLoopSurface.count_one_count_value` in its FORMER form, likewise. -/
theorem count_one_count_value_former (step : ResolvedArgumentAlgorithm) (ctx : EvalCtx) (env : ValEnv)
    (name : String) (cells : List NeedSupply.Sourced) (s s₁ t : EvalState)
    (bound : ProductBoundSequenceBuiltinArguments)
    (hi : (invokeNeed step).runState s = (.ok (some (.builtin .countBuiltin)), s₁))
    (hb : (toProduct <$> evalUnbounded
        (.bindSequenceBuiltinArguments .countBuiltin {} (stepArguments cells) ctx env)).runState s₁ =
      (.ok bound, t)) (hv : bound.view? = none) (hs : bound.slice? = none) (hp : bound.pending? = none) :
    (repeatAfterSetup evalUnbounded step ctx env name 1 cells).runState s =
      (.ok (.atom (Int.ofNat bound.preparedInput.items.length), 1),
        pushCompleted t [.atom (Int.ofNat bound.preparedInput.items.length)]) := by
  obtain ⟨x, hx, rfl⟩ := map_runState_ok_inv hb
  cases x with
  | ordinary input controls =>
    exact FiniteLoopSurface.count_one_count_value step ctx env name cells s s₁ t input controls hi hx
  | argumentView _ => simp [toProduct] at hv
  | retainedSlice _ _ => simp [toProduct] at hs
  | pendingCandidates _ _ => simp [toProduct] at hp

end

end KatLang.BoundCollectionAlternatives
