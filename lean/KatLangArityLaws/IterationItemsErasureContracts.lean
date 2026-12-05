import KatLangArityLaws.IterationItemsErasure
import KatLangArityLaws.AddressInvariantBodies
import KatLangArityLaws.CanonicalValuesBodies
import KatLangArityLaws.EvaluatorCacheLaws
import KatLangArityLaws.EvaluatorPublications
import KatLangArityLaws.PlanActiveCells

/-!
# Collection-consumer contracts over arbitrary former binding answers (E-32)

The binding answer may contain any stored iteration list. Each theorem assumes the same
contract for this recursive request as for the other requests in the corresponding body law.
The address and canonicality contracts cover the prepared items and the stored list independently.
Since ledger E-33 the consumer the former one is compared with is the frozen PRODUCT consumer
(`BoundCollectionAlternatives.lean`), which is the sum type's consumer as it stood until 2026-12-05
(`HandBuiltCallbackStages.historicalApplyBuiltinCountedSequence`) over the precedence of its answers.
-/

namespace KatLang.IterationItemsErasure

open CallPlan EvaluatorCore
variable (rec : EvalRec) (bind : LegacyBindOracle) (b : Builtin) (metadata : SequenceBuiltinMetadata)
    (args : List ResolvedArgumentAlgorithm) (ctx : EvalCtx) (env : ValEnv)

section
open EvaluatorDialogue

/-- The first request returns a former record. Its continuation can be replayed with that answer
    and the exit state of the request, including when its iteration list is inconsistent. -/
theorem legacyApply_bind_then_resume :
    legacyApplyBuiltinCountedSequence rec bind b metadata args ctx env =
      (bind b metadata args ctx env >>= fun r =>
        legacyApplyBuiltinCountedSequence rec (fun _ _ _ _ _ => pure r) b metadata args ctx env) := by
  simp only [legacyApplyBuiltinCountedSequence, EvalM.pure_bind]

/-- On a translated binding reply the product consumer uses the same continuation. -/
theorem apply_bind_then_resume (pbind : BoundCollectionAlternatives.ProductBindOracle) :
    BoundCollectionAlternatives.productApplyBuiltinCountedSequence rec pbind b metadata args ctx env =
      (pbind b metadata args ctx env >>= fun r =>
        legacyApplyBuiltinCountedSequence rec (fun _ _ _ _ _ => pure (withIteration r)) b metadata args ctx env) := by
  rw [← legacyApply_eq, legacyApply_bind_then_resume, translateBind, map_bind_left]

/-- The sum type's consumer as it stood until 2026-12-05 uses the same continuation on the derived view of its
    reply's product record. -/
theorem apply_bind_then_resume_current :
    HandBuiltCallbackStages.historicalApplyBuiltinCountedSequence rec b metadata args ctx env =
      (rec.bindSequenceBuiltinArguments b metadata args ctx env >>= fun r =>
        legacyApplyBuiltinCountedSequence rec
          (fun _ _ _ _ _ => pure (withIteration (BoundCollectionAlternatives.toProduct r))) b metadata args ctx env) := by
  rw [← BoundCollectionAlternatives.productApply_translate, apply_bind_then_resume,
    BoundCollectionAlternatives.translateBind, map_bind_left]

/-- The rest of the ordered requests form an ordinary evaluator dialogue for every former answer. -/
noncomputable def legacyApply_resume_sequential (r : LegacyBoundSequenceBuiltinArguments) :
    Sequential (fun oracle =>
      legacyApplyBuiltinCountedSequence oracle (fun _ _ _ _ _ => pure r) b metadata args ctx env) := by
  simp only [legacyApplyBuiltinCountedSequence, EvalM.pure_bind]
  dialogue

end

section
open AddressInvariant HeapAddressValidity

private theorem legacyBoundV_mono : PMono (fun r h => LegacyBoundV h r) := by
  intro r h h' g v
  obtain ⟨ve, vi⟩ := (legacyBoundV_iff h r).mp v
  exact (legacyBoundV_iff h' r).mpr ⟨BoundCollectionAlternatives.ProductBoundV.mono g ve, CRLV.mono g vi⟩

set_option maxHeartbeats 2000000 in
theorem legacyApply_sound (hrec : RecSound rec)
    (hbind : SoundI (CallPre (.bindSequenceBuiltinArguments b metadata args ctx env))
      (bind b metadata args ctx env) (fun r h => LegacyBoundV h r)) :
    SoundI (CallPre (.applyBuiltinCountedSequence b metadata args ctx env))
      (legacyApplyBuiltinCountedSequence rec bind b metadata args ctx env)
      (CallPost (.applyBuiltinCountedSequence b metadata args ctx env)) := by
  unfold legacyApplyBuiltinCountedSequence
  refine SoundI.bind hbind legacyBoundV_mono ?_
  intro r
  unfold LegacyBoundV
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
theorem legacyApply_canon (hrec : RecCanon rec)
    (hpre : CallPreC (.applyBuiltinCountedSequence b metadata args ctx env))
    (hbind : CSound (bind b metadata args ctx env) LegacyCanon) :
    CSound (legacyApplyBuiltinCountedSequence rec bind b metadata args ctx env)
      (CallPostC (.applyBuiltinCountedSequence b metadata args ctx env)) := by
  unfold legacyApplyBuiltinCountedSequence
  refine CSound.bind hbind ?_
  intro r hr
  obtain ⟨hi, hit, hs⟩ := hr
  cs_tac

end

section
open EvaluatorCacheLaws

set_option maxHeartbeats 2000000 in
theorem legacyApply_pres {R : EvalState → EvalState → Prop} [StateRel R] [WriteFrame R]
    (hrec : ∀ c, Preserves R (rec c)) (hbind : Preserves R (bind b metadata args ctx env)) :
    Preserves R (legacyApplyBuiltinCountedSequence rec bind b metadata args ctx env) := by
  unfold legacyApplyBuiltinCountedSequence
  refine pres_bind hbind (fun r => ?_)
  pres_tac

end

section
open EvaluatorDiscipline

set_option maxHeartbeats 2000000 in
theorem legacyApply_disciplined (hrec : ∀ c, Disciplined (rec c))
    (hbind : Disciplined (bind b metadata args ctx env)) :
    Disciplined (legacyApplyBuiltinCountedSequence rec bind b metadata args ctx env) := by
  unfold legacyApplyBuiltinCountedSequence
  refine Disciplined.bind hbind (fun r => ?_)
  disc_tac

end

section
open MemoLinks

set_option maxHeartbeats 2000000 in
theorem legacyApply_linkDisc (hrec : ∀ c, LinkDisc (rec c))
    (hbind : LinkDisc (bind b metadata args ctx env)) :
    LinkDisc (legacyApplyBuiltinCountedSequence rec bind b metadata args ctx env) := by
  unfold legacyApplyBuiltinCountedSequence
  refine LinkDisc.bind hbind (fun r => ?_)
  link_tac

end

section
open ActiveCells

set_option maxHeartbeats 2000000 in
theorem legacyApply_actDisc (hrec : ∀ c, ActDisc (rec c))
    (hbind : ActDisc (bind b metadata args ctx env)) :
    ActDisc (legacyApplyBuiltinCountedSequence rec bind b metadata args ctx env) := by
  unfold legacyApplyBuiltinCountedSequence
  refine ActDisc.bind hbind (fun r => ?_)
  act_tac

end

section
open Publications

set_option maxHeartbeats 2000000 in
theorem legacyApply_pubDisc (hrec : ∀ c, PubDisc (rec c)) (hres : ResSusp rec)
    (hbind : PubDisc (bind b metadata args ctx env)) :
    PubDisc (legacyApplyBuiltinCountedSequence rec bind b metadata args ctx env) := by
  unfold legacyApplyBuiltinCountedSequence
  refine PubDisc.bind hbind (fun r => ?_)
  pub_tac

end

end KatLang.IterationItemsErasure
