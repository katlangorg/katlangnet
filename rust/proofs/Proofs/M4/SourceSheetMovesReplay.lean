import Proofs.M4.SourceSheetMovesTurn
import Proofs.M4.SourceFinalSurveyGrowth

/-! Selection and replay extend the entire pattern vector. Follow
the range through closing, sealing, marking and arrangement on the
actual return. In particular no accepted-range test is assumed here. -/

namespace RustM4.Sheet.SourceSheetMoves.Tables

open Aeneas.Std katlang_kernel RustM2 SourceSheetPrograms SourceSheetResolution
open Configured.SourceSealing.Runs
open Access.Root (Returns returns_admissible frame_at)
open scoped Access.Root
open Configured.Idle (Range singleton recorded)
open signature (Selection)

variable {c d e : Selection} {g h : graph.Graph} {s : scope.Scopes} {f : «structure».Facts}
  {m u : budget.Meter} {o : Opening} {q : Picked o} {p : Survey q}

open Configured.SourceFinalPlans
open Configured.SourceFinalSurvey (resolved_adds selected_tables)

private theorem publish (g) : ∀ it c, Tells Before c (signature.replay.Replay.publish_loop it g c) := by
  apply signature.replay.Replay.publish_loop.fixpoint_induct g
    (motive := fun loop => ∀ it c, Tells Before c (loop it c))
  · frame_admissible
  intro loop ih it c
  dsimp only
  repeat' first | (refine moved ?_ (ih _ _); exact ⟨rfl,rfl,rfl⟩) | (apply finished; exact ⟨rfl,rfl,rfl⟩) | run_step

private theorem interval {t lifted}
    (call : signature.replay.resolve g s t c m = .ok (lifted,h,d,u)) :
    d.ranges = c.ranges := by
  unfold signature.replay.resolve at call
  obtain ⟨_,_,call⟩ := returned call
  obtain ⟨_,_,call⟩ := returned call
  obtain ⟨_,_,call⟩ := returned call
  obtain ⟨⟨_,_,_,_⟩,_,call⟩ := returned call
  simp only [uncurry_apply_pair] at call
  split at call
  swap
  · cases Result.ok_injective call
    rfl
  obtain ⟨_,_,call⟩ := returned call
  obtain ⟨_,_,call⟩ := returned call
  obtain ⟨_,_,call⟩ := returned call
  obtain ⟨_,_,call⟩ := returned call
  obtain ⟨_,_,call⟩ := returned call
  obtain ⟨⟨_,_,_⟩,walk,call⟩ := returned call
  simp only [uncurry_apply_pair] at call
  split at call
  · obtain ⟨_,write,call⟩ := returned call
    unfold signature.replay.Replay.publish at write
    obtain ⟨_,_,write⟩ := returned write
    obtain ⟨_,_,write⟩ := returned write
    cases Result.ok_injective call
    have same := publish _ _ _ _ write
    exact same.ranges
  cases Result.ok_injective call
  rfl

private theorem selected (p : Survey q) :
    q.h.patterns.val <+: p.after.patterns.val ∧ Begun q.u p.result := by
  obtain ⟨state,clean⟩ := mapped p
  obtain ⟨_,_,one,two,three,paid⟩ := p.entered
  have start := o.start.fields.choices
  obtain ⟨adds,_⟩ := selected_tables state clean start one two three paid p.select
  obtain ⟨equations,answers,plans⟩ := empty_selection start
  have ready := source_begun equations answers plans one two three
  exact ⟨adds.patterns,ready.kept (select_kept _ _ _ _ _ _ _ p.select)⟩

theorem replay (p : Survey q) (again : Replayed p) (ok : q.b.failure = none) :
    q.sel.ranges = p.result.ranges ∧ q.h.patterns.val <+: q.k.patterns.val ∧
      ∃ flag g c m, signature.replay.resolve p.after q.u q.map p.result p.clock = .ok (flag,g,c,m) ∧
        q.sel.answers = c.answers ∧ q.k = g := by
  obtain ⟨prior,old⟩ := selected p
  have start := (settle_start q.settle).trans (build_start o.start.fields.scope)
  obtain ⟨last,run,eq⟩ := again
  rw [eq]
  unfold signature.prepare_rewrite at run
  obtain ⟨⟨lifted,g₁,c₁,m₁⟩,one,run⟩ := returned run
  obtain ⟨⟨c₂,m₂⟩,two,run⟩ := returned run
  obtain ⟨⟨c₃,m₃⟩,three,run⟩ := returned run
  obtain ⟨⟨c₄,m₄⟩,four,run⟩ := returned run
  have final : g₁ = q.k ∧ last.ranges = c₄.ranges ∧ m₄.failure = none ∧ last.answers = c₄.answers := by
    simp only [uncurry_apply_pair] at run
    split at run
    · split at run
      · rename_i live
        obtain ⟨⟨c₅,m₅⟩,arrange,run⟩ := returned run
        have clean : m₄.failure = none := by simpa using live
        obtain ⟨graph,same,_⟩ := (show g₁ = q.k ∧ c₅ = last ∧ m₅ = q.b from by
          simpa only [Prod.mk.injEq] using Result.ok_injective run)
        exact ⟨graph,by rw [←same,arrange_same arrange],clean,by rw [←same,arrange_same arrange]⟩
      cases Result.ok_injective run
      exact ⟨rfl,rfl,ok,rfl⟩
    cases Result.ok_injective run
    exact ⟨rfl,rfl,ok,rfl⟩
  have begun : Begun q.u c₂ := (old.kept (resolve_kept _ _ _ _ _ _ one)).kept
    (Configured.SourceFinalPlans.close_kept _ _ _ _ _ _ _ two)
  obtain ⟨_,built⟩ := sealed_ready three (marked_clean four final.2.2.1) start
    (by rw [begun.plans]; exact Nat.zero_le _) begun.sound begun.answers begun.located
  have flags := Configured.SourceSealing.marked_flags four
  have close : Before c₁ c₂ := Tables.close_kept _ _ _ _ _ _ _ two
  exact ⟨final.2.1.trans ((flagged_alike flags).ranges.trans
    ((sealed_alike built start).ranges.trans (close.ranges.trans (interval one)))),
    by rw [←final.1]; exact prior.trans (resolved_adds one).patterns,
    _,_,_,_,one,final.2.2.2.trans ((flagged_alike flags).answers.trans
      ((sealed_alike built start).answers.trans (Configured.SourceSealing.close_closed two).answers)),final.1.symm⟩

end RustM4.Sheet.SourceSheetMoves.Tables
