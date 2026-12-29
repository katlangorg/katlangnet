import Proofs.M4.NoticeOccurrence
import Proofs.M4.RewritePlacement

/-! Follow occurrences in reverse row order. The frame from each
actual rewrite supplies the next call's written-signature premises.
Both the stopped and completed rewrites retain an indexed log. -/

namespace RustM4.Reporting.Forward.Flow

open Aeneas.Std katlang_kernel Access.Root Access.Placement

set_option maxHeartbeats 850000 in
theorem bodyLoop (s b v v1 i v2 v3 v4 v5 v6 v7 i1 t i2 v8 v9 v10 v11 i3 i4 o i5 order) :
    ∀ self arena map meter j, Heads arena s → Backed s self →
      Preserves s (rewrite.Rewrites.body_loop1 self arena map s b v v1 i v2 v3 v4 v5 v6 v7 i1 t
        i2 v8 v9 v10 v11 i3 i4 o i5 meter order j) := by
  apply rewrite.Rewrites.body_loop1.fixpoint_induct s b v v1 i v2 v3 v4 v5 v6 v7 i1 t i2 v8 v9 v10
    v11 i3 i4 o i5 order
    (motive := fun loop => ∀ self arena map meter j, Heads arena s → Backed s self →
      Preserves s (loop self arena map meter j))
  · frame_admissible
  intro loop ih self arena map meter j heads prior
  dsimp only
  intro out run
  split at run
  case' isTrue =>
    split at run
    case' isTrue =>
      obtain ⟨j',_,run⟩ := returned run
      obtain ⟨_,_,run⟩ := returned run
      split at run
      · exact ih _ _ _ _ _ heads prior out run
      obtain ⟨⟨mid,g,r,u⟩,write,run⟩ := returned run
      have valid : Backed s mid := occurrence _ _ _ _ _ _ heads prior _ write
      have next : Heads g s := heads.after (Keep.occurrence _ _ _ _ _ _ _ _ write)
      simp only [uncurry_apply_pair] at run
      split at run
      · exact ih {mid with stopped := some (i5,some j')} g r u j' next valid out run
      exact ih mid g r u j' next valid out run
  all_goals
    cases Result.ok_injective run
    exact prior

theorem body {self arena map s choices id meter out g map' meter'}
    (heads : Heads arena s) (prior : Backed s self)
    (call : rewrite.Rewrites.body self arena map s choices id meter = .ok (out,g,map',meter')) :
    Backed s out ∧ Heads g s := by
  refine ⟨?_,heads.after (Keep.rewritten _ _ _ _ _ _ _ _ call)⟩
  rw [rewrite.Rewrites.body] at call
  obtain ⟨⟨mid,prog⟩,start,call⟩ := returned call
  have initialized : Backed s mid := install _ _ _ _ prior _ start
  have front : Heads prog s := heads.after (Keep.install _ _ _ _ _ start)
  obtain ⟨_,_,call⟩ := returned call
  split at call
  · obtain ⟨_,_,call⟩ := returned call
    obtain ⟨_,_,call⟩ := returned call
    obtain ⟨_,_,call⟩ := returned call
    obtain ⟨_,_,call⟩ := returned call
    cases Result.ok_injective call
    exact initialized
  obtain ⟨⟨r,_,_,_⟩,loop,call⟩ := returned call
  have valid : Backed s r :=
    bodyLoop _ _ _ _ _ _ _ _ _ _ _ _ _ _ _ _ _ _ _ _ _ _ _ _ _ _ _ _ front initialized _ loop
  obtain ⟨_,_,call⟩ := returned call
  obtain ⟨_,_,call⟩ := returned call
  obtain ⟨_,_,call⟩ := returned call
  obtain ⟨_,_,call⟩ := returned call
  cases Result.ok_injective call
  exact valid

end RustM4.Reporting.Forward.Flow
