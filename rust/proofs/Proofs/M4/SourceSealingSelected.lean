import Proofs.M4.SourceSealingSteady
import Proofs.M4.SourceSealingChoice

/-! The whole choice leaves stored markers and demands. Each turn surveys its bodies on the program
that the earlier turns have left. -/

namespace RustM4.Configured.SourceSealing

open Aeneas Aeneas.Std Result katlang_kernel Access.Root Runs

variable {g h : graph.Graph} {c d : signature.Selection} {m u : budget.Meter}

private theorem select_loop_neat (s f t known order) : ∀ c g m x turn, (∀ z ∈ c.system.uses.val, Neat g z) →
    Returns (fun x => ∀ z ∈ x.1.system.uses.val, Neat x.2.1 z)
      (signature.select.Selection.select_loop1 c g s f t m known x order turn) := by
  apply signature.select.Selection.select_loop1.fixpoint_induct s f t known order
    (motive := fun loop => ∀ c g m x turn, (∀ z ∈ c.system.uses.val, Neat g z) →
      Returns (fun x => ∀ z ∈ x.1.system.uses.val, Neat x.2.1 z) (loop c g m x turn))
  · frame_admissible
  · intro loop ih c g m x turn neat v run
    dsimp only at run
    obtain ⟨o,_,run⟩ := returned run
    cases o with
    | none => cases Result.ok_injective run; exact neat
    | some i =>
      obtain ⟨o,_,run⟩ := returned run
      cases o with
      | none => simp at run
      | some set =>
        obtain ⟨keys,_,run⟩ := returned run
        obtain ⟨⟨c1,m1⟩,one,run⟩ := returned run
        have n1 : ∀ z ∈ c1.system.uses.val, Neat g z := Rewalked.neat (survey_closed _ _ _ _ _ _ _ _ one) neat
        simp only [uncurry_apply_pair] at run
        obtain ⟨c2,two,run⟩ := returned run
        have k2 : c2.system.uses = c1.system.uses := by
          split at two
          · exact boundaries_steady _ _ _ _ _ two
          split at two
          · exact boundaries_steady _ _ _ _ _ two
          · cases Result.ok_injective two
            rfl
        obtain ⟨⟨c3,g1,x1,m2⟩,three,run⟩ := returned run
        have k3 : c3.system.uses = c2.system.uses := unit_steady _ _ _ _ _ _ _ three
        have grown : Enlarged g g1 := unit_grows _ _ _ _ _ _ _ three
        simp only [uncurry_apply_pair] at run
        obtain ⟨⟨b,c4⟩,four,run⟩ := returned run
        have k4 : c4.system.uses = c3.system.uses := turn_steady _ _ _ _ _ _ four
        have n4 : ∀ z ∈ c4.system.uses.val, Neat g1 z := fun z hz =>
          grown.neat (n1 z (by rw [k4,k3,k2] at hz; exact hz))
        simp only [uncurry_apply_pair] at run
        split at run
        · obtain ⟨_,_,run⟩ := returned run
          exact ih _ _ _ _ _ n4 v run
        · split at run
          · obtain ⟨c5,five,run⟩ := returned run
            have k5 : c5.system.uses = c4.system.uses := discard_steady _ _ _ five
            cases Result.ok_injective run
            exact fun z hz => n4 z (by rw [k5] at hz; exact hz)
          · cases Result.ok_injective run
            exact n4

/-- The choice leaves stored markers and demands. -/
theorem source_selected_uses {s : scope.Scopes} {f : «structure».Facts} {t : overlay.Map}
    (run : signature.select.Selection.select c g s f t m = .ok (d,h,u))
    (neat : ∀ x ∈ c.system.uses.val, Neat g x) : ∀ x ∈ d.system.uses.val, Neat h x := by
  unfold signature.select.Selection.select at run
  dsimp only at run
  obtain ⟨_,_,run⟩ := returned run
  obtain ⟨_,_,run⟩ := returned run
  obtain ⟨⟨b,_⟩,_,run⟩ := returned run
  simp only [uncurry_apply_pair] at run
  split at run
  · obtain ⟨_,_,run⟩ := returned run
    obtain ⟨_,_,run⟩ := returned run
    obtain ⟨_,_,run⟩ := returned run
    obtain ⟨_,_,run⟩ := returned run
    obtain ⟨⟨_,_,_,_⟩,go,run⟩ := returned run
    cases Result.ok_injective run
    refine select_loop_neat _ _ _ _ _ _ _ _ _ _ ?_ _ go
    exact neat
  · cases Result.ok_injective run
    exact neat

end RustM4.Configured.SourceSealing
