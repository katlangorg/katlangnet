import Proofs.M4.SourceFinalPlansBegun
import Proofs.M4.SourceFinalPlansChosen
import Proofs.M4.SourceFinalPlansReplay
import Proofs.M4.SourceFinalPlansFinished
import Proofs.M4.RegionGate

/-! A finished selection went through every phase with a clean meter.
The seal of this run supplies the plans and the stored references. -/

namespace RustM4.Configured.SourceFinalPlans

open Aeneas.Std katlang_kernel RustM2

variable {c d : signature.Selection} {g h : graph.Graph} {s : scope.Scopes}
  {f : «structure».Facts} {t : overlay.Map} {m u : budget.Meter}

/-- What the final selection keeps for a graph `h`. -/
structure Lifted (d : signature.Selection) (h : graph.Graph) (s : scope.Scopes) : Prop where
  ready : Lifting.Ready d h s
  plans : Lifting.Plans d h s d.system.equations.val d.answers.val d.plans.val

/-- A later selection with the same meaning and the same plans keeps it, for any graph with the same lists. -/
theorem Lifted.moved (old : Lifted c g s) (next : Alike c d) (plans : d.plans = c.plans)
    (lists : h.patterns = g.patterns) : Lifted d h s := by
  refine ⟨next.ready lists old.ready ?_,?_⟩
  · rw [plans,next.equations]
    exact old.ready.initial
  · rw [plans,next.equations,next.answers]
    exact next.plans lists old.plans

/-- The seal of a selection without plans gives each equation its plan. -/
private theorem sealed_lifted (ready : Lifting.Ready c g s) (built : Lifting.Prepared c d g s)
    (start : s.start = 0#usize) (empty : c.plans.val = []) : Lifted d g s := by
  have alike := sealed_alike built start
  obtain ⟨⟨ps,more,listed⟩,_⟩ := built
  rw [empty,List.nil_append] at more
  unfold Lifting.pending at listed
  rw [empty,List.length_nil,List.drop_zero,List.drop_zero] at listed
  refine ⟨alike.ready rfl ready ?_,?_⟩
  · rw [more,plans_size listed,alike.equations]
  · rw [more,alike.equations,alike.answers]
    exact alike.plans rfl listed

private theorem bundled {lifted : Bool} {c1 : signature.Selection} {m1 : budget.Meter}
    (run : (if lifted then
        if core.option.Option.is_none m1.failure then do
          let (c2,m2) ← signature.bundles.Selection.arrange c1 g s t m1
          Result.ok (g,c2,m2)
        else Result.ok (g,c1,m1)
      else Result.ok (g,c1,m1) : Result (graph.Graph × signature.Selection × budget.Meter)) = .ok (h,d,u))
    (clean : u.failure = none) :
    h = g ∧ Alike c1 d ∧ d.plans = c1.plans ∧ m1.failure = none := by
  split at run
  · split at run
    · rename_i still
      obtain ⟨⟨c2,m2⟩,one,run⟩ := returned run
      cases Result.ok_injective run
      have same := arrange_same one
      refine ⟨rfl,?_,by rw [same],?_⟩
      · rw [same]
        exact ⟨rfl,rfl,rfl,rfl,rfl,rfl⟩
      · cases failed : m1.failure with
        | none => rfl
        | some _ => simp [core.option.Option.is_none,failed] at still
    · cases Result.ok_injective run
      exact ⟨rfl,.refl _,rfl,clean⟩
  · cases Result.ok_injective run
    exact ⟨rfl,.refl _,rfl,clean⟩

/-- **The last phases.** Any selection in the state `Begun` gets its plans here. -/
theorem source_planned (start : s.start = 0#usize) (old : Begun s c)
    (run : signature.prepare_rewrite g s f t c m = .ok (h,d,u)) (clean : u.failure = none) :
    Lifted d h s := by
  unfold signature.prepare_rewrite at run
  obtain ⟨⟨lifted,g1,c1,m1⟩,one,run⟩ := returned run
  obtain ⟨⟨c2,m2⟩,two,run⟩ := returned run
  obtain ⟨⟨c3,m3⟩,three,run⟩ := returned run
  obtain ⟨⟨c4,m4⟩,four,run⟩ := returned run
  obtain ⟨rfl,last,plans,clean⟩ := bundled run clean
  have first : Kept c c1 := resolve_kept _ _ _ _ _ _ one
  have second : Kept c1 c2 := close_kept _ _ _ _ _ _ _ two
  have begun := (old.kept first).kept second
  obtain ⟨ready,built⟩ := sealed_ready three (marked_clean four clean) start
    (by rw [begun.plans]; exact Nat.zero_le _) begun.sound begun.answers begun.located
  have flags := SourceSealing.marked_flags four
  exact (sealed_lifted ready built start begun.plans).moved ((flagged_alike flags).trans last)
    (by rw [plans,flags.1]) rfl

private theorem reopened (run : signature.Selection.reopen c g = .ok d) : d.finished = false := by
  unfold signature.Selection.reopen at run
  obtain ⟨_,_,run⟩ := returned run
  obtain ⟨_,_,run⟩ := returned run
  cases Result.ok_injective run
  rfl

/-- **A finished and accepted selection** that began with the empty one. The levels start at zero. -/
theorem source_lifted (init : signature.Selection.empty = .ok c) (start : s.start = 0#usize)
    (run : signature.complete g s f t c m = .ok (h,d,u)) (done : d.finished = true)
    (accepted : Lifting.blocked d 0#usize = false) : Lifted d h s := by
  obtain ⟨equations,answers,plans⟩ := empty_selection init
  unfold signature.complete at run
  obtain ⟨c1,first,run⟩ := returned run
  have off := reopened first
  split at run
  · dsimp only at run
    split at run
    · cases Result.ok_injective run
      rw [off] at done
      cases done
    · obtain ⟨⟨y,g1,m1⟩,next,run⟩ := returned run
      obtain ⟨c2,last,run⟩ := returned run
      have begun := source_begun equations answers plans first next last
      obtain ⟨⟨g2,c3,m2⟩,phase,run⟩ := returned run
      cases Result.ok_injective run
      have clean : u.failure = none := by
        cases failed : u.failure with
        | none => rfl
        | some _ => simp [core.option.Option.is_none,failed] at done
      have accepted : Lifting.blocked c3 0#usize = false := accepted
      suffices Lifted c3 h s from this.moved ⟨rfl,rfl,rfl,rfl,rfl,rfl⟩ rfl rfl
      split at phase
      · obtain ⟨⟨c4,g3,m3⟩,select,phase⟩ := returned phase
        obtain ⟨b,asked,phase⟩ := returned phase
        rw [Lifting.refusal_range] at asked
        cases Result.ok_injective asked
        split at phase
        · rename_i refused
          cases Result.ok_injective phase
          rw [accepted] at refused
          cases refused
        · split at phase
          · have chosen : Kept c2 c4 := select_kept _ _ _ _ _ _ _ select
            exact source_planned start (begun.kept chosen) phase clean
          · rename_i failed
            cases Result.ok_injective phase
            simp [core.option.Option.is_none,clean] at failed
      · rename_i failed
        cases Result.ok_injective phase
        simp [core.option.Option.is_none,clean] at failed
  · cases Result.ok_injective run
    rw [off] at done
    cases done

end RustM4.Configured.SourceFinalPlans
