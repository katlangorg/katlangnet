import Proofs.M4.PostedIndex
import Proofs.M4.RootReturns

/-! Resolving the path of a single provider changes reference slots
only. A later path sees exactly the declarations and provider keys
present at the start of this one. -/

namespace RustM4.Lookup.Census

open Aeneas.Std katlang_kernel Ownership Access.Root
open katlang_kernel.«structure»

variable {f t x y : Facts} {id : graph.Instance}

def References (base after : Facts) : Prop :=
  after = {base with references := after.references}

theorem References.write {i r back} (prior : References f t)
    (step : Facts.at t i = .ok (r,back)) (v : Reference) : References f (back v) := by
  rw [Facts.at] at step
  obtain ⟨⟨_,_⟩,_,step⟩ := returned step
  obtain ⟨⟨o,_⟩,_,step⟩ := returned step
  cases o with
  | none => simp at step
  | some _ =>
    cases Result.ok_injective step
    unfold References
    rw [show t = _ from prior]

private theorem path_only (base : Facts) (g : graph.Graph) (s : scope.Scopes) :
    ∀ work x c a, References base x →
      Returns (fun p => References base p.2.1) (opens.Facts.target_loop work x g s c a) := by
  apply opens.Facts.target_loop.fixpoint_induct g s
    (motive := fun loop => ∀ work x c a, References base x →
      Returns (fun p => References base p.2.1) (loop work x c a))
  · frame_admissible
  · intro loop ih work x c a h p run
    dsimp only at run
    obtain ⟨⟨o,j⟩,_,run⟩ := returned run
    cases o with
    | none => cases Result.ok_injective run; exact h
    | some n =>
      obtain ⟨_,_,run⟩ := returned run
      obtain ⟨⟨_,_⟩,_,run⟩ := returned run
      obtain ⟨⟨_,_⟩,write,run⟩ := returned run
      exact ih j _ _ _ (h.write write _) _ run

theorem path_record {g s n c r b}
    (run : opens.Facts.target f g s n c = .ok (r,t,b)) : References f t := by
  rw [opens.Facts.target] at run
  obtain ⟨⟨_,steps⟩,_,run⟩ := returned run
  obtain ⟨_,_,run⟩ := returned run
  obtain ⟨⟨_,_⟩,_,run⟩ := returned run
  obtain ⟨⟨_,_⟩,write,run⟩ := returned run
  have fresh : References f f := rfl
  exact path_only f g s steps _ _ _ (fresh.write write _) (r,t,b) run

end RustM4.Lookup.Census
