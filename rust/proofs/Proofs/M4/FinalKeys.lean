import Proofs.M4.PathKeys
import Proofs.M4.ProviderKeys
import Proofs.M4.RootPromote

/-! The final projection can stop before processing a level or after
checking its open targets. The table survives both meter exits. -/

namespace RustM4.Lookup.Census

open Aeneas.Std katlang_kernel Ownership Access.Root
open katlang_kernel.«structure» katlang_kernel.«structure».solve
open Ownership.Settlement
open Ownership.Settlement.Trace (thread)

variable {base f t : «structure».Facts} {bound : Nat}

private theorem targets (g : graph.Graph) (v v1 i i1 v2 v3 v4 i2 i3 i4 i5 v5 v6) :
    ∀ it x c, Kept base x bound → Returns (fun p => Kept base p.1 bound)
      (project_final_loop0_loop0 it g v v1 i i1 v2 v3 v4 i2 i3 i4 i5 v5 v6 x c) := by
  apply project_final_loop0_loop0.fixpoint_induct g v v1 i i1 v2 v3 v4 i2 i3 i4 i5 v5 v6
    (motive := fun loop => ∀ it x c, Kept base x bound →
      Returns (fun p => Kept base p.1 bound) (loop it x c))
  · frame_admissible
  · intro loop ih it x c h p run
    dsimp only at run
    obtain ⟨⟨o,j⟩,_,run⟩ := returned run
    cases o with
    | none => cases Result.ok_injective run; exact h
    | some n =>
      obtain ⟨⟨_,_,_⟩,step,run⟩ := returned run
      exact ih j _ _ (h.target step) _ run

private theorem projected (g : graph.Graph) (v v1 i i1 v2 v3 v4 i2 i3 i4 i5 v5 v6) :
    ∀ it x m, Kept base x bound → Returns (fun p => Kept base p.1 bound)
      (project_final_loop0 it g v v1 i i1 v2 v3 v4 i2 i3 i4 i5 v5 v6 x m) := by
  apply project_final_loop0.fixpoint_induct g v v1 i i1 v2 v3 v4 i2 i3 i4 i5 v5 v6
    (motive := fun loop => ∀ it x m, Kept base x bound →
      Returns (fun p => Kept base p.1 bound) (loop it x m))
  · frame_admissible
  · intro loop ih it x m h p run
    dsimp only at run
    obtain ⟨⟨o,j⟩,_,run⟩ := returned run
    cases o with
    | none => cases Result.ok_injective run; exact h
    | some id =>
      obtain ⟨_,_,run⟩ := returned run
      obtain ⟨_,_,run⟩ := returned run
      obtain ⟨⟨ok,_⟩,_,run⟩ := returned run
      cases ok
      case false => cases Result.ok_injective run; exact h
      obtain ⟨_,_,run⟩ := returned run
      obtain ⟨_,_,run⟩ := returned run
      obtain ⟨⟨_,_⟩,step,run⟩ := returned run
      obtain ⟨_,_,run⟩ := returned run
      obtain ⟨_,_,run⟩ := returned run
      obtain ⟨iter,_,run⟩ := returned run
      obtain ⟨⟨y,c⟩,opens,run⟩ := returned run
      have hy : Kept base y bound := targets g v v1 i i1 v2 v3 v4 i2 i3 i4 i5 v5 v6 iter _ _ (h.project step) (y,c) opens
      obtain ⟨⟨ok,_⟩,_,run⟩ := returned run
      cases ok with
      | false => cases Result.ok_injective run; exact hy
      | true => exact ih j _ _ hy _ run

theorem Kept.project_final {g s m m'} (h : Kept base f bound)
    (run : solve.project_final g s f m = .ok (t,m')) : Kept base t bound := by
  rw [solve.project_final] at run
  obtain ⟨_,_,run⟩ := returned run
  exact projected g _ _ _ _ _ _ _ _ _ _ _ _ _ _ _ _ h (t,m') run

theorem Keys.project_final {g s m m'} (h : Keys f bound)
    (run : solve.project_final g s f m = .ok (t,m')) : Keys t bound :=
  (h.start.project_final run).toKeys

end RustM4.Lookup.Census
