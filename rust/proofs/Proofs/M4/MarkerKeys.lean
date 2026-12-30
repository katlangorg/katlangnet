import Proofs.M4.RootPromote
import Proofs.M4.FactEdits

/-! An unresolved spread marker may require another round.
Keeping that marker does not allocate another body. -/

namespace RustM4.Lookup.Census

open Aeneas.Std katlang_kernel Ownership Access.Root
open katlang_kernel.«structure» katlang_kernel.«structure».solve
open Ownership.Settlement
open Ownership.Settlement.Trace (thread)

variable {base f t : «structure».Facts} {bound : Nat}

private theorem markers (g : graph.Graph) (v v1 i i1 v2 v3 v4 i2 i3 i4 i5 v5 v6) :
    ∀ it l x q, Kept base x bound → Returns (fun p => Kept base p.2.1 bound)
      (Layers.keep_markers_loop it l g v v1 i i1 v2 v3 v4 i2 i3 i4 i5 v5 v6 x q) := by
  apply Layers.keep_markers_loop.fixpoint_induct g v v1 i i1 v2 v3 v4 i2 i3 i4 i5 v5 v6
    (motive := fun loop => ∀ it l x q, Kept base x bound →
      Returns (fun p => Kept base p.2.1 bound) (loop it l x q))
  · frame_admissible
  · intro loop ih it l x q h p run
    dsimp only at run
    obtain ⟨⟨o,j⟩,_,run⟩ := returned run
    cases o with
    | none => cases Result.ok_injective run; exact h
    | some id =>
      obtain ⟨flag,_,run⟩ := returned run
      cases flag with
      | false => exact ih j l x q h _ run
      | true =>
        obtain ⟨⟨_,_⟩,_,run⟩ := returned run
        obtain ⟨_,_,run⟩ := returned run
        obtain ⟨⟨_,_⟩,_,run⟩ := returned run
        obtain ⟨_,_,run⟩ := returned run
        obtain ⟨⟨_,_⟩,write,run⟩ := returned run
        obtain ⟨_,mark,run⟩ := returned run
        cases Result.ok_injective mark
        obtain ⟨_,_,run⟩ := returned run
        exact ih j _ _ _ (h.put write _ (by rfl)) _ run

theorem kept_retained (g : graph.Graph) (l : Layers) (s : scope.Scopes) (x : Facts) (q : Queue) :
    Kept base x bound → Returns (fun p => Kept base p.2.1 bound) (Layers.keep_markers l g s x q) := by
  intro h p run
  rw [Layers.keep_markers] at run
  obtain ⟨_,_,run⟩ := returned run
  exact markers g _ _ _ _ _ _ _ _ _ _ _ _ _ _ l _ q h p run

theorem retained (g : graph.Graph) (l : Layers) (s : scope.Scopes) (x : Facts) (q : Queue) :
    Keys x bound → Returns (fun p => Keys p.2.1 bound) (Layers.keep_markers l g s x q) := by
  intro h p run
  exact (kept_retained g l s x q h.start p run).toKeys

end RustM4.Lookup.Census
