import Proofs.M4.SourceSealingGrowth

/-! The composition of a parameter list adds and completes lists. -/

namespace RustM4.Configured.SourceSealing

open Aeneas Aeneas.Std Result katlang_kernel Access.Root

private theorem composition_grows (g e) : Enlarges g (signature.shapes.Composition.new g e) := by
  unfold signature.shapes.Composition.new
  repeat' first | apply signature_grows | growth_step

private theorem item_grows (c g s p l) : Enlarges g (signature.shapes.Composition.item c g s p l) := by
  unfold signature.shapes.Composition.item
  repeat' first | apply put_grows | apply signature_grows | growth_step

private theorem merge_loop_grows (s) : ∀ c g, Enlarges g (signature.shapes.Composition.merge_loop c g s) := by
  apply signature.shapes.Composition.merge_loop.fixpoint_induct s (motive := fun loop => ∀ c g, Enlarges g (loop c g))
  · frame_admissible
  · intro loop ih c g
    dsimp only
    repeat' first | apply ih | apply item_grows | apply put_grows | growth_step

private theorem merge_grows (c g s l) : Enlarges g (signature.shapes.Composition.merge c g s l) := by
  unfold signature.shapes.Composition.merge
  repeat' first | apply merge_loop_grows | growth_step

private theorem compose_loop_grows (s) : ∀ it g c, Enlarges g (signature.shapes.compose_loop it g s c) := by
  apply signature.shapes.compose_loop.fixpoint_induct s (motive := fun loop => ∀ it g c, Enlarges g (loop it g c))
  · frame_admissible
  · intro loop ih it g c
    dsimp only
    repeat' first | apply ih | apply merge_grows | growth_step

private theorem recover_loop_grows (l) : ∀ g seen i, Enlarges g (signature.shapes.recover_loop g l seen i) := by
  apply signature.shapes.recover_loop.fixpoint_induct l (motive := fun loop => ∀ g seen i, Enlarges g (loop g seen i))
  · frame_admissible
  · intro loop ih g seen i
    dsimp only
    repeat' first | apply ih | apply replace_grows | growth_step

private theorem recover_grows (g l) : Enlarges g (signature.shapes.recover g l) := by
  unfold signature.shapes.recover
  apply recover_loop_grows

theorem compose_grows (g s e b) : Enlarges g (signature.shapes.compose g s e b) := by
  unfold signature.shapes.compose
  repeat' first
    | apply composition_grows
    | apply compose_loop_grows
    | apply signature_grows
    | apply recover_grows
    | growth_step

end RustM4.Configured.SourceSealing
