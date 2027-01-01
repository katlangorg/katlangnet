import Proofs.M4.SourceSealingShapes

/-! The rounds of a component and the search over its guards only add parameter lists. -/

namespace RustM4.Configured.SourceSealing

open Aeneas Aeneas.Std Result katlang_kernel Access.Root

private theorem equation_grows (r g s y k m) : Enlarges g (signature.rounds.Reading.equation r g s y k m) := by
  unfold signature.rounds.Reading.equation
  repeat' first | apply compose_grows | growth_step

private theorem step_loop_grows (o v v1 v2 v3 i i1 s y) : ∀ it g m n,
    Enlarges g (signature.rounds.Reading.step_loop it o v v1 v2 v3 i i1 g s y m n) := by
  apply signature.rounds.Reading.step_loop.fixpoint_induct o v v1 v2 v3 i i1 s y
    (motive := fun loop => ∀ it g m n, Enlarges g (loop it g m n))
  · frame_admissible
  · intro loop ih it g m n
    dsimp only
    repeat' first | apply ih | apply equation_grows | growth_step

private theorem step_grows (r g s y ks m) : Enlarges g (signature.rounds.Reading.step r g s y ks m) := by
  unfold signature.rounds.Reading.step
  repeat' first | apply step_loop_grows | growth_step

private theorem settle_loop_grows (s y ks) : ∀ r g m v a w,
    Enlarges g (signature.rounds.Reading.settle_loop r g s y ks m v a w) := by
  apply signature.rounds.Reading.settle_loop.fixpoint_induct s y ks
    (motive := fun loop => ∀ r g m v a w, Enlarges g (loop r g m v a w))
  · frame_admissible
  · intro loop ih r g m v a w
    dsimp only
    repeat' first | apply ih | apply step_grows | growth_step

private theorem settle_grows (r g s y ks m) : Enlarges g (signature.rounds.Reading.settle r g s y ks m) := by
  unfold signature.rounds.Reading.settle
  repeat' first | apply settle_loop_grows | growth_step

theorem component_grows (r g s y ks b m) : Enlarges g (signature.rounds.Reading.component r g s y ks b m) := by
  unfold signature.rounds.Reading.component
  repeat' first | apply step_grows | apply settle_grows | growth_step

private theorem classify_loop_grows (s y v i) : ∀ it r g m,
    Enlarges g (signature.rounds.Reading.classify_loop it r g s y m v i) := by
  apply signature.rounds.Reading.classify_loop.fixpoint_induct s y v i
    (motive := fun loop => ∀ it r g m, Enlarges g (loop it r g m))
  · frame_admissible
  · intro loop ih it r g m
    dsimp only
    repeat' first | apply ih | apply component_grows | growth_step

theorem classify_grows (r g s y d m) : Enlarges g (signature.rounds.Reading.classify r g s y d m) := by
  unfold signature.rounds.Reading.classify
  repeat' first | apply classify_loop_grows | growth_step

private theorem trial_loop_grows (i v v1 s y w) : ∀ p g x m,
    Enlarges g (signature.search.Domain.step_loop p i v v1 g s y x m w) := by
  apply signature.search.Domain.step_loop.fixpoint_induct i v v1 s y w
    (motive := fun loop => ∀ p g x m, Enlarges g (loop p g x m))
  · frame_admissible
  · intro loop ih p g x m
    dsimp only
    repeat' first | apply ih | apply classify_grows | growth_step

private theorem trial_grows (d g s y x m p) : Enlarges g (signature.search.Domain.step d g s y x m p) := by
  unfold signature.search.Domain.step
  repeat' first | apply trial_loop_grows | growth_step

private theorem support_loop_grows (d s y a) : ∀ p g x m v,
    Enlarges g (signature.search.Domain.support_loop p d g s y x m a v) := by
  apply signature.search.Domain.support_loop.fixpoint_induct d s y a
    (motive := fun loop => ∀ p g x m v, Enlarges g (loop p g x m v))
  · frame_admissible
  · intro loop ih p g x m v
    dsimp only
    repeat' first | apply ih | apply trial_grows | growth_step

private theorem support_grows (d g s y x m a) : Enlarges g (signature.search.Domain.support d g s y x m a) := by
  unfold signature.search.Domain.support
  repeat' first | apply support_loop_grows | growth_step

private theorem enumerate_loop_grows (i v v1 s y) : ∀ p g x m r,
    Enlarges g (signature.search.Domain.enumerate_loop p i v v1 g s y x m r) := by
  apply signature.search.Domain.enumerate_loop.fixpoint_induct i v v1 s y
    (motive := fun loop => ∀ p g x m r, Enlarges g (loop p g x m r))
  · frame_admissible
  · intro loop ih p g x m r
    dsimp only
    repeat' first | apply ih | apply trial_grows | apply support_grows | growth_step

private theorem enumerate_grows (d g s y x m r) : Enlarges g (signature.search.Domain.enumerate d g s y x m r) := by
  unfold signature.search.Domain.enumerate
  repeat' first | apply enumerate_loop_grows | growth_step

private theorem solve_grows (d g s y x m) : Enlarges g (signature.search.Domain.solve d g s y x m) := by
  unfold signature.search.Domain.solve
  repeat' first | apply enumerate_grows | growth_step

theorem search_grows (d g s y x m) : Enlarges g (signature.select.Domain.search d g s y x m) := by
  unfold signature.select.Domain.search
  repeat' first | apply solve_grows | apply classify_grows | growth_step

end RustM4.Configured.SourceSealing
