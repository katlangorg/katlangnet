import Proofs.M4.RewriteOverlay

/-! Transforming a read into an explicit reference, lowering a dot or
rebuilding a child list does not reassign any body or declaration. -/

namespace RustM4.Access.Placement.Pass

open Aeneas.Std katlang_kernel Root

theorem bundle : ∀ m g r, Preserves g (overlay.Map.bundle m g r) :=
  fun m g r => Keep.stable (Keep.bundle m g r)

theorem copied : ∀ m g n expr, Preserves g (overlay.Map.from m g n expr) :=
  fun m g n expr => Keep.stable (Keep.copied m g n expr)

theorem children : ∀ m g n, Preserves g (overlay.Map.children m g n) :=
  fun m g n => Keep.stable (Keep.children m g n)

theorem spread : ∀ m g r whereAt, Preserves g (overlay.Map.spread m g r whereAt) :=
  fun m g r whereAt => Keep.stable (Keep.spread m g r whereAt)

private theorem lowered : ∀ m g n k r fb args,
    Preserves g (overlay.Map.lowered m g n k r fb args) := by
  intro m g n k r fb args
  unfold overlay.Map.lowered
  repeat' first | apply copied | apply rows | apply spread | pass_step

private theorem edge : ∀ m g f s n, Preserves g (overlay.Map.detect_edge m g f s n) := by
  intro m g f s n
  unfold overlay.Map.detect_edge
  repeat' first | apply lowered | apply children | pass_step

set_option maxHeartbeats 750000 in
private theorem detector : ∀ m g f s n, Preserves g (overlay.Map.detector m g f s n) := by
  intro m g f s n
  unfold overlay.Map.detector
  repeat' first | apply edge | apply children | apply copied | pass_step

private theorem occurrences (f s v) :
    ∀ m g i, Preserves g (overlay.Map.level_loop0 m g f s v i) := by
  apply overlay.Map.level_loop0.fixpoint_induct f s v
    (motive := fun loop => ∀ m g i, Preserves g (loop m g i))
  · frame_admissible
  · intro loop ih m g i
    dsimp only
    repeat' first | apply ih | apply detector | pass_step

theorem publish : ∀ m g id, Preserves g (overlay.Map.publish m g id) :=
  fun m g id => Keep.stable (Keep.publish m g id)

private theorem containers (m id) :
    ∀ it g prior, Preserves g (overlay.Map.level_loop1 it m g id prior) := by
  apply overlay.Map.level_loop1.fixpoint_induct m id
    (motive := fun loop => ∀ it g prior, Preserves g (loop it g prior))
  · frame_admissible
  · intro loop ih it g prior
    dsimp only
    repeat' first | apply ih | apply publish | pass_step

private theorem level : ∀ m g f s id, Preserves g (overlay.Map.level m g f s id) := by
  intro m g f s id
  unfold overlay.Map.level
  repeat' first | apply occurrences | apply containers | apply publish | apply patternVector | pass_step

private theorem levels (f v v1 i i1 v2 v3 v4 i2 i3 i4 i5 v5 v6) :
    ∀ it m g, Preserves g (overlay.Map.detect_loop it m g f v v1 i i1 v2 v3 v4 i2 i3 i4 i5 v5 v6) := by
  apply overlay.Map.detect_loop.fixpoint_induct f v v1 i i1 v2 v3 v4 i2 i3 i4 i5 v5 v6
    (motive := fun loop => ∀ it m g, Preserves g (loop it m g))
  · frame_admissible
  · intro loop ih it m g
    dsimp only
    repeat' first | apply ih | apply level | pass_step

theorem detected : ∀ m g f s, Preserves g (overlay.Map.detect m g f s) := by
  intro m g f s
  unfold overlay.Map.detect
  repeat' first | apply levels | pass_step

end RustM4.Access.Placement.Pass
