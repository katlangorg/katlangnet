import Proofs.M4.PlacementCalls

/-! Shape composition can create and repair pattern vectors. None of
these changes the fields used for placement. -/

namespace RustM4.Access.Placement.Pass

open Aeneas.Std katlang_kernel Root

theorem initialShape : ∀ arena eq, Preserves arena (signature.shapes.Composition.new arena eq) := by
  intro arena eq
  unfold signature.shapes.Composition.new
  repeat' first | apply patternVector | pass_step

private theorem pushShape : ∀ arena parent p,
    Preserves arena (signature.shapes.put arena parent p) := by
  intro arena parent p
  unfold signature.shapes.put
  repeat' pass_step
  simp [Preserves,Returns]

set_option maxHeartbeats 2300000 in
private theorem putItem : ∀ self arena scopes p parent,
    Preserves arena (signature.shapes.Composition.item self arena scopes p parent) := by
  intro self arena scopes p parent
  unfold signature.shapes.Composition.item
  repeat' first | apply pushShape | apply patternVector | pass_step

set_option maxHeartbeats 680000 in
private theorem mergeParts (scopes) : ∀ self arena,
    Preserves arena (signature.shapes.Composition.merge_loop self arena scopes) := by
  apply signature.shapes.Composition.merge_loop.fixpoint_induct scopes
    (motive := fun loop => ∀ self arena, Preserves arena (loop self arena))
  · frame_admissible
  · intro loop ih self arena
    dsimp only
    repeat' first | apply ih | apply putItem | apply pushShape | pass_step

theorem mergeShape : ∀ self arena scopes source,
    Preserves arena (signature.shapes.Composition.merge self arena scopes source) := by
  intro self arena scopes source
  unfold signature.shapes.Composition.merge
  repeat' first | apply mergeParts | pass_step

private theorem composeParts (scopes) : ∀ iter arena merged,
    Preserves arena (signature.shapes.compose_loop iter arena scopes merged) := by
  apply signature.shapes.compose_loop.fixpoint_induct scopes
    (motive := fun loop => ∀ iter arena merged, Preserves arena (loop iter arena merged))
  · frame_admissible
  · intro loop ih iter arena merged
    dsimp only
    repeat' first | apply ih | apply mergeShape | pass_step

set_option maxHeartbeats 350000 in
theorem replacePattern : ∀ arena list i b,
    Preserves arena (signature.shapes.replace arena list i b) := by
  intro arena list i b
  unfold signature.shapes.replace
  repeat' pass_step

set_option maxHeartbeats 350000 in
private theorem restorePatterns (patterns) : ∀ arena seen i,
    Preserves arena (signature.shapes.recover_loop arena patterns seen i) := by
  apply signature.shapes.recover_loop.fixpoint_induct patterns
    (motive := fun loop => ∀ arena seen i, Preserves arena (loop arena seen i))
  · frame_admissible
  · intro loop ih arena seen i
    dsimp only
    repeat' first | apply ih | apply replacePattern | pass_step

theorem recoverShape : ∀ arena patterns,
    Preserves arena (signature.shapes.recover arena patterns) := by
  intro arena patterns
  unfold signature.shapes.recover
  apply restorePatterns

set_option maxHeartbeats 680000 in
theorem composeShape : ∀ arena scopes eq lifted,
    Preserves arena (signature.shapes.compose arena scopes eq lifted) := by
  intro arena scopes eq lifted
  unfold signature.shapes.compose
  repeat' first
    | apply initialShape
    | apply composeParts
    | apply patternVector
    | apply recoverShape
    | pass_step

end RustM4.Access.Placement.Pass
