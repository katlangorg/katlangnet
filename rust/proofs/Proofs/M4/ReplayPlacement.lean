import Proofs.M4.ListPlacement

/-! Follow the graph through replay, nested replacements and sealing,
including a stopped preparation. -/

namespace RustM4.Access.Placement.SelectionFrame

open Aeneas.Std katlang_kernel Root

set_option maxHeartbeats 350000 in
private theorem stepLoop (scopes map system) : ∀ iter self arena meter next,
    Preserves arena (signature.replay.Replay.step_loop iter self arena scopes map system meter next) :=
      by
  apply signature.replay.Replay.step_loop.fixpoint_induct scopes map system
    (motive := fun loop => ∀ iter self arena meter next, Preserves arena (loop iter self arena meter
      next))
  · frame_admissible
  · intro loop ih iter self arena meter next
    dsimp only
    repeat' first | apply ih | apply lifts | apply completedList | selection_step

private theorem step : ∀ self arena scopes map system keys meter,
    Preserves arena (signature.replay.Replay.step self arena scopes map system keys meter) := by
  intro self arena scopes map system keys meter
  unfold signature.replay.Replay.step
  repeat' first | apply stepLoop | selection_step

set_option maxHeartbeats 350000 in
private theorem settleLoop (scopes map system keys) : ∀ self arena meter settled,
    Preserves arena (signature.replay.Replay.settle_loop self arena scopes map system keys meter
      settled) := by
  apply signature.replay.Replay.settle_loop.fixpoint_induct scopes map system keys
    (motive := fun loop => ∀ self arena meter settled, Preserves arena (loop self arena meter settled))
  · frame_admissible
  · intro loop ih self arena meter settled
    dsimp only
    repeat' first | apply ih | apply step | selection_step

private theorem settle : ∀ self arena scopes map system keys meter,
    Preserves arena (signature.replay.Replay.settle self arena scopes map system keys meter) := by
  intro self arena scopes map system keys meter
  unfold signature.replay.Replay.settle
  apply settleLoop

set_option maxHeartbeats 350000 in
private theorem sealLifts (map system) : ∀ iter self arena meter work,
    Preserves arena (signature.replay.Replay.seal_loop0 iter self arena map system meter work) := by
  apply signature.replay.Replay.seal_loop0.fixpoint_induct map system
    (motive := fun loop => ∀ iter self arena meter work, Preserves arena (loop iter self arena meter
      work))
  · frame_admissible
  · intro loop ih iter self arena meter work
    dsimp only
    repeat' first | apply ih | apply lifts | selection_step

private theorem changes : ∀ self arena keys,
    Preserves arena (signature.origins.Component.changes self arena keys) := by
  intro self arena keys
  unfold signature.origins.Component.changes
  repeat' first | apply patternVector | selection_step

private theorem finishNested : ∀ arena changes copies id meter,
    Preserves arena (signature.origins.nested.finish arena changes copies id meter) := by
  intro arena changes copies id meter
  unfold signature.origins.nested.finish
  repeat' first | apply patternVector | selection_step

set_option maxHeartbeats 680000 in
private theorem replaceLoop (changes) : ∀ work arena meter copies visited,
    Preserves arena (signature.origins.nested.replaced_loop0 work arena changes meter copies visited)
      := by
  apply signature.origins.nested.replaced_loop0.fixpoint_induct changes
    (motive := fun loop => ∀ work arena meter copies visited, Preserves arena (loop work arena meter
      copies visited))
  · frame_admissible
  · intro loop ih work arena meter copies visited
    dsimp only
    repeat' first | apply ih | apply finishNested | selection_step

private theorem replaced : ∀ arena list changes meter,
    Preserves arena (signature.origins.nested.replaced arena list changes meter) := by
  intro arena list changes meter
  unfold signature.origins.nested.replaced
  repeat' first | apply replaceLoop | selection_step

set_option maxHeartbeats 350000 in
private theorem sealChanges (changes) : ∀ iter self arena meter,
    Preserves arena (signature.replay.Replay.seal_loop1 iter self arena meter changes) := by
  apply signature.replay.Replay.seal_loop1.fixpoint_induct changes
    (motive := fun loop => ∀ iter self arena meter, Preserves arena (loop iter self arena meter))
  · frame_admissible
  · intro loop ih iter self arena meter
    dsimp only
    repeat' first | apply ih | apply replaced | selection_step

set_option maxHeartbeats 680000 in
private theorem sealBodies : ∀ self arena map system keys meter,
    Preserves arena (signature.replay.Replay.seal self arena map system keys meter) := by
  intro self arena map system keys meter
  unfold signature.replay.Replay.seal
  repeat' first | apply sealLifts | apply changes | apply sealChanges | selection_step

set_option maxHeartbeats 350000 in
private theorem replayGroup : ∀ self arena scopes map system keys meter,
    Preserves arena (signature.replay.Replay.group self arena scopes map system keys meter) := by
  intro self arena scopes map system keys meter
  unfold signature.replay.Replay.group
  repeat' first | apply step | apply settle | apply sealBodies | selection_step

private theorem replayGroups (scopes map system) : ∀ iter self arena meter,
    Preserves arena (signature.replay.Replay.unit_loop iter self arena scopes map system meter) := by
  apply signature.replay.Replay.unit_loop.fixpoint_induct scopes map system
    (motive := fun loop => ∀ iter self arena meter, Preserves arena (loop iter self arena meter))
  · frame_admissible
  · intro loop ih iter self arena meter
    dsimp only
    repeat' first | apply ih | apply replayGroup | selection_step

private theorem replayUnit : ∀ self arena scopes map system keys meter,
    Preserves arena (signature.replay.Replay.unit self arena scopes map system keys meter) := by
  intro self arena scopes map system keys meter
  unfold signature.replay.Replay.unit
  repeat' first | apply replayGroups | selection_step

set_option maxHeartbeats 1200000 in
private theorem replayUnits (scopes map b v v1 i v2 v3 v4 v5 v6 v7 i1 t i2 v8 v9 v10 v11 i3 i4 o) : ∀
    iter arena meter replay,
    Preserves arena (signature.replay.resolve_loop1 iter arena scopes map b v v1 i v2 v3 v4 v5 v6 v7 i1
      t i2 v8 v9 v10 v11 i3 i4 o meter replay) := by
  apply signature.replay.resolve_loop1.fixpoint_induct scopes map b v v1 i v2 v3 v4 v5 v6 v7 i1 t i2 v8
    v9 v10 v11 i3 i4 o
    (motive := fun loop => ∀ iter arena meter replay, Preserves arena (loop iter arena meter replay))
  · frame_admissible
  · intro loop ih iter arena meter replay
    dsimp only
    repeat' first | apply ih | apply replayUnit | selection_step

set_option maxHeartbeats 680000 in
private theorem replay : ∀ arena scopes map selection meter,
    Preserves arena (signature.replay.resolve arena scopes map selection meter) := by
  intro arena scopes map selection meter
  unfold signature.replay.resolve
  repeat' first | apply replayUnits | selection_step

set_option maxHeartbeats 350000 in
theorem prepared : ∀ arena scopes facts map result meter,
    Preserves arena (signature.prepare_rewrite arena scopes facts map result meter) := by
  intro arena scopes facts map result meter
  unfold signature.prepare_rewrite
  repeat' first | apply replay | selection_step

end RustM4.Access.Placement.SelectionFrame

namespace RustM4.Access.Placement.Pass

open Aeneas.Std katlang_kernel Root

theorem prepared : ∀ arena scopes facts map result meter,
    Preserves arena (signature.prepare_rewrite arena scopes facts map result meter) := by
  intro arena scopes facts map result meter
  exact SelectionFrame.stable (SelectionFrame.prepared arena scopes facts map result meter)

end RustM4.Access.Placement.Pass
