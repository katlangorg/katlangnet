import Proofs.M4.ShapePlacement

/-! During replay, reified pattern lists and their lifted origins are
separate from the table of members and the assignment on each body. -/

namespace RustM4.Access.Placement.SelectionFrame

open Aeneas.Std katlang_kernel Root

private theorem voteLoop (list) : ∀ arena i,
    Preserves arena (signature.shapes.vote_loop arena list i) := by
  apply signature.shapes.vote_loop.fixpoint_induct list
    (motive := fun loop => ∀ arena i, Preserves arena (loop arena i))
  · frame_admissible
  · intro loop ih arena i
    dsimp only
    repeat' first | apply ih | apply replacePattern | selection_step

private theorem vote : ∀ arena list, Preserves arena (signature.shapes.vote arena list) := by
  intro arena list
  unfold signature.shapes.vote
  apply voteLoop

set_option maxHeartbeats 350000 in
private theorem view : ∀ self arena map read list,
    Preserves arena (signature.lists.Lists.view self arena map read list) := by
  intro self arena map read list
  unfold signature.lists.Lists.view
  repeat' first | apply patternVector | apply vote | selection_step

private theorem replayList : ∀ self arena map system read,
    Preserves arena (signature.replay.Replay.list self arena map system read) := by
  intro self arena map system read
  unfold signature.replay.Replay.list
  repeat' first | apply view | selection_step

set_option maxHeartbeats 680000 in
private theorem gatherLifts (map system) : ∀ iter self arena meter out seen,
    Preserves arena (signature.replay.Replay.lifts_loop iter self arena map system meter out seen) :=
      by
  apply signature.replay.Replay.lifts_loop.fixpoint_induct map system
    (motive := fun loop => ∀ iter self arena meter out seen, Preserves arena (loop iter self arena
      meter out seen))
  · frame_admissible
  · intro loop ih iter self arena meter out seen
    dsimp only
    repeat' first | apply ih | apply replayList | selection_step

theorem lifts : ∀ self arena map system k meter,
    Preserves arena (signature.replay.Replay.lifts self arena map system k meter) := by
  intro self arena map system k meter
  unfold signature.replay.Replay.lifts
  repeat' first | apply gatherLifts | selection_step

private theorem mergeLoop (scopes) : ∀ iter arena merge,
    Preserves arena (signature.shapes.merged_loop iter arena scopes merge) := by
  apply signature.shapes.merged_loop.fixpoint_induct scopes
    (motive := fun loop => ∀ iter arena merge, Preserves arena (loop iter arena merge))
  · frame_admissible
  · intro loop ih iter arena merge
    dsimp only
    repeat' first | apply ih | apply mergeShape | selection_step

private theorem merged : ∀ arena scopes lists taken,
    Preserves arena (signature.shapes.merged arena scopes lists taken) := by
  intro arena scopes lists taken
  unfold signature.shapes.merged
  repeat' first | apply patternVector | apply mergeLoop | selection_step

set_option maxHeartbeats 2300000 in
private theorem listTail : ∀ self arena scopes lifts,
    Preserves arena (signature.lists.Lists.tail self arena scopes lifts) := by
  intro self arena scopes lifts
  unfold signature.lists.Lists.tail
  repeat' first | apply merged | selection_step

set_option maxHeartbeats 350000 in
private theorem listPart : ∀ self arena scopes list names,
    Preserves arena (signature.lists.Lists.part self arena scopes list names) := by
  intro self arena scopes list names
  unfold signature.lists.Lists.part
  repeat' first | apply merged | selection_step

set_option maxHeartbeats 2300000 in
private theorem composeList : ∀ self arena scopes eq lifts,
    Preserves arena (signature.lists.Lists.compose self arena scopes eq lifts) := by
  intro self arena scopes eq lifts
  unfold signature.lists.Lists.compose
  repeat' first | apply listTail | apply patternVector | apply merged | apply listPart | selection_step

private theorem recovered : ∀ arena list, Preserves arena (signature.shapes.recovered arena list) := by
  intro arena list
  unfold signature.shapes.recovered
  repeat' first | apply patternVector | apply recoverShape | selection_step

set_option maxHeartbeats 680000 in
theorem completedList : ∀ self arena scopes eq lifts meter,
    Preserves arena (signature.lists.Lists.complete self arena scopes eq lifts meter) := by
  intro self arena scopes eq lifts meter
  unfold signature.lists.Lists.complete
  repeat' first | apply composeList | apply patternVector | apply recovered | selection_step

end RustM4.Access.Placement.SelectionFrame

namespace RustM4.Access.Placement.Pass

open Aeneas.Std katlang_kernel Root

theorem lifts : ∀ self arena map system k meter,
    Preserves arena (signature.replay.Replay.lifts self arena map system k meter) := by
  intro self arena map system k meter
  exact SelectionFrame.stable (SelectionFrame.lifts self arena map system k meter)

theorem completedList : ∀ self arena scopes eq lifts meter,
    Preserves arena (signature.lists.Lists.complete self arena scopes eq lifts meter) := by
  intro self arena scopes eq lifts meter
  exact SelectionFrame.stable (SelectionFrame.completedList self arena scopes eq lifts meter)

end RustM4.Access.Placement.Pass
