import Proofs.M4.SelectionFrame

/-! Ballot construction and registration can add signatures. Follow each
returned arena through declaration and analysis. -/

namespace RustM4.Access.Placement.SelectionFrame

open Aeneas.Std katlang_kernel Root

set_option maxHeartbeats 680000 in
private theorem tally (arena) : ∀ iter names out,
    Preserves arena (signature.equations.Ballot.result_loop iter arena names out) := by
  apply signature.equations.Ballot.result_loop.fixpoint_induct arena
    (motive := fun loop => ∀ iter names out, Preserves arena (loop iter names out))
  · frame_admissible
  · intro loop ih iter names out
    dsimp only
    repeat' first | apply ih | apply patternVector | selection_step

set_option maxHeartbeats 350000 in
private theorem ballot : ∀ self arena system,
    Preserves arena (signature.equations.Ballot.result self arena system) := by
  intro self arena system
  unfold signature.equations.Ballot.result
  repeat' first | apply tally | selection_step

private theorem family : ∀ arena system id,
    Preserves arena (signature.equations.family arena system id) := by
  intro arena system id
  unfold signature.equations.family
  repeat' first | apply ballot | selection_step

set_option maxHeartbeats 680000 in
private theorem recordFamily : ∀ self arena facts id,
    Preserves arena (signature.equations.System.register self arena facts id) := by
  intro self arena facts id
  unfold signature.equations.System.register
  repeat' first | apply family | selection_step

set_option maxHeartbeats 680000 in
private theorem installGroups (v v1 i i1 v2 v3 v4 i2 i3 i4 i5 v5 v6 facts) : ∀ iter self arena,
    Preserves arena (signature.equations.System.declare_loop1 iter self arena v v1 i i1 v2 v3 v4 i2 i3
      i4 i5 v5 v6 facts) := by
  apply signature.equations.System.declare_loop1.fixpoint_induct v v1 i i1 v2 v3 v4 i2 i3 i4 i5 v5 v6
    facts
    (motive := fun loop => ∀ iter self arena, Preserves arena (loop iter self arena))
  · frame_admissible
  · intro loop ih iter self arena
    dsimp only
    repeat' first | apply ih | apply recordFamily | selection_step

private theorem declarations : ∀ self arena scopes facts,
    Preserves arena (signature.equations.System.declare self arena scopes facts) := by
  intro self arena scopes facts
  unfold signature.equations.System.declare
  repeat' first | apply installGroups | selection_step

theorem analyze : ∀ self arena scopes facts meter,
    Preserves arena (signature.equations.System.analyze self arena scopes facts meter) := by
  intro self arena scopes facts meter
  unfold signature.equations.System.analyze
  repeat' first | apply declarations | selection_step

end RustM4.Access.Placement.SelectionFrame

namespace RustM4.Access.Placement.Pass

open Aeneas.Std katlang_kernel Root

theorem analyze : ∀ self arena scopes facts meter,
    Preserves arena (signature.equations.System.analyze self arena scopes facts meter) := by
  intro self arena scopes facts meter
  exact SelectionFrame.stable (SelectionFrame.analyze self arena scopes facts meter)

end RustM4.Access.Placement.Pass
