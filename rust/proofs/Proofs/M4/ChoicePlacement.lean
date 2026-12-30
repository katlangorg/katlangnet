import Proofs.M4.DomainPlacement

/-! Track both local and joint selection. The graph in a failed vote can
still contain entries from earlier rounds. -/

namespace RustM4.Access.Placement.SelectionFrame

open Aeneas.Std katlang_kernel Root

set_option maxHeartbeats 1200000 in
private theorem search : ∀ self arena scopes system state meter,
    Preserves arena (signature.select.Domain.search self arena scopes system state meter) := by
  intro self arena scopes system state meter
  unfold signature.select.Domain.search
  repeat' first | apply solve | apply classify | selection_step

set_option maxHeartbeats 680000 in
private theorem unitLocal : ∀ self arena scopes state keys meter,
    Preserves arena (signature.select.Selection.local self arena scopes state keys meter) := by
  intro self arena scopes state keys meter
  unfold signature.select.Selection.local
  repeat' first | apply component | apply classify | apply search | selection_step

set_option maxHeartbeats 680000 in
private theorem localGroups (scopes groups) : ∀ self arena state meter regions i,
    Preserves arena (signature.select.Selection.unit_loop0 self arena scopes state meter groups regions
      i) := by
  apply signature.select.Selection.unit_loop0.fixpoint_induct scopes groups
    (motive := fun loop => ∀ self arena state meter regions i, Preserves arena (loop self arena state
      meter regions i))
  · frame_admissible
  · intro loop ih self arena state meter regions i
    dsimp only
    repeat' first | apply ih | apply unitLocal | selection_step

set_option maxHeartbeats 680000 in
private theorem regionSearch : ∀ self arena scopes state groups parts meter,
    Preserves arena (signature.select.Selection.region self arena scopes state groups parts meter) :=
      by
  intro self arena scopes state groups parts meter
  unfold signature.select.Selection.region
  repeat' first | apply search | selection_step

set_option maxHeartbeats 4000000 in
private theorem joint : ∀ self arena scopes state groups region meter,
    Preserves arena (signature.select.Selection.joint self arena scopes state groups region meter) :=
      by
  intro self arena scopes state groups region meter
  unfold signature.select.Selection.joint
  repeat' first | apply regionSearch | selection_step

set_option maxHeartbeats 350000 in
private theorem jointGroups (scopes groups) : ∀ iter self arena state meter,
    Preserves arena (signature.select.Selection.unit_loop1 iter self arena scopes state meter groups)
      := by
  apply signature.select.Selection.unit_loop1.fixpoint_induct scopes groups
    (motive := fun loop => ∀ iter self arena state meter, Preserves arena (loop iter self arena state
      meter))
  · frame_admissible
  · intro loop ih iter self arena state meter
    dsimp only
    repeat' first | apply ih | apply joint | selection_step

set_option maxHeartbeats 350000 in
private theorem unitSearch : ∀ self arena scopes state keys meter,
    Preserves arena (signature.select.Selection.unit self arena scopes state keys meter) := by
  intro self arena scopes state keys meter
  unfold signature.select.Selection.unit
  repeat' first | apply localGroups | apply jointGroups | selection_step

set_option maxHeartbeats 680000 in
private theorem selectGroups (scopes facts map known order) : ∀ self arena meter state turn,
    Preserves arena (signature.select.Selection.select_loop1 self arena scopes facts map meter known
      state order turn) := by
  apply signature.select.Selection.select_loop1.fixpoint_induct scopes facts map known order
    (motive := fun loop => ∀ self arena meter state turn, Preserves arena (loop self arena meter state
      turn))
  · frame_admissible
  · intro loop ih self arena meter state turn
    dsimp only
    repeat' first | apply ih | apply unitSearch | selection_step
    simp [Preserves,Returns]

set_option maxHeartbeats 350000 in
theorem selected : ∀ self arena scopes facts map meter,
    Preserves arena (signature.select.Selection.select self arena scopes facts map meter) := by
  intro self arena scopes facts map meter
  unfold signature.select.Selection.select
  repeat' first | apply selectGroups | selection_step

end RustM4.Access.Placement.SelectionFrame

namespace RustM4.Access.Placement.Pass

open Aeneas.Std katlang_kernel Root

theorem selected : ∀ self arena scopes facts map meter,
    Preserves arena (signature.select.Selection.select self arena scopes facts map meter) := by
  intro self arena scopes facts map meter
  exact SelectionFrame.stable (SelectionFrame.selected self arena scopes facts map meter)

end RustM4.Access.Placement.Pass
