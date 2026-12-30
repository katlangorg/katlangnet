import Proofs.M4.EquationPlacement
import Proofs.M4.ChoicePlacement
import Proofs.M4.ReplayPlacement

/-! Compose equation construction, search and replay in the order used by
the production selection call. -/

namespace RustM4.Access.Placement.SelectionFrame

open Aeneas.Std katlang_kernel Root

set_option maxHeartbeats 350000 in
theorem completed : ∀ arena scopes facts map result meter,
    Preserves arena (signature.complete arena scopes facts map result meter) := by
  intro arena scopes facts map result meter
  unfold signature.complete
  repeat' first | apply analyze | apply selected | apply prepared | selection_step

end RustM4.Access.Placement.SelectionFrame

namespace RustM4.Access.Placement.Pass

open Aeneas.Std katlang_kernel Root

theorem completed : ∀ arena scopes facts map result meter,
    Preserves arena (signature.complete arena scopes facts map result meter) := by
  intro arena scopes facts map result meter
  exact SelectionFrame.stable (SelectionFrame.completed arena scopes facts map result meter)

end RustM4.Access.Placement.Pass
