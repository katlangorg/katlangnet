import Proofs.M4.RewriteCalls

/-! Common graph operations used by both detection and rewriting.
Changing an output row leaves every pattern and the written kind
of each declaration in place. -/

namespace RustM4.Access.Placement.Keep

open Aeneas.Std katlang_kernel Root

theorem bundle : ∀ m g r, Keeps g (overlay.Map.bundle m g r) := by
  intro m g r
  unfold overlay.Map.bundle
  repeat' first | apply rows | keep_step

theorem copied : ∀ m g n expr, Keeps g (overlay.Map.from m g n expr) := by
  intro m g n expr
  unfold overlay.Map.from
  repeat' keep_step

private theorem comparison : ∀ m g tail, Keeps g (overlay.Map.comparison m g tail) := by
  intro m g tail
  unfold overlay.Map.comparison
  repeat' keep_step

set_option maxHeartbeats 850000 in
theorem children : ∀ m g n, Keeps g (overlay.Map.children m g n) := by
  intro m g n
  unfold overlay.Map.children
  repeat' first | apply copied | apply comparison | apply bundle | keep_step

theorem spread : ∀ m g r whereAt, Keeps g (overlay.Map.spread m g r whereAt) := by
  intro m g r whereAt
  unfold overlay.Map.spread
  repeat' first | apply node | keep_step

theorem publish : ∀ m g id, Keeps g (overlay.Map.publish m g id) := by
  intro m g id
  unfold overlay.Map.publish
  repeat' first | apply bundle | keep_step

end RustM4.Access.Placement.Keep
