import Proofs.M4.RootEdges

namespace RustM4.Access.Root

open Aeneas.Std katlang_kernel

theorem adjust {i : graph.Instance} {x y : Flow} {α : Type} [Carries α] {r : Result α}
    (call : Preserves i y r) (edit : Stays i x y) : Preserves i x r :=
  fun a h => edit.trans (call a h)

scoped macro "same_book" : tactic => `(tactic|
  exact ⟨⟨le_rfl,rfl,fun _ e => e⟩,Recorded.same rfl rfl rfl rfl rfl rfl⟩)

/-- Decompose the return through a bind. An arbitrary result suffices
for an operation that passes no flow back. When it passes one back,
compose the two preservation proofs. -/
scoped macro "port_step" : tactic => `(tactic|
  first
  | apply connect
  | apply grow
  | apply includeNeed
  | (apply finish; same_book)
  | (refine metered ?_ ?_; intro _ _ used; exact Charge.spend used; intro; intro)
  | (refine metered ?_ ?_; intro _ _ used; exact Charge.read used; intro; intro)
  | (refine metered ?_ ?_; intro _ _ used; exact Charge.query used; intro; intro)
  | (apply chain; rotate_left; port_arg)
  | (apply skip; port_arg)
  | split
  | simp only [uncurry_apply_pair,Function.uncurry_apply_pair])

theorem reading (root : graph.Instance) (x : Flow) (g : graph.Graph) (m : graph.Member)
    (k : Slot) : Preserves root x (exposure.Flow.read x g m k) := by
  unfold exposure.Flow.read
  repeat' port_step

set_option maxHeartbeats 650000 in
theorem crossing (root : graph.Instance) (x : Flow) (g : graph.Graph) (i : graph.Instance)
    (k : Slot) (mode : exposure.paths.Trail) :
    Preserves root x (exposure.paths.Flow.crossing x g i k mode) := by
  unfold exposure.paths.Flow.crossing
  repeat' port_step

set_option maxHeartbeats 750000 in
theorem bundle (root : graph.Instance) (x : Flow) (g : graph.Graph) (i : graph.Instance)
    (k : Slot) (r : graph.Rows) (work : walk.Pending (graph.Node × Slot)) :
    Preserves root x (exposure.collect.Flow.bundle x g i k r work) := by
  unfold exposure.collect.Flow.bundle
  repeat' first | (refine adjust (connect _ _ _ _) ?_; same_book) | port_step

set_option maxHeartbeats 850000 in
theorem descend (root : graph.Instance) (x : Flow) (g : graph.Graph) (i : graph.Instance)
    (k : Slot) (t : graph.Term) (work : walk.Pending (graph.Node × Slot)) :
    Preserves root x (exposure.collect.Flow.descend x g i k t work) := by
  unfold exposure.collect.Flow.descend
  repeat' first | apply bundle | port_step

end RustM4.Access.Root
