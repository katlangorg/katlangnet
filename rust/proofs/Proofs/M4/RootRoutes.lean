import Proofs.M4.RootFlow

/-! Reader extensions follow the resolved route, including the case
where a path cycles or an unavailable word ends the search. -/

namespace RustM4.Access.Root

open Aeneas.Std katlang_kernel

variable (root : graph.Instance) (g : graph.Graph) (s : scope.Scopes)
  (facts : «structure».Facts) (map : overlay.Map)

set_option maxHeartbeats 900000 in
theorem parameters (reader : Slot) (word : graph.Name) :
    ∀ current x, Preserves root x (exposure.collect.Flow.parameter_loop current x g s reader word) := by
  apply exposure.collect.Flow.parameter_loop.fixpoint_induct g s reader word
    (motive := fun loop => ∀ current x, Preserves root x (loop current x))
  · frame_admissible
  · intro loop ih o x
    dsimp only
    repeat' first | apply ih | port_step

theorem parameter (x : Flow) (site : graph.Instance) (k : Slot) (n : graph.Name) :
    Preserves root x (exposure.collect.Flow.parameter x g s site k n) := by
  unfold exposure.collect.Flow.parameter
  apply parameters

set_option maxHeartbeats 1100000 in
theorem opened (reader : Slot) (through : graph.Instance) (m : graph.Member) :
    ∀ current x, Preserves root x
      (exposure.paths.Flow.opened_name_loop current x g s reader through m) := by
  apply exposure.paths.Flow.opened_name_loop.fixpoint_induct g s reader through m
    (motive := fun loop => ∀ current x, Preserves root x (loop current x))
  · frame_admissible
  · intro loop ih o x
    dsimp only
    repeat' first | apply ih | apply reading | port_step

theorem opened_name (x : Flow) (site : graph.Instance) (k : Slot) (r : «structure».Resolution) :
    Preserves root x (exposure.paths.Flow.opened_name x g s site k r) := by
  unfold exposure.paths.Flow.opened_name
  repeat' first | apply opened | port_step

private theorem repeated_loop :
    exposure.paths.Flow.trail_loop1 = exposure.paths.Flow.trail_loop0 := by rfl'

set_option maxHeartbeats 2600000 in
theorem paths (site : graph.Instance) (k : Slot) (mode : exposure.paths.Trail) :
    ∀ x node cross, Preserves root x
      (exposure.paths.Flow.trail_loop0 x g s facts map site k mode node cross) := by
  apply exposure.paths.Flow.trail_loop0.fixpoint_induct g s facts map site k mode
    (motive := fun loop => ∀ x node cross, Preserves root x (loop x node cross))
  · frame_admissible
  · intro loop ih x node cross
    dsimp only
    repeat' first | apply ih | apply crossing | apply opened_name | apply reading | port_step

theorem trail (x : Flow) (site : graph.Instance) (k : Slot) (n : graph.Node)
    (mode : exposure.paths.Trail) :
    Preserves root x (exposure.paths.Flow.trail x g s facts map site k n mode) := by
  simp only [exposure.paths.Flow.trail,repeated_loop]
  repeat' first | apply paths | port_step

theorem path (x : Flow) (atRow : graph.Instance × Slot) (n : graph.Node) :
    Preserves root x (exposure.paths.Flow.path x g s facts map atRow n) := by
  obtain ⟨site,k⟩ := atRow
  exact trail root g s facts map x site k n .Value

theorem reference (x : Flow) (id : graph.Instance) (n : graph.Node) :
    Preserves root x (exposure.paths.Flow.reference x g s facts map id n) := by
  unfold exposure.paths.Flow.reference
  repeat' first | apply trail | port_step

set_option maxHeartbeats 1700000 in
theorem expressions (site : graph.Instance) :
    ∀ w x, Preserves root x (exposure.collect.Flow.expression_loop w x g s facts map site) := by
  apply exposure.collect.Flow.expression_loop.fixpoint_induct g s facts map site
    (motive := fun loop => ∀ w x, Preserves root x (loop w x))
  · frame_admissible
  · intro loop ih w x
    dsimp only
    repeat' first
      | apply ih
      | apply descend
      | apply parameter
      | apply path
      | apply bundle
      | apply opened_name
      | apply reading
      | port_step

theorem expression (x : Flow) (atRow : graph.Instance × Slot) (n : graph.Node) :
    Preserves root x (exposure.collect.Flow.expression x g s facts map atRow n) := by
  unfold exposure.collect.Flow.expression
  repeat' first | apply expressions | port_step

end RustM4.Access.Root
