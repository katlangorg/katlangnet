import Proofs.M4.PortChecks

namespace RustM4.Access.Ports

open Aeneas.Std katlang_kernel Root

variable (g : graph.Graph) (s : scope.Scopes)
  (facts : «structure».Facts) (map : overlay.Map)

set_option maxHeartbeats 900000 in
theorem parameters (reader : Slot) (word : graph.Name) :
    ∀ current x, Checks g reader x (exposure.collect.Flow.parameter_loop current x g s reader word) := by
  apply exposure.collect.Flow.parameter_loop.fixpoint_induct g s reader word
    (motive := fun loop => ∀ current x, Checks g reader x (loop current x))
  · frame_admissible
  · intro loop ih o x
    dsimp only
    repeat' first | apply ih | check_step

theorem parameter (x : Flow) (site : graph.Instance) (k : Slot) (n : graph.Name) :
    Checks g k x (exposure.collect.Flow.parameter x g s site k n) := by
  unfold exposure.collect.Flow.parameter
  apply Ports.parameters

set_option maxHeartbeats 1100000 in
theorem opened (reader : Slot) (through : graph.Instance) (m : graph.Member) :
    ∀ current x, Checks g reader x
      (exposure.paths.Flow.opened_name_loop current x g s reader through m) := by
  apply exposure.paths.Flow.opened_name_loop.fixpoint_induct g s reader through m
    (motive := fun loop => ∀ current x, Checks g reader x (loop current x))
  · frame_admissible
  · intro loop ih o x
    dsimp only
    repeat' first | apply ih | apply Ports.reading | check_step

theorem opened_name (x : Flow) (site : graph.Instance) (k : Slot) (r : «structure».Resolution) :
    Checks g k x (exposure.paths.Flow.opened_name x g s site k r) := by
  unfold exposure.paths.Flow.opened_name
  repeat' first | apply Ports.opened | check_step

private theorem repeated_loop :
    exposure.paths.Flow.trail_loop1 = exposure.paths.Flow.trail_loop0 := by rfl'

set_option maxHeartbeats 2600000 in
theorem paths (site : graph.Instance) (k : Slot) (mode : exposure.paths.Trail) :
    ∀ x node cross, Checks g k x
      (exposure.paths.Flow.trail_loop0 x g s facts map site k mode node cross) := by
  apply exposure.paths.Flow.trail_loop0.fixpoint_induct g s facts map site k mode
    (motive := fun loop => ∀ x node cross, Checks g k x (loop x node cross))
  · frame_admissible
  · intro loop ih x node cross
    dsimp only
    repeat' first | apply ih | apply Ports.crossing | apply Ports.opened_name | apply Ports.reading | check_step

theorem trail (x : Flow) (site : graph.Instance) (k : Slot) (n : graph.Node)
    (mode : exposure.paths.Trail) :
    Checks g k x (exposure.paths.Flow.trail x g s facts map site k n mode) := by
  simp only [exposure.paths.Flow.trail,repeated_loop]
  repeat' first | apply Ports.paths | check_step

theorem path (x : Flow) (atRow : graph.Instance × Slot) (n : graph.Node) :
    Checks g atRow.2 x (exposure.paths.Flow.path x g s facts map atRow n) := by
  unfold exposure.paths.Flow.path
  repeat' first | apply Ports.trail | check_step

theorem reference (x : Flow) (id : graph.Instance) (n : graph.Node) :
    Checks g id x (exposure.paths.Flow.reference x g s facts map id n) := by
  intro z run safe _
  unfold exposure.paths.Flow.reference at run
  obtain ⟨w,loc,run⟩ := returned run
  obtain ⟨y,through,final⟩ := returned run
  obtain ⟨_,crossed,opened⟩ := place safe loc
  have move := Ports.trail g s facts map x id w.crossed n .Through y through safe crossed
  exact move.thenDo (Ports.trail g s facts map y id w.opened n .Reference z final
    move.safe (move.keep opened))

end RustM4.Access.Ports
