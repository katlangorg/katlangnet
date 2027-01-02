import Proofs.M4.IdleLayout

/-! A completed resolution began with a clear meter. Recover the
actual size test even for sources which loaded a resource table.
Cancellation by the loader cannot clear a prior failure. -/

namespace RustM4.Configured

open Aeneas.Std katlang_kernel

theorem entry_failure {l a original root}
    (call : katlang_kernel.begin l = .ok (a,original,root))
    (clear : a.meter.failure = none) :
    Absent.initialFailure l.program l.deferred.policy = none ∧
    l.modules.cancelled = false := by
  obtain ⟨later,fits,quiet,room⟩ := (RootClock.from_begin call).clear.mp clear
  exact ⟨Absent.clear_iff.mpr ⟨later,fits,room⟩,quiet⟩

theorem starting_room {l a original root}
    (call : katlang_kernel.begin l = .ok (a,original,root))
    (clear : a.meter.failure = none) : l.program.bodies.val.length < Usize.max := by
  have slots := Idle.exposure_room (entry_failure call clear).1
  have := RustM3.Driver.platform
  omega

end RustM4.Configured
