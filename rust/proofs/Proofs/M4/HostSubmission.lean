import Relations.M4.HostStorage
import Proofs.M4.HostPacking
import Proofs.M4.HostBounds
import Proofs.M4.AdmissionPrefix

namespace RustM4.Host

open Aeneas.Std katlang_kernel

theorem packed_submission {s} (fresh : Registered s)
    (fits : Registration.Fits s.arena s.access s.parents.val) (e : host.Entry) :
    ∃ g a, Registration.Packed s.arena s.access s.parents.val g a ∧ Maps s g ∧
      ((¬WellFormed s e g a ∧ host.submit s e = .ok ⟨g,a,e,.Malformed⟩) ∨
       (WellFormed s e g a ∧ host.submit s e = Aeneas.Std.bind
         (admission.check_program g (alloc.vec.Vec.deref a) e)
         (fun z => .ok ⟨z.2,a,e,z.1⟩))) := by
  obtain ⟨g,a,run,ok,maps⟩ := Registration.register fresh fits
  refine ⟨g,a,ok,maps,?_⟩
  rw [host.submit,core.slice.Slice.iter,bind_ok,run,bind_ok]
  cases flag : s.invalid with
  | true => exact .inl ⟨by simp [WellFormed,flag],rfl⟩
  | false =>
    obtain ⟨b,check,exactly⟩ := Bounds.valid g (alloc.vec.Vec.deref a)
      (alloc.vec.Vec.len s.arena.bodies) e
    cases b with
    | false =>
      have bad : ¬WellFormed s e g a := fun h =>
        Bool.false_ne_true (exactly.mpr (by simpa using h.2))
      exact .inl ⟨bad,by simp [check]⟩
    | true =>
      have good : WellFormed s e g a := ⟨flag,by simpa using exactly.mp rfl⟩
      exact .inr ⟨good,by simp [check];rfl⟩

end RustM4.Host
