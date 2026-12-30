import Proofs.M4.IdleExposure
import Proofs.M4.IdleValidation
import Proofs.M4.IdleRefusal
import Proofs.M4.RootlessResolve

/-! No parser root and no resource stop. The original structural
result and meter survive identity assignment, validation, exposure
and the final limits pass. Publication still evaluates eligibility,
but there is no block on which to call admission. -/

namespace RustM4.Configured.Idle

open Aeneas.Std katlang_kernel RustM3.Projection

variable {l : Loaded} {a b : Analysis} {e : exposure.Exposure}

theorem applied (first : katlang_kernel.begin l = .ok (a,none,none))
    (next : resolve a none = .ok b) (done : Resolved a b) (empty : b.scopes.order.val = [])
    (root : b.root = none) (ok : b.meter.failure = none) (clean : b.reports.refused = false)
    (complete : scope.Scopes.complete b.scopes b.program = .ok b.scopes)
    (result : classify b true = .ok {b with exposure := e}) :
    passes l = .ok {b with exposure := e} := by
  have check : preflight.source b.program b.root false = .ok none := by
    simp [root,preflight.source]
  have atEnd : classify {b with structural := none} true = .ok {b with exposure := e} := by
    rw [←done.check]
    exact result
  simp only [passes,first,bind_ok,uncurry_apply_pair,next,ok,core.option.Option.is_none,
    core.option.Option.is_some,Option.isNone,Option.isSome,ite_true,Bool.false_eq_true,ite_false,
    lift,identify empty,done.check,check,done.rewrites.done,clean,show decide (¬ False) = true from rfl,complete,
    validated empty,atEnd,check_limits]

theorem publish_empty (pass : passes l = .ok a) (root : a.root = none) :
    ∃ z, complete l = .ok z ∧ z = {a with modules := {a.modules with published := z.modules.published}} ∧
      (z.modules.published = true ↔ Eligible z) ∧ z.admission = none ∧
      ∀ t, katlang_kernel.deliver t z = .ok ⟨z,none⟩ := by
  obtain ⟨flag,call,yes⟩ := Route.decision a
  let z := {a with modules := {a.modules with published := flag}}
  have final : katlang_kernel.publish a = .ok z := by
    cases flag <;> simp [katlang_kernel.publish,call,root,z]
  have no : z.admission = none := (Route.retains pass).2.2.2.2.2
  exact ⟨z,by rw [complete,pass,bind_ok,final],rfl,yes,no,
    fun t => Route.no_admission t z (by simp [no])⟩

end RustM4.Configured.Idle
