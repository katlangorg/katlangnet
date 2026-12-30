import Proofs.M4.InactiveBegin
import Proofs.M4.NoticeEnding

/-! The last two reporting operations always succeed, including
with a full diagnostic buffer. A structural refusal is still recorded
when the meter carries cancellation. -/

namespace RustM4.Configured

open Aeneas.Std katlang_kernel

theorem limit_result (a : Analysis) :
    ∃ r, check_limits a = .ok {a with reports := r} := by
  obtain ⟨r,wrote⟩ := report a.reports .Analysis none .StaticLimit .Error
  have preserve : {a.meter with failure := a.meter.failure} = a.meter := rfl
  cases h : a.meter.failure with
  | none =>
    exact ⟨a.reports,by simp [check_limits,h,core.option.Option.is_some]⟩
  | some stop =>
    rw [h] at preserve
    cases stop <;>
      simp only [check_limits,h,core.option.Option.is_some,Option.isSome_some,
        bind_ok,uncurry_apply_pair,Bool.false_eq_true,↓reduceIte,reports.Reports.error,
        wrote,preserve] <;> exact ⟨_,rfl⟩

theorem structural_result (r : reports.Reports) (f : preflight.Rejection) :
    ∃ t, reports.Reports.structure r f = .ok t := by
  unfold reports.Reports.structure
  cases f with
  | Depth n site =>
    rw [bind_ok]
    exact report r .Analysis site (.Structure (.Depth n site)) .Error
  | Cycle site =>
    rw [bind_ok]
    exact report r .Analysis site (.Structure (.Cycle site)) .Error

def conclude (a : Analysis) : Result Analysis := do
  let b ← check_limits a
  match b.structural with
  | none => Result.ok b
  | some refusal =>
    let r ← reports.Reports.structure b.reports refusal
    Result.ok {b with reports := r}

theorem concluded (a : Analysis) :
    ∃ r, conclude a = .ok {a with reports := r} ∧
      Reporting.Writes a.reports r (Reporting.ending a) := by
  obtain ⟨r,check⟩ := limit_result a
  obtain ⟨t,run⟩ : ∃ t, conclude a = .ok {a with reports := t} := by
    cases h : a.structural with
    | none => exact ⟨r,by simp [conclude,check,h]⟩
    | some f =>
      obtain ⟨t,wrote⟩ := structural_result r f
      exact ⟨t,by simp [conclude,check,h,wrote]⟩
  refine ⟨t,run,?_⟩
  rw [conclude,check,bind_ok] at run
  exact Reporting.closing check run

theorem unpublished (a : Analysis) (stop : a.meter.failure ≠ none) :
    publish a = .ok {a with modules := {a.modules with published := false}} := by
  obtain ⟨b,call,ok⟩ := Route.decision a
  cases b
  · simp [publish,call]
  exact (stop (ok.mp rfl).2.2.2.2.1).elim

end RustM4.Configured
