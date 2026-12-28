import Proofs.M4.RootReservation
import Proofs.M4.Quiet
import Relations.Contract

/-! Initial analysis as a production caller observes it. The raw report
history and its order come from the source theorem, with no supplied
syntax tree, acceptance premise, cap lower bound or profile restriction. -/

namespace RustM4.Loading

open Aeneas.Std katlang_kernel

theorem preserves {a b flag} (h : publish a = .ok b) (s : Skipped a.modules flag) :
    Skipped b.modules flag := by
  obtain ⟨ready,read,iff⟩ := Route.decision a
  cases ready
  · simp only [publish,read,bind_ok,Bool.false_eq_true,↓reduceIte] at h
    cases Result.ok_injective h
    exact s
  cases r : a.root with
  | none =>
    simp only [publish,read,bind_ok,↓reduceIte,r] at h
    cases Result.ok_injective h
    exact s
  | some =>
    obtain ⟨_,_,_,_,rfl,_,_⟩ := Route.on_root h (iff.mp rfl) r
    exact s

theorem configured {t cap profile ops policy inputs a}
    (h : with_modules t cap profile ops policy inputs = .ok a)
    (fits : ¬ Over t inputs)
    {early : List diagnostics.Diagnostic}
    (history : RustM3.Retains a.document.diagnostics early (min cap.val 1000))
    (skip : early.any RustM3.errorBit = true ∨ inputs = none) :
    Skipped a.modules (early.any RustM3.errorBit) := by
  rw [Route.normal fits] at h
  obtain ⟨d,get,h⟩ := returned h
  obtain ⟨l,load,h⟩ := returned h
  rw [katlang_kernel.complete] at h
  obtain ⟨v,run,h⟩ := returned h
  obtain ⟨document,_,modules,_,_,prior⟩ := Route.retains run
  have original := (Route.submitted h prior).1.trans (document.trans (Route.written load))
  rw [original] at history
  apply preserves h
  rw [modules]
  exact skip_from_parser load history skip

theorem refused {t cap profile ops policy inputs a}
    (h : with_modules t cap profile ops policy inputs = .ok a)
    (bad : a.document.diagnostics.errors.val ≠ 0) :
    a.modules.published = false ∧ a.admission = none ∧ deliver t a = .ok ⟨a,none⟩ := by
  have fits : ¬ Over t inputs := by
    intro over
    exact bad (Route.refused_root h over).noErrors
  obtain ⟨_,_,published,submitted⟩ := Route.entry h fits
  have no : ¬ RustM3.Projection.Eligible a := fun yes => bad yes.1
  have never := mt published.mp no
  have hidden : a.admission = none := by
    cases some' : a.admission with
    | none => rfl
    | some v => exact (no (submitted.mp (by simp [some'])).1).elim
  exact ⟨by simpa using never,hidden,Route.no_admission t a (by simp [hidden])⟩

theorem guarded {language : RustM3.Language} (parser : RustM3.Total language)
    (t : RustM3.Units) (cap : Usize) (profile : reader.Profile)
    (ops : Slice prelude.Operation) (policy : budget.Policy) (inputs : Option modules.source.Inputs) :
    ∃ d history, katlang_kernel.parser.parse t cap profile = .ok d ∧ RustM3.Spec language t cap profile d ∧
      RustM3.Retains d.diagnostics history (min cap.val 1000) ∧
      ∀ a, with_modules t cap profile ops policy inputs = .ok a →
        (RootRefusal t cap inputs a ∧ deliver t a = .ok ⟨a,none⟩) ∨
        (¬ Over t inputs ∧ a.document = d ∧
        (inputs = none → Skipped a.modules (history.any RustM3.errorBit)) ∧
        (history.any RustM3.errorBit = true →
          Skipped a.modules true ∧ a.modules.published = false ∧
          a.admission = none ∧ deliver t a = .ok ⟨a,none⟩)) := by
  obtain ⟨d,read,spec⟩ := parser t cap profile
  have raw := spec
  obtain ⟨lexed,_,_,_,_,_,_,actual,_,saved⟩ := raw
  have hist : RustM3.Retains d.diagnostics (lexed ++ actual) (min cap.val 1000) := saved
  refine ⟨d,_,read,spec,hist,?_⟩
  intro a run
  by_cases over : Over t inputs
  · have early := Route.refused_root run over
    exact .inl ⟨early,Route.no_admission t a (by simp [early.stopped])⟩
  have same := Result.ok_injective ((Route.entry run over).1.symm.trans read)
  rw [←same] at hist
  refine .inr ⟨over,same,fun h => configured run over hist (.inr h),?_⟩
  intro bad
  have skip := configured run over hist (.inl bad)
  rw [bad] at skip
  have has := RustM3.blocking _ hist
  simp [diagnostics.Notices.blocked,bad,bne_iff_ne,RustM2.eqval] at has
  exact ⟨skip,refused run has⟩

end RustM4.Loading
