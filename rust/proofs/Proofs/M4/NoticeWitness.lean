import Proofs.M4.NoticeStages
import Proofs.M4.NoticeSource
import Proofs.M4.SelectionReceipt

/-! No assumption about the solver is needed for a provisional return
or a rewrite log with no unsupplied fault. Read the log from the actual
returned analysis, including a refused analysis. -/

namespace RustM4.Reporting

open Aeneas.Std katlang_kernel

def NeedsCount (a : Analysis) : Prop :=
  a.provisional = false ∧ ∃ f ∈ a.rewrites.issues.val, ∃ d miss, f.problem = .Unsupplied d miss

private theorem current {l a root} (call : katlang_kernel.begin l = .ok (a,none,root)) :
    l.modules.missing = false := by
  rw [katlang_kernel.begin] at call
  obtain ⟨⟨_,_,old⟩,read,call⟩ := returned call
  obtain ⟨_,_,call⟩ := returned call
  obtain ⟨_,_,call⟩ := returned call
  obtain ⟨_,_,call⟩ := returned call
  obtain ⟨⟨_,_⟩,_,call⟩ := returned call
  obtain ⟨_,_,call⟩ := returned call
  obtain ⟨_,_,call⟩ := returned call
  obtain ⟨_,_,call⟩ := returned call
  obtain ⟨_,_,call⟩ := returned call
  obtain ⟨_,_,call⟩ := returned call
  obtain ⟨_,_,call⟩ := returned call
  have empty : old = none := congrArg (fun p => p.2.1) (Result.ok_injective call)
  subst old
  cases h : l.modules.missing with
  | false => rfl
  | true =>
    simp only [h,↓reduceIte] at read
    obtain ⟨_,_,read⟩ := returned read
    cases Result.ok_injective read

private theorem missing {t cap profile ops policy inputs a l}
    (call : with_modules t cap profile ops policy inputs = .ok a)
    (room : ¬ Loading.Over t inputs)
    (acquired : acquire t a.document profile ops policy inputs = .ok l) :
    a.provisional = l.modules.missing := by
  obtain ⟨read,_⟩ := Route.entry call room
  rw [Route.normal room,read,bind_ok,acquired,bind_ok,katlang_kernel.complete] at call
  obtain ⟨_,run,pub⟩ := returned call
  obtain ⟨_,same,_,_,_,prior⟩ := Route.retains run
  exact (Route.submitted pub prior).2.1.trans same

theorem census {t cap profile ops policy inputs a l}
    (run : with_modules t cap profile ops policy inputs = .ok a)
    (fits : ¬ Loading.Over t inputs)
    (acquired : acquire t a.document profile ops policy inputs = .ok l)
    (check : NeedsCount a → ∀ first root, katlang_kernel.begin l = .ok (first,none,root) →
      Forward.Directories first) : Pass.CountedAt l := by
  intro first root r init resolveCall
  by_cases need : NeedsCount a
  · exact (Forward.resolved (check need first root init) resolveCall).1.census
  have active := (missing run fits acquired).trans (current init)
  obtain ⟨d,l',_,_,_,_,read,load,start,step,_,same,_⟩ := Applied.receipt run fits
  cases Result.ok_injective (read.symm.trans (Route.entry run fits).1)
  cases Result.ok_injective (load.symm.trans acquired)
  cases Result.ok_injective (start.symm.trans init)
  cases Result.ok_injective (step.symm.trans resolveCall)
  intro j f entry d miss problem
  apply False.elim
  exact need ⟨active,f,by rw [same]; exact List.mem_of_getElem? entry,d,miss,problem⟩

theorem observed {t cap profile ops policy inputs a}
    (run : with_modules t cap profile ops policy inputs = .ok a)
    (fits : ¬ Loading.Over t inputs)
    (check : NeedsCount a → ∀ l, acquire t a.document profile ops policy inputs = .ok l →
      ∀ first root, katlang_kernel.begin l = .ok (first,none,root) → Forward.Directories first)
    (room : a.reports.count.val < Usize.max) :
    ∃ early late, RustM3.Retains a.document.diagnostics early (min cap.val 1000) ∧
      Summary a.reports early late (min cap.val 1000) ∧
      (∀ stop, a.meter.failure = some stop → stop ≠ .Cancelled →
        ∃ notice ∈ late, notice.reason = .StaticLimit) ∧
      (a.document.diagnostics.errors.val > 0 →
        Loading.Skipped a.modules true ∧ a.admission = none) :=
  history run fits (fun l read => census run fits read (fun need => check need l read)) room

end RustM4.Reporting
