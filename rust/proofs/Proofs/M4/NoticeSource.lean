import Proofs.M4.NoticePasses
import Proofs.M4.NoticeLoading
import Proofs.M4.Configured
import Proofs.WholeSource

/-! Composition from the M3 parser history through publication on real
source calls. The two remaining bounds concern the omissions of a
visible rewrite and saturation of the final counter. Neither premise
mentions the intended diagnostic prefix or the contents of the history. -/

namespace RustM4.Reporting

open Aeneas.Std katlang_kernel

theorem acquired {t d profile ops policy inputs l}
    (call : acquire t d profile ops policy inputs = .ok l) :
    ∃ r, reports.Reports.new d.diagnostics = .ok r ∧ Adds r l.initial := by
  rw [acquire] at call
  obtain ⟨_,_,call⟩ := returned call
  obtain ⟨⟨_,_⟩,_,call⟩ := returned call
  obtain ⟨_,_,call⟩ := returned call
  obtain ⟨_,_,call⟩ := returned call
  obtain ⟨⟨_,_⟩,_,call⟩ := returned call
  obtain ⟨_,_,call⟩ := returned call
  obtain ⟨_,_,call⟩ := returned call
  obtain ⟨r,reports,call⟩ := returned call
  obtain ⟨_,_,call⟩ := returned call
  obtain ⟨_,_,call⟩ := returned call
  obtain ⟨⟨_,_,_⟩,load,call⟩ := returned call
  obtain ⟨⟨_,_⟩,_,call⟩ := returned call
  obtain ⟨_,_,call⟩ := returned call
  cases Result.ok_injective call
  exact ⟨_,reports,Pass.load _ _ _ _ _ _ _ load⟩

theorem recorded {t cap profile ops policy inputs a}
    (run : with_modules t cap profile ops policy inputs = .ok a)
    (fits : ¬ Loading.Over t inputs)
    (valid : ∀ l, acquire t a.document profile ops policy inputs = .ok l → Pass.CountedAt l) :
    ∃ r ns, reports.Reports.new a.document.diagnostics = .ok r ∧
      Writes r a.reports (ns ++ ending a) := by
  have parsed := (Route.entry run fits).1
  rw [Route.normal fits,parsed,bind_ok] at run
  obtain ⟨l,load,run⟩ := returned run
  rw [katlang_kernel.complete] at run
  obtain ⟨b,process,run⟩ := returned run
  obtain ⟨r,start,extras,writes⟩ := acquired load
  obtain ⟨ns,issued⟩ := Pass.visible process (valid l load)
  obtain ⟨same,last⟩ := published run
  refine ⟨r,extras ++ ns,start,?_⟩
  rw [← same,← last,List.append_assoc]
  exact writes.thenDo issued

theorem blocked {t cap profile ops policy inputs a early}
    (run : with_modules t cap profile ops policy inputs = .ok a)
    (fits : ¬ Loading.Over t inputs)
    (raw : RustM3.Retains a.document.diagnostics early (min cap.val 1000))
    (bad : a.document.diagnostics.errors.val > 0) :
    Loading.Skipped a.modules true ∧ a.admission = none := by
  have refused : diagnostics.Notices.blocked a.document.diagnostics = .ok true := by
    simp [diagnostics.Notices.blocked,bne_iff_ne,Nat.ne_of_gt bad]
  have bit := Result.ok_injective ((RustM3.blocking _ raw).symm.trans refused)
  have skip := Loading.configured run fits raw (.inl bit)
  rw [bit] at skip
  exact ⟨skip,(Loading.refused run (Nat.ne_of_gt bad)).2.1⟩

theorem history {t cap profile ops policy inputs a}
    (run : with_modules t cap profile ops policy inputs = .ok a)
    (fits : ¬ Loading.Over t inputs)
    (valid : ∀ l, acquire t a.document profile ops policy inputs = .ok l → Pass.CountedAt l)
    (room : a.reports.count.val < Usize.max) :
    ∃ early late, RustM3.Retains a.document.diagnostics early (min cap.val 1000) ∧
      Summary a.reports early late (min cap.val 1000) ∧
      (∀ stop, a.meter.failure = some stop → stop ≠ .Cancelled →
        ∃ notice ∈ late, notice.reason = (match stop with
          | .Unconfirmed i => .Unconfirmed i
          | _ => .StaticLimit)) ∧
      (a.document.diagnostics.errors.val > 0 →
        Loading.Skipped a.modules true ∧ a.admission = none) := by
  obtain ⟨d,read,spec⟩ := RustM3.source_parser t cap profile
  have same := Result.ok_injective (read.symm.trans (Route.entry run fits).1)
  subst d
  obtain ⟨lexed,_,_,_,_,_,_,actual,_,saved⟩ := spec
  have raw : RustM3.Retains a.document.diagnostics (lexed ++ actual) (min cap.val 1000) := saved
  obtain ⟨r,ns,init,trace⟩ := recorded run fits valid
  obtain ⟨_,fresh,prior⟩ := start _ raw
  cases Result.ok_injective (fresh.symm.trans init)
  have complete := trace.unsaturated prior room
  rw [List.nil_append] at complete
  refine ⟨_,_,raw,complete,?_,blocked run fits raw⟩
  intro stop hit bad
  obtain ⟨event,member,reason⟩ := limit_written hit bad
  refine ⟨event,List.mem_append_right _ member,?_⟩
  cases stop <;> exact reason

end RustM4.Reporting
