import Proofs.M4.Reports

/-! Writing a diagnostic is total. A full buffer still records the
counts and the severity of the first omitted diagnostic. -/

namespace RustM4.Configured

open Aeneas.Std katlang_kernel

theorem report (r : reports.Reports) (p : reports.Phase) (loc : Option graph.Site)
    (why : reports.Reason) (level : diagnostics.Severity) :
    ∃ t, reports.Reports.record r p loc why level = .ok t := by
  by_cases room : alloc.vec.Vec.len r.prefix < r.available
  · have cap : r.prefix.val.length < Usize.max := by
      simp [UScalar.lt_equiv] at room
      apply room.trans_le
      simp [Usize.max,Usize.numBits]
      exact Nat.le_sub_one_of_lt r.available.hBounds
    obtain ⟨_,add,_⟩ := RustM2.push r.prefix (⟨p,loc,why,level⟩ : reports.Notice) cap
    cases level <;>
      simp only [reports.Reports.record,lift,bind_ok,ite_true,Bool.false_eq_true,ite_false,
        room,add] <;> exact ⟨_,rfl⟩
  · cases level <;> cases h : r.dropped <;>
      simp [reports.Reports.record,lift,h,core.option.Option.is_none,
        show ¬r.prefix.val.length < r.available.val by simpa using room]

end RustM4.Configured
