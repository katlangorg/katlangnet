import Proofs.M4.NoticeCalls

/-! Only a refused signature emits a selection diagnostic. The
exposure walk records its denials through the same sink. -/

namespace RustM4.Reporting.Pass

open Aeneas.Std katlang_kernel Access.Root

theorem denialsLoop (g) : ∀ it self,
    Preserves self (reports.Reports.denials_loop it self g) := by
  apply reports.Reports.denials_loop.fixpoint_induct g
    (motive := fun loop => ∀ it self, Preserves self (loop it self))
  · frame_admissible
  intro loop ih it self
  dsimp only
  repeat' first | apply ih | notice_step

theorem denials : ∀ self g ds,
    Preserves self (reports.Reports.denials self g ds) := by
  intro self g ds
  unfold reports.Reports.denials
  repeat' first | apply denialsLoop | notice_step

theorem rejectedLoop (p g s choices i) : ∀ it self,
    Preserves self (reports.Reports.rejected_loop1 it self p g s choices i) := by
  apply reports.Reports.rejected_loop1.fixpoint_induct p g s choices i
    (motive := fun loop => ∀ it self, Preserves self (loop it self))
  · frame_admissible
  intro loop ih it self
  dsimp only
  repeat' first | apply ih | notice_step

theorem rejected : ∀ self p g s choices i keys,
    Preserves self (reports.Reports.rejected self p g s choices i keys) := by
  intro self p g s choices i keys
  unfold reports.Reports.rejected
  repeat' first | apply rejectedLoop | notice_step

theorem refusalsLoop (p g s choices last) : ∀ self i,
    Preserves self (reports.Reports.refusals_loop self p g s choices last i) := by
  apply reports.Reports.refusals_loop.fixpoint_induct p g s choices last
    (motive := fun loop => ∀ self i, Preserves self (loop self i))
  · frame_admissible
  intro loop ih self i
  dsimp only
  repeat' first | apply ih | apply rejected | notice_step

theorem refusals : ∀ self p g s choices unit,
    Preserves self (reports.Reports.refusals self p g s choices unit) := by
  intro self p g s choices unit
  unfold reports.Reports.refusals
  repeat' first | apply refusalsLoop | notice_step

theorem selectionLoop (g v v1 i i1 v2 v3 v4 i2 i3 i4 i5 v5 v6) : ∀ it self,
    Preserves self (reports.Reports.selection_loop it self g v v1 i i1 v2 v3 v4 i2 i3 i4 i5 v5 v6) := by
  apply reports.Reports.selection_loop.fixpoint_induct g v v1 i i1 v2 v3 v4 i2 i3 i4 i5 v5 v6
    (motive := fun loop => ∀ it self, Preserves self (loop it self))
  · frame_admissible
  intro loop ih it self
  dsimp only
  repeat' first | apply ih | apply imported | notice_step

theorem selection : ∀ self g s choices,
    Preserves self (reports.Reports.selection self g s choices) := by
  intro self g s choices
  unfold reports.Reports.selection
  repeat' first | apply selectionLoop | apply refusals | notice_step

end RustM4.Reporting.Pass
