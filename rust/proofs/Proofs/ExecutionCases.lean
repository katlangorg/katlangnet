import Proofs.Ran
import Proofs.Projection.Procedures
import Proofs.Theorems
import Proofs.AboveLimit

/-! Every ordinary return is a diagnosis, a length or implementation limit, or an actual execution from the projected raw view. -/

namespace RustM3.Projection

open Aeneas.Std katlang_kernel RustM2 RustM3.Fragment

variable {t : Text} {d : raw.Document} {p : elaboration.Program} {r : evaluation.Report}

theorem representation {w} (parse : parser.parse t lexer.MAX_NOTICES .Native = .ok d)
    (clean : d.diagnostics.errors.val = 0) (read : View d w)
    (run : Projected t (.Ok r)) :
    (∃ x, Input t x ∧ x.worksheet = w ∧ Live t w r) ∨ (¬ ∃ x, Input t x) := by
  by_cases old : ∃ x, Input t x
  · obtain ⟨x,inside⟩ := old
    obtain ⟨doc,get,image⟩ := preservation t x inside
    have same := parse.symm.trans get
    simp at same
    subst doc
    unfold Image at image
    cases diagnosis : issueFor x with
    | none =>
      rw [diagnosis] at image
      have used := Fragment.project image.2.2.2
      have eq := used.symm.trans (project read)
      simp at eq
      obtain ⟨v,done,live⟩ := RustM2.admitted_source t x inside diagnosis
      have actual := done.unique run
      simp at actual
      exact .inl ⟨x,inside,eq,eq ▸ actual ▸ live⟩
    | some issue =>
      cases issue <;> simp [diagnosis,clean] at image
  exact .inr old

theorem clear (get : FragmentPlan t d (.Ok p)) :
    ∃ row, View d row ∧ Ran row p := by
  cases get with
  | literal read => exact ⟨_,sound _ _ read,rfl⟩
  | call read rest => exact ⟨_,sound _ _ read,accepted rest⟩

theorem projected_classification : Comparison := by
  intro t result run
  have original := run
  cases result with
  | Err l =>
    have outside := RustM2.limit_outside original
    cases run with
    | large parse clean _ | outside parse clean _ _ | ran parse clean _ _ _ =>
      exact ⟨_,parse,.limit clean outside⟩
  | Ok r =>
    cases run with
    | diagnosed parse error refusal =>
      obtain ⟨v,stopped,facts⟩ := no_execution t _ parse error
      cases stopped.unique original
      exact ⟨_,parse,.diagnosed error facts⟩
    | ran parse clean small get exec =>
      obtain ⟨row,view,retained⟩ := clear get
      exact ⟨_,parse,.execution clean small view retained exec (executed exec)
          (representation parse clean view original)⟩

end RustM3.Projection
