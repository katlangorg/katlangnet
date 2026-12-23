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
    (run : katlang_kernel.run t = .ok (.Ok r)) :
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
      have actual := done.symm.trans run
      simp at actual
      exact .inl ⟨x,inside,eq,eq ▸ actual ▸ live⟩
    | some issue =>
      cases issue <;> simp [diagnosis,clean] at image
  exact .inr old

theorem clear {w} (small : t.val.length ≤ 4096) (clean : d.diagnostics.errors.val = 0)
    (get : elaboration.elaborate t d = .ok (.Ok w)) :
    ∃ row program, w = .Accepted program ∧ View d row ∧ Ran row program := by
  simp [elaboration.elaborate,diagnostics.Notices.blocked,eqval,clean,
    UScalar.lt_equiv,Nat.not_lt_of_le small] at get
  obtain ⟨a,read,rest⟩ := bind_value get
  cases a with
  | Err => simp at rest
  | Ok row =>
    have view := sound _ _ read
    cases row with
    | Literal =>
      simp at rest
      subst w
      exact ⟨_,_,rfl,view,rfl⟩
    | Application =>
      obtain ⟨program,ok,facts⟩ := accepted rest
      exact ⟨_,_,ok,view,facts⟩

theorem classification : Classified := by
  intro t result run
  obtain ⟨d,parse⟩ := parsed run
  refine ⟨d,parse,?_⟩
  rcases Nat.eq_zero_or_pos d.diagnostics.errors.val with clean|error
  · cases result with
    | Err l => exact .limit clean (RustM2.limit_outside run)
    | Ok r =>
      have small : t.val.length ≤ 4096 := by
        by_contra! over
        rcases overExecutionLimit over parse with ⟨_,h⟩|⟨bad,_⟩
        · simp [run] at h
        omega
      have done := run
      simp only [katlang_kernel.run,parse,bind_ok] at done
      obtain ⟨step,get,rest⟩ := bind_value done
      cases step with
      | Err => simp at rest
      | Ok stage =>
        obtain ⟨row,p,rfl,view,retained⟩ := clear small clean get
        have exec : evaluation.execute p = .ok (.Ok r) := rest
        exact .execution clean small view retained exec (executed exec)
          (representation parse clean view run)
  obtain ⟨r,stopped,facts⟩ := no_execution t d parse error
  have eq := stopped.symm.trans run
  simp at eq
  subst result
  exact .diagnosed error facts

end RustM3.Projection
