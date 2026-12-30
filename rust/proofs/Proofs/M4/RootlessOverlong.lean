import Proofs.M4.RootlessSource
import Proofs.M4.NoticeSource

/-! Text beyond the lexical source allowance takes the regular
parser route for every caller table, even when it also exceeds
the aggregate module limit. The parser error is counted at every
capacity. No request or execution is possible. -/

namespace RustM4.Configured.Idle

open Aeneas.Std katlang_kernel

theorem overlong {t : RustM3.Units} {ops : Slice prelude.Operation}
    {inputs : Option modules.source.Inputs} (large : 2097152 < t.val.length)
    (fit : CallerTables.Fits ops inputs) (cap : Usize) (profile : reader.Profile)
    (policy : budget.Policy) :
    ∃ z, with_modules t cap profile ops policy inputs = .ok z ∧
      RustM3.Spec RustM3.Grammar.language t cap profile z.document ∧
      z.document.diagnostics.errors.val = 1 ∧ Loading.Skipped z.modules true ∧
      z.modules.requests.val = [] ∧ z.modules.deferred.val = [] ∧
      z.modules.published = false ∧ z.admission = none ∧
      katlang_kernel.deliver t z = .ok ⟨z,none⟩ ∧
      (∀ body table, materialization.requested z body = .ok none ∧
        Completion.SelectedBody z body table) := by
  obtain ⟨d,get,root,_,_,_,_,_,errors⟩ := RustM3.source_limit t cap profile large
  have within : ¬Loading.Over t inputs := by
    rintro ⟨_,_,small,_⟩
    omega
  obtain ⟨z,run,spec,requests,pending,denied,out,no⟩ := submission get root fit within policy
  have count : z.document.diagnostics.errors.val = 1 := by
    rwa [←Result.ok_injective (get.symm.trans (Route.entry run within).1)]
  have bad : z.document.diagnostics.errors.val > 0 := by omega
  have copy := spec
  obtain ⟨lexed,_,_,_,_,_,_,actual,_,saved⟩ := copy
  have raw : RustM3.Retains z.document.diagnostics (lexed ++ actual) (min cap.val 1000) := saved
  have skipped := (Reporting.blocked run within raw bad).1
  have hidden : z.modules.published = false := Bool.eq_false_iff.mpr (fun pub =>
    (Nat.ne_of_gt bad) (((Route.entry run within).2.2.1.mp pub).1))
  exact ⟨z,run,spec,count,skipped,requests,pending,hidden,denied,out,no⟩

end RustM4.Configured.Idle
