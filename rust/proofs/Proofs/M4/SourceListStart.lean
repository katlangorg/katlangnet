import Proofs.M4.SourceParserTail

/-! Scheduling the next expression in a bundle contributes no new
root. The More frame consumes the result before the enclosing action
can observe it. -/

namespace RustM4.SourceAdmission.SourceBranches.Expansion.ParserJobs

open Aeneas.Std katlang_kernel RustM3 parser ParserRoom

theorem start_list (out : raw.Bundle) (lines : expression.Lines) :
    Preserves (.Expr (.List out lines)) := by
  intro w p s xs q _ _ _ pending root run _
  change expression.Parser.parse_expression {p with stack := s} (.List out lines) = .ok q at run
  simp only [expression.Parser.parse_expression,Parser.expression] at run
  obtain ⟨mid,first,run⟩ := returned run
  obtain ⟨_,push,first⟩ := returned first
  cases Result.ok_injective first
  obtain ⟨_,second,run⟩ := returned run
  cases Result.ok_injective run
  have work := Targets.pushed (Targets.pushed pending push) second
  refine ⟨_,work,root.1,fun clean => ?_⟩
  obtain ⟨paths,_,route⟩ := root.2 clean
  exact ⟨paths,(fun _ => rfl),(fun h => by cases h),route⟩

end RustM4.SourceAdmission.SourceBranches.Expansion.ParserJobs
