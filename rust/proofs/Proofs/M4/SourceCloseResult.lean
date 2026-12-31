import Proofs.M4.SourceFrontierClose
import Proofs.M4.SourceParserTail

/-! A body frame follows the parser's actual pop. The register on
entry is stale. On return the new row accounts for the closed scope
and, for a call, the saved arguments. -/

namespace RustM4.SourceAdmission.SourceBranches.Expansion.ParserJobs

open Aeneas.Std katlang_kernel RustM3 parser ParserRoom SourceImage.Discovery

theorem close_result {w : Driver.SourceFile} {p q : Parser} {s : katlang_kernel.parser.Stack}
    {how : expression.Delimited} {i : raw.Body} {start : layout.Index} {xs : List Action}
    {js : List Job} (seen : ParserRoom.Reached w p) (stack : Machine.Pending s xs)
    (prior : Frontier p.tree (.body i :: (delimited p.tree how ++ js)))
    (step : Machine.dispatch w.text {p with stack := s} (.Expr (.Body how i start)) = .ok q)
    (live : q.input.stopped = false) :
    Machine.Pending q.stack xs ∧ ResultRoot q js := by
  change expression.Parser.parse_expression {p with stack := s} (.Body how i start) = .ok q at step
  rw [expression.Parser.parse_expression.eq_def] at step
  obtain ⟨eq,ok⟩ :=
    source_frontier_close (p := {p with stack := s}) step live
      (reached_indices (p := p) seen) prior
  exact ⟨by rw [eq]; exact stack,ok⟩

end RustM4.SourceAdmission.SourceBranches.Expansion.ParserJobs
