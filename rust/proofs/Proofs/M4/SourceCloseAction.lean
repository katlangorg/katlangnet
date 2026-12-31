import Proofs.M4.SourceClosePaths
import Proofs.M4.SourceCloseResult
import Proofs.M4.SourceSavedRows
import Proofs.M4.SourceFrontierDrop

/-! The result of closing a delimiter replaces the saved scope and
any pending call arguments. With a diagnostic, the next frame may
ignore that register. A clean path has a waiting consumer. -/

namespace RustM4.SourceAdmission.SourceBranches.Expansion.ParserJobs

open Aeneas.Std katlang_kernel RustM3 parser ParserRoom SourceImage.Discovery
open SourceDeclaredJobs

variable {w : Driver.SourceFile} {p q : Parser} {s : katlang_kernel.parser.Stack}
  {xs : List Action} {x : Action}

theorem parked_before (seen : ParserRoom.Reached w p)
    (pop : katlang_kernel.parser.Stack.pop p.stack = .ok (some x,s))
    (pending : Machine.Pending s xs)
    (tables : q.declarations.tables = p.declarations.tables)
    (groups : q.tree.groups = p.tree.groups)
    (links : q.tree.links = p.tree.links)
    (lists : p.tree.bundles.val <+: q.tree.bundles.val) :
    parked q xs = parked p xs := by
  have same : destinations q.tree = destinations p.tree := by
    funext d
    cases d <;> simp only [destinations,groups]
  rw [parked,saved_before (b := q.tree) seen pop pending lists links,tables,
    parked,waiting,waiting,declared,declared,same]

theorem returned_row (tail : Machine.Pending q.stack xs)
    (out : ResultRoot q (parked q xs))
    (clean : Journal.Clean (Journal.stamp q.input) →
      needs xs = true ∧ Routed xs ∧
        ∃ n, q.result = some n ∧ Covers q.tree (.row n :: parked q xs)) :
    Active q := by
  obtain ⟨n,eq,front⟩ := out
  refine ⟨xs,tail,?_,?_⟩
  · rw [jobs,eq]
    split
    · exact front
    exact Frontier.discard (ys := [.row n]) front
  intro valid
  obtain ⟨on,route,i,get,paths⟩ := clean valid
  rw [jobs,on,get,ite_eq_left rfl]
  exact ⟨paths,route⟩

theorem close_action (how : expression.Delimited) (i : raw.Body) (start : layout.Index) :
    Preserves (.Expr (.Body how i start)) := by
  intro w p s xs q seen _ pop stack roots step live
  have before : jobs p (.Expr (.Body how i start) :: xs) =
      .body i :: (delimited p.tree how ++ parked p xs) := by
    simp [jobs,needs,Blocks.consumes,parked,saved,held,families,Registry.levels,
      Registry.key,List.append_assoc]
  unfold Roots at roots
  rw [before] at roots
  obtain ⟨tail,result⟩ := close_result seen stack roots.1 step live
  have prior := (Journal.dispatch step).clean
  change expression.Parser.parse_expression {p with stack := s} (.Body how i start) = .ok q at step
  rw [expression.Parser.parse_expression.eq_def] at step
  obtain ⟨tables,groups,links,lists,paths⟩ :=
    source_close_paths (p := {p with stack := s}) (xs := parked p xs) step
      (reached_indices (p := p) seen)
  have old := parked_before (q := q) seen pop stack tables groups links lists
  apply returned_row tail
  · rwa [old]
  intro clean
  obtain ⟨cover,on,route⟩ := roots.2 (prior clean)
  rw [old]
  exact ⟨on rfl,route,paths clean cover⟩

end RustM4.SourceAdmission.SourceBranches.Expansion.ParserJobs
