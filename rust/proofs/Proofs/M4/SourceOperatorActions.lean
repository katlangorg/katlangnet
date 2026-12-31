import Proofs.M4.SourceOperatorPaths
import Proofs.M4.SourceCloseAction

/-! The two operator frames use the register as the right operand.
A binary frame also owns the saved left operand. Both hand their
one new row to the next consumer when the parse is clean. -/

namespace RustM4.SourceAdmission.SourceBranches.Expansion.ParserJobs

open Aeneas.Std katlang_kernel RustM3 parser ParserRoom SourceImage.Discovery

private theorem operator_action (left : Option raw.Node) (op : layout.Index) :
    Preserves (.Expr (match (generalizing := false) left with
      | none => .Negate op
      | some n => .Binary n op)) := by
  intro w p s xs q seen _ pop stack roots step live
  have prior := (Journal.dispatch step).clean
  have call : (match (generalizing := false) left with
      | none => expression.Parser.negate {p with stack := s} op
      | some n => expression.Parser.binary {p with stack := s} n op) = .ok q := by
    change expression.Parser.parse_expression {p with stack := s} (match (generalizing := false) left with
      | none => .Negate op
      | some n => .Binary n op) = .ok q at step
    cases left <;> rw [expression.Parser.parse_expression.eq_def] at step <;> exact step
  obtain ⟨tail,tables,frame,n,got,paths⟩ :=
    source_operator_paths (p := {p with stack := s}) (left := left) (op := op)
      (xs := parked p xs) call
  change p.result = some n at got
  change q.tree = {p.tree with nodes := q.tree.nodes} at frame
  have old := parked_before (q := q) seen pop stack tables (by rw [frame])
    (by rw [frame]) (by rw [frame])
  have jobsAt : jobs p (.Expr (match (generalizing := false) left with
      | none => .Negate op
      | some k => .Binary k op) :: xs) =
      .row n :: (left.toList.map Job.row ++ parked p xs) := by
    cases left <;> simp [jobs,needs,Blocks.consumes,parked,saved,held,families,Registry.levels,
      Registry.key,List.append_assoc,got]
  unfold Roots at roots
  rw [jobsAt] at roots
  apply returned_row (q := q) (xs := xs) (by rw [tail]; exact stack)
  · rw [old]
    have root : ResultRoot {p with stack := s} (left.toList.map Job.row ++ parked p xs) :=
      ⟨n,got,roots.1⟩
    cases left with
    | none => exact ResultRoot.negate (xs := parked p xs) root call
    | some k => exact ResultRoot.binary (left := k) root call live
  intro clean
  obtain ⟨cover,route⟩ := roots.2 (prior clean)
  rw [old]
  have next : needs xs = true ∧ Routed xs := by
    cases left <;> exact ⟨route.1 rfl,route.2⟩
  exact ⟨next.1,next.2,paths clean cover⟩

theorem negate_action (op : layout.Index) : Preserves (.Expr (.Negate op)) :=
  operator_action none op

theorem binary_action (n : raw.Node) (op : layout.Index) : Preserves (.Expr (.Binary n op)) :=
  operator_action (some n) op

end RustM4.SourceAdmission.SourceBranches.Expansion.ParserJobs
