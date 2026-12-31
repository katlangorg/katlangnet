import Proofs.M4.SourceListStart
import Proofs.M4.SourceListFrame

/-! A More action consumes precisely the expression in the register.
The receiving bundle accounts for this row in the waiting roots, even
when an input error ends the list. -/

namespace RustM4.SourceAdmission.SourceBranches.Expansion.ParserJobs

open Aeneas.Std katlang_kernel RustM3 parser ParserRoom SourceImage.Discovery

variable {p q : Parser} {xs : List Action} {out : raw.Bundle} {lines : expression.Lines}

/-- Moving the result to the waiting consumer keeps the frontier.
The extra path requirement is used only on a clean parse. -/
def Receives (p : Parser) (xs : List Action) (out : raw.Bundle) : Prop :=
  ∀ n t, p.result = some n → raw.Tree.put p.tree out n = .ok t →
    Frontier p.tree (.row n :: parked p xs) →
      Frontier t (parked {p with tree := t} xs) ∧
      (Covers p.tree (.row n :: parked p xs) → Covers t (parked {p with tree := t} xs))

theorem list_step {u : katlang_kernel.parser.Stack}
    (stack : Machine.Pending u xs) (empty : needs xs = false)
    (roots : Roots p (.Expr (.More out lines) :: xs))
    (clean : Journal.Clean (Journal.stamp q.input) → Journal.Clean (Journal.stamp p.input))
    (call : expression.Parser.more {p with stack := u} out lines = .ok q)
    (receive : Receives p xs out) : Active q := by
  obtain ⟨tab,_,⟨n,get,put⟩,rest⟩ := source_list_frame call
  change p.result = some n at get
  have before : jobs p (.Expr (.More out lines) :: xs) = .row n :: parked p xs := by
    change p.result.toList.map Job.row ++ parked p xs = _
    rw [get]
    rfl
  unfold Roots at roots
  rw [before] at roots
  obtain ⟨count,paths⟩ := receive n q.tree get put roots.1
  have same : parked {p with tree := q.tree} xs = parked q xs := by
    change q.declarations = p.declarations at tab
    rw [parked,parked,tab]
  rw [same] at count paths
  rcases rest with eq | push
  · refine ⟨xs,by rw [eq]; exact stack,?_⟩
    unfold Roots
    rw [jobs,empty,ite_eq_right (by decide)]
    refine ⟨count,fun ok => ?_⟩
    obtain ⟨prior,_,route⟩ := roots.2 (clean ok)
    exact ⟨paths prior,route⟩
  refine ⟨_,Targets.pushed stack push,count,fun ok => ?_⟩
  obtain ⟨prior,_,route⟩ := roots.2 (clean ok)
  exact ⟨paths prior,(fun h => by cases h),route⟩

theorem more_action (out : raw.Bundle) (lines : expression.Lines)
    (receive : ∀ (w : Driver.SourceFile) (p : Parser) (s : katlang_kernel.parser.Stack) xs,
      ParserRoom.Reached w p → p.input.stopped = false →
      katlang_kernel.parser.Stack.pop p.stack = .ok (some (.Expr (.More out lines)),s) →
      Machine.Pending s xs → Receives p xs out) : Preserves (.Expr (.More out lines)) := by
  intro w p s xs q seen live pop stack roots step _
  exact list_step stack (unused seen live pop stack (by intro h; cases h) rfl) roots
    (Journal.dispatch step).clean step (receive w p s xs seen live pop stack)

end RustM4.SourceAdmission.SourceBranches.Expansion.ParserJobs
