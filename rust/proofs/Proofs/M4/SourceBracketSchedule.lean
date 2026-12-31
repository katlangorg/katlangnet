import Proofs.M4.SourceBracketStart
import Proofs.M4.SourceBracketAction

/-! Entering a list and entering a selector both allocate a new empty
bundle. The selector moves the last result to its suspended receiver.
A nonempty bracket pushes a list task above that same consumer. -/

namespace RustM4.SourceAdmission.SourceBranches.Expansion.ParserJobs

open Aeneas.Std katlang_kernel RustM3 parser ParserRoom SourceImage.Discovery SourceFormJobs

theorem bracket_schedule {w : Driver.SourceFile} {p u q : Parser}
    {x : Action} {s : katlang_kernel.parser.Stack} {xs ys : List Action}
    {lhs : Option raw.Node}
    (seen : ParserRoom.Reached w p)
    (pop : katlang_kernel.parser.Stack.pop p.stack = .ok (some x,s))
    (pending : Machine.Pending s xs)
    (stack : Machine.Pending u.stack ys)
    (suffix : ys = xs ∨ ys = .Expr .Postfix :: xs)
    (tree : u.tree = p.tree) (tables : u.declarations = p.declarations)
    (prior : Frontier p.tree (lhs.toList.map Job.row ++ parked p xs))
    (clean : Journal.Clean (Journal.stamp q.input) →
      Covers p.tree (lhs.toList.map Job.row ++ parked p xs) ∧ needs ys = true ∧ Routed ys)
    (call : expression.Parser.brackets u lhs = .ok q)
    (live : q.input.stopped = false) : Active q := by
  have ok := reached_indices (p := p) seen
  obtain ⟨decls,_,shape,lists,front,k,place,work⟩ :=
    source_bracket_start stack (tree.symm ▸ prior) (tree.symm ▸ ok) call live
  rw [tree] at shape lists place
  have before : p.tree.bundles.val <+: q.tree.bundles.val := ⟨_,lists.symm⟩
  have same := parked_before (q := q) seen pop pending (by rw [decls,tables])
    (by rw [shape]) (by rw [shape]) before
  have stable : parked q ys = parked p xs := by
    rcases suffix with rfl | rfl
    · exact same
    simpa [parked,saved,held,families,Registry.key,Registry.levels] using same
  have empty : rows q.tree k = [] := by simp [SourceFormJobs.rows,lists,place]
  have next : Journal.Clean (Journal.stamp q.input) →
      Covers q.tree (lhs.toList.map Job.row ++ parked p xs) ∧ needs ys = true ∧ Routed ys := by
    intro h
    obtain ⟨paths,on,route⟩ := clean h
    exact ⟨paths.extend ok (by rw [shape]) before (by rw [shape]),on,route⟩
  rcases work with work | work
  all_goals
    refine ⟨_,work,?_⟩
    unfold Roots
    rw [←stable] at front next
    simp [jobs,needs,Blocks.consumes,parked,saved,held,empty,families,Registry.key,
      Registry.levels,List.append_assoc] at front ⊢
    refine ⟨front,fun h => ?_⟩
    obtain ⟨paths,on,route⟩ := next h
    simp [parked,saved,List.append_assoc] at paths
  · exact ⟨paths,(fun _ => on),route⟩
  exact ⟨paths,(fun h => by cases h),(fun _ => on),route⟩

end RustM4.SourceAdmission.SourceBranches.Expansion.ParserJobs
