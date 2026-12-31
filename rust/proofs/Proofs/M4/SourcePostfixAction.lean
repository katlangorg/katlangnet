import Proofs.M4.SourceBracketAction
import Proofs.M4.SourcePostfixSpread

/-! Scheduling the next postfix action keeps the old waiting clauses.
The spread takes over the paths from the previous result. -/

namespace RustM4.SourceAdmission.SourceBranches.Expansion.ParserJobs

open Aeneas.Std katlang_kernel RustM3 parser ParserRoom SourceImage.Discovery SourceFormJobs

theorem spread_action {w : Driver.SourceFile} {p u q : Parser}
    {s : katlang_kernel.parser.Stack} {xs : List Action} {n : raw.Node}
    (seen : ParserRoom.Reached w p)
    (pop : katlang_kernel.parser.Stack.pop p.stack = .ok (some (.Expr .Postfix),s))
    (pending : Machine.Pending s xs)
    (root : Roots p (.Expr .Postfix :: xs)) (last : p.result = some n)
    (push : Parser.expression {p with stack := s} .Postfix = .ok u)
    (clean : Journal.Clean (Journal.stamp q.input) → Journal.Clean (Journal.stamp p.input))
    (call : expression.Parser.postfix_spread u n = .ok q)
    (live : q.input.stopped = false) : Active q := by
  rw [Parser.expression] at push
  obtain ⟨after,schedule,push⟩ := returned push
  cases Result.ok_injective push
  have stack := Targets.pushed pending schedule
  unfold Roots at root
  have before : jobs p (.Expr .Postfix :: xs) = .row n :: parked p xs := by
    simp [jobs,needs,Blocks.consumes,parked,saved,held,families,Registry.key,Registry.levels,last]
  rw [before] at root
  obtain ⟨work,decls,shape,nodes,k,get,front,carry⟩ :=
    source_postfix_spread (p := {p with stack := after}) (xs := parked p xs) last root.1 call live
  change q.tree = {p.tree with nodes := q.tree.nodes} at shape
  change q.declarations = p.declarations at decls
  have old := parked_before (q := q) seen pop pending (by rw [decls])
    (by rw [shape]) (by rw [shape]) (by rw [shape])
  have same : parked q (.Expr .Postfix :: xs) = parked p xs := by
    simpa [parked,saved,held,families,Registry.levels,Registry.key] using old
  apply returned_row (q := q) (xs := .Expr .Postfix :: xs) (by rw [work]; exact stack)
  · rw [same]
    exact ⟨k,get,front⟩
  intro ok
  obtain ⟨cover,route⟩ := root.2 (clean ok)
  refine ⟨rfl,route,k,get,?_⟩
  rw [same]
  intro i b read full
  have bodies : q.tree.bodies = p.tree.bodies := by rw [shape]
  obtain ⟨j,mem,path⟩ := cover i b (by rwa [←bodies]) full
  rcases List.mem_cons.mp mem with rfl | prior
  · exact ⟨_,List.mem_cons_self,carry i path⟩
  exact ⟨j,List.mem_cons_of_mem _ prior,node_extension shape nodes path⟩

end RustM4.SourceAdmission.SourceBranches.Expansion.ParserJobs
