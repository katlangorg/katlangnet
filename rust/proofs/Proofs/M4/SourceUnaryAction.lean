import Proofs.M4.SourceUnaryFrame
import Proofs.M4.SourceOpenStart

/-! Unary parsing schedules its operands or returns a node immediately.
The latter case may recover from an error. On a clean return the
old consumer remains next, through the nesting restoration. -/

namespace RustM4.SourceAdmission.SourceBranches.Expansion.ParserJobs

open Aeneas.Std katlang_kernel RustM3 parser ParserRoom SourceImage.Discovery

theorem unary_action : Preserves (.Expr .Unary) := by
  intro w p s xs q seen _ pop pending root step live
  have clean := (Journal.dispatch step).clean
  have before : jobs p (.Expr .Unary :: xs) = parked p xs := by
    simp [jobs,needs,Blocks.consumes,parked,saved,held,families,Registry.levels,Registry.key]
  unfold Roots at root
  rw [before] at root
  obtain ⟨tab,work⟩ := source_unary_frame (p := {p with stack := s}) (q := q)
    pending root.1 step live
  change q.declarations = p.declarations at tab
  rcases work with ⟨tree,plan⟩ | ⟨stack,shape,nodes,result⟩
  · change q.tree = p.tree at tree
    rcases plan with stack | stack | ⟨op,stack⟩
    all_goals
      refine ⟨_,stack,?_⟩
      unfold Roots
      rw [tree]
      simp [jobs,needs,Blocks.consumes,parked,saved,held,families,Registry.levels,
        Registry.key,tree,tab] at root ⊢
      refine ⟨root.1,fun ok => ?_⟩
      obtain ⟨paths,on,route⟩ := root.2 (clean ok)
    · exact ⟨paths,(fun _ => rfl),(fun _ => rfl),on,route⟩
    · exact ⟨paths,on,route⟩
    exact ⟨paths,(fun _ => rfl),on,route⟩
  change q.tree = {p.tree with nodes := q.tree.nodes} at shape
  have same : parked q (.Exit :: xs) = parked p xs := by
    have old := parked_before (q := q) seen pop pending (by rw [tab])
      (by rw [shape]) (by rw [shape]) (by rw [shape])
    rw [←old]
    simp [parked,saved,held,families,Registry.levels,Registry.key]
  apply returned_row stack
  · rw [same]; exact result
  intro ok
  obtain ⟨paths,on,route⟩ := root.2 (clean ok)
  obtain ⟨n,get,_⟩ := result
  refine ⟨on rfl,route,n,get,?_⟩
  rw [same]
  intro i b read full
  obtain ⟨j,mem,path⟩ := paths.extend (reached_indices (p := p) seen)
    (b := q.tree) (by rw [shape]) (by rw [shape]) nodes i b read full
  exact ⟨_,List.mem_cons_of_mem _ mem,path⟩

end RustM4.SourceAdmission.SourceBranches.Expansion.ParserJobs
