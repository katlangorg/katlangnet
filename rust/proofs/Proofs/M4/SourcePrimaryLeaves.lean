import Proofs.M4.SourceNameRoot
import Proofs.M4.SourceBracketAction

/-! A primary that returns a node immediately leaves the waiting
frames in place. Old declaration paths do not go through the new
node. They stay live even on the path through a Grace wrapper. -/

namespace RustM4.SourceAdmission.SourceBranches.Expansion.ParserJobs

open Aeneas.Std katlang_kernel RustM3 parser ParserRoom SourceImage.Discovery

variable {w : Driver.SourceFile} {p u q : Parser} {s : katlang_kernel.parser.Stack}
  {xs : List Action}

theorem primary_leaf (seen : ParserRoom.Reached w p)
    (pop : katlang_kernel.parser.Stack.pop p.stack = .ok (some (.Expr .Primary),s))
    (pending : Machine.Pending s xs)
    (clean : Journal.Clean (Journal.stamp q.input) →
      Covers p.tree (parked p xs) ∧ needs xs = true ∧ Routed xs)
    (stack : q.stack = s) (tables : q.declarations = p.declarations)
    (shape : q.tree = {p.tree with nodes := q.tree.nodes})
    (nodes : p.tree.nodes.val <+: q.tree.nodes.val)
    (out : ResultRoot q (parked p xs)) : Active q := by
  have same := parked_before (q := q) seen pop pending (by rw [tables])
    (by rw [shape]) (by rw [shape]) (by rw [shape])
  apply returned_row (xs := xs) (by rwa [stack])
  · rwa [same]
  intro ok
  obtain ⟨paths,on,route⟩ := clean ok
  obtain ⟨n,get,_⟩ := out
  refine ⟨on,route,n,get,?_⟩
  rw [same]
  intro i b read full
  have bodies : q.tree.bodies = p.tree.bodies := by rw [shape]
  obtain ⟨j,mem,path⟩ := paths i b (by rwa [←bodies]) full
  exact ⟨j,List.mem_cons_of_mem _ mem,node_extension shape nodes path⟩

theorem primary_name (seen : ParserRoom.Reached w p)
    (pop : katlang_kernel.parser.Stack.pop p.stack = .ok (some (.Expr .Primary),s))
    (pending : Machine.Pending s xs)
    (prior : Frontier p.tree (parked p xs))
    (clean : Journal.Clean (Journal.stamp q.input) →
      Covers p.tree (parked p xs) ∧ needs xs = true ∧ Routed xs)
    (tree : u.tree = p.tree) (tables : u.declarations = p.declarations)
    (stack : u.stack = s) (call : grammar.Parser.name u = .ok q) : Active q := by
  obtain ⟨frames,decls,shape,nodes,out⟩ := source_name_root (xs := parked p xs)
    (by rwa [tree]) call
  rw [tree] at shape nodes
  exact primary_leaf seen pop pending clean (frames.trans stack) (decls.trans tables)
    shape nodes out

end RustM4.SourceAdmission.SourceBranches.Expansion.ParserJobs
