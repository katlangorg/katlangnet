import Proofs.M4.SourceDotFallback
import Proofs.M4.SourceBracketAction

/-! A member keeps its receiver as the only operand. A spread
receiver also needs the fallback, as the callee of the new call.
In both cases the old receiver still covers its own declarations. -/

namespace RustM4.SourceAdmission.SourceBranches.Expansion.ParserJobs

open Aeneas.Std katlang_kernel parser SourceImage.Discovery

theorem dot_arguments {p q : Parser} {r k : raw.Node} {field : source.Span}
    {dot : lexer.Token} {xs : List Job} {s : expression.Supply}
    (prior : Frontier p.tree (.row r :: xs))
    (named : grammar.Parser.dot_name p dot = .ok (some (field,k),q))
    (route : s = .Member r field k dot.span ∨ s = .SpreadReceiver r k dot.span) :
    q.stack = p.stack ∧ q.declarations = p.declarations ∧
    q.tree = {p.tree with nodes := q.tree.nodes} ∧ p.tree.nodes.val <+: q.tree.nodes.val ∧
    Frontier q.tree (arguments q.tree s none ++ xs) ∧
    (Covers p.tree (.row r :: xs) → Covers q.tree (arguments q.tree s none ++ xs)) := by
  obtain ⟨stack,tables,_,shape,nodes,one,both⟩ := source_dot_fallback prior named
  refine ⟨stack,tables,shape,nodes,?_,?_⟩
  · rcases route with rfl | rfl
    · exact one
    exact both field k rfl
  intro covers i b hit full
  have bodies : q.tree.bodies = p.tree.bodies := by rw [shape]
  obtain ⟨j,mem,path⟩ := covers i b (by rwa [←bodies]) full
  refine ⟨j,?_,node_extension shape nodes path⟩
  rcases route with rfl | rfl
  · exact mem
  exact List.mem_cons_of_mem _ mem

end RustM4.SourceAdmission.SourceBranches.Expansion.ParserJobs
