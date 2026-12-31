import Proofs.M4.SourceDotArguments
import Proofs.M4.SourceDotResult

/-! Completing a dot without an argument bundle replaces the
receiver by a single result. Carriers under the receiver move to
that result, while the other parked roots still work unchanged. -/

namespace RustM4.SourceAdmission.SourceBranches.Expansion.ParserJobs

open Aeneas.Std katlang_kernel parser SourceImage.Discovery

theorem dot_finish {p q t : Parser} {r k : raw.Node} {field span : source.Span}
    {dot : lexer.Token} {xs : List Job} {s : expression.Supply}
    (prior : Frontier p.tree (.row r :: xs))
    (named : grammar.Parser.dot_name p dot = .ok (some (field,k),q))
    (route : s = .Member r field k dot.span ∨ s = .SpreadReceiver r k dot.span)
    (ok : Configured.Absent.Indices q.tree)
    (result : expression.Parser.complete_call q s none span = .ok t)
    (live : t.input.stopped = false) :
    t.stack = p.stack ∧ t.declarations = p.declarations ∧
    t.tree = {p.tree with bundles := t.tree.bundles, nodes := t.tree.nodes} ∧
    p.tree.bundles.val <+: t.tree.bundles.val ∧ p.tree.nodes.val <+: t.tree.nodes.val ∧
    ∃ n, t.result = some n ∧ Frontier t.tree (.row n :: xs) ∧
      (Covers p.tree (.row r :: xs) → Covers t.tree (.row n :: xs)) := by
  obtain ⟨stack,tables,shape,nodes,front,paths⟩ := dot_arguments prior named route
  obtain ⟨frames,decls,tree,bundles,more,keep,n,out,after,member⟩ :=
    source_dot_result front ok result live
  have same : q.tree.bundles = p.tree.bundles := by rw [shape]
  refine ⟨frames.trans stack,decls.trans tables,?_,same ▸ bundles,nodes.trans more,
    n,out,after,?_⟩
  · rw [tree,shape]
  intro before i b hit full
  have bodies : t.tree.bodies = q.tree.bodies := by rw [tree]
  obtain ⟨j,mem,path⟩ := paths before i b (by rwa [←bodies]) full
  rcases List.mem_append.mp mem with arg | saved
  · exact ⟨.row n,List.mem_cons_self,member i j arg path⟩
  exact ⟨j,List.mem_cons_of_mem _ saved,keep i j path⟩

end RustM4.SourceAdmission.SourceBranches.Expansion.ParserJobs
