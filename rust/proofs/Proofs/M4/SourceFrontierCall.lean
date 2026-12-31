import Proofs.M4.SourceCallPaths
import Proofs.M4.SourceFrontierTables

/-! On a spread receiver the parser copies the arguments into a
new bundle. Account for the saved callee before the receiver and
replace all those roots by the one resulting expression. -/

namespace RustM4.SourceAdmission.SourceBranches.Expansion

open Aeneas.Std katlang_kernel SourceImage.Discovery SourceFormJobs
open parser.expression

def arguments (a : raw.Tree) (s : Supply) (args : Option raw.Bundle) : List Job :=
  (match s with
    | .Call k => [Job.row k]
    | .Member r _ _ _ => [Job.row r]
    | .SpreadReceiver r k _ => [Job.row k, Job.row r]) ++
      (args.map (SourceFormJobs.rows a)).getD []

theorem Frontier.call {p q : parser.Parser} {s : Supply} {args : Option raw.Bundle}
    {span : source.Span} {xs : List Job}
    (prior : Frontier p.tree (arguments p.tree s args ++ xs))
    (ok : Configured.Absent.Indices p.tree)
    (bound : ∀ a, args = some a → a.val < p.tree.bundles.val.length)
    (run : parser.expression.Parser.complete_call p s args span = .ok q) :
    (q.result = p.result ∧ q.tree.nodes = p.tree.nodes ∧
      ¬ParserRoom.Journal.Clean (ParserRoom.Journal.stamp q.input)) ∨
    ∃ n, q.result = some n ∧ Frontier q.tree (.row n :: xs) := by
  obtain ⟨frame,lists,unchanged | ⟨n,e,out,addr,added,jobs⟩⟩ := source_call_paths run bound
  · exact .inl unchanged
  have fresh : p.tree.nodes.val[n.val]? = none := by simp [addr]
  have read : q.tree.nodes.val[n.val]? = some e := by simp [addr,added]
  have same := congrArg raw.Tree.bodies frame
  have ext : q.tree = {p.tree with
      bundles := q.tree.bundles, nodes := q.tree.nodes, bodies := q.tree.bodies} := by rw [frame]
  have bodies : p.tree.bodies.val <+: q.tree.bodies.val := by rw [same]
  refine .inr ⟨n,out,expression ?_ fresh read
    (Original.extensions ok ext lists ⟨_,added.symm⟩ bodies)⟩
  rw [jobs]
  cases s <;> exact prior

end RustM4.SourceAdmission.SourceBranches.Expansion
