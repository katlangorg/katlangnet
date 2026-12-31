import Proofs.M4.SourcePrimaryLeaves
import Proofs.M4.SourceDelimitedSchedule
import Proofs.M4.SourceBracketSchedule

/-! A primary may start parsing inside a delimiter or schedule a
prefix operation. Neither case needs the old result register. The
parser may already have advanced the reader to recover an operand. -/

namespace RustM4.SourceAdmission.SourceBranches.Expansion.ParserJobs

open Aeneas.Std katlang_kernel RustM3 parser ParserRoom SourceImage.Discovery

variable {w : Driver.SourceFile} {p u q : Parser} {s : katlang_kernel.parser.Stack}
  {xs : List Action}

theorem primary_open (seen : ParserRoom.Reached w p)
    (pop : katlang_kernel.parser.Stack.pop p.stack = .ok (some (.Expr .Primary),s))
    (pending : Machine.Pending s xs)
    (prior : Frontier p.tree (parked p xs))
    (clean : Journal.Clean (Journal.stamp q.input) →
      Covers p.tree (parked p xs) ∧ needs xs = true ∧ Routed xs)
    (tree : u.tree = p.tree) (tables : u.declarations = p.declarations)
    (stack : u.stack = s)
    (call : expression.Parser.delimited u .Group = .ok q ∨
      expression.Parser.delimited u .Block = .ok q ∨
      expression.Parser.brackets u none = .ok q)
    (live : q.input.stopped = false) : Active q := by
  have wait : Machine.Pending u.stack xs := by rwa [stack]
  have ok : Configured.Absent.Indices u.tree := tree.symm ▸ reached_indices seen
  have stable : ∀ b : raw.Tree, u.tree.bundles.val <+: b.bundles.val →
      b.links = u.tree.links → saved b xs = saved u.tree xs := by
    rw [tree]
    exact fun _ => saved_before seen pop pending
  have same : parked u xs = parked p xs := by rw [parked,parked,tree,tables]
  rcases call with group | block | bracket
  · exact delimited_schedule wait ok stable (by rw [same,tree]; exact prior)
      (by rw [same,tree]; exact clean) group live
  · exact delimited_schedule wait ok stable (by rw [same,tree]; exact prior)
      (by rw [same,tree]; exact clean) block live
  exact bracket_schedule (lhs := none) seen pop pending wait (.inl rfl) tree tables prior clean bracket live

theorem primary_prefix (pending : Machine.Pending s xs)
    (prior : Frontier p.tree (parked p xs))
    (clean : Journal.Clean (Journal.stamp q.input) →
      Covers p.tree (parked p xs) ∧ needs xs = true ∧ Routed xs)
    (tree : u.tree = p.tree) (tables : u.declarations = p.declarations)
    (stack : u.stack = s)
    (call : (∃ r, expression.Parser.prefix_not {u with input := r} = .ok q) ∨
      (∃ r, Parser.expression {u with input := r} .Unary = .ok q)) : Active q := by
  have tail : Machine.Pending u.stack xs := by rwa [stack]
  rcases call with ⟨r,step⟩ | ⟨r,step⟩
  case inl =>
    rw [expression.Parser.prefix_not] at step
    obtain ⟨⟨_,_⟩,_,step⟩ := returned step
    obtain ⟨_,first,step⟩ := returned step
    rw [Parser.expression] at first
    obtain ⟨_,save,first⟩ := returned first
    cases Result.ok_injective first
    rw [Parser.expression] at step
    obtain ⟨_,push,step⟩ := returned step
    cases Result.ok_injective step
    refine ⟨_,Targets.pushed (Targets.pushed tail save) push,?_⟩
    simp [Roots,jobs,needs,Blocks.consumes,parked,saved,held,families,Registry.levels,
      Registry.key,tree,tables] at prior clean ⊢
    refine ⟨prior,fun h => ?_⟩
    obtain ⟨paths,on,route⟩ := clean h
    exact ⟨paths,(fun _ => rfl),(fun _ => on),route⟩
  rw [Parser.expression] at step
  obtain ⟨_,push,step⟩ := returned step
  cases Result.ok_injective step
  refine ⟨_,Targets.pushed tail push,?_⟩
  simp [Roots,jobs,needs,Blocks.consumes,parked,saved,held,families,Registry.levels,
    Registry.key,tree,tables] at prior clean ⊢
  refine ⟨prior,fun h => ?_⟩
  obtain ⟨paths,on,route⟩ := clean h
  exact ⟨paths,(fun _ => on),route⟩

end RustM4.SourceAdmission.SourceBranches.Expansion.ParserJobs
