import Proofs.M4.SourcePostfixPaths
import Proofs.M4.SourcePostfixAction
import Proofs.M4.SourceDotAction
import Proofs.M4.SourceBracketSchedule

/-! A postfix may leave the result with the old consumer, schedule
an argument list, or read the receiver again with its spreads removed.
In the last case the receiver either stays in the result register or
moves to the waiting frame for the retired selector. -/

namespace RustM4.SourceAdmission.SourceBranches.Expansion.ParserJobs

open Aeneas.Std katlang_kernel RustM3 parser ParserRoom SourceImage.Discovery

variable {p q : Parser} {s : katlang_kernel.parser.Stack} {xs : List Action}

private theorem postpone {k : raw.Node}
    (tail : Machine.Pending s (.Expr .Postfix :: xs))
    (tree : q.tree = p.tree) (tables : q.declarations = p.declarations)
    (prior : Frontier p.tree (.row k :: parked p xs))
    (clean : Journal.Clean (Journal.stamp q.input) →
      Covers p.tree (.row k :: parked p xs) ∧ Routed (.Expr .Postfix :: xs))
    (next : (q.stack = s ∧ q.result = some k) ∨
      ∃ r v, Parser.expression {p with stack := s, input := r} (.Retired k p.input.at) = .ok v ∧
        Parser.expression v .Primary = .ok q) : Active q := by
  rcases next with ⟨eq,last⟩ | ⟨_,_,wait,resume⟩
  · have same : jobs q (.Expr .Postfix :: xs) = .row k :: parked p xs := by
      simp [jobs,needs,Blocks.consumes,parked,saved,held,families,Registry.key,Registry.levels,
        tree,tables,last]
    exact ⟨.Expr .Postfix :: xs,by rw [eq]; exact tail,by rw [Roots,same,tree]; exact ⟨prior,clean⟩⟩
  rw [Parser.expression] at wait resume
  obtain ⟨_,push,wait⟩ := returned wait
  cases Result.ok_injective wait
  obtain ⟨_,top,resume⟩ := returned resume
  cases Result.ok_injective resume
  refine ⟨_,Targets.pushed (Targets.pushed tail push) top,?_⟩
  simp [Roots,jobs,needs,Blocks.consumes,parked,saved,held,families,Registry.key,Registry.levels,
    List.append_assoc] at prior clean ⊢
  exact ⟨prior,fun h => ⟨(clean h).1,(fun _ => rfl),(fun _ => rfl),(clean h).2⟩⟩

theorem postfix_action : Preserves (.Expr .Postfix) := by
  intro w p s xs q seen running pop pending root step live
  have clean := (Journal.dispatch step).clean
  change expression.Parser.postfix {p with stack := s} = .ok q at step
  have before : jobs p (.Expr .Postfix :: xs) =
      p.result.toList.map Job.row ++ parked p xs := by
    simp [jobs,needs,Blocks.consumes,parked,saved,held,families,Registry.key,Registry.levels]
  rcases source_postfix_paths step with rfl | ⟨n,u,last,push,call⟩
  · refine ⟨xs,pending,?_⟩
    rw [Roots,before] at root
    constructor
    · change Frontier p.tree (if needs xs then _ else parked p xs)
      split
      · exact root.1
      exact Frontier.discard root.1
    intro ok
    obtain ⟨paths,on,route⟩ := root.2 ok
    rw [jobs,on rfl,ite_eq_left rfl]
    exact ⟨paths,route⟩
  change p.result = some n at last
  have front := root
  rw [Roots,before,last] at front
  have paths : Journal.Clean (Journal.stamp q.input) →
      Covers p.tree (.row n :: parked p xs) ∧ Routed (.Expr .Postfix :: xs) :=
    fun h => front.2 (clean h)
  rcases call with spread | args | brackets | ⟨_,_,dot⟩ | ⟨tree,tables,k,move,carry,next⟩
  · exact spread_action seen pop pending root last push clean spread live
  · rw [Parser.expression] at push
    obtain ⟨z,save,push⟩ := returned push
    cases Result.ok_injective push
    exact postfix_lists (u := {p with stack := z}) (supply := .Call n)
      seen pop pending (Targets.pushed pending save)
      rfl rfl (reached_indices (p := p) seen) front.1 paths args live
  · rw [Parser.expression] at push
    obtain ⟨z,save,push⟩ := returned push
    cases Result.ok_injective push
    exact bracket_schedule (u := {p with stack := z}) (lhs := some n)
      seen pop pending (Targets.pushed pending save)
      (.inr rfl) rfl rfl front.1 (fun h => ⟨(paths h).1,rfl,(paths h).2⟩) brackets live
  · exact postfix_dot seen running pop pending front.1 paths last push dot live
  rw [Parser.expression] at push
  obtain ⟨z,save,push⟩ := returned push
  cases Result.ok_injective push
  refine postpone (p := p) (k := k) (Targets.pushed pending save) tree tables
    (move _ front.1) ?_ next
  intro h
  refine ⟨?_,(paths h).2⟩
  intro i b hit full
  obtain ⟨j,mem,path⟩ := (paths h).1 i b hit full
  rcases List.mem_cons.mp mem with rfl | old
  · exact ⟨_,List.mem_cons_self,carry i path⟩
  exact ⟨_,List.mem_cons_of_mem _ old,path⟩

end RustM4.SourceAdmission.SourceBranches.Expansion.ParserJobs
