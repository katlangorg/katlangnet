import Proofs.M4.SourceParserRoots
import Proofs.M4.SourceComparePaths
import Proofs.M4.SourceRawCarriers

/-! A comparison can suspend before emitting its node. The same
declaring bodies are reachable through the suspended operands or
through the emitted node. Keep the written leading operand separate
from the right operands in the link table. -/

namespace RustM4.SourceAdmission.SourceBranches.Expansion.ParserJobs

open Aeneas.Std katlang_kernel RustM3 parser SourceImage.Discovery SourceFormJobs

def Through (t : raw.Tree) (b : raw.Body) (js : List Job) :=
  ∃ j ∈ js, Contains t b j

private theorem next_link {a t : raw.Tree} {b : raw.Body} {first lhs rhs last : raw.Node}
    {key c} (jobs : uses t (.Comparison lhs key) =
      (match c with
       | none => [Job.row lhs]
       | some k => uses a (.Comparison first k)) ++ [Job.row rhs])
    (left : Contains t b (.row lhs) ↔ Contains t b (.row first))
    (right : Contains t b (.row rhs) ↔ Contains t b (.row last)) :
    Through t b (comparison t lhs (some key)) ↔
      Through t b (.row last :: comparison a first c) := by
  rw [comparison,jobs]
  cases c <;> simp [Through,comparison,left,right,or_comm,exists_or,or_and_right]

theorem compare_paths {p q : Parser} {first last : raw.Node} {c : Option raw.Chain}
    {prev : Usize} {op : layout.Index} {xs : List Action}
    (call : expression.Parser.comparison p first c prev op = .ok q)
    (stack : Machine.Pending p.stack xs) (get : p.result = some last)
    (clean : ParserRoom.Journal.Clean (ParserRoom.Journal.stamp q.input)) :
    let prior := Job.row last :: comparison p.tree first c
    (∃ lhs key d atOp, Machine.Pending q.stack
      (.Expr (.Expression 6#usize) :: .Expr (.Compare lhs (some key) d atOp) :: xs) ∧
      ∀ b, Through q.tree b (comparison q.tree lhs (some key)) ↔ Through q.tree b prior) ∨
    (q.stack = p.stack ∧ ∃ n, q.result = some n ∧
      ∀ b, Contains q.tree b (.row n) ↔ Through q.tree b prior) := by
  intro prior
  obtain ⟨k,lhs,rhs,key,old,same,_,_,_,jobs,finish⟩ := source_compare_paths call stack
  cases Option.some.inj (old.symm.trans get)
  have both (keep : ∀ (k : raw.Node) x, p.tree.nodes.val[k.val]? = some x →
      q.tree.nodes.val[k.val]? = some x) (b : raw.Body) :
      Through q.tree b (comparison q.tree lhs (some key)) ↔ Through q.tree b prior := by
    obtain ⟨left,right⟩ := same (fun n => Contains q.tree b (.row n)) (by
      intro i e j marker read form
      simp only [Contains.operands (keep i e read),form,uses,List.mem_singleton,exists_eq_left])
    cases c <;> exact next_link jobs left right
  rcases finish with ⟨nodes,_,d,k,pending⟩ | ⟨stackEq,stop | ⟨n,e,out,addr,added,form⟩⟩
  · exact .inl ⟨_,_,d,k,pending,both (by rw [nodes]; intros; assumption)⟩
  · exact (stop.2.2 clean).elim
  have fresh : q.tree.nodes.val[n.val]? = some e := by simp [added,addr]
  refine .inr ⟨stackEq,n,out,fun b => ?_⟩
  rw [Contains.operands fresh,form]
  apply both _ b
  intro j x hit
  rwa [added,List.getElem?_append_left (List.getElem?_eq_some_iff.mp hit).choose]

end RustM4.SourceAdmission.SourceBranches.Expansion.ParserJobs
