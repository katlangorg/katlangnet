import Proofs.M4.UseTerms
import Proofs.M4.UseLink

/-! The leading operand stays ordinary as links are appended.
Each subsequent operand is checked at its own insertion. -/

namespace RustM4.ParserRoom.Uses.Expr

open Aeneas.Std katlang_kernel RustM3 parser Access.Root
open Journal (Clean stamp)
open Blocks (consumes produces future reserved block direct Typed Available)

variable {p q : Parser} {a b : raw.Tree} {s u : parser.Stack} {xs : List Action}
  {α : Type} {n : raw.Node}

theorem comparison {first chain previous op}
    (start : Start p (.Expr (.Compare first chain previous op)))
    (call : expression.Parser.comparison p first chain previous op = .ok q) : Valid q := by
  obtain ⟨xs,initial,t,beginAt,reg⟩ := start
  have ok := beginAt.pop.safe
  have input : Space.node ⟨p.tree,xs,[]⟩ first := beginAt.pop.frame beginAt.held
  rw [expression.Parser.comparison.eq_def] at call
  obtain ⟨_,_,call⟩ := returned call
  obtain ⟨⟨r,a,v,d,s,o,lhs,links,depth⟩,create,call⟩ := returned call
  have ready : Progress ⟨p.tree,xs,[]⟩ ⟨a,xs,[]⟩ ∧ s = p.stack ∧ o = p.result ∧
      Space.node ⟨a,xs,[]⟩ lhs := by
    cases chain
    case some => cases Result.ok_injective create;exact ⟨ok.same,rfl,rfl,input⟩
    obtain ⟨⟨_,u⟩,left,create⟩ := returned create
    obtain ⟨⟨_,_⟩,alloc,create⟩ := returned create
    obtain ⟨_,_,create⟩ := returned create
    cases Result.ok_injective create
    obtain ⟨tree,stack,result,good⟩ := operand left ok input
    rw [tree] at alloc
    have grow := ok.chain alloc
    exact ⟨grow,stack,result,grow.node good⟩
  obtain ⟨grow,stack,result,lead⟩ := ready
  obtain ⟨n,last,call⟩ := returned call
  obtain ⟨⟨_,u⟩,right,call⟩ := returned call
  obtain ⟨b,put,call⟩ := returned call
  have old : Parser.last p = .ok n := last_of_result (result.symm.trans (last_result last))
  have second := grow.node (released (((reg rfl).last old).drop))
  obtain ⟨tree,stackEq,_,final⟩ := operand right grow.safe second
  change u.tree = a at tree
  rw [tree] at put
  have insert := grow.safe.link put final
  have saved : Machine.Pending u.stack xs := (stackEq.trans stack).symm ▸ initial
  have typed : Typed xs true := t
  obtain ⟨_,_,call⟩ := returned call
  obtain ⟨_,_,call⟩ := returned call
  obtain ⟨_,_,call⟩ := returned call
  obtain ⟨_,_,call⟩ := returned call
  intro clean
  split at call
  case' isTrue =>
    obtain ⟨_,_,call⟩ := returned call
    split at call
    · obtain ⟨⟨_,_⟩,_,call⟩ := returned call
      obtain ⟨_,save,call⟩ := returned call
      have wait := last_push save saved typed insert.safe rfl rfl rfl rfl (insert.node lead)
      exact Tail.active (Tail.expr call wait rfl rfl rfl rfl (fun _ => rfl))
  all_goals
    have done := chained (p := {u with tree := b}) call clean insert.safe (insert.node lead) rfl
    exact done.active saved typed

end RustM4.ParserRoom.Uses.Expr
