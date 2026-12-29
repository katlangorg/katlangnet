import Proofs.M4.UseTerms

/-! Unary and binary operators read ordinary operands. The difference
between a continued and a misplaced spread changes only the issue. -/

namespace RustM4.ParserRoom.Uses.Expr

open Aeneas.Std katlang_kernel RustM3 parser Access.Root
open Journal (Clean stamp)
open Blocks (consumes produces future reserved block direct Typed Available)

variable {p q : Parser} {a b : raw.Tree} {s u : parser.Stack} {xs : List Action}
  {α : Type} {n : raw.Node}

theorem unary_value {op} (call : expression.Parser.negate p op = .ok q)
    (stack : Machine.Pending p.stack xs) (typed : Typed xs true) (ok : Safe ⟨p.tree,xs,[]⟩)
    (use : ∀ i, Parser.last p = .ok i → Space.node ⟨p.tree,xs,[]⟩ i) : Active q := by
  rw [expression.Parser.negate] at call
  obtain ⟨i,last,call⟩ := returned call
  obtain ⟨⟨_,v⟩,read,call⟩ := returned call
  obtain ⟨_,_,call⟩ := returned call
  obtain ⟨_,_,call⟩ := returned call
  obtain ⟨tree,same,_,value⟩ := operand read ok (use i last)
  rw [←tree] at ok value
  rw [←same] at stack
  exact (yielded call ok value (List.nil_subset _)).active stack typed

theorem negate {op} (start : Start p (.Expr (.Negate op)))
    (call : expression.Parser.negate p op = .ok q) : Active q := by
  obtain ⟨ys,stack,typed,ok,reg⟩ := start
  exact unary_value call stack typed ok.pop.safe fun _ read =>
    released (((reg rfl).last read).drop)

theorem recovered {span op} {u : Parser} (insert : expression.Parser.placeholder p span = .ok u)
    (call : expression.Parser.negate u op = .ok q) (start : Tail p.tree p.stack true) :
    Active q := by
  obtain ⟨xs,stack,typedOk,t⟩ := start
  rw [expression.Parser.placeholder,expression.Parser.yield_node] at insert
  obtain ⟨⟨node,tree⟩,add,insert⟩ := returned insert
  cases Result.ok_injective insert
  obtain ⟨grow,use⟩ := typedOk.ordinary add trivial (by simp [Blocks.block])
  apply unary_value call stack t grow.safe
  intro i last
  have eq : some node = some i := last_result last
  cases Option.some.inj eq
  exact use

theorem binary {left op} (start : Start p (.Expr (.Binary left op)))
    (call : expression.Parser.binary p left op = .ok q) : Valid q := by
  rw [expression.Parser.binary] at call
  obtain ⟨_,_,call⟩ := returned call
  obtain ⟨⟨lhs,u⟩,read,call⟩ := returned call
  obtain ⟨n,last,call⟩ := returned call
  obtain ⟨_,_,call⟩ := returned call
  obtain ⟨⟨v,_,_⟩,issue,call⟩ := returned call
  have same : v = u := by
    split at issue
    · obtain ⟨_,_,issue⟩ := returned issue
      obtain ⟨_,_,issue⟩ := returned issue
      obtain ⟨_,_,issue⟩ := returned issue
      cases Result.ok_injective issue;rfl
    cases Result.ok_injective issue;rfl
  subst v
  obtain ⟨⟨_,w⟩,rhs,call⟩ := returned call
  obtain ⟨_,_,call⟩ := returned call
  obtain ⟨_,_,call⟩ := returned call
  obtain ⟨_,_,call⟩ := returned call
  obtain ⟨xs,stack,t,safe,reg⟩ := start
  have ok := safe.pop.safe
  obtain ⟨tree,stackEq,result,first⟩ := operand read ok (safe.pop.frame safe.held)
  have old : Parser.last p = .ok n := last_of_result (result.symm.trans (last_result last))
  have second := released (((reg rfl).last old).drop)
  rw [←tree] at ok first second
  obtain ⟨other,done,_,final⟩ := operand rhs ok second
  rw [←other] at ok first final
  rw [←stackEq,←done] at stack
  intro clean
  exact (chained call clean ok ⟨first,final⟩ rfl).active stack t

end RustM4.ParserRoom.Uses.Expr
