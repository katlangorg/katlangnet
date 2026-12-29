import Proofs.M4.UseAnswers
import Proofs.M4.UseCopy

/-! A call or dot uses the stored receiver. A spread receiver starts
a new argument list, with the remaining arguments copied in order. -/

namespace RustM4.ParserRoom.Uses

open Aeneas.Std katlang_kernel RustM3 parser
open Blocks (consumes produces future reserved direct Typed Register Available)

variable {p q : Parser} {a b : raw.Tree} {s u : parser.Stack} {xs ys : List Action}
  {x : Action} {r : Option raw.Node} {c d : Bool}

open Journal (Clean stamp)

theorem complete_call {supply args span}
    (run : expression.Parser.complete_call p supply args span = .ok q)
    (clean : Clean (stamp q.input)) (ok : Safe ⟨p.tree,xs,[]⟩)
    (inputs : Space.supply ⟨p.tree,xs,[]⟩ supply)
    (rows : Space.args ⟨p.tree,xs,[]⟩ args) : Done p.stack xs q := by
  rw [expression.Parser.complete_call.eq_def] at run
  cases supply
  case Call =>
    cases args
    · simp at run
    obtain ⟨_,_,run⟩ := returned run
    exact chained run clean ok ⟨inputs,rows⟩ rfl
  case Member =>
    obtain ⟨_,_,run⟩ := returned run
    exact chained run clean ok ⟨inputs.1,rows,inputs.2⟩ rfl
  obtain ⟨⟨out,_⟩,make,run⟩ := returned run
  obtain ⟨t,put,run⟩ := returned run
  obtain ⟨v,copy,run⟩ := returned run
  obtain ⟨_,_,run⟩ := returned run
  obtain ⟨grow,dest⟩ := ok.bundle make
  have add := grow.safe.add put dest.1 (grow.node inputs.1)
  have tail : Progress ⟨t,xs,[]⟩ ⟨v,xs,[]⟩ := by
    cases args
    · cases Result.ok_injective copy;exact add.safe.same
    exact add.safe.copy copy (add.bundle dest) (add.bundle (grow.bundle rows))
  exact chained (p := {p with tree := v}) run clean tail.safe
    ⟨tail.node (add.node (grow.node inputs.2)),tail.bundle (add.bundle dest)⟩ rfl

theorem close_brackets {lhs items pos}
    (ok : Safe ⟨p.tree,.Expr (.Brackets lhs items pos) :: xs,[]⟩)
    (run : expression.Parser.close_brackets p lhs items pos = .ok q)
    (clean : Clean (stamp q.input)) : Done p.stack xs q := by
  have valid := ok.pop.frame ok.held
  rw [expression.Parser.close_brackets] at run
  obtain ⟨r,_,run⟩ := returned run
  obtain ⟨_,_,run⟩ := returned run
  cases lhs <;> obtain ⟨_,_,run⟩ := returned run
  · exact yielded (p := {p with input := r}) run ok.pop.safe valid.2 (List.nil_subset _)
  exact chained (p := {p with input := r}) run clean ok.pop.safe ⟨valid.1 _ rfl,valid.2⟩ rfl

end RustM4.ParserRoom.Uses
