import Proofs.M4.UsePostfix
import Proofs.M4.UsePrimary
import Proofs.M4.UseCompare
import Proofs.M4.UseOperator

/-! All expression actions on a clean trace. Retired syntax
reports before returning, even with no visible diagnostic slots. -/

namespace RustM4.ParserRoom.Uses.Expr

open Aeneas.Std katlang_kernel RustM3 parser Access.Root
open Journal (Clean stamp)
open Blocks (consumes produces future reserved block direct Typed Available)

variable {p q : Parser} {a b : raw.Tree} {s u : parser.Stack} {xs : List Action}
  {α : Type} {n : raw.Node}

theorem retired {lhs pos} (call : expression.Parser.retired p lhs pos = .ok q) :
    ¬Clean (stamp q.input) := by
  intro clean
  rw [expression.Parser.retired] at call
  obtain ⟨_,_,call⟩ := returned call
  obtain ⟨_,_,call⟩ := returned call
  obtain ⟨_,err,call⟩ := returned call
  obtain ⟨_,_,call⟩ := returned call
  obtain ⟨⟨_,_⟩,_,call⟩ := returned call
  obtain ⟨_,_,call⟩ := returned call
  obtain ⟨_,_,call⟩ := returned call
  exact Journal.refused err ((Journal.chained _ _ _ _ _ _ call).clean clean)

theorem expressions {step} (prior : Start p (.Expr step))
    (run : expression.Parser.parse_expression p step = .ok q) : Valid q := by
  intro clean
  rw [expression.Parser.parse_expression.eq_def] at run
  cases step with
  | List =>
    obtain ⟨_,save,run⟩ := returned run
    have wait := Tail.expr save prior.tail rfl rfl rfl rfl (fun _ => rfl)
    exact Tail.active (Tail.expr run wait rfl rfl rfl rfl (fun _ => rfl))
  | More => exact more prior run
  | Expression => exact begin_expression p _ _ run prior.tail clean
  | Operators => exact operators prior run
  | Binary => exact binary prior run clean
  | Compare => exact comparison prior run clean
  | Unary => exact unary p _ run prior.tail clean
  | Negate => exact negate prior run
  | Power => exact power prior run
  | Postfix => exact postfix_step prior run clean
  | Primary => exact primary p _ run prior.tail clean
  | Body =>
    obtain ⟨_,stack,t,ok,_⟩ := prior
    exact (close_body ok run clean).active stack t
  | Brackets =>
    obtain ⟨_,stack,t,ok,_⟩ := prior
    exact (close_brackets ok run clean).active stack t
  | Retired => exact False.elim (retired run clean)

end RustM4.ParserRoom.Uses.Expr
