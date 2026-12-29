import Proofs.M4.BlockPostfix
import Proofs.M4.BlockPrimary

/-! All expression actions obey the producer and consumer protocol.
Only the list continuation stores its result in a row bundle. -/

namespace RustM4.ParserRoom.Blocks.Expr

open Aeneas.Std katlang_kernel RustM3 parser Access.Root
open Targets.Pass (View)

theorem expressions {p q : Parser} {step}
    (prior : Start p (.Expr step)) (run : expression.Parser.parse_expression p step = .ok q) :
    Active q := by
  rw [expression.Parser.parse_expression.eq_def] at run
  cases step with
  | List =>
    obtain ⟨_,save,run⟩ := returned run
    have wait := Tail.expr save prior.tail rfl rfl rfl rfl
    exact Tail.active (Tail.expr run wait rfl rfl rfl rfl)
  | More => exact more prior run
  | Expression => exact begin_expression p _ _ run prior.tail
  | Operators => exact operators p _ _ run (prior.carry rfl rfl)
  | Binary => exact binary p _ _ _ run prior.tail
  | Compare => exact comparison p _ _ _ _ _ run prior.tail
  | Unary => exact unary p _ run prior.tail
  | Negate => exact negate p _ _ run prior.tail
  | Power => exact power p _ run (prior.carry rfl rfl)
  | Postfix => exact postfix_step p _ run (prior.carry rfl rfl)
  | Primary => exact primary p _ run prior.tail
  | Body =>
    obtain ⟨_,stack,ok,t,_⟩ := prior
    exact (close_body ok run).active stack t
  | Brackets =>
    obtain ⟨_,stack,ok,t,_⟩ := prior
    exact (close_brackets ok.tail run).active stack t
  | Retired =>
    obtain ⟨_,stack,ok,t,_⟩ := prior
    exact (retired ok.tail run).active stack t

end RustM4.ParserRoom.Blocks.Expr
