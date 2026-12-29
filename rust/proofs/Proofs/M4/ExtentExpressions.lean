import Proofs.M4.ExtentClose
import Proofs.M4.ExtentPrimary
import Proofs.M4.ExtentPostfix
import Proofs.M4.ExtentCompare

/-! The pending expression step retains its address budget until its
consumer takes the result. List construction starts without a result. -/

namespace RustM4.ParserRoom.Extent

open Aeneas.Std katlang_kernel RustM3 parser Access.Root
open Configured.Absent (Indexed Indices)
open Meter (width reserve Protected keys key)

variable {a b c : raw.Tree} {xs ys : List Action} {x : Action} {p q : Parser}
  {i j k l : Nat} {n : raw.Node} {out : raw.Bundle} {s u : parser.Stack}
  {ks ls : List Nat}

namespace Expr

open Targets.Pass (View)
open Blocks (consumes produces)

theorem expressions {step} (prior : Start p (.Expr step))
    (run : expression.Parser.parse_expression p step = .ok q) : Active q := by
  rw [expression.Parser.parse_expression.eq_def] at run
  cases step with
  | List =>
    obtain ⟨mid,save,run⟩ := returned run
    have wait : Wait mid.tree mid.stack := queue (prior.tail rfl) save rfl rfl trivial le_rfl
    exact Tail.active (queue wait run rfl rfl trivial le_rfl)
  | More => exact more prior run
  | Expression => exact begin_expression p _ _ run (prior.tail rfl)
  | Operators => exact operators p _ _ run (prior.tail rfl)
  | Binary => exact binary p _ _ _ run ((prior.tail rfl).less (Nat.zero_le _))
  | Compare => exact compare p _ _ _ _ _ run (prior.tail rfl)
  | Unary => exact unary p _ run (prior.tail rfl)
  | Negate => exact negate p _ _ run ((prior.tail rfl).less (Nat.zero_le _))
  | Power => exact power p _ run (prior.tail rfl)
  | Postfix => exact postfix_step p _ run (prior.tail rfl)
  | Primary => exact primary p _ run (prior.tail rfl)
  | Body => exact close_body prior run
  | Brackets => exact close_brackets prior run
  | Retired => exact retired p _ _ _ run ((prior.tail rfl).less (Nat.zero_le _))

end Expr

end RustM4.ParserRoom.Extent
