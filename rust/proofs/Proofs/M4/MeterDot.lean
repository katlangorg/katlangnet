import Proofs.M4.MeterSpelling
import Proofs.M4.MeterCalls
import Proofs.M4.MeterOpening

/-! A dot can introduce a fallback and start a delimited call.
The fallback is stored even when dispatch will not select it. -/

namespace RustM4.ParserRoom.Meter

open Aeneas.Std katlang_kernel RustM3 parser Access.Root
open Journal (OnTape Tracked stamp)

variable {r v y : reader.Reader} {p q : Parser} {w : Driver.SourceFile}
  {a b c : raw.Tree} {s u : parser.Stack} {xs ys : List Action}
  {x : Action} {i j k : Nat} {n : raw.Node} {out : raw.Bundle}

theorem dot (p : Parser) (n t) :
    Work p.tree p.stack 20 (expression.Parser.dot p n t) := by
  unfold expression.Parser.dot
  repeat' charge_step (first | apply dot_name | apply arguments | apply finish_call)

theorem postfix_spread (p : Parser) (n) :
    Work p.tree p.stack 1 (expression.Parser.postfix_spread p n) := by
  unfold expression.Parser.postfix_spread
  repeat' charge_step chained_step

end RustM4.ParserRoom.Meter
