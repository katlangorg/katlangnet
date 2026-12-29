import Proofs.M4.ShellTokens

/-! Completing a call may change the result, splice arguments, or
emit a block. Every new block uses the saved scope address. -/

namespace RustM4.ParserRoom.Shells.Pass

open Aeneas.Std katlang_kernel RustM3 parser Access.Root
open Targets.Pass (View)

theorem chained (p : Parser) (form left child op) (valid : ∀ i, form = raw.Form.Block i → False) :
    Stays p.tree p.stack (expression.Parser.chained p form left child op) := by
  unfold expression.Parser.chained
  repeat' first | (apply plain;exact valid) | shell_step

theorem complete_call (p : Parser) (supply args opening) :
    Stays p.tree p.stack (expression.Parser.complete_call p supply args opening) := by
  rw [expression.Parser.complete_call.eq_def]
  repeat' first | (apply chained;intro _ h;cases h) | shell_step

theorem close_brackets (p : Parser) (lhs items atPos) :
    Stays p.tree p.stack (expression.Parser.close_brackets p lhs items atPos) := by
  rw [expression.Parser.close_brackets.eq_def]
  repeat' first | (apply chained;intro _ h;cases h) | (apply plain;intro _ h;cases h) | shell_step

theorem close_body (p : Parser) (what) (id : raw.Body) (start) (safe : Free p.tree id.val) :
    Stays p.tree p.stack (expression.Parser.close_body p what id start) := by
  rw [expression.Parser.close_body.eq_def]
  have valid : Form p.tree (.Block id) := by intro _ eq;cases eq;exact safe
  repeat' first
    | apply complete_call
    | (apply yield_node;exact valid)
    | (apply newSlot; intro _ _ hit;exact group hit safe)
    | (apply newSlot; intro _ _ hit;exact emit hit (fun _ => valid))
    | shell_step

theorem retired (p : Parser) (n atPos) :
    Stays p.tree p.stack (expression.Parser.retired p n atPos) := by
  unfold expression.Parser.retired
  repeat' first | (apply chained;intro _ h;cases h) | shell_step

theorem reject_grace (p : Parser) :
    Stays p.tree p.stack (grammar.Parser.reject_grace p) := by
  unfold grammar.Parser.reject_grace
  repeat' first | apply tildes | shell_step

theorem dot_name (p : Parser) (dot) :
    Stays p.tree p.stack (grammar.Parser.dot_name p dot) := by
  unfold grammar.Parser.dot_name
  repeat' first | apply tildes | apply reference | shell_step

theorem postfix_spread (p : Parser) (n) :
    Stays p.tree p.stack (expression.Parser.postfix_spread p n) := by
  unfold expression.Parser.postfix_spread
  repeat' first | (apply chained;intro _ h;cases h) | shell_step

theorem arguments (p : Parser) (supply) :
    Stays p.tree p.stack (expression.Parser.arguments p supply) := by
  unfold expression.Parser.arguments
  repeat' first | apply delimited | shell_step

theorem dot (p : Parser) (receiver token) :
    Stays p.tree p.stack (expression.Parser.dot p receiver token) := by
  unfold expression.Parser.dot
  repeat' first | apply dot_name | apply arguments | apply complete_call | shell_step

theorem postfix_step (p : Parser) :
    Stays p.tree p.stack (expression.Parser.postfix p) := by
  unfold expression.Parser.postfix
  repeat' first | apply postfix_spread | apply arguments | apply brackets | apply dot | apply reject_grace | shell_step

end RustM4.ParserRoom.Shells.Pass
