import Proofs.M4.PatternSlotTokens

/-! Postfix parsing and call arguments do not create pending heads. -/

namespace RustM4.ParserRoom.PatternSlots.Pass

open Aeneas.Std katlang_kernel RustM3 parser Access.Root

theorem chained (p : Parser) (form left child op) :
    Stays p.tree p.stack (expression.Parser.chained p form left child op) := by
  unfold expression.Parser.chained
  repeat' first | apply yield_node | slots_step

theorem complete_call (p : Parser) (supply args opening) :
    Stays p.tree p.stack (expression.Parser.complete_call p supply args opening) := by
  rw [expression.Parser.complete_call.eq_def]
  repeat' first | apply chained | slots_step

theorem close_brackets (p : Parser) (lhs items atPos) :
    Stays p.tree p.stack (expression.Parser.close_brackets p lhs items atPos) := by
  rw [expression.Parser.close_brackets.eq_def]
  repeat' first | apply chained | apply yield_node | slots_step

theorem close_body (p : Parser) (what id start) :
    Stays p.tree p.stack (expression.Parser.close_body p what id start) := by
  rw [expression.Parser.close_body.eq_def]
  repeat' first | apply complete_call | apply yield_node | slots_step

theorem retired (p : Parser) (n atPos) :
    Stays p.tree p.stack (expression.Parser.retired p n atPos) := by
  unfold expression.Parser.retired
  repeat' first | apply chained | slots_step

theorem reject_grace (p : Parser) :
    Stays p.tree p.stack (grammar.Parser.reject_grace p) := by
  unfold grammar.Parser.reject_grace
  repeat' first | apply tildes | slots_step

theorem dot_name (p : Parser) (dot) :
    Stays p.tree p.stack (grammar.Parser.dot_name p dot) := by
  unfold grammar.Parser.dot_name
  repeat' first | apply tildes | apply reference | slots_step

theorem postfix_spread (p : Parser) (n) :
    Stays p.tree p.stack (expression.Parser.postfix_spread p n) := by
  unfold expression.Parser.postfix_spread
  repeat' first | apply chained | slots_step

theorem arguments (p : Parser) (supply) :
    Stays p.tree p.stack (expression.Parser.arguments p supply) := by
  unfold expression.Parser.arguments
  repeat' first | apply delimited | slots_step

theorem dot (p : Parser) (receiver token) :
    Stays p.tree p.stack (expression.Parser.dot p receiver token) := by
  unfold expression.Parser.dot
  repeat' first | apply dot_name | apply arguments | apply complete_call | slots_step

theorem postfix_step (p : Parser) :
    Stays p.tree p.stack (expression.Parser.postfix p) := by
  unfold expression.Parser.postfix
  repeat' first | apply postfix_spread | apply arguments | apply brackets | apply dot | apply reject_grace | slots_step

end RustM4.ParserRoom.PatternSlots.Pass
