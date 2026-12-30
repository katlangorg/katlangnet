import Proofs.M4.PatternSlotTokens

/-! Postfix parsing and call arguments do not create pending heads. -/

namespace RustM4.ParserRoom.PatternSlots.Claims.Pass

open Aeneas.Std katlang_kernel RustM3 parser Access.Root

theorem chained (p : Parser) (form left child op) :
    Balanced p.tree p.stack (expression.Parser.chained p form left child op) := by
  unfold expression.Parser.chained
  repeat' first | apply yield_node | budget_step

theorem complete_call (p : Parser) (supply args opening) :
    Balanced p.tree p.stack (expression.Parser.complete_call p supply args opening) := by
  rw [expression.Parser.complete_call.eq_def]
  repeat' first | apply chained | budget_step

theorem close_brackets (p : Parser) (lhs items atPos) :
    Balanced p.tree p.stack (expression.Parser.close_brackets p lhs items atPos) := by
  rw [expression.Parser.close_brackets.eq_def]
  repeat' first | apply chained | apply yield_node | budget_step

theorem close_body (p : Parser) (what id start) :
    Balanced p.tree p.stack (expression.Parser.close_body p what id start) := by
  rw [expression.Parser.close_body.eq_def]
  repeat' first | apply complete_call | apply yield_node | budget_step

theorem retired (p : Parser) (n atPos) :
    Balanced p.tree p.stack (expression.Parser.retired p n atPos) := by
  unfold expression.Parser.retired
  repeat' first | apply chained | budget_step

theorem reject_grace (p : Parser) :
    Balanced p.tree p.stack (grammar.Parser.reject_grace p) := by
  unfold grammar.Parser.reject_grace
  repeat' first | apply tildes | budget_step

theorem dot_name (p : Parser) (dot) :
    Balanced p.tree p.stack (grammar.Parser.dot_name p dot) := by
  unfold grammar.Parser.dot_name
  repeat' first | apply tildes | apply reference | budget_step

theorem postfix_spread (p : Parser) (n) :
    Balanced p.tree p.stack (expression.Parser.postfix_spread p n) := by
  unfold expression.Parser.postfix_spread
  repeat' first | apply chained | budget_step

theorem arguments (p : Parser) (supply) :
    Balanced p.tree p.stack (expression.Parser.arguments p supply) := by
  unfold expression.Parser.arguments
  repeat' first | apply delimited | budget_step

theorem dot (p : Parser) (receiver token) :
    Balanced p.tree p.stack (expression.Parser.dot p receiver token) := by
  unfold expression.Parser.dot
  repeat' first | apply dot_name | apply arguments | apply complete_call | budget_step

theorem postfix_step (p : Parser) :
    Balanced p.tree p.stack (expression.Parser.postfix p) := by
  unfold expression.Parser.postfix
  repeat' first | apply postfix_spread | apply arguments | apply brackets | apply dot | apply reject_grace | budget_step

end RustM4.ParserRoom.PatternSlots.Claims.Pass

namespace RustM4.ParserRoom.PatternSlots.Pass

open Aeneas.Std katlang_kernel RustM3 parser Access.Root

theorem chained (p : Parser) (form left child op) :
    Stays p.tree p.stack (expression.Parser.chained p form left child op) :=
  fun q get => (Claims.Pass.chained p form left child op q get).toFlow

theorem complete_call (p : Parser) (supply args opening) :
    Stays p.tree p.stack (expression.Parser.complete_call p supply args opening) :=
  fun q get => (Claims.Pass.complete_call p supply args opening q get).toFlow

theorem close_brackets (p : Parser) (lhs items atPos) :
    Stays p.tree p.stack (expression.Parser.close_brackets p lhs items atPos) :=
  fun q get => (Claims.Pass.close_brackets p lhs items atPos q get).toFlow

theorem close_body (p : Parser) (what id start) :
    Stays p.tree p.stack (expression.Parser.close_body p what id start) :=
  fun q get => (Claims.Pass.close_body p what id start q get).toFlow

theorem retired (p : Parser) (n atPos) :
    Stays p.tree p.stack (expression.Parser.retired p n atPos) :=
  fun q get => (Claims.Pass.retired p n atPos q get).toFlow

theorem reject_grace (p : Parser) :
    Stays p.tree p.stack (grammar.Parser.reject_grace p) :=
  fun q get => (Claims.Pass.reject_grace p q get).toFlow

theorem dot_name (p : Parser) (dot) :
    Stays p.tree p.stack (grammar.Parser.dot_name p dot) :=
  fun q get => (Claims.Pass.dot_name p dot q get).toFlow

theorem postfix_spread (p : Parser) (n) :
    Stays p.tree p.stack (expression.Parser.postfix_spread p n) :=
  fun q get => (Claims.Pass.postfix_spread p n q get).toFlow

theorem arguments (p : Parser) (supply) :
    Stays p.tree p.stack (expression.Parser.arguments p supply) :=
  fun q get => (Claims.Pass.arguments p supply q get).toFlow

theorem dot (p : Parser) (receiver token) :
    Stays p.tree p.stack (expression.Parser.dot p receiver token) :=
  fun q get => (Claims.Pass.dot p receiver token q get).toFlow

theorem postfix_step (p : Parser) :
    Stays p.tree p.stack (expression.Parser.postfix p) :=
  fun q get => (Claims.Pass.postfix_step p q get).toFlow

end RustM4.ParserRoom.PatternSlots.Pass
