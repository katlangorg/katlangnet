import Proofs.M4.BundleTokens

/-! The receiver, postfix and call steps may add nodes and argument
bundles. Only a delimiter can add a scope and it pays immediately. -/

namespace RustM4.ParserRoom.Bundles.Pass

open Aeneas.Std katlang_kernel RustM3 parser Access.Root

theorem chained (p : Parser) (form left child op) :
    Balanced p.tree p.stack (expression.Parser.chained p form left child op) := by
  unfold expression.Parser.chained
  repeat' first | apply yield_node | bundle_step

theorem complete_call (p : Parser) (supply args opening) :
    Balanced p.tree p.stack (expression.Parser.complete_call p supply args opening) := by
  rw [expression.Parser.complete_call.eq_def]
  repeat' first | apply chained | bundle_step

theorem close_brackets (p : Parser) (lhs items atPos) :
    Balanced p.tree p.stack (expression.Parser.close_brackets p lhs items atPos) := by
  rw [expression.Parser.close_brackets.eq_def]
  repeat' first | apply chained | apply yield_node | bundle_step

theorem close_body (p : Parser) (what id start) :
    Balanced p.tree p.stack (expression.Parser.close_body p what id start) := by
  rw [expression.Parser.close_body.eq_def]
  repeat' first | apply complete_call | apply yield_node | bundle_step

theorem retired (p : Parser) (n atPos) :
    Balanced p.tree p.stack (expression.Parser.retired p n atPos) := by
  unfold expression.Parser.retired
  repeat' first | apply chained | bundle_step

theorem reject_grace (p : Parser) :
    Balanced p.tree p.stack (grammar.Parser.reject_grace p) := by
  unfold grammar.Parser.reject_grace
  repeat' first | apply tildes | bundle_step

theorem dot_name (p : Parser) (dot) :
    Balanced p.tree p.stack (grammar.Parser.dot_name p dot) := by
  unfold grammar.Parser.dot_name
  repeat' first | apply tildes | apply reference | bundle_step

theorem postfix_spread (p : Parser) (n) :
    Balanced p.tree p.stack (expression.Parser.postfix_spread p n) := by
  unfold expression.Parser.postfix_spread
  repeat' first | apply chained | bundle_step

theorem arguments (p : Parser) (supply) :
    Balanced p.tree p.stack (expression.Parser.arguments p supply) := by
  unfold expression.Parser.arguments
  repeat' first | apply delimited | bundle_step

theorem dot (p : Parser) (receiver token) :
    Balanced p.tree p.stack (expression.Parser.dot p receiver token) := by
  unfold expression.Parser.dot
  repeat' first | apply dot_name | apply arguments | apply complete_call | bundle_step

theorem postfix_step (p : Parser) :
    Balanced p.tree p.stack (expression.Parser.postfix p) := by
  unfold expression.Parser.postfix
  repeat' first | apply postfix_spread | apply arguments | apply brackets | apply dot | apply reject_grace | bundle_step

end RustM4.ParserRoom.Bundles.Pass
