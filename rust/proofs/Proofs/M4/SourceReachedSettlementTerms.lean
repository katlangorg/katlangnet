import Proofs.M4.SourceReachedSettlementTree

/-! The steps for expressions add no marks, apart from the names themselves. -/

namespace RustM4.Configured.SourceReachedSettlement.Marks

open Aeneas.Std katlang_kernel RustM3 parser Access.Root ParserRoom
open parser.declarations

theorem expr {a} (p : Parser) (step) (same : p.tree.nodes.val = a) :
    Keeps a (Parser.expression p step) := by
  subst same
  rw [Parser.expression.eq_def]
  repeat' parse_tree

theorem yield_node {a} (p : Parser) (form span chain) (same : p.tree.nodes.val = a)
    (plain : Plain form) :
    Keeps a (expression.Parser.yield_node p form span chain) := by
  subst same
  rw [expression.Parser.yield_node.eq_def]
  repeat' parse_tree

theorem placeholder {a} (p : Parser) (span) (same : p.tree.nodes.val = a) :
    Keeps a (expression.Parser.placeholder p span) := by
  subst same
  rw [expression.Parser.placeholder.eq_def]
  repeat' first | apply yield_node | parse_tree

theorem junk {a} (p : Parser) (t issue) (same : p.tree.nodes.val = a) :
    Keeps a (grammar.Parser.junk p t issue) := by
  subst same
  rw [grammar.Parser.junk.eq_def]
  repeat' first | apply placeholder | parse_tree

theorem initial_star {a} (p : Parser) (t) (same : p.tree.nodes.val = a) :
    Keeps a (grammar.Parser.initial_star p t) := by
  subst same
  rw [grammar.Parser.initial_star.eq_def]
  repeat' first | apply expr | apply placeholder | parse_tree

theorem unexpected {a} (p : Parser) (t) (same : p.tree.nodes.val = a) :
    Keeps a (grammar.Parser.unexpected p t) := by
  subst same
  rw [grammar.Parser.unexpected.eq_def]
  repeat' first | apply placeholder | parse_tree

theorem after_token {a} (p : Parser) (t) (same : p.tree.nodes.val = a) :
    Keeps a (expression.Parser.after_token p t) := by
  subst same
  rw [expression.Parser.after_token.eq_def]
  repeat' first | apply placeholder | parse_tree

theorem recover_operand {a} (p : Parser) (same : p.tree.nodes.val = a) :
    Keeps a (grammar.Parser.recover_operand p) := by
  subst same
  rw [grammar.Parser.recover_operand.eq_def]
  repeat' first | apply after_token | apply placeholder | parse_tree

theorem plan {a} (p : Parser) (step) (same : p.tree.nodes.val = a) :
    Keeps a (Parser.body p step) := by
  subst same
  rw [Parser.body.eq_def]
  repeat' parse_tree

theorem new_scope {a} (p : Parser) (body place) (same : p.tree.nodes.val = a) :
    Keeps a (declarations.Parser.scope p body place) := by
  subst same
  rw [declarations.Parser.scope.eq_def]
  repeat' first | apply plan | parse_tree

theorem start_parentheses {a} (p : Parser) (body) (same : p.tree.nodes.val = a) :
    Keeps a (declarations.Parser.start_parentheses p body) := by
  subst same
  rw [declarations.Parser.start_parentheses.eq_def]
  repeat' first | apply new_scope | parse_tree

theorem start_block {a} (p : Parser) (body) (same : p.tree.nodes.val = a) :
    Keeps a (declarations.Parser.start_block p body) := by
  subst same
  rw [declarations.Parser.start_block.eq_def]
  repeat' first | apply new_scope | parse_tree

theorem delimited {a} (p : Parser) (what) (same : p.tree.nodes.val = a) :
    Keeps a (expression.Parser.delimited p what) := by
  subst same
  rw [expression.Parser.delimited.eq_def]
  repeat' first | apply expr | apply start_block | apply start_parentheses | parse_tree

theorem brackets {a} (p : Parser) (lhs) (same : p.tree.nodes.val = a) :
    Keeps a (expression.Parser.brackets p lhs) := by
  subst same
  rw [expression.Parser.brackets.eq_def]
  repeat' first | apply expr | parse_tree

theorem prefix_not {a} (p : Parser) (same : p.tree.nodes.val = a) :
    Keeps a (expression.Parser.prefix_not p) := by
  subst same
  rw [expression.Parser.prefix_not.eq_def]
  repeat' first | apply expr | parse_tree

theorem chained {a} (p : Parser) (form left child_depth op) (same : p.tree.nodes.val = a)
    (plain : Plain form) :
    Keeps a (expression.Parser.chained p form left child_depth op) := by
  subst same
  rw [expression.Parser.chained.eq_def]
  repeat' first | apply yield_node | parse_tree

theorem complete_call {a} (p : Parser) (supply arguments opening) (same : p.tree.nodes.val = a) :
    Keeps a (expression.Parser.complete_call p supply arguments opening) := by
  subst same
  rw [expression.Parser.complete_call.eq_def]
  repeat' first | apply chained | parse_tree

theorem close_body {a} (p : Parser) (what body start) (same : p.tree.nodes.val = a) :
    Keeps a (expression.Parser.close_body p what body start) := by
  subst same
  rw [expression.Parser.close_body.eq_def]
  repeat' first | apply yield_node | apply complete_call | parse_tree

theorem close_brackets {a} (p : Parser) (lhs items «at») (same : p.tree.nodes.val = a) :
    Keeps a (expression.Parser.close_brackets p lhs items «at») := by
  subst same
  rw [expression.Parser.close_brackets.eq_def]
  repeat' first | apply yield_node | apply chained | parse_tree

theorem retired {a} (p : Parser) (n «at») (same : p.tree.nodes.val = a) :
    Keeps a (expression.Parser.retired p n «at») := by
  subst same
  rw [expression.Parser.retired.eq_def]
  repeat' first | apply chained | parse_tree

theorem reject_grace {a} (p : Parser) (same : p.tree.nodes.val = a) :
    Keeps a (grammar.Parser.reject_grace p) := by
  subst same
  rw [grammar.Parser.reject_grace.eq_def]
  repeat' first | apply tildes | parse_tree

theorem supply_args {a} (p : Parser) (supply) (same : p.tree.nodes.val = a) :
    Keeps a (expression.Parser.arguments p supply) := by
  subst same
  rw [expression.Parser.arguments.eq_def]
  repeat' first | apply delimited | parse_tree

theorem postfix_spread {a} (p : Parser) (n) (same : p.tree.nodes.val = a) :
    Keeps a (expression.Parser.postfix_spread p n) := by
  subst same
  rw [expression.Parser.postfix_spread.eq_def]
  repeat' first | apply chained | parse_tree

theorem power {a} (p : Parser) (same : p.tree.nodes.val = a) :
    Keeps a (expression.Parser.power p) := by
  subst same
  rw [expression.Parser.power.eq_def]
  repeat' first | apply expr | parse_tree

theorem operand {a} (p : Parser) (n issue) (same : p.tree.nodes.val = a) :
    Keeps a (expression.Parser.operand p n issue) := by
  subst same
  rw [expression.Parser.operand.eq_def]
  repeat' parse_tree

theorem negate {a} (p : Parser) (op) (same : p.tree.nodes.val = a) :
    Keeps a (expression.Parser.negate p op) := by
  subst same
  rw [expression.Parser.negate.eq_def]
  repeat' first | apply operand | apply yield_node | parse_tree

theorem level_step {a} (p : Parser) (same : p.tree.nodes.val = a) :
    Keeps a (expression.Parser.level p) := by
  subst same
  rw [expression.Parser.level.eq_def]
  repeat' parse_tree

theorem unary {a} (p : Parser) (same : p.tree.nodes.val = a) :
    Keeps a (expression.Parser.unary p) := by
  subst same
  rw [expression.Parser.unary.eq_def]
  repeat' first
    | apply level_step | apply after_token | apply expr | apply placeholder
    | apply negate | parse_tree

theorem compare_next {a} (p : Parser) (seenFirst chain previous op) (same : p.tree.nodes.val = a) :
    Keeps a (expression.Parser.comparison p seenFirst chain previous op) := by
  subst same
  rw [expression.Parser.comparison.eq_def]
  repeat' first | apply operand | apply expr | apply chained | parse_tree

theorem combine {a} (p : Parser) (left op) (same : p.tree.nodes.val = a) :
    Keeps a (expression.Parser.binary p left op) := by
  subst same
  rw [expression.Parser.binary.eq_def]
  repeat' first | apply operand | apply chained | parse_tree

theorem next_operator {a} (p : Parser) (min) (same : p.tree.nodes.val = a) :
    Keeps a (expression.Parser.operators p min) := by
  subst same
  rw [expression.Parser.operators.eq_def]
  repeat' first | apply expr | parse_tree

theorem begin_expression {a} (p : Parser) (min) (same : p.tree.nodes.val = a) :
    Keeps a (expression.Parser.begin_expression p min) := by
  subst same
  rw [expression.Parser.begin_expression.eq_def]
  repeat' first | apply level_step | apply expr | apply prefix_not | parse_tree

theorem more_items {a} (p : Parser) (out lines) (same : p.tree.nodes.val = a) :
    Keeps a (expression.Parser.more p out lines) := by
  subst same
  rw [expression.Parser.more.eq_def]
  repeat' first | apply expr | parse_tree

end RustM4.Configured.SourceReachedSettlement.Marks
