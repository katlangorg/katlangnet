import Proofs.M4.AssignmentPermit

/-! Ordinary pattern items can append holes, literals, binders and
nested lists. Every such write goes to the task's own destination. -/

namespace RustM4.ParserRoom.Targets.Pass

open Aeneas.Std katlang_kernel RustM3 parser Access.Root

theorem consume (p : Parser) (i kind) :
    Edits p.tree p.stack i (patterns.Parser.consume_postfix p kind) := by
  unfold patterns.Parser.consume_postfix
  repeat' edit_step

theorem bind_name (p : Parser) (text i span mode) :
    Edits p.tree p.stack i (patterns.Parser.binding p text i span mode) := by
  unfold patterns.Parser.binding
  repeat' edit_step

theorem hole (p : Parser) (i) : Edits p.tree p.stack i (patterns.Parser.hole p i) := by
  unfold patterns.Parser.hole
  repeat' edit_step

theorem pattern_item (p : Parser) (i) :
    Edits p.tree p.stack i (patterns.Parser.pattern_item p i) := by
  unfold patterns.Parser.pattern_item
  repeat' edit_step

theorem missing (p : Parser) (i) : Edits p.tree p.stack i (patterns.Parser.missing_pattern p i) := by
  unfold patterns.Parser.missing_pattern
  repeat' first | apply hole | edit_step

theorem negative (p : Parser) (i) :
    Edits p.tree p.stack i (patterns.Parser.negative_pattern p i) := by
  unfold patterns.Parser.negative_pattern
  repeat' first | apply hole | edit_step

theorem identifier_binder (p : Parser) (text i) :
    Edits p.tree p.stack i (patterns.Parser.identifier_pattern p text i) := by
  unfold patterns.Parser.identifier_pattern
  repeat' first | apply bind_name | apply consume | edit_step

theorem graced (p : Parser) (text i) :
    Edits p.tree p.stack i (patterns.Parser.graced_pattern p text i) := by
  unfold patterns.Parser.graced_pattern
  repeat' first | apply bind_name | apply consume | apply hole | edit_step

theorem collecting (p : Parser) (text i) :
    Edits p.tree p.stack i (patterns.Parser.collecting p text i) := by
  unfold patterns.Parser.collecting
  repeat' first | apply bind_name | apply consume | apply hole | edit_step

theorem close_pattern (p : Parser) (i j start errors) :
    Edits p.tree p.stack i (patterns.Parser.pattern_close p i j start errors) := by
  unfold patterns.Parser.pattern_close
  repeat' edit_step

end RustM4.ParserRoom.Targets.Pass
