import Proofs.M4.JournalReader

/-! Consumption and recovery in patterns, including collecting
names, literal patterns and the two Grace spellings. -/

namespace RustM4.ParserRoom.Journal

open Aeneas.Std katlang_kernel RustM3 parser Access.Root
open parser.declarations

theorem hole (p : Parser) (into) :
    Keeps (stamp p.input) (patterns.Parser.hole p into) := by
  rw [patterns.Parser.hole.eq_def]
  repeat' parse_step

private theorem missing_pattern_loop0 :
    ∀ r depth, Keeps (stamp r) (patterns.Parser.missing_pattern_loop0 r depth) := by
  apply patterns.Parser.missing_pattern_loop0.fixpoint_induct
    (motive := fun loop => ∀ r depth, Keeps (stamp r) (loop r depth))
  · frame_admissible
  intro loop ih r depth
  dsimp only
  repeat' first | apply ih | parse_step

private theorem missing_pattern_loop1 :
    ∀ r depth, Keeps (stamp r) (patterns.Parser.missing_pattern_loop1 r depth) := by
  apply patterns.Parser.missing_pattern_loop1.fixpoint_induct
    (motive := fun loop => ∀ r depth, Keeps (stamp r) (loop r depth))
  · frame_admissible
  intro loop ih r depth
  dsimp only
  repeat' first | apply ih | parse_step

theorem missing_pattern (p : Parser) (into) :
    Keeps (stamp p.input) (patterns.Parser.missing_pattern p into) := by
  rw [patterns.Parser.missing_pattern.eq_def]
  repeat' first
    | apply hole | apply missing_pattern_loop0 | apply missing_pattern_loop1
    | parse_step

private theorem consume_postfix_loop (kind) :
    ∀ r, Keeps (stamp r) (patterns.Parser.consume_postfix_loop r kind) := by
  apply patterns.Parser.consume_postfix_loop.fixpoint_induct kind
    (motive := fun loop => ∀ r, Keeps (stamp r) (loop r))
  · frame_admissible
  intro loop ih r
  dsimp only
  repeat' first | apply ih | parse_step

theorem consume_postfix (p : Parser) (kind) :
    Keeps (stamp p.input) (patterns.Parser.consume_postfix p kind) := by
  rw [patterns.Parser.consume_postfix.eq_def]
  repeat' first | apply consume_postfix_loop | parse_step

theorem pattern_binding (p : Parser) (text into «name» binder) :
    Keeps (stamp p.input) (patterns.Parser.binding p text into «name» binder) := by
  rw [patterns.Parser.binding.eq_def]
  repeat' parse_step

theorem schedule_pattern (p : Parser) (task) :
    Keeps (stamp p.input) (patterns.Parser.schedule_pattern p task) := by
  rw [patterns.Parser.schedule_pattern.eq_def]
  repeat' parse_step

theorem identifier_pattern (p : Parser) (text into) :
    Keeps (stamp p.input) (patterns.Parser.identifier_pattern p text into) := by
  rw [patterns.Parser.identifier_pattern.eq_def]
  repeat' first
    | apply schedule_pattern | apply consume_postfix | apply pattern_binding
    | parse_step

theorem negative_pattern (p : Parser) (into) :
    Keeps (stamp p.input) (patterns.Parser.negative_pattern p into) := by
  rw [patterns.Parser.negative_pattern.eq_def]
  repeat' first | apply hole | parse_step

theorem graced_pattern_loop :
    ∀ r, Keeps (stamp r) (patterns.Parser.graced_pattern_loop r) := by
  apply patterns.Parser.graced_pattern_loop.fixpoint_induct
    (motive := fun loop => ∀ r, Keeps (stamp r) (loop r))
  · frame_admissible
  intro loop ih r
  dsimp only
  repeat' first | apply ih | parse_step

theorem graced_pattern (p : Parser) (text into) :
    Keeps (stamp p.input) (patterns.Parser.graced_pattern p text into) := by
  rw [patterns.Parser.graced_pattern.eq_def]
  repeat' first
    | apply graced_pattern_loop | apply consume_postfix | apply pattern_binding
    | apply hole | apply schedule_pattern | parse_step

theorem collecting_loop :
    ∀ r, Keeps (stamp r) (patterns.Parser.collecting_loop r) := by
  apply patterns.Parser.collecting_loop.fixpoint_induct
    (motive := fun loop => ∀ r, Keeps (stamp r) (loop r))
  · frame_admissible
  intro loop ih r
  dsimp only
  repeat' first | apply ih | parse_step

theorem collecting (p : Parser) (text into) :
    Keeps (stamp p.input) (patterns.Parser.collecting p text into) := by
  rw [patterns.Parser.collecting.eq_def]
  repeat' first
    | apply collecting_loop | apply pattern_binding | apply hole
    | apply consume_postfix | apply schedule_pattern | parse_step

theorem pattern_item (p : Parser) (into) :
    Keeps (stamp p.input) (patterns.Parser.pattern_item p into) := by
  rw [patterns.Parser.pattern_item.eq_def]
  repeat' first | apply schedule_pattern | parse_step

theorem atom (p : Parser) (text into) :
    Keeps (stamp p.input) (patterns.Parser.atom p text into) := by
  rw [patterns.Parser.atom.eq_def]
  repeat' first
    | apply identifier_pattern | apply missing_pattern | apply negative_pattern
    | apply collecting | apply schedule_pattern | apply pattern_item | apply graced_pattern
    | parse_step

theorem pattern_close (p : Parser) (into items start errors) :
    Keeps (stamp p.input) (patterns.Parser.pattern_close p into items start errors) := by
  rw [patterns.Parser.pattern_close.eq_def]
  repeat' parse_step

theorem parse_pattern (p : Parser) (text step) :
    Keeps (stamp p.input) (patterns.Parser.parse_pattern p text step) := by
  rw [patterns.Parser.parse_pattern.eq_def]
  repeat' first | apply atom | apply pattern_item | apply pattern_close | parse_step

end RustM4.ParserRoom.Journal
