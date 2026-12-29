import Proofs.M4.MeterWork

/-! Pattern recovery emits either a hole, a binder or a suspended
atom. Each needs space for only one pattern. -/

namespace RustM4.ParserRoom.Meter

open Aeneas.Std katlang_kernel RustM3 parser Access.Root
open Journal (OnTape Tracked stamp)

variable {r v y : reader.Reader} {p q : Parser} {w : Driver.SourceFile}
  {a b c : raw.Tree} {s u : parser.Stack} {xs ys : List Action}
  {x : Action} {i j k : Nat} {n : raw.Node} {out : raw.Bundle}

theorem consume (p : Parser) (kind) :
    Work p.tree p.stack 0 (patterns.Parser.consume_postfix p kind) := by
  unfold patterns.Parser.consume_postfix
  repeat' free_step

theorem bind_name (p : Parser) (text i span mode) :
    Work p.tree p.stack 13 (patterns.Parser.binding p text i span mode) := by
  unfold patterns.Parser.binding
  repeat' charge_step storage_step

theorem hole (p : Parser) (i) : Work p.tree p.stack 13 (patterns.Parser.hole p i) := by
  unfold patterns.Parser.hole
  repeat' charge_step storage_step

theorem pattern_item (p : Parser) (i) :
    Work p.tree p.stack 13 (patterns.Parser.pattern_item p i) := by
  unfold patterns.Parser.pattern_item
  repeat' charge_step storage_step

theorem missing (p : Parser) (i) : Work p.tree p.stack 13 (patterns.Parser.missing_pattern p i) := by
  unfold patterns.Parser.missing_pattern
  repeat' charge_step (apply hole)

theorem negative (p : Parser) (i) :
    Work p.tree p.stack 13 (patterns.Parser.negative_pattern p i) := by
  unfold patterns.Parser.negative_pattern
  repeat' charge_step (first | apply hole | storage_step)

theorem identifier_binder (p : Parser) (text i) :
    Work p.tree p.stack 13 (patterns.Parser.identifier_pattern p text i) := by
  unfold patterns.Parser.identifier_pattern
  repeat' charge_step (first | apply bind_name | apply consume | storage_step)

theorem graced (p : Parser) (text i) :
    Work p.tree p.stack 13 (patterns.Parser.graced_pattern p text i) := by
  unfold patterns.Parser.graced_pattern
  repeat' charge_step (first | apply bind_name | apply consume | apply hole | storage_step)

theorem collecting (p : Parser) (text i) :
    Work p.tree p.stack 13 (patterns.Parser.collecting p text i) := by
  unfold patterns.Parser.collecting
  repeat' charge_step (first | apply bind_name | apply consume | apply hole | storage_step)

theorem close_pattern (p : Parser) (i j start errors) :
    Work p.tree p.stack 13 (patterns.Parser.pattern_close p i j start errors) := by
  unfold patterns.Parser.pattern_close
  repeat' charge_step storage_step

end RustM4.ParserRoom.Meter
