import Proofs.M4.ExtentPatternTree

/-! Follow every pattern action, including unclosed heads and
recovery. None of these actions publishes an expression. -/

namespace RustM4.ParserRoom.Extent

open Aeneas.Std katlang_kernel RustM3 parser Access.Root
open Configured.Absent (Indexed Indices)
open Meter (width reserve Protected keys key)

variable {a b c : raw.Tree} {xs ys : List Action} {x : Action} {p q : Parser}
  {i j k l : Nat} {n : raw.Node} {out : raw.Bundle} {s u : parser.Stack}
  {ks ls : List Nat}

namespace Pass

theorem suffix (p : Parser) (kind) :
    Stays p.tree p.stack (patterns.Parser.consume_postfix p kind) := by
  unfold patterns.Parser.consume_postfix
  repeat' extent_pattern

theorem bind_name (p : Parser) (text h span mode) :
    Stays p.tree p.stack (patterns.Parser.binding p text h span mode) := by
  unfold patterns.Parser.binding
  repeat' extent_pattern

theorem hole (p : Parser) (h) : Stays p.tree p.stack (patterns.Parser.hole p h) := by
  unfold patterns.Parser.hole
  repeat' extent_pattern

theorem item (p : Parser) (h) : Stays p.tree p.stack (patterns.Parser.pattern_item p h) := by
  unfold patterns.Parser.pattern_item
  repeat' extent_pattern

theorem missing (p : Parser) (h) : Stays p.tree p.stack (patterns.Parser.missing_pattern p h) := by
  unfold patterns.Parser.missing_pattern
  repeat' first | apply hole | extent_pattern

theorem negative (p : Parser) (h) : Stays p.tree p.stack (patterns.Parser.negative_pattern p h) := by
  unfold patterns.Parser.negative_pattern
  repeat' first | apply hole | extent_pattern

theorem binder (p : Parser) (text h) :
    Stays p.tree p.stack (patterns.Parser.identifier_pattern p text h) := by
  unfold patterns.Parser.identifier_pattern
  repeat' first | apply bind_name | apply suffix | extent_pattern

theorem graced (p : Parser) (text h) :
    Stays p.tree p.stack (patterns.Parser.graced_pattern p text h) := by
  unfold patterns.Parser.graced_pattern
  repeat' first | apply bind_name | apply suffix | apply hole | extent_pattern

theorem collector (p : Parser) (text h) :
    Stays p.tree p.stack (patterns.Parser.collecting p text h) := by
  unfold patterns.Parser.collecting
  repeat' first | apply bind_name | apply suffix | apply hole | extent_pattern

theorem close (p : Parser) (h g start errors) :
    Stays p.tree p.stack (patterns.Parser.pattern_close p h g start errors) := by
  unfold patterns.Parser.pattern_close
  repeat' extent_pattern

theorem atom (p : Parser) (text h) : Stays p.tree p.stack (patterns.Parser.atom p text h) := by
  unfold patterns.Parser.atom
  repeat' first | apply missing | apply binder | apply negative | apply collector
                | apply graced | apply item | extent_pattern

theorem patterns (p : Parser) (text task) :
    Stays p.tree p.stack (patterns.Parser.parse_pattern p text task) := by
  rw [patterns.Parser.parse_pattern.eq_def]
  cases task with
  | Atom h =>
    intro q run
    obtain ⟨⟨beginning,r⟩,_,run⟩ := returned run
    cases beginning
    · cases Result.ok_injective run;exact fun h => h
    obtain ⟨s,push,run⟩ := returned run
    intro ok
    exact atom {p with input := r,stack := s} text h _ run (ok.exit push)
  | More => repeat' first | apply item | extent_pattern
  | Meta => repeat' extent_pattern
  | Close => apply close

end Pass

end RustM4.ParserRoom.Extent
