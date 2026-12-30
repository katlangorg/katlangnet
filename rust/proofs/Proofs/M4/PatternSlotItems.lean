import Proofs.M4.PatternSlotCells

/-! Only the close callback can insert a pattern referring to
another list. Its saved inner address works for either delimiter
and for a missing closer on a recovery path. -/

namespace RustM4.ParserRoom.PatternSlots.Pass

open Aeneas.Std katlang_kernel RustM3 parser Access.Root
open Targets.Pass (View)

theorem pattern_vector {a s} : Stays a s (raw.Tree.parameters a) :=
  newSlot fun call => (parameters call).1

theorem push_pattern {a : raw.Tree} {s i x} (ok : Nested a.patterns.val.length x) :
    Stays a s (raw.Tree.push_pattern a i x) :=
  onTree fun call => PatternSlots.append call ok

theorem rebind_pattern {a s i j x} : Stays a s (raw.Tree.rebind a i j x) :=
  onTree fun call => rebind call

theorem pattern (p : Parser) (task) (good : Saved p.tree.patterns.val.length (.Pattern task)) :
    Stays p.tree p.stack (patterns.Parser.schedule_pattern p task) := by
  intro q get
  rw [patterns.Parser.schedule_pattern] at get
  obtain ⟨_,push,get⟩ := returned get
  cases Result.ok_injective get
  exact ⟨.refl _,fun ok => ok.push push good⟩

theorem numeral {t sign x} (call : patterns.number t sign = .ok x) (n) : Nested n x := by
  unfold patterns.number at call
  split at call
  · simp at call
  · obtain ⟨_,_,call⟩ := returned call
    cases Result.ok_injective call
    exact trivial
  simp at call

theorem number {a : raw.Tree} {s t sign} {k : raw.Pattern → Result Parser}
    (tail : ∀ x, Nested a.patterns.val.length x → Stays a s (k x)) :
    Stays a s (Aeneas.Std.bind (patterns.number t sign) k) := by
  intro q run
  obtain ⟨x,get,run⟩ := returned run
  exact tail x (numeral get _) q run

scoped macro "pattern_step" : tactic => `(tactic|
  first | apply pattern_vector | (apply push_pattern; first | exact trivial | assumption)
        | apply rebind_pattern | (apply Pass.pattern; exact trivial)
        | (apply Pass.number; intro; intro) | slots_step)

theorem consume (p : Parser) (kind) :
    Stays p.tree p.stack (patterns.Parser.consume_postfix p kind) := by
  unfold patterns.Parser.consume_postfix
  repeat' pattern_step

theorem bind_name (p : Parser) (text i span mode) :
    Stays p.tree p.stack (patterns.Parser.binding p text i span mode) := by
  unfold patterns.Parser.binding
  repeat' pattern_step

theorem hole (p : Parser) (i) : Stays p.tree p.stack (patterns.Parser.hole p i) := by
  unfold patterns.Parser.hole
  repeat' pattern_step

theorem pattern_item (p : Parser) (i) :
    Stays p.tree p.stack (patterns.Parser.pattern_item p i) := by
  unfold patterns.Parser.pattern_item
  repeat' pattern_step

theorem missing (p : Parser) (i) : Stays p.tree p.stack (patterns.Parser.missing_pattern p i) := by
  unfold patterns.Parser.missing_pattern
  repeat' first | apply hole | pattern_step

theorem negative (p : Parser) (i) :
    Stays p.tree p.stack (patterns.Parser.negative_pattern p i) := by
  unfold patterns.Parser.negative_pattern
  repeat' first | apply hole | pattern_step

theorem identifier_binder (p : Parser) (text i) :
    Stays p.tree p.stack (patterns.Parser.identifier_pattern p text i) := by
  unfold patterns.Parser.identifier_pattern
  repeat' first | apply bind_name | apply consume | pattern_step

theorem graced (p : Parser) (text i) :
    Stays p.tree p.stack (patterns.Parser.graced_pattern p text i) := by
  unfold patterns.Parser.graced_pattern
  repeat' first | apply bind_name | apply consume | apply hole | pattern_step

theorem collecting (p : Parser) (text i) :
    Stays p.tree p.stack (patterns.Parser.collecting p text i) := by
  unfold patterns.Parser.collecting
  repeat' first | apply bind_name | apply consume | apply hole | pattern_step

theorem close_pattern (p : Parser) (i j : raw.Patterns) (start errors)
    (valid : j.val < p.tree.patterns.val.length) :
    Stays p.tree p.stack (patterns.Parser.pattern_close p i j start errors) := by
  unfold patterns.Parser.pattern_close
  repeat' pattern_step

end RustM4.ParserRoom.PatternSlots.Pass
