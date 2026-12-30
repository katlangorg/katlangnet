import Proofs.M4.OperandFlow

/-! Patterns can change the written signature. They cannot acquire
an expression result or change any saved row. -/

namespace RustM4.ParserRoom.Operands.Pass

open Aeneas.Std katlang_kernel RustM3 parser Access.Root
open Targets.Pass (View)

theorem pattern_vector {a s z} : Stays a s z (raw.Tree.parameters a) := by
  rintro ⟨_,_⟩ call
  rw [raw.Tree.parameters] at call
  obtain ⟨_,_,call⟩ := returned call
  cases Result.ok_injective call
  apply keep
  apply Change.same <;> rfl

theorem push_pattern {a s z i x} : Stays a s z (raw.Tree.push_pattern a i x) := by
  intro b call
  rw [raw.Tree.push_pattern] at call
  obtain ⟨⟨_,_⟩,_,call⟩ := returned call
  obtain ⟨⟨o,_⟩,_,call⟩ := returned call
  cases o
  · simp at call
  obtain ⟨_,_,call⟩ := returned call
  cases Result.ok_injective call
  apply keep
  apply Change.same <;> rfl

theorem rebind {a b i j x} (call : raw.Tree.rebind a i j x = .ok b) : Change a b := by
  rw [raw.Tree.rebind] at call
  obtain ⟨⟨_,_⟩,_,call⟩ := returned call
  obtain ⟨⟨o,_⟩,_,call⟩ := returned call
  cases o
  · simp at call
  obtain ⟨⟨_,_⟩,_,call⟩ := returned call
  obtain ⟨⟨o,_⟩,_,call⟩ := returned call
  cases o
  · simp at call
  cases Result.ok_injective call
  apply Change.same <;> rfl

theorem rebind_pattern {a s z i j x} : Stays a s z (raw.Tree.rebind a i j x) :=
  onTree fun get => rebind get

theorem pattern (p : Parser) (task) :
    Stays p.tree p.stack p.result (patterns.Parser.schedule_pattern p task) := by
  intro q get
  rw [patterns.Parser.schedule_pattern] at get
  obtain ⟨_,push,get⟩ := returned get
  cases Result.ok_injective get
  exact fun ok => ok.push push trivial

scoped macro "bind_frame" : tactic => `(tactic|
  first | apply pattern_vector | apply push_pattern | apply rebind_pattern | apply Pass.pattern | frame_step)

theorem consume (p : Parser) (kind) :
    Stays p.tree p.stack p.result (patterns.Parser.consume_postfix p kind) := by
  unfold patterns.Parser.consume_postfix
  repeat' bind_frame

theorem bind_name (p : Parser) (text i span mode) :
    Stays p.tree p.stack p.result (patterns.Parser.binding p text i span mode) := by
  unfold patterns.Parser.binding
  repeat' bind_frame

theorem hole (p : Parser) (i) : Stays p.tree p.stack p.result (patterns.Parser.hole p i) := by
  unfold patterns.Parser.hole
  repeat' bind_frame

theorem pattern_item (p : Parser) (i) :
    Stays p.tree p.stack p.result (patterns.Parser.pattern_item p i) := by
  unfold patterns.Parser.pattern_item
  repeat' bind_frame

theorem missing (p : Parser) (i) : Stays p.tree p.stack p.result (patterns.Parser.missing_pattern p i) := by
  unfold patterns.Parser.missing_pattern
  repeat' first | apply hole | bind_frame

theorem negative (p : Parser) (i) :
    Stays p.tree p.stack p.result (patterns.Parser.negative_pattern p i) := by
  unfold patterns.Parser.negative_pattern
  repeat' first | apply hole | bind_frame

theorem identifier_binder (p : Parser) (text i) :
    Stays p.tree p.stack p.result (patterns.Parser.identifier_pattern p text i) := by
  unfold patterns.Parser.identifier_pattern
  repeat' first | apply bind_name | apply consume | bind_frame

theorem graced (p : Parser) (text i) :
    Stays p.tree p.stack p.result (patterns.Parser.graced_pattern p text i) := by
  unfold patterns.Parser.graced_pattern
  repeat' first | apply bind_name | apply consume | apply hole | bind_frame

theorem collecting (p : Parser) (text i) :
    Stays p.tree p.stack p.result (patterns.Parser.collecting p text i) := by
  unfold patterns.Parser.collecting
  repeat' first | apply bind_name | apply consume | apply hole | bind_frame

theorem close_pattern (p : Parser) (i j start errors) :
    Stays p.tree p.stack p.result (patterns.Parser.pattern_close p i j start errors) := by
  unfold patterns.Parser.pattern_close
  repeat' bind_frame

end RustM4.ParserRoom.Operands.Pass
