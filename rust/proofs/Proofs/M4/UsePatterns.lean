import Proofs.M4.UseFlow

/-! Patterns can change the written signature. They cannot acquire
an expression result or change any saved row. -/

namespace RustM4.ParserRoom.Uses.Pass

open Aeneas.Std katlang_kernel RustM3 parser Access.Root
open Targets.Pass (View)

theorem pattern_vector {a s} : Stays a s (raw.Tree.parameters a) := by
  rintro ⟨_,_⟩ call
  rw [raw.Tree.parameters] at call
  obtain ⟨_,_,call⟩ := returned call
  cases Result.ok_injective call
  apply keep
  apply Quiet.same <;> rfl

theorem push_pattern {a s i x} : Stays a s (raw.Tree.push_pattern a i x) := by
  intro b call
  rw [raw.Tree.push_pattern] at call
  obtain ⟨⟨_,_⟩,_,call⟩ := returned call
  obtain ⟨⟨o,_⟩,_,call⟩ := returned call
  cases o
  · simp at call
  obtain ⟨_,_,call⟩ := returned call
  cases Result.ok_injective call
  apply keep
  apply Quiet.same <;> rfl

theorem rebind {a b i j x} (call : raw.Tree.rebind a i j x = .ok b) : Quiet a b := by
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
  apply Quiet.same <;> rfl

theorem rebind_pattern {a s i j x} : Stays a s (raw.Tree.rebind a i j x) :=
  onTree fun get => rebind get

theorem schedule (p : Parser) (task) :
    Stays p.tree p.stack (patterns.Parser.schedule_pattern p task) := by
  intro q get
  rw [patterns.Parser.schedule_pattern] at get
  obtain ⟨_,push,get⟩ := returned get
  cases Result.ok_injective get
  exact fun ok => ok.push push rfl rfl rfl rfl (fun _ _ => trivial)

scoped macro "binding_step" : tactic => `(tactic|
  first | apply pattern_vector | apply push_pattern | apply rebind_pattern | apply schedule | silent_step)

theorem consume (p : Parser) (kind) :
    Stays p.tree p.stack (patterns.Parser.consume_postfix p kind) := by
  unfold patterns.Parser.consume_postfix
  repeat' binding_step

theorem bind_name (p : Parser) (text i span mode) :
    Stays p.tree p.stack (patterns.Parser.binding p text i span mode) := by
  unfold patterns.Parser.binding
  repeat' binding_step

theorem hole (p : Parser) (i) : Stays p.tree p.stack (patterns.Parser.hole p i) := by
  unfold patterns.Parser.hole
  repeat' binding_step

theorem pattern_item (p : Parser) (i) :
    Stays p.tree p.stack (patterns.Parser.pattern_item p i) := by
  unfold patterns.Parser.pattern_item
  repeat' binding_step

theorem missing (p : Parser) (i) : Stays p.tree p.stack (patterns.Parser.missing_pattern p i) := by
  unfold patterns.Parser.missing_pattern
  repeat' first | apply hole | binding_step

theorem negative (p : Parser) (i) :
    Stays p.tree p.stack (patterns.Parser.negative_pattern p i) := by
  unfold patterns.Parser.negative_pattern
  repeat' first | apply hole | binding_step

theorem identifier_binder (p : Parser) (text i) :
    Stays p.tree p.stack (patterns.Parser.identifier_pattern p text i) := by
  unfold patterns.Parser.identifier_pattern
  repeat' first | apply bind_name | apply consume | binding_step

theorem graced (p : Parser) (text i) :
    Stays p.tree p.stack (patterns.Parser.graced_pattern p text i) := by
  unfold patterns.Parser.graced_pattern
  repeat' first | apply bind_name | apply consume | apply hole | binding_step

theorem collecting (p : Parser) (text i) :
    Stays p.tree p.stack (patterns.Parser.collecting p text i) := by
  unfold patterns.Parser.collecting
  repeat' first | apply bind_name | apply consume | apply hole | binding_step

theorem close_pattern (p : Parser) (i j start errors) :
    Stays p.tree p.stack (patterns.Parser.pattern_close p i j start errors) := by
  unfold patterns.Parser.pattern_close
  repeat' binding_step

end RustM4.ParserRoom.Uses.Pass
