import Proofs.M4.FamilyRules

/-! A recursive pattern operation can change spelling recovery and
its destination without entering a clause family. -/

namespace RustM4.ParserRoom.Registry.Pass

open Aeneas.Std katlang_kernel RustM3 parser Access.Root
open Targets.Pass (View)

theorem pattern_vector {a ts s} : Stays a ts s (raw.Tree.parameters a) := by
  rintro ⟨_,_⟩ call
  rw [raw.Tree.parameters] at call
  obtain ⟨_,_,call⟩ := returned call
  cases Result.ok_injective call
  intro t ok
  exact ok.keep (by apply Keeps.same <;> rfl)

theorem push_pattern {a ts s i x} : Stays a ts s (raw.Tree.push_pattern a i x) := by
  intro b call
  rw [raw.Tree.push_pattern] at call
  obtain ⟨⟨_,_⟩,_,call⟩ := returned call
  obtain ⟨⟨o,_⟩,_,call⟩ := returned call
  cases o
  · simp at call
  obtain ⟨_,_,call⟩ := returned call
  cases Result.ok_injective call
  intro t ok
  exact ok.keep (by apply Keeps.same <;> rfl)

theorem rebind {a b i j x} (call : raw.Tree.rebind a i j x = .ok b) : Keeps a b := by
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
  apply Keeps.same <;> rfl

theorem rebind_pattern {a ts s i j x} : Stays a ts s (raw.Tree.rebind a i j x) :=
  onTree fun get => rebind get

theorem schedule (p : Parser) (task) :
    Stays p.tree p.declarations.tables.val p.stack (patterns.Parser.schedule_pattern p task) := by
  intro q get
  rw [patterns.Parser.schedule_pattern] at get
  obtain ⟨_,push,get⟩ := returned get
  cases Result.ok_injective get
  exact (fun {_} ok => ok.push push rfl fun _ => trivial)

scoped macro "registry_pattern" : tactic => `(tactic|
  first | apply pattern_vector | apply push_pattern | apply rebind_pattern | apply schedule | family_step)

theorem consume (p : Parser) (kind) :
    Stays p.tree p.declarations.tables.val p.stack (patterns.Parser.consume_postfix p kind) := by
  unfold patterns.Parser.consume_postfix
  repeat' registry_pattern

theorem bind_name (p : Parser) (text i span mode) :
    Stays p.tree p.declarations.tables.val p.stack (patterns.Parser.binding p text i span mode) := by
  unfold patterns.Parser.binding
  repeat' registry_pattern

theorem hole (p : Parser) (i) : Stays p.tree p.declarations.tables.val p.stack (patterns.Parser.hole p i) := by
  unfold patterns.Parser.hole
  repeat' registry_pattern

theorem pattern_item (p : Parser) (i) :
    Stays p.tree p.declarations.tables.val p.stack (patterns.Parser.pattern_item p i) := by
  unfold patterns.Parser.pattern_item
  repeat' registry_pattern

theorem missing (p : Parser) (i) : Stays p.tree p.declarations.tables.val p.stack (patterns.Parser.missing_pattern p i) := by
  unfold patterns.Parser.missing_pattern
  repeat' first | apply hole | registry_pattern

theorem negative (p : Parser) (i) :
    Stays p.tree p.declarations.tables.val p.stack (patterns.Parser.negative_pattern p i) := by
  unfold patterns.Parser.negative_pattern
  repeat' first | apply hole | registry_pattern

theorem identifier_binder (p : Parser) (text i) :
    Stays p.tree p.declarations.tables.val p.stack (patterns.Parser.identifier_pattern p text i) := by
  unfold patterns.Parser.identifier_pattern
  repeat' first | apply bind_name | apply consume | registry_pattern

theorem graced (p : Parser) (text i) :
    Stays p.tree p.declarations.tables.val p.stack (patterns.Parser.graced_pattern p text i) := by
  unfold patterns.Parser.graced_pattern
  repeat' first | apply bind_name | apply consume | apply hole | registry_pattern

theorem collecting (p : Parser) (text i) :
    Stays p.tree p.declarations.tables.val p.stack (patterns.Parser.collecting p text i) := by
  unfold patterns.Parser.collecting
  repeat' first | apply bind_name | apply consume | apply hole | registry_pattern

theorem close_pattern (p : Parser) (i j start errors) :
    Stays p.tree p.declarations.tables.val p.stack (patterns.Parser.pattern_close p i j start errors) := by
  unfold patterns.Parser.pattern_close
  repeat' registry_pattern

end RustM4.ParserRoom.Registry.Pass
