import Proofs.M4.BundleFlow

/-! Actions on a pattern list change neither the bundle table nor
the two addresses held by each stored scope. -/

namespace RustM4.ParserRoom.Bundles.Pass

open Aeneas.Std katlang_kernel RustM3 parser Access.Root
open Targets.Pass (View)

theorem pattern_vector {a s} : Balanced a s (raw.Tree.parameters a) := by
  rintro ⟨_,_⟩ call
  rw [raw.Tree.parameters] at call
  obtain ⟨_,_,call⟩ := returned call
  cases Result.ok_injective call
  apply Write.flow
  exact .idle rfl le_rfl

theorem push_pattern {a s i x} : Balanced a s (raw.Tree.push_pattern a i x) := by
  intro b call
  rw [raw.Tree.push_pattern] at call
  obtain ⟨⟨_,_⟩,_,call⟩ := returned call
  obtain ⟨⟨o,_⟩,_,call⟩ := returned call
  cases o
  · simp at call
  obtain ⟨_,_,call⟩ := returned call
  cases Result.ok_injective call
  apply Write.flow
  exact .idle rfl le_rfl

theorem rebind {a b i j x} (call : raw.Tree.rebind a i j x = .ok b) : Fixed a b := by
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
  exact .idle rfl le_rfl

theorem rebind_pattern {a s i j x} : Balanced a s (raw.Tree.rebind a i j x) :=
  onTree fun get => rebind get

theorem schedule (p : Parser) (task) :
    Balanced p.tree p.stack (patterns.Parser.schedule_pattern p task) := by
  intro q get
  rw [patterns.Parser.schedule_pattern] at get
  obtain ⟨_,push,get⟩ := returned get
  cases Result.ok_injective get
  exact Bundles.push _ push

scoped macro "item_step" : tactic => `(tactic|
  first | apply pattern_vector | apply push_pattern | apply rebind_pattern | apply schedule | bundle_step)

theorem consume (p : Parser) (kind) :
    Balanced p.tree p.stack (patterns.Parser.consume_postfix p kind) := by
  unfold patterns.Parser.consume_postfix
  repeat' item_step

theorem bind_name (p : Parser) (text i span mode) :
    Balanced p.tree p.stack (patterns.Parser.binding p text i span mode) := by
  unfold patterns.Parser.binding
  repeat' item_step

theorem hole (p : Parser) (i) : Balanced p.tree p.stack (patterns.Parser.hole p i) := by
  unfold patterns.Parser.hole
  repeat' item_step

theorem pattern_item (p : Parser) (i) :
    Balanced p.tree p.stack (patterns.Parser.pattern_item p i) := by
  unfold patterns.Parser.pattern_item
  repeat' item_step

theorem missing (p : Parser) (i) : Balanced p.tree p.stack (patterns.Parser.missing_pattern p i) := by
  unfold patterns.Parser.missing_pattern
  repeat' first | apply hole | item_step

theorem negative (p : Parser) (i) :
    Balanced p.tree p.stack (patterns.Parser.negative_pattern p i) := by
  unfold patterns.Parser.negative_pattern
  repeat' first | apply hole | item_step

theorem identifier_binder (p : Parser) (text i) :
    Balanced p.tree p.stack (patterns.Parser.identifier_pattern p text i) := by
  unfold patterns.Parser.identifier_pattern
  repeat' first | apply bind_name | apply consume | item_step

theorem graced (p : Parser) (text i) :
    Balanced p.tree p.stack (patterns.Parser.graced_pattern p text i) := by
  unfold patterns.Parser.graced_pattern
  repeat' first | apply bind_name | apply consume | apply hole | item_step

theorem collecting (p : Parser) (text i) :
    Balanced p.tree p.stack (patterns.Parser.collecting p text i) := by
  unfold patterns.Parser.collecting
  repeat' first | apply bind_name | apply consume | apply hole | item_step

theorem close_pattern (p : Parser) (i j start errors) :
    Balanced p.tree p.stack (patterns.Parser.pattern_close p i j start errors) := by
  unfold patterns.Parser.pattern_close
  repeat' item_step

end RustM4.ParserRoom.Bundles.Pass
