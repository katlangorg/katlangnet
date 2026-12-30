import Proofs.M4.PatternClaimWrite
import Proofs.M4.PatternClaimFlow

/-! Only the close callback can insert a pattern referring to
another list. Its saved inner address works for either delimiter
and for a missing closer on a recovery path. -/

namespace RustM4.ParserRoom.PatternSlots.Claims.Pass

open Aeneas.Std katlang_kernel RustM3 parser Access.Root
open Targets.Pass (View)

theorem pattern_vector {a s} : Balanced a s (raw.Tree.parameters a) :=
  newSlot fun call => allocated call

theorem push_pattern {a : raw.Tree} {s i x} (ok : Nested a.patterns.val.length x)
    (empty : inner x = none) : Balanced a s (raw.Tree.push_pattern a i x) :=
  onTree fun call => by
    have h := inserted call ok
    rw [empty] at h
    exact h

theorem rebind_pattern {a s i j x} : Balanced a s (raw.Tree.rebind a i j x) :=
  onTree fun call => rebound call

theorem pattern (p : Parser) (task) (good : Saved p.tree.patterns.val.length (.Pattern task))
    (empty : held (.Pattern task) = none) :
    Balanced p.tree p.stack (patterns.Parser.schedule_pattern p task) := by
  intro q get
  rw [patterns.Parser.schedule_pattern] at get
  obtain ⟨_,push,get⟩ := returned get
  cases Result.ok_injective get
  have h := Stage.push (a := p.tree) push good
  rw [empty] at h
  exact h

theorem numeral {t sign x} (call : patterns.number t sign = .ok x) (n) : Nested n x ∧ inner x = none := by
  unfold patterns.number at call
  split at call
  · simp at call
  · obtain ⟨_,_,call⟩ := returned call
    cases Result.ok_injective call
    exact ⟨trivial,rfl⟩
  simp at call

theorem number {a : raw.Tree} {s t sign} {k : raw.Pattern → Result Parser}
    (tail : ∀ x, Nested a.patterns.val.length x → inner x = none → Balanced a s (k x)) :
    Balanced a s (Aeneas.Std.bind (patterns.number t sign) k) := by
  intro q run
  obtain ⟨x,get,run⟩ := returned run
  exact tail x (numeral get _).1 (numeral get 0).2 q run

scoped macro "claim_step" : tactic => `(tactic|
  first | apply pattern_vector | (apply push_pattern <;> first | exact trivial | rfl | assumption)
        | apply rebind_pattern | (apply Pass.pattern <;> first | exact trivial | rfl)
        | (apply Pass.number; intro; intro; intro) | budget_step)

theorem consume (p : Parser) (kind) :
    Balanced p.tree p.stack (patterns.Parser.consume_postfix p kind) := by
  unfold patterns.Parser.consume_postfix
  repeat' claim_step

theorem bind_name (p : Parser) (text i span mode) :
    Balanced p.tree p.stack (patterns.Parser.binding p text i span mode) := by
  unfold patterns.Parser.binding
  repeat' claim_step

theorem hole (p : Parser) (i) : Balanced p.tree p.stack (patterns.Parser.hole p i) := by
  unfold patterns.Parser.hole
  repeat' claim_step

theorem pattern_item (p : Parser) (i) :
    Balanced p.tree p.stack (patterns.Parser.pattern_item p i) := by
  unfold patterns.Parser.pattern_item
  repeat' claim_step

theorem missing (p : Parser) (i) : Balanced p.tree p.stack (patterns.Parser.missing_pattern p i) := by
  unfold patterns.Parser.missing_pattern
  repeat' first | apply hole | claim_step

theorem negative (p : Parser) (i) :
    Balanced p.tree p.stack (patterns.Parser.negative_pattern p i) := by
  unfold patterns.Parser.negative_pattern
  repeat' first | apply hole | claim_step

theorem bind_identifier (p : Parser) (text i) :
    Balanced p.tree p.stack (patterns.Parser.identifier_pattern p text i) := by
  unfold patterns.Parser.identifier_pattern
  repeat' first | apply bind_name | apply consume | claim_step

theorem graced (p : Parser) (text i) :
    Balanced p.tree p.stack (patterns.Parser.graced_pattern p text i) := by
  unfold patterns.Parser.graced_pattern
  repeat' first | apply bind_name | apply consume | apply hole | claim_step

theorem collecting (p : Parser) (text i) :
    Balanced p.tree p.stack (patterns.Parser.collecting p text i) := by
  unfold patterns.Parser.collecting
  repeat' first | apply bind_name | apply consume | apply hole | claim_step

theorem close_pattern (p : Parser) (i j : raw.Patterns) (start errors)
    (valid : j.val < p.tree.patterns.val.length) :
    Spending p.tree p.stack (some j) (patterns.Parser.pattern_close p i j start errors) := by
  intro q run
  rw [patterns.Parser.pattern_close] at run
  obtain ⟨_,_,run⟩ := returned run
  obtain ⟨_,_,run⟩ := returned run
  obtain ⟨_,_,run⟩ := returned run
  obtain ⟨_,_,run⟩ := returned run
  obtain ⟨_,_,run⟩ := returned run
  obtain ⟨_,_,run⟩ := returned run
  obtain ⟨_,_,run⟩ := returned run
  split at run
  · obtain ⟨_,_,run⟩ := returned run
    obtain ⟨_,write,run⟩ := returned run
    cases Result.ok_injective run
    exact (inserted write valid).flow _
  obtain ⟨_,write,run⟩ := returned run
  cases Result.ok_injective run
  exact (inserted write valid).flow _

end RustM4.ParserRoom.PatternSlots.Claims.Pass

namespace RustM4.ParserRoom.PatternSlots.Pass

open Aeneas.Std katlang_kernel RustM3 parser Access.Root

theorem pattern_vector {a s} : Stays a s (raw.Tree.parameters a) :=
  fun q get => (Claims.Pass.pattern_vector q get).toFlow

theorem push_pattern {a : raw.Tree} {s i x} (ok : Nested a.patterns.val.length x) :
    Stays a s (raw.Tree.push_pattern a i x) :=
  onTree fun call => PatternSlots.append call ok

theorem rebind_pattern {a s i j x} : Stays a s (raw.Tree.rebind a i j x) :=
  fun q get => (Claims.Pass.rebind_pattern q get).toFlow

theorem pattern (p : Parser) (task) (good : Saved p.tree.patterns.val.length (.Pattern task)) :
    Stays p.tree p.stack (patterns.Parser.schedule_pattern p task) := by
  intro q get
  rw [patterns.Parser.schedule_pattern] at get
  obtain ⟨_,push,get⟩ := returned get
  cases Result.ok_injective get
  exact ⟨.refl _,fun ok => ok.push push good⟩

theorem numeral {t sign x} (call : patterns.number t sign = .ok x) (n) : Nested n x :=
  (Claims.Pass.numeral call n).1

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
    Stays p.tree p.stack (patterns.Parser.consume_postfix p kind) :=
  fun q get => (Claims.Pass.consume p kind q get).toFlow

theorem bind_name (p : Parser) (text i span mode) :
    Stays p.tree p.stack (patterns.Parser.binding p text i span mode) :=
  fun q get => (Claims.Pass.bind_name p text i span mode q get).toFlow

theorem hole (p : Parser) (i) : Stays p.tree p.stack (patterns.Parser.hole p i) :=
  fun q get => (Claims.Pass.hole p i q get).toFlow

theorem pattern_item (p : Parser) (i) :
    Stays p.tree p.stack (patterns.Parser.pattern_item p i) :=
  fun q get => (Claims.Pass.pattern_item p i q get).toFlow

theorem missing (p : Parser) (i) : Stays p.tree p.stack (patterns.Parser.missing_pattern p i) :=
  fun q get => (Claims.Pass.missing p i q get).toFlow

theorem negative (p : Parser) (i) :
    Stays p.tree p.stack (patterns.Parser.negative_pattern p i) :=
  fun q get => (Claims.Pass.negative p i q get).toFlow

theorem identifier_binder (p : Parser) (text i) :
    Stays p.tree p.stack (patterns.Parser.identifier_pattern p text i) :=
  fun q get => (Claims.Pass.bind_identifier p text i q get).toFlow

theorem graced (p : Parser) (text i) :
    Stays p.tree p.stack (patterns.Parser.graced_pattern p text i) :=
  fun q get => (Claims.Pass.graced p text i q get).toFlow

theorem collecting (p : Parser) (text i) :
    Stays p.tree p.stack (patterns.Parser.collecting p text i) :=
  fun q get => (Claims.Pass.collecting p text i q get).toFlow

theorem close_pattern (p : Parser) (i j : raw.Patterns) (start errors)
    (valid : j.val < p.tree.patterns.val.length) :
    Stays p.tree p.stack (patterns.Parser.pattern_close p i j start errors) :=
  fun q get => (Claims.Pass.close_pattern p i j start errors valid q get).toFlow

end RustM4.ParserRoom.PatternSlots.Pass
