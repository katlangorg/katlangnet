import Proofs.M4.PatternSlotItems

/-! Entering an inner list allocates its address before queuing
the closer. All callbacks between them preserve the address. -/

namespace RustM4.ParserRoom.PatternSlots.Claims.Pass

open Aeneas.Std katlang_kernel RustM3 parser Access.Root
open Targets.Pass (View)

theorem atom (p : Parser) (text i) : Balanced p.tree p.stack (patterns.Parser.atom p text i) := by
  intro q run
  rw [patterns.Parser.atom] at run
  obtain ⟨t,_,run⟩ := returned run
  cases kind : t.kind <;> rw [kind] at run
  case Identifier => exact bind_identifier _ _ _ _ run
  case Star => exact collecting _ _ _ _ run
  case Tilde => exact graced _ _ _ _ run
  case Minus => exact negative _ _ _ run
  case Number =>
    obtain ⟨⟨_,_⟩,_,run⟩ := returned run
    obtain ⟨_,value,run⟩ := returned run
    obtain ⟨_,push,run⟩ := returned run
    cases Result.ok_injective run
    have slot := numeral value p.tree.patterns.val.length
    have result := inserted push slot.1
    rw [slot.2] at result
    exact result.flow _
  case KeywordTrue | KeywordFalse =>
    obtain ⟨⟨_,_⟩,_,run⟩ := returned run
    obtain ⟨_,_,run⟩ := returned run
    obtain ⟨_,push,run⟩ := returned run
    cases Result.ok_injective run
    exact (inserted push trivial).flow _
  case StringLiteral =>
    obtain ⟨⟨_,_⟩,_,run⟩ := returned run
    cases k : t.payload <;> rw [k] at run
    · simp at run
    · simp at run
    obtain ⟨_,push,run⟩ := returned run
    cases Result.ok_injective run
    exact (inserted push trivial).flow _
  case LParen | LBracket =>
    obtain ⟨⟨_,r⟩,_,run⟩ := returned run
    obtain ⟨⟨j,a⟩,fresh,run⟩ := returned run
    obtain ⟨_,_,run⟩ := returned run
    obtain ⟨u,push,run⟩ := returned run
    have inside := (PatternSlots.parameters fresh).2
    have mid : Funded p.tree p.stack u.tree u.stack := by
      rw [patterns.Parser.schedule_pattern] at push
      obtain ⟨_,send,push⟩ := returned push
      cases Result.ok_injective push
      exact Stage.allocate fresh (Stage.push send inside)
    obtain ⟨_,_,run⟩ := returned run
    obtain ⟨close,_,run⟩ := returned run
    cases close
    · exact mid.trans (pattern_item _ _ _ run)
    cases Result.ok_injective run
    exact mid
  all_goals exact missing _ _ _ run

theorem dispatch (p : Parser) (text task)
    (ok : Saved p.tree.patterns.val.length (.Pattern task)) :
    Spending p.tree p.stack (held (.Pattern task)) (patterns.Parser.parse_pattern p text task) := by
  rw [patterns.Parser.parse_pattern.eq_def]
  cases task with
  | Atom i =>
    intro q run
    obtain ⟨⟨beginning,r⟩,_,run⟩ := returned run
    cases beginning
    · cases Result.ok_injective run;exact Stage.refl _ _
    obtain ⟨s,push,run⟩ := returned run
    have more : Funded p.tree p.stack p.tree s := Stage.push push trivial
    exact more.trans (atom {p with input := r,stack := s} text i _ run)
  | More => repeat' first | apply pattern_item | claim_step
  | Meta => repeat' claim_step
  | Close => exact close_pattern _ _ _ _ _ ok

end RustM4.ParserRoom.PatternSlots.Claims.Pass

namespace RustM4.ParserRoom.PatternSlots.Pass

open Aeneas.Std katlang_kernel RustM3 parser Access.Root

theorem atom (p : Parser) (text i) : Stays p.tree p.stack (patterns.Parser.atom p text i) :=
  fun q get => (Claims.Pass.atom p text i q get).toFlow

theorem dispatch (p : Parser) (text task)
    (ok : Saved p.tree.patterns.val.length (.Pattern task)) :
    Stays p.tree p.stack (patterns.Parser.parse_pattern p text task) :=
  fun q get => (Claims.Pass.dispatch p text task ok q get).toFlow

end RustM4.ParserRoom.PatternSlots.Pass
