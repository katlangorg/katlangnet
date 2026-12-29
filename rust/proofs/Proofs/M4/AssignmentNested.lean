import Proofs.M4.AssignmentPatterns

/-! Entering a nested pattern creates a new writable slot. The close
callback keeps permission on the outer vector while that slot is in use. -/

namespace RustM4.ParserRoom.Targets.Pass

open Aeneas.Std katlang_kernel RustM3 parser Access.Root

theorem atom {p q : Parser} {text i} (h : Active p.tree p.stack i)
    (run : patterns.Parser.atom p text i = .ok q) : Protected q := by
  rw [patterns.Parser.atom] at run
  obtain ⟨t,_,run⟩ := returned run
  cases kind : t.kind <;> rw [kind] at run
  case Identifier => exact (identifier_binder _ _ _ _ run h).done
  case Star => exact (collecting _ _ _ _ run h).done
  case Tilde => exact (graced _ _ _ _ run h).done
  case Minus => exact (negative _ _ _ run h).done
  case Number | KeywordTrue | KeywordFalse =>
    obtain ⟨⟨_,_⟩,_,run⟩ := returned run
    obtain ⟨_,_,run⟩ := returned run
    obtain ⟨_,push,run⟩ := returned run
    cases Result.ok_injective run
    exact (appendPattern _ _ _ _ _ push h).done
  case StringLiteral =>
    obtain ⟨⟨_,_⟩,_,run⟩ := returned run
    cases k : t.payload <;> rw [k] at run
    · simp at run
    · simp at run
    obtain ⟨_,push,run⟩ := returned run
    cases Result.ok_injective run
    exact (appendPattern _ _ _ _ _ push h).done
  case LParen | LBracket =>
    obtain ⟨⟨_,r⟩,_,run⟩ := returned run
    obtain ⟨⟨j,a⟩,fresh,run⟩ := returned run
    obtain ⟨_,_,run⟩ := returned run
    obtain ⟨_,push,run⟩ := returned run
    have next := h.nested fresh {p with input := r, tree := a} rfl rfl push
    obtain ⟨_,_,run⟩ := returned run
    obtain ⟨close,_,run⟩ := returned run
    cases close
    · exact (pattern_item _ _ _ run next).done
    cases Result.ok_injective run; exact next.done
  all_goals exact (missing _ _ _ run h).done

theorem patterns {p q : Parser} {text task} (ok : Active p.tree p.stack (destination task))
    (run : patterns.Parser.parse_pattern p text task = .ok q) : Protected q := by
  cases task with
  | Atom i =>
    rw [patterns.Parser.parse_pattern.eq_def] at run
    obtain ⟨⟨beginning,r⟩,_,run⟩ := returned run
    cases beginning
    · cases Result.ok_injective run;exact ok.done
    obtain ⟨s,push,run⟩ := returned run
    exact atom (p := {p with input := r,stack := s}) (ok.exit push) run
  | More i =>
    have step : Edits p.tree p.stack i (patterns.Parser.parse_pattern p text (.More i)) := by
      rw [patterns.Parser.parse_pattern.eq_def]
      repeat' first | apply pattern_item | edit_step
    exact (step _ run ok).done
  | Meta i pos start =>
    have step : Edits p.tree p.stack i (patterns.Parser.parse_pattern p text (.Meta i pos start)) := by
      rw [patterns.Parser.parse_pattern.eq_def]
      repeat' edit_step
    exact (step _ run ok).done
  | Close =>
    rw [patterns.Parser.parse_pattern.eq_def] at run
    exact (close_pattern _ _ _ _ _ _ run ok).done

end RustM4.ParserRoom.Targets.Pass
