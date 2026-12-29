import Proofs.M4.ShellPatterns

/-! Entering pattern recursion schedules only exit and pattern actions. -/

namespace RustM4.ParserRoom.Shells.Pass

open Aeneas.Std katlang_kernel RustM3 parser Access.Root
open Targets.Pass (View)

set_option maxHeartbeats 960000 in
theorem atom (p : Parser) (text i) : Stays p.tree p.stack (patterns.Parser.atom p text i) := by
  unfold patterns.Parser.atom
  repeat' first | apply missing | apply identifier_binder | apply negative | apply collecting
                | apply graced | apply pattern_item | pattern_step

theorem patterns (p : Parser) (text task) :
    Stays p.tree p.stack (patterns.Parser.parse_pattern p text task) := by
  rw [patterns.Parser.parse_pattern.eq_def]
  cases task with
  | Atom i =>
    intro q run
    obtain ⟨⟨beginning,r⟩,_,run⟩ := returned run
    cases beginning
    · cases Result.ok_injective run;exact Moves.refl _ _
    obtain ⟨s,push,run⟩ := returned run
    exact Moves.trans (Moves.push _ push trivial)
      (atom {p with input := r,stack := s} text i _ run)
  | More => repeat' first | apply pattern_item | pattern_step
  | Meta => repeat' pattern_step
  | Close => apply close_pattern

end RustM4.ParserRoom.Shells.Pass
