import Proofs.M4.FamilyPatterns

/-! Entering pattern recursion schedules only exit and pattern actions. -/

namespace RustM4.ParserRoom.Registry.Pass

open Aeneas.Std katlang_kernel RustM3 parser Access.Root
open Targets.Pass (View)

set_option maxHeartbeats 960000 in
theorem atom (p : Parser) (text i) : Stays p.tree p.declarations.tables.val p.stack (patterns.Parser.atom p text i) := by
  unfold patterns.Parser.atom
  repeat' first | apply missing | apply identifier_binder | apply negative | apply collecting
                | apply graced | apply pattern_item | registry_pattern

theorem patterns (p : Parser) (text task) :
    Stays p.tree p.declarations.tables.val p.stack (patterns.Parser.parse_pattern p text task) := by
  rw [patterns.Parser.parse_pattern.eq_def]
  cases task with
  | Atom i =>
    intro q run
    obtain ⟨⟨beginning,r⟩,_,run⟩ := returned run
    cases beginning
    · cases Result.ok_injective run;exact Flow.refl _ _ _
    obtain ⟨s,push,run⟩ := returned run
    intro t ok
    exact atom {p with input := r,stack := s} text i _ run (ok.push push rfl fun _ => trivial)
  | More => repeat' first | apply pattern_item | registry_pattern
  | Meta => repeat' registry_pattern
  | Close => apply close_pattern

end RustM4.ParserRoom.Registry.Pass
