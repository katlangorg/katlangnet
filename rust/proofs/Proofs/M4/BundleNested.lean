import Proofs.M4.BundleItems

/-! A nested pattern can leave an exit frame on the parser stack. -/

namespace RustM4.ParserRoom.Bundles.Pass

open Aeneas.Std katlang_kernel RustM3 parser Access.Root
open Targets.Pass (View)

set_option maxHeartbeats 960000 in
theorem atom (p : Parser) (text i) : Balanced p.tree p.stack (patterns.Parser.atom p text i) := by
  unfold patterns.Parser.atom
  repeat' first | apply missing | apply identifier_binder | apply negative | apply collecting
                | apply graced | apply pattern_item | item_step

theorem patterns (p : Parser) (text task) :
    Balanced p.tree p.stack (patterns.Parser.parse_pattern p text task) := by
  rw [patterns.Parser.parse_pattern.eq_def]
  cases task with
  | Atom i =>
    intro q run
    obtain ⟨⟨beginning,r⟩,_,run⟩ := returned run
    cases beginning
    · cases Result.ok_injective run;exact Step.refl _ _
    obtain ⟨s,push,run⟩ := returned run
    exact Step.trans (Bundles.push _ push) (atom {p with input := r,stack := s} text i _ run)
  | More => repeat' first | apply pattern_item | item_step
  | Meta => repeat' item_step
  | Close => apply close_pattern

end RustM4.ParserRoom.Bundles.Pass
