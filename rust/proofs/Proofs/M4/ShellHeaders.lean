import Proofs.M4.ShellMembers
import Proofs.M4.ShellPatterns

/-! No head operation puts a holder in the set of regular addresses.
The signature repair proof applies to any invariant preserved by rebind. -/

namespace RustM4.ParserRoom.Shells.Pass

open Aeneas.Std katlang_kernel RustM3 parser Access.Root
open Targets.Pass (View)

open declarations

theorem output_marker (p : Parser) (pos clause) :
    Stays p.tree p.stack (declarations.Parser.output_marker p pos clause) := by
  unfold declarations.Parser.output_marker
  repeat' shell_step

theorem signature (p : Parser) (text root pos) :
    Stays p.tree p.stack (signatures.Parser.signature p text root pos) := by
  rintro ⟨_,q⟩ call
  have stable : Targets.Repair.Stable (Advance p.tree) := fun h step => h.trans (.rebind step)
  obtain ⟨kept,same⟩ := Targets.Repair.signature stable (Advance.refl _) call
  change Moves p.tree p.stack q.tree q.stack
  rw [same]
  exact kept.moves _

set_option maxHeartbeats 960000 in
theorem finish_head (p : Parser) (text start) :
    Stays p.tree p.stack (groups.Parser.finish_head p text start) := by
  unfold groups.Parser.finish_head
  repeat' first | apply signature | apply output_marker | apply find_family | shell_step

theorem begin_head (p : Parser) (table pos first close pub) :
    Stays p.tree p.stack (groups.Parser.begin_head p table pos first close pub) := by
  unfold groups.Parser.begin_head
  repeat' first | apply pattern_item | pattern_step

theorem named (p : Parser) (text scope pub close) :
    Stays p.tree p.stack (declarations.Parser.named p text scope pub close) := by
  rw [declarations.Parser.named.eq_def]
  repeat' first | apply begin_head | apply output_marker | shell_step

theorem reserved_literal (p : Parser) (stop) :
    Stays p.tree p.stack (declarations.Parser.reserved_literal p stop) := by
  unfold declarations.Parser.reserved_literal
  repeat' shell_step

end RustM4.ParserRoom.Shells.Pass
