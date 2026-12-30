import Proofs.M4.AssignmentRepair
import Proofs.M4.OperandPatterns

/-! Repaired patterns and newly interned groups preserve the
operand tables and the current value register. -/

namespace RustM4.ParserRoom.Operands.Pass

open Aeneas.Std katlang_kernel RustM3 parser Access.Root
open Targets.Pass (View)

open declarations

theorem find_family (p : Parser) (start) :
    Stays p.tree p.stack p.result (groups.Parser.find_family p start) := by
  intro q run
  rw [groups.Parser.find_family] at run
  obtain ⟨⟨entry,_⟩,_,run⟩ := returned run
  simp only [Aeneas.Std.uncurry] at run
  cases h : entry.group <;> rw [h] at run
  · obtain ⟨_,_,run⟩ := returned run
    obtain ⟨_,_,run⟩ := returned run
    obtain ⟨_,_,run⟩ := returned run
    obtain ⟨⟨_,_⟩,_,run⟩ := returned run
    obtain ⟨_,_,run⟩ := returned run
    cases Result.ok_injective run
    apply keep
    exact Change.same rfl rfl rfl
  cases Result.ok_injective run
  exact Moves.refl _ _ _

private theorem result_signature {p q : Parser} {text root pos facts}
    (run : signatures.Parser.signature p text root pos = .ok (facts,q)) : q.result = p.result := by
  rw [signatures.Parser.signature] at run
  obtain ⟨_,_,run⟩ := returned run
  obtain ⟨_,_,run⟩ := returned run
  obtain ⟨⟨_,_,_,_,_,_,_⟩,_,run⟩ := returned run
  obtain ⟨_,_,run⟩ := returned run
  split at run
  · split at run
    · obtain ⟨_,_,run⟩ := returned run
      obtain ⟨⟨_,_,_,_,_,_⟩,_,run⟩ := returned run
      cases Result.ok_injective run
      rfl
    cases Result.ok_injective run
    rfl
  cases Result.ok_injective run
  rfl

theorem output_marker (p : Parser) (pos clause) :
    Stays p.tree p.stack p.result (declarations.Parser.output_marker p pos clause) := by
  unfold declarations.Parser.output_marker
  repeat' frame_step

theorem signature (p : Parser) (text root pos) :
    Stays p.tree p.stack p.result (signatures.Parser.signature p text root pos) := by
  rintro ⟨_,q⟩ call
  have stable : Targets.Repair.Stable (Change p.tree) := fun h step => h.trans (rebind step)
  obtain ⟨kept,same⟩ := Targets.Repair.signature stable (Change.refl _) call
  change Moves p.tree p.stack p.result q.tree q.stack q.result
  rw [same,result_signature call]
  exact keep kept _ _

set_option maxHeartbeats 960000 in
theorem finish_head (p : Parser) (text start) :
    Stays p.tree p.stack p.result (groups.Parser.finish_head p text start) := by
  unfold groups.Parser.finish_head
  repeat' first | apply signature | apply output_marker | apply find_family | frame_step

theorem begin_head (p : Parser) (table pos first close pub) :
    Stays p.tree p.stack p.result (groups.Parser.begin_head p table pos first close pub) := by
  unfold groups.Parser.begin_head
  repeat' first | apply pattern_item | bind_frame

theorem named (p : Parser) (text scope pub close) :
    Stays p.tree p.stack p.result (declarations.Parser.named p text scope pub close) := by
  rw [declarations.Parser.named.eq_def]
  repeat' first | apply begin_head | apply output_marker | frame_step

theorem reserved_literal (p : Parser) (stop) :
    Stays p.tree p.stack p.result (declarations.Parser.reserved_literal p stop) := by
  unfold declarations.Parser.reserved_literal
  repeat' frame_step

end RustM4.ParserRoom.Operands.Pass
