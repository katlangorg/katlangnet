import Proofs.M4.MeterBind

/-! Allow one new family for a completed head. Signature
recovery can rebind patterns in place. It cannot append any. -/

namespace RustM4.ParserRoom.Meter

open Aeneas.Std katlang_kernel RustM3 parser Access.Root
open Journal (OnTape Tracked stamp)

variable {r v y : reader.Reader} {p q : Parser} {w : Driver.SourceFile}
  {a b c : raw.Tree} {s u : parser.Stack} {xs ys : List Action}
  {x : Action} {i j k : Nat} {n : raw.Node} {out : raw.Bundle}

open declarations

theorem find_family (p : Parser) (start) :
    Work p.tree p.stack 1 (groups.Parser.find_family p start) := by
  intro q run
  rw [groups.Parser.find_family] at run
  obtain ⟨⟨entry,_⟩,_,run⟩ := returned run
  simp only [Aeneas.Std.uncurry] at run
  cases h : entry.group <;> rw [h] at run
  · obtain ⟨v,push,run⟩ := returned run
    obtain ⟨_,_,run⟩ := returned run
    obtain ⟨_,_,run⟩ := returned run
    obtain ⟨⟨_,_⟩,_,run⟩ := returned run
    obtain ⟨_,_,run⟩ := returned run
    cases Result.ok_injective run
    exact (edit_groups (gs := v) (by simp [Host.pushedAny push])).flow _
  cases Result.ok_injective run
  exact (Flow.refl _ _).raise (by decide)

theorem output_marker (p : Parser) (pos clause) :
    Work p.tree p.stack 0 (declarations.Parser.output_marker p pos clause) := by
  unfold declarations.Parser.output_marker
  repeat' free_step

theorem signature (p : Parser) (text root pos) :
    Work p.tree p.stack 0 (signatures.Parser.signature p text root pos) := by
  rintro ⟨_,q⟩ call
  have stable : Targets.Repair.Stable (fun b => Spent p.tree b 0) :=
    fun h step => h.trans (rebind step)
  obtain ⟨kept,same⟩ := Targets.Repair.signature stable (Spent.refl _) call
  change Flow p.tree p.stack q.tree q.stack 0
  rw [same]
  exact kept.flow _

set_option maxHeartbeats 960000 in
theorem finish_head (p : Parser) (text start) :
    Work p.tree p.stack 302 (groups.Parser.finish_head p text start) := by
  unfold groups.Parser.finish_head
  repeat' charge_step (first
    | apply signature | apply output_marker | apply find_family | storage_step)

theorem begin_head (p : Parser) (table pos first close pub) :
    Work p.tree p.stack 317 (groups.Parser.begin_head p table pos first close pub) := by
  unfold groups.Parser.begin_head
  repeat' charge_step (first | apply pattern_item | storage_step)

theorem named (p : Parser) (text scope pub close) :
    Work p.tree p.stack 317 (declarations.Parser.named p text scope pub close) := by
  rw [declarations.Parser.named.eq_def]
  repeat' charge_step (first | apply begin_head | apply output_marker | storage_step)

theorem reserved_literal (p : Parser) (stop) :
    Work p.tree p.stack 0 (declarations.Parser.reserved_literal p stop) := by
  unfold declarations.Parser.reserved_literal
  repeat' free_step

end RustM4.ParserRoom.Meter
