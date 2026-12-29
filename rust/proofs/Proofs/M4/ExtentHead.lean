import Proofs.M4.ExtentPatterns

/-! A family begins with an empty group. A recovered signature
can rebind patterns. Each published head and each property obtains
its own row address after these edits. -/

namespace RustM4.ParserRoom.Extent

open Aeneas.Std katlang_kernel RustM3 parser Access.Root
open Configured.Absent (Indexed Indices)
open Meter (width reserve Protected keys key)

variable {a b c : raw.Tree} {xs ys : List Action} {x : Action} {p q : Parser}
  {i j k l : Nat} {n : raw.Node} {out : raw.Bundle} {s u : parser.Stack}
  {ks ls : List Nat}

namespace Pass

open declarations

theorem rows : Stays a s (raw.Tree.bundle a) := by
  rintro ⟨_,_⟩ call
  exact keep (bundle call).stable _

theorem find_family (p : Parser) (start) :
    Stays p.tree p.stack (groups.Parser.find_family p start) := by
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
    apply keep
    apply fixed <;> rfl
  cases Result.ok_injective run
  exact fun h => h

theorem output_marker (p : Parser) (pos clause) :
    Stays p.tree p.stack (declarations.Parser.output_marker p pos clause) := by
  unfold declarations.Parser.output_marker
  repeat' extent_step

theorem signature (p : Parser) (text root pos) :
    Stays p.tree p.stack (signatures.Parser.signature p text root pos) := by
  rintro ⟨_,q⟩ call
  have stable : Targets.Repair.Stable (Stable p.tree) := fun h step => h.trans (stable_rebind step)
  obtain ⟨kept,same⟩ := Targets.Repair.signature stable (Pays.refl _ _) call
  change Moves p.tree p.stack q.tree q.stack
  rw [same]
  exact keep kept _

set_option maxHeartbeats 960000 in
theorem finish_head (p : Parser) (text start) :
    Stays p.tree p.stack (groups.Parser.finish_head p text start) := by
  unfold groups.Parser.finish_head
  repeat' first | apply signature | apply output_marker | apply find_family | apply rows | extent_step

theorem begin_head (p : Parser) (table pos first close pub) :
    Stays p.tree p.stack (groups.Parser.begin_head p table pos first close pub) := by
  unfold groups.Parser.begin_head
  repeat' first | apply item | extent_pattern

theorem named (p : Parser) (text scope pub close) :
    Stays p.tree p.stack (declarations.Parser.named p text scope pub close) := by
  rw [declarations.Parser.named.eq_def]
  repeat' first | apply begin_head | apply output_marker | apply rows | extent_step

theorem reserved_literal (p : Parser) (stop) :
    Stays p.tree p.stack (declarations.Parser.reserved_literal p stop) := by
  unfold declarations.Parser.reserved_literal
  repeat' extent_step

end Pass

end RustM4.ParserRoom.Extent
