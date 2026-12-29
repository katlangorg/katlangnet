import Proofs.M4.BlockPatterns

/-! A family starts empty. Interning a name does not claim a body.
The reservation for a property or a clause starts at allocation of
its own output rows, after marker and signature recovery. -/

namespace RustM4.ParserRoom.Blocks.Pass

open Aeneas.Std katlang_kernel RustM3 parser Access.Root
open Targets.Pass (View)
open declarations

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
    change Stable p.tree {p.tree with groups := v}
    intro xs
    refine Growth.preserved ?_ ?_ ?_
    · apply Growth.same
      · rfl
      · exact le_rfl
      exact fun _ _ h => h
    · simp [claimed,Registry.allArms,Registry.arms,Host.pushedAny push,alloc.vec.Vec.new,
        properties]
    exact fun _ _ _ => rfl
  cases Result.ok_injective run
  exact Moves.refl _ _

theorem start_rows {a : raw.Tree} {s : Stack} {k : raw.Bundle × raw.Tree → Result Parser}
    (tail : ∀ i b, raw.Tree.bundle a = .ok (i,b) → ∀ q, k (i,b) = .ok q →
      Tail a s false → Tail q.tree q.stack false) :
    Stays a s (Aeneas.Std.bind (raw.Tree.bundle a) k) := by
  intro q get
  obtain ⟨⟨_,_⟩,make,run⟩ := returned get
  exact tail _ _ make _ run

theorem reserve {p q : Parser} {step out a}
    (call : Parser.body p step = .ok q)
    (make : raw.Tree.bundle a = .ok (out,p.tree))
    (h : Tail a p.stack false) (before : consumes (.Body step) = false)
    (target : reserved p.tree (.Body step) = [out.val]) :
    Tail q.tree q.stack false := Tail.fresh make call h before target

scoped macro "start_output" : tactic => `(tactic|
  (apply start_rows
   intro i b make q run t
   obtain ⟨_,schedule,run⟩ := returned run
   exact Tail.list run (reserve schedule make t rfl rfl)))

theorem output_marker (p : Parser) (pos clause) :
    Stays p.tree p.stack (declarations.Parser.output_marker p pos clause) := by
  unfold declarations.Parser.output_marker
  repeat' silent_step

theorem signature (p : Parser) (text root pos) :
    Stays p.tree p.stack (signatures.Parser.signature p text root pos) := by
  rintro ⟨_,q⟩ call
  have stable : Targets.Repair.Stable (Stable p.tree) := fun h step => h.trans (rebind step)
  obtain ⟨kept,same⟩ := Targets.Repair.signature stable (Stable.refl _) call
  change Moves p.tree p.stack q.tree q.stack
  rw [same]
  exact keep kept _

set_option maxHeartbeats 960000 in
theorem finish_head (p : Parser) (text start) :
    Stays p.tree p.stack (groups.Parser.finish_head p text start) := by
  unfold groups.Parser.finish_head
  repeat' first | apply signature | apply output_marker | apply find_family | start_output | silent_step

theorem begin_head (p : Parser) (table pos first close pub) :
    Stays p.tree p.stack (groups.Parser.begin_head p table pos first close pub) := by
  unfold groups.Parser.begin_head
  repeat' first | apply pattern_item | binding_step

theorem named (p : Parser) (text scope pub close) :
    Stays p.tree p.stack (declarations.Parser.named p text scope pub close) := by
  rw [declarations.Parser.named.eq_def]
  repeat' first | apply begin_head | apply output_marker | start_output | silent_step

theorem reserved_literal (p : Parser) (stop) :
    Stays p.tree p.stack (declarations.Parser.reserved_literal p stop) := by
  unfold declarations.Parser.reserved_literal
  repeat' silent_step

end RustM4.ParserRoom.Blocks.Pass
