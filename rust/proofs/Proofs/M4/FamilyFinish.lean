import Proofs.M4.FamilyHeader

/-! Replace the pending head by its clause frame and schedule its
rows. The same scope stays below it, even on a recovered head. -/

namespace RustM4.ParserRoom.Registry.Pass

open Aeneas.Std katlang_kernel RustM3 parser Access.Root
open Targets.Pass (View)

open declarations

variable {p q : Parser} {t : Units}

theorem finish_head {start} (due : Due t p (.Body (.Head start)))
    (run : groups.Parser.finish_head p t start = .ok q) : At t q := by
  obtain ⟨xs,prior,h⟩ := due
  have small : start.parameters.val < Usize.max := h.tasks.1.1
  have own : start.table.val ∈ levels xs := h.tasks.1.2
  have base := h.skip rfl
  rw [groups.Parser.finish_head] at run
  dsimp only at run
  split at run
  case' isTrue =>
    obtain ⟨_,_,run⟩ := returned run
    obtain ⟨_,_,run⟩ := returned run
    obtain ⟨⟨_,_,_,_,_,_,_,_,_,_,_,_,_⟩,_,run⟩ := returned run
  all_goals
    obtain ⟨r,_,run⟩ := returned run
    obtain ⟨_,_,run⟩ := returned run
    obtain ⟨⟨_,u⟩,scan,run⟩ := returned run
    obtain ⟨⟨_,v⟩,marker,run⟩ := returned run
    obtain ⟨stack,first⟩ := signature (p := {p with input := r}) base scan
    obtain ⟨tree,frames,tables⟩ := output_marker marker
    have mid : Checked t v xs := by rw [Checked,tree,tables];exact first
    obtain ⟨_,_,run⟩ := returned run
    obtain ⟨_,_,run⟩ := returned run
    obtain ⟨⟨r',_⟩,_,run⟩ := returned run
    obtain ⟨⟨j,w⟩,find,run⟩ := returned run
    obtain ⟨after,updated,live⟩ := find_family (p := {v with input := r'}) mid own find
    obtain ⟨⟨y,_⟩,fresh,run⟩ := returned run
    have same : y.tree = w.tree ∧ y.stack = w.stack ∧
        y.declarations.tables = w.declarations.tables := by
      split at fresh
      · cases Result.ok_injective fresh;exact ⟨rfl,rfl,rfl⟩
      obtain ⟨⟨_,_⟩,edit,fresh⟩ := returned fresh
      obtain ⟨⟨⟨_,_⟩,_⟩,_,fresh⟩ := returned fresh
      cases Result.ok_injective fresh
      exact ⟨rfl,rfl,family_mut edit _⟩
    obtain ⟨⟨_,_⟩,make,run⟩ := returned run
    obtain ⟨z,plan,run⟩ := returned run
    have ready : At t z := by
      rw [Parser.body] at plan
      obtain ⟨_,push,plan⟩ := returned plan
      cases Result.ok_injective plan
      have m : Machine.Pending y.stack xs := by
        change w.stack = v.stack at after
        change u.stack = p.stack at stack
        rw [same.2.1,after,frames,stack]
        exact prior
      rw [same.1] at make
      refine ⟨_,Targets.pushed m push,?_⟩
      simp only [same.2.2]
      exact ⟨updated.slots,⟨⟨small,live⟩,updated.tasks⟩,bundle make updated.written⟩
    exact expr z _ q run ready

end RustM4.ParserRoom.Registry.Pass
