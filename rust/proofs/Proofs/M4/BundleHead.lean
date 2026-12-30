import Proofs.M4.BundleSchedule
import Proofs.M4.AssignmentRepair

/-! Beginning a head reserves pattern storage alone. Finishing
that head allocates the rows of the pending clause. -/

namespace RustM4.ParserRoom.Bundles.Pass

open Aeneas.Std katlang_kernel RustM3 parser Access.Root
open Targets.Pass (View)

open declarations

theorem find_family (p : Parser) (start) :
    Balanced p.tree p.stack (groups.Parser.find_family p start) := by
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
    exact Write.flow (.idle rfl le_rfl) _
  cases Result.ok_injective run
  exact Step.refl _ _

theorem signature {p q : Parser} {text root pos facts}
    (call : signatures.Parser.signature p text root pos = .ok (facts,q)) :
    Funded p.tree p.stack q.tree q.stack := by
  have stable : Targets.Repair.Stable (Fixed p.tree) := fun h step => h.trans (rebind step)
  obtain ⟨kept,same⟩ := Targets.Repair.signature stable (Write.refl _) call
  rw [same]
  exact kept.flow _

theorem output_marker (p : Parser) (pos clause) :
    Balanced p.tree p.stack (declarations.Parser.output_marker p pos clause) := by
  unfold declarations.Parser.output_marker
  repeat' bundle_step

set_option maxHeartbeats 960000 in
theorem finish_head (p : Parser) (text) (start : groups.HeadStart) :
    Balanced p.tree p.stack (groups.Parser.finish_head p text start) := by
  intro q run
  rw [groups.Parser.finish_head] at run
  split at run
  case' isTrue =>
    obtain ⟨_,_,run⟩ := returned run
    obtain ⟨_,_,run⟩ := returned run
    obtain ⟨⟨_,_,_,_,_,_,_,_,_,_,_,_,_⟩,_,run⟩ := returned run
  all_goals
    obtain ⟨_,_,run⟩ := returned run
    obtain ⟨_,_,run⟩ := returned run
    obtain ⟨⟨⟨_,_⟩,u⟩,read,run⟩ := returned run
    obtain ⟨⟨_,v⟩,mark,run⟩ := returned run
    obtain ⟨_,_,run⟩ := returned run
    obtain ⟨_,_,run⟩ := returned run
    obtain ⟨⟨_,recovered⟩,_,run⟩ := returned run
    obtain ⟨⟨_,w⟩,found,run⟩ := returned run
    obtain ⟨⟨z,_⟩,update,run⟩ := returned run
    have unchanged : Funded w.tree w.stack z.tree z.stack := by
      cases recovered
      · obtain ⟨⟨_,_⟩,_,update⟩ := returned update
        obtain ⟨⟨⟨_,_⟩,_⟩,_,update⟩ := returned update
        cases Result.ok_injective update
        exact Step.refl _ _
      cases Result.ok_injective update
      exact Step.refl _ _
    obtain ⟨⟨_,t⟩,create,run⟩ := returned run
    obtain ⟨next,queue,run⟩ := returned run
    have first := signature read
    have second : Funded u.tree u.stack v.tree v.stack := output_marker _ _ _ _ mark
    have third : Funded v.tree v.stack w.tree w.stack := find_family _ _ _ found
    have rest := (second.trans third).trans unchanged
    have scheduled : Funded z.tree z.stack next.tree next.stack := allocate create (queued queue)
    exact ((first.trans rest).trans scheduled).trans (expr next _ q run)

theorem begin_head (p : Parser) (table pos first close pub) :
    Balanced p.tree p.stack (groups.Parser.begin_head p table pos first close pub) := by
  intro q run
  rw [groups.Parser.begin_head] at run
  obtain ⟨⟨i,t⟩,create,run⟩ := returned run
  obtain ⟨_,_,run⟩ := returned run
  obtain ⟨_,_,run⟩ := returned run
  obtain ⟨u,queue,run⟩ := returned run
  have mid : Funded p.tree p.stack u.tree u.stack :=
    Step.trans (pattern_vector (a := p.tree) (s := p.stack) (i,t) create) (queued queue)
  obtain ⟨_,_,run⟩ := returned run
  split at run
  · cases Result.ok_injective run; exact mid
  exact mid.trans (pattern_item _ _ _ run)

theorem named (p : Parser) (text scope pub close) :
    Balanced p.tree p.stack (declarations.Parser.named p text scope pub close) := by
  intro q run
  rw [declarations.Parser.named] at run
  obtain ⟨u,move,run⟩ := returned run
  have start : Funded p.tree p.stack u.tree u.stack := by
    cases pub
    · cases Result.ok_injective move; exact Step.refl _ _
    obtain ⟨_,_,move⟩ := returned move
    cases Result.ok_injective move
    exact Step.refl _ _
  iterate 11 obtain ⟨_,_,run⟩ := returned run
  cases close
  case some =>
    have next := begin_head _ _ _ _ _ _ _ run
    exact start.trans next
  obtain ⟨⟨_,v⟩,mark,run⟩ := returned run
  obtain ⟨_,_,run⟩ := returned run
  obtain ⟨⟨_,_⟩,create,run⟩ := returned run
  obtain ⟨w,queue,run⟩ := returned run
  have marked : Funded u.tree u.stack v.tree v.stack := output_marker _ _ _ _ mark
  have reserve : Funded v.tree v.stack w.tree w.stack := allocate create (queued queue)
  exact ((start.trans marked).trans reserve).trans (expr w _ _ run)

theorem reserved_literal (p : Parser) (stop) :
    Balanced p.tree p.stack (declarations.Parser.reserved_literal p stop) := by
  unfold declarations.Parser.reserved_literal
  repeat' bundle_step

end RustM4.ParserRoom.Bundles.Pass
