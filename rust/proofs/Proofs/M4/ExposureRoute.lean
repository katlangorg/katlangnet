import Proofs.M4.RegionFlags
import Proofs.M4.Necessary
import Proofs.M4.SavedFlow

namespace RustM4.Access

open Aeneas.Std katlang_kernel RustM2

variable {g : graph.Graph} {s : scope.Scopes} {f : Flow} {scopeFacts : «structure».Facts}
variable {u : overlay.Map} {choice : Bool} {root : Option graph.Instance}
variable {m t : budget.Meter} {e : exposure.Exposure}

def emptyExposure : exposure.Exposure :=
  ⟨false,alloc.vec.Vec.new _,alloc.vec.Vec.new _,none,⟨alloc.vec.Vec.new _⟩,alloc.vec.Vec.new _⟩

theorem withheld (bad : choice = false ∨ m.failure ≠ none) :
    exposure.derive g s scopeFacts u root choice m = .ok (emptyExposure,m) := by
  cases choice
  · simp [exposure.derive,exposure.Exposure.withheld,exposure.levels.Levels.empty,emptyExposure]
  have no := bad.resolve_left (by simp)
  cases eq : m.failure with
  | none => exact (no eq).elim
  | some _ =>
    simp [exposure.derive,eq,exposure.Exposure.withheld,exposure.levels.Levels.empty,emptyExposure]

structure Derives (g : graph.Graph) (s : scope.Scopes) (facts : «structure».Facts)
    (u : overlay.Map) (root : Option graph.Instance) (m : budget.Meter)
    (e : exposure.Exposure) (t : budget.Meter) : Prop where
  clean : m.failure = none
  clear : t.failure = none
  flags : Flags s g e
  actual : ∃ new start final,
    exposure.Flow.new g s m = .ok new ∧
    exposure.collect.Flow.collect new g s facts u root = .ok start ∧
    exposure.settle.Flow.solve start = .ok final ∧
    exposure.settle.Flow.classify final g = .ok e.members ∧
    exposure.rows.Flow.row_inputs final g root = .ok e.rows ∧
    final.levels = e.levels ∧ final.clock = t

theorem derived (run : exposure.derive g s scopeFacts u root choice m = .ok (e,t))
    (published : e.complete = true) :
    choice = true ∧ Derives g s scopeFacts u root m e t := by
  have live : ¬(choice = false ∨ m.failure ≠ none) := by
    intro bad
    rw [withheld bad] at run
    cases Result.ok_injective run
    cases published
  have yes : choice = true := by cases choice <;> simp_all
  have clean : m.failure = none := by by_contra error;exact live (.inr error)
  simp [exposure.derive,yes,clean] at run
  obtain ⟨initial,created,run⟩ := returned run
  obtain ⟨start,collected,run⟩ := returned run
  obtain ⟨last,solved,run⟩ := returned run
  obtain ⟨members,emitted,run⟩ := returned run
  obtain ⟨rows,row,run⟩ := returned run
  cases final : last.clock.failure with
  | some _ =>
    simp [final,exposure.Exposure.withheld,exposure.levels.Levels.empty] at run
    obtain ⟨rfl,rfl⟩ := run
    cases published
  | none =>
    simp [final] at run
    obtain ⟨b,empty,run⟩ := returned run
    have eq := flags_empty s b empty
    split at run
    · rename_i yesB
      have blank := eq.mp yesB
      obtain ⟨rfl,rfl⟩ := Result.ok_injective run
      exact ⟨yes,clean,final,by simp [Flags,blank],initial,start,last,created,collected,
        solved,emitted,row,rfl,rfl⟩
    rename_i noB
    have active := mt eq.mpr noB
    obtain ⟨marks,done,run⟩ := returned run
    rw [exposure.provisional,core.slice.Slice.iter,bind_ok] at done
    have head : Rest ⟨alloc.vec.Vec.deref g.members,0⟩ g.members.val := by simp [Rest]
    obtain ⟨xs,total,all⟩ := flag_loop (s := s) (v := alloc.vec.Vec.new _) (z := marks)
      head (by simp) done
    obtain ⟨⟨saved,after⟩,kept,run⟩ := returned run
    obtain ⟨levels,clock⟩ := Saved.save kept
    obtain ⟨rfl,rfl⟩ := Result.ok_injective run
    exact ⟨yes,clean,by rwa [clock],by simpa [Flags,active,total] using all,
      initial,start,last,created,collected,solved,emitted,row,levels.symm,clock.symm⟩

end RustM4.Access
