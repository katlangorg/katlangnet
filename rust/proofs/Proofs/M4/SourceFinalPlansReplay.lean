import Proofs.M4.SourceFinalPlansKept

/-! The replay can replace an answer that is already in its slot. It adds
none. Every proof about the functions of the replay stays in this file. -/

namespace RustM4.Configured.SourceFinalPlans

open Aeneas.Std katlang_kernel SourceSealing.Runs
open Access.Root (Returns returns_admissible frame_at)
open scoped Access.Root

variable {c d : signature.Selection} {g h : graph.Graph}

local macro "replay_step" : tactic => `(tactic| first
  | (apply finished; exact .same rfl rfl rfl rfl)
  | run_step)

/-- Listing the cells returns the same system. -/
private theorem cells_kept (absent : signature.Answer) : ∀ it (y : signature.System) vs ws b,
    Returns (fun x => x.1 = y) (signature.replay.resolve_loop0 it y vs ws b absent) := by
  apply signature.replay.resolve_loop0.fixpoint_induct absent
    (motive := fun loop => ∀ it (y : signature.System) vs ws b, Returns (fun x => x.1 = y) (loop it y vs ws b))
  · frame_admissible
  · intro loop ih it y vs ws b v run
    obtain ⟨⟨o,it1⟩,_,run⟩ := returned run
    cases o with
    | none => cases Result.ok_injective run; rfl
    | some p =>
      obtain ⟨_,_,run⟩ := returned run
      obtain ⟨⟨y1,b1⟩,lifts,run⟩ := returned run
      have same : y1 = y := by
        split at lifts
        · obtain ⟨_,_,lifts⟩ := returned lifts
          cases Result.ok_injective lifts
          rfl
        · cases Result.ok_injective lifts
          rfl
      obtain ⟨_,_,run⟩ := returned run
      obtain ⟨_,_,run⟩ := returned run
      obtain ⟨_,_,run⟩ := returned run
      exact (ih _ _ _ _ _ v run).trans same

private theorem publish_loop_kept (g : graph.Graph) : ∀ it c,
    Tells Kept c (signature.replay.Replay.publish_loop it g c) := by
  apply signature.replay.Replay.publish_loop.fixpoint_induct g
    (motive := fun loop => ∀ it c, Tells Kept c (loop it c))
  · frame_admissible
  · intro loop ih it c v run
    obtain ⟨⟨o,it1⟩,_,run⟩ := returned run
    cases o with
    | none => cases Result.ok_injective run; exact .same rfl rfl rfl rfl
    | some p =>
      obtain ⟨⟨s,back⟩,one,run⟩ := returned run
      obtain ⟨⟨o,fill⟩,two,run⟩ := returned run
      have size := slot_ran one two
      have onward : ∀ x, loop it1 {c with answers := back (fill x)} = .ok v → Kept c v := by
        intro x run
        have next := ih _ _ v run
        refine Kept.trans ?_ next
        exact ⟨.refl _,size _,rfl⟩
      rcases o with _|(_|a)
      · exact onward _ run
      · exact onward _ run
      · obtain ⟨_,_,run⟩ := returned run
        obtain ⟨_,_,run⟩ := returned run
        dsimp only at run
        split at run <;> exact onward _ run

private theorem publish_kept (r g c) : Tells Kept c (signature.replay.Replay.publish r g c) := by
  unfold signature.replay.Replay.publish
  repeat' first | apply publish_loop_kept | replay_step

/-- The replay as a whole. -/
theorem resolve_kept (g s t c m) : Tells Kept c (signature.replay.resolve g s t c m) := by
  have listed : ∀ {β : Type} [Leaves β] {it vs ws b absent}
      {next : signature.System × alloc.vec.Vec Bool × alloc.vec.Vec signature.Answer × Bool → Result β},
      (∀ z, Tells Kept c (next (c.system,z))) →
      Tells Kept c (Aeneas.Std.bind (signature.replay.resolve_loop0 it c.system vs ws b absent) next) := by
    intro β _ it vs ws b absent next h v run
    obtain ⟨⟨y,z⟩,go,last⟩ := returned run
    have same : y = c.system := cells_kept _ _ _ _ _ _ _ go
    subst same
    exact h z v last
  have sent : ∀ r g i j, Tells Kept c (signature.replay.Replay.publish r g {c with forms := i,cycles := j}) :=
    fun r g i j => moved (d := {c with forms := i,cycles := j}) (.same rfl rfl rfl rfl) (publish_kept _ _ _)
  unfold signature.replay.resolve
  repeat' first | (apply listed; intro z) | apply sent | replay_step

end RustM4.Configured.SourceFinalPlans
