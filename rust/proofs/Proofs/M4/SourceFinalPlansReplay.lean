import Proofs.M4.SourceFinalPlansKept
import Proofs.M4.SourceChoosingZones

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

open RustM2 SourceChoosing

/-- Only confirmed replacements may change an answer. The comparison
reads the original slots. The subsequent writes leave the unread
suffix equal to that original table. -/
structure Published (g : graph.Graph) (c d : signature.Selection) : Prop where
  frame : d = {c with answers := d.answers}
  size : d.answers.val.length = c.answers.val.length
  preserve : ∀ P : Option signature.Answer → Prop, (∀ a ∈ c.answers.val, P a) →
    (∀ a b, P (some a) → signature.shapes.same g a b = .ok true → P (some b)) →
    ∀ a ∈ d.answers.val, P a

private theorem Published.refl (g c) : Published g c c := ⟨rfl,rfl,fun _ old _ => old⟩

set_option maxHeartbeats 1500000 in
private theorem publish_loop {g : graph.Graph} (original : signature.Selection) :
    ∀ (xs : List signature.Answer) (it : Cursor signature.Answer) (c d : signature.Selection),
      Rest it.iter xs → it.count.val + xs.length ≤ Usize.max →
      (∀ j, it.count.val ≤ j → c.answers.val[j]? = original.answers.val[j]?) →
      signature.replay.Replay.differing_loop it g original = .ok none →
      signature.replay.Replay.publish_loop it c = .ok d → Published g c d := by
  intro xs
  induction xs with
  | nil =>
    intro it c d rest _ _ _ run
    rw [signature.replay.Replay.publish_loop.eq_def,last rest,bind_ok] at run
    cases Result.ok_injective run
    exact .refl _ _
  | cons x xs ih =>
    intro it c d rest room suffix check run
    obtain ⟨j,turn,tail,count⟩ := advance rest room
    simp only [List.length_cons] at room
    rw [signature.replay.Replay.differing_loop.eq_def,turn,bind_ok] at check
    rw [signature.replay.Replay.publish_loop.eq_def,turn,bind_ok] at run
    simp only [uncurry_apply_pair,deref_val,RustM4.fetch,bind_ok,← suffix _ le_rfl] at check
    have checked : signature.replay.Replay.differing_loop j g original = .ok none ∧
        ∀ a, c.answers.val[it.count.val]? = some (some a) → signature.shapes.same g a x = .ok true := by
      cases read : c.answers.val[it.count.val]? with
      | none => rw [read] at check; exact ⟨check,by simp⟩
      | some o =>
        rw [read] at check
        cases o with
        | none => exact ⟨check,by simp⟩
        | some a =>
          obtain ⟨b,compare,check⟩ := returned check
          cases b with
          | false => cases Result.ok_injective check
          | true => exact ⟨check,by simpa using compare⟩
    have next := fun z => ih j z d tail (by omega)
    have unchanged : signature.replay.Replay.publish_loop j c = .ok d → Published g c d :=
      next c (fun k hk => suffix k (by omega)) checked.1
    simp only [uncurry_apply_pair] at run
    split at run
    swap
    · exact unchanged run
    simp only [lift,alloc.vec.Vec.deref_mut,bind_ok,uncurry_apply_pair,held] at run
    cases read : c.answers.val[it.count.val]? with
    | none =>
      rw [read] at run
      simp only [RustM3.Slots.untouched] at run
      exact unchanged run
    | some slot =>
      rw [read] at run
      have write : ∀ v : Option signature.Answer,
          (∀ P : Option signature.Answer → Prop, (∀ a ∈ c.answers.val, P a) →
            (∀ a b, P (some a) → signature.shapes.same g a b = .ok true → P (some b)) → P v) →
          signature.replay.Replay.publish_loop j {c with answers := RustM3.write c.answers it.count v} =
            .ok d → Published g c d := by
        intro v valid go
        have later := next {c with answers := RustM3.write c.answers it.count v} (by
          intro k hk
          simp only [RustM3.write_val,List.getElem?_set_ne (show it.count.val ≠ k by omega)]
          exact suffix k (by omega)) checked.1 go
        refine ⟨later.frame,later.size.trans (edited_size _ _ _),?_⟩
        intro P old step
        exact later.preserve P (written_all old (valid P old step)) step
      cases slot with
      | none => exact write none (fun _ old _ => old _ (List.mem_of_getElem? read)) run
      | some a => exact write (some x) (fun _ old step =>
          step a x (old _ (List.mem_of_getElem? read)) (checked.2 _ read)) run

theorem publication {r g c d m u}
    (call : signature.replay.Replay.publish r g c m = .ok (d,u)) :
    Published g c d ∧ (u.failure = none → m.failure = none) := by
  unfold signature.replay.Replay.publish at call
  obtain ⟨o,check,call⟩ := returned call
  cases o with
  | some i =>
    obtain ⟨_,stop,call⟩ := returned call
    cases Result.ok_injective call
    refine ⟨.refl _ _,?_⟩
    cases h : m.failure <;> simp [budget.Meter.stop,h] at stop <;> subst_vars <;> simp_all
  | none =>
    unfold signature.replay.Replay.differing at check
    simp only [core.slice.Slice.iter,core.iter.traits.iterator.Iterator.enumerate.trait_default,
      core.iter.traits.iterator.Iterator.enumerate.default,bind_ok] at check call
    obtain ⟨_,go,call⟩ := returned call
    cases Result.ok_injective call
    have e : (alloc.vec.Vec.deref r.cells).val = r.cells.val := Slice.from_val _ _
    have top : r.cells.val.length ≤ Usize.max := r.cells.property
    exact ⟨publish_loop c (alloc.vec.Vec.deref r.cells).val _ c _ (rest_start _)
      (by rw [e]; simp) (fun _ _ => rfl) check go,id⟩

private theorem publish_kept (r g c m) :
    Tells Kept c (signature.replay.Replay.publish r g c m) := by
  rintro ⟨d,u⟩ call
  have h := (publication call).1
  exact ⟨by rw [h.frame]; exact .refl _,h.size,by rw [h.frame]⟩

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
  have sent : ∀ r g i j u, Tells Kept c (signature.replay.Replay.publish r g {c with forms := i,cycles := j} u) :=
    fun r g i j u => moved (d := {c with forms := i,cycles := j}) (.same rfl rfl rfl rfl) (publish_kept _ _ _ _)
  unfold signature.replay.resolve
  repeat' first | (apply listed; intro z) | apply sent | replay_step

end RustM4.Configured.SourceFinalPlans
