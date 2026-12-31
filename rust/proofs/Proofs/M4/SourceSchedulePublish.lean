import Proofs.M4.SourceScheduleStages
import Proofs.M4.Route

/-! The publication gate requires work only for an eligible root.
Recording an admission traverses a selection only when new clause
regions have appeared. The graph at that point includes the wrapper. -/

namespace RustM4.Configured.Schedule

open Aeneas.Std katlang_kernel RustM3.Projection

/-- Without a new region the first loop stops immediately and the
empty flag vector bypasses both later loops, even for a nonempty order. -/
theorem recorded_prefix (a : Analysis)
    (covered : a.scopes.regions.val.length ≤ a.deferred.undecided.val.length) :
    materialization.record_admission a =
      .ok {a with deferred := {a.deferred with admitted := true}} := by
  have stop : ¬alloc.vec.Vec.len a.deferred.undecided < alloc.vec.Vec.len a.scopes.regions := by
    simpa using covered
  rw [materialization.record_admission,materialization.undecided.record,
    materialization.undecided.record_loop0]
  have nil : alloc.vec.Vec.is_empty (alloc.vec.Vec.new Bool) = .ok true := by
    simp [alloc.vec.Vec.is_empty]
  simp only [ite_eq_right stop,bind_ok,uncurry_apply_pair,nil,ite_true]

def Checks : Prop :=
  ∀ l, Input l → ∀ a, passes l = .ok a → Eligible a →
    ∀ id, a.root = some id → ∃ v h, admission.check_root a.program id = .ok (v,h)

def Records : Prop :=
  ∀ l, Input l → ∀ a, passes l = .ok a → Eligible a →
    ∀ id, a.root = some id → ∀ h, admission.check_root a.program id = .ok (.Admitted,h) →
      a.deferred.undecided.val.length < a.scopes.regions.val.length →
      ∃ v, materialization.undecided.record h ⟨a.scopes,a.facts,a.map⟩ a.selection
        a.deferred.undecided = .ok v

private theorem registered {a : Analysis} {h : graph.Graph}
    (save : a.deferred.undecided.val.length < a.scopes.regions.val.length →
      ∃ v, materialization.undecided.record h ⟨a.scopes,a.facts,a.map⟩ a.selection
        a.deferred.undecided = .ok v) :
    ∃ b, materialization.record_admission
      {a with program := h,modules := {a.modules with published := true}} = .ok b := by
  rcases Nat.lt_or_ge a.deferred.undecided.val.length a.scopes.regions.val.length with lt | le
  · obtain ⟨v,run⟩ := save lt
    simp only [materialization.record_admission,run,bind_ok]
    exact ⟨_,rfl⟩
  exact ⟨_,recorded_prefix _ le⟩

theorem publication (root : Checks) (save : Records) : Publication := by
  intro l source a pass
  obtain ⟨b,call,yes⟩ := Route.decision a
  rw [publish,call,bind_ok]
  cases b
  · exact ⟨_,rfl⟩
  have ready := yes.mp rfl
  rw [ite_eq_left rfl]
  cases hit : a.root with
  | none => exact ⟨_,rfl⟩
  | some id =>
    obtain ⟨v,h,run⟩ := root l source a pass ready id hit
    cases v <;> simp only [run,bind_ok,uncurry_apply_pair,Bool.false_eq_true,↓reduceIte]
    all_goals try exact ⟨_,rfl⟩
    obtain ⟨_,done⟩ := registered (save l source a pass ready id hit h run)
    rw [hit] at done
    rw [done,bind_ok]
    exact ⟨_,rfl⟩

end RustM4.Configured.Schedule
