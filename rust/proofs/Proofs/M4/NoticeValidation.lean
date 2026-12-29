import Proofs.M4.NoticeCalls

/-! Reporting during validation preserves the earlier prefix. Open targets,
collisions and missing outputs all contribute to the same history. -/

namespace RustM4.Reporting.Pass

open Aeneas.Std katlang_kernel Access.Root

theorem invalid : ∀ self site p,
    Preserves self (reports.validation.Reports.invalid self site p) := by
  intro self site p
  unfold reports.validation.Reports.invalid
  repeat' notice_step

theorem outputsLoop (g s f) : ∀ it self,
    Preserves self (reports.validation.Reports.outputs_loop it self g s f) := by
  apply reports.validation.Reports.outputs_loop.fixpoint_induct g s f
    (motive := fun loop => ∀ it self, Preserves self (loop it self))
  · frame_admissible
  intro loop ih it self
  dsimp only
  repeat' first | apply ih | apply invalid | notice_step

theorem outputs : ∀ self g s f order,
    Preserves self (reports.validation.Reports.outputs self g s f order) := by
  intro self g s f order
  unfold reports.validation.Reports.outputs
  repeat' first | apply outputsLoop | notice_step

theorem targetLoop (g s f id) : ∀ it self,
    Preserves self (reports.validation.Reports.providers_loop0_loop0 it self g s f id) := by
  apply reports.validation.Reports.providers_loop0_loop0.fixpoint_induct g s f id
    (motive := fun loop => ∀ it self, Preserves self (loop it self))
  · frame_admissible
  intro loop ih it self
  dsimp only
  repeat' first | apply ih | apply invalid | notice_step

theorem providersLoop (g s f) : ∀ it self,
    Preserves self (reports.validation.Reports.providers_loop0 it self g s f) := by
  apply reports.validation.Reports.providers_loop0.fixpoint_induct g s f
    (motive := fun loop => ∀ it self, Preserves self (loop it self))
  · frame_admissible
  intro loop ih it self
  dsimp only
  repeat' first | apply ih | apply targetLoop | notice_step

theorem providers : ∀ self g s f order,
    Preserves self (reports.validation.Reports.providers self g s f order) := by
  intro self g s f order
  unfold reports.validation.Reports.providers
  repeat' first | apply providersLoop | notice_step

theorem collisionLoop (m owner site) : ∀ it self,
    Preserves self (reports.validation.Reports.collision_loop it self m owner site) := by
  apply reports.validation.Reports.collision_loop.fixpoint_induct m owner site
    (motive := fun loop => ∀ it self, Preserves self (loop it self))
  · frame_admissible
  intro loop ih it self
  dsimp only
  repeat' first | apply ih | apply invalid | notice_step

theorem collision : ∀ self g m owner b,
    Preserves self (reports.validation.Reports.collision self g m owner b) := by
  intro self g m owner b
  unfold reports.validation.Reports.collision
  repeat' first | apply collisionLoop | apply invalid | notice_step

theorem collidingLoop (g s id) : ∀ it self,
    Preserves self (reports.validation.Reports.colliding_loop it self g s id) := by
  apply reports.validation.Reports.colliding_loop.fixpoint_induct g s id
    (motive := fun loop => ∀ it self, Preserves self (loop it self))
  · frame_admissible
  intro loop ih it self
  dsimp only
  repeat' first | apply ih | apply collision | notice_step

theorem colliding : ∀ self g s id,
    Preserves self (reports.validation.Reports.colliding self g s id) := by
  intro self g s id
  unfold reports.validation.Reports.colliding
  repeat' first | apply collidingLoop | notice_step

theorem collisionsLoop (g s selected) : ∀ it self,
    Preserves self (reports.validation.Reports.collisions_loop it self g s selected) := by
  apply reports.validation.Reports.collisions_loop.fixpoint_induct g s selected
    (motive := fun loop => ∀ it self, Preserves self (loop it self))
  · frame_admissible
  intro loop ih it self
  dsimp only
  repeat' first | apply ih | apply colliding | notice_step

theorem collisions : ∀ self g s order selected,
    Preserves self (reports.validation.Reports.collisions self g s order selected) := by
  intro self g s order selected
  unfold reports.validation.Reports.collisions
  repeat' first | apply collisionsLoop | notice_step

theorem enteredLoop (g v v1 i i1 v2 v3 v4 i2 i3 i4 i5 v5 v6) : ∀ work self order seen,
    Preserves self (reports.validation.Reports.entered_loop0 work self g v v1 i i1 v2 v3 v4 i2 i3 i4 i5 v5 v6 order seen) := by
  apply reports.validation.Reports.entered_loop0.fixpoint_induct g v v1 i i1 v2 v3 v4 i2 i3 i4 i5 v5 v6
    (motive := fun loop => ∀ work self order seen, Preserves self (loop work self order seen))
  · frame_admissible
  intro loop ih work self order seen
  dsimp only
  repeat' first | apply ih | apply imported | notice_step

theorem entered : ∀ self g s,
    Preserves self (reports.validation.Reports.entered self g s) := by
  intro self g s
  unfold reports.validation.Reports.entered
  repeat' first | apply enteredLoop | notice_step

theorem validate : ∀ self g s f selected,
    Preserves self (reports.validation.Reports.validate self g s f selected) := by
  intro self g s f selected
  unfold reports.validation.Reports.validate
  repeat' first | apply entered | apply collisions | apply providers | apply outputs | notice_step

end RustM4.Reporting.Pass
