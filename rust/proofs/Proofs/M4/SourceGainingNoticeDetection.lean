import Proofs.M4.NoticeDetection
import Proofs.M4.PlannedEvidence

/-! The closed pass, both marker spellings, and the remaining detection
paths all extend the same chronological history, for the code with the
planned changes. -/

namespace RustM4.Planned.Reporting.Pass

open Aeneas.Std katlang_kernel Access.Root RustM4.Reporting.Pass

set_option maxHeartbeats 800000 in
theorem read : ∀ g s f m n self gains,
    Preserves self (planned.reports.detection.read g s f m n self gains) := by
  intro g s f m n self gains
  unfold planned.reports.detection.read
  repeat' first | apply detect | notice_step

set_option maxHeartbeats 800000 in
theorem grace : ∀ g s f m n state self,
    Preserves self (planned.reports.detection.grace g s f m n state self) := by
  intro g s f m n state self
  unfold planned.reports.detection.grace
  repeat' first | apply detect | notice_step

set_option maxHeartbeats 800000 in
theorem expression : ∀ state g s f m n self,
    Preserves self (planned.reports.detection.State.expression state g s f m n self) := by
  intro state g s f m n self
  unfold planned.reports.detection.State.expression
  repeat' first | apply read | apply grace | notice_step

set_option maxHeartbeats 1200000 in
theorem closedLoop (g s f m id) : ∀ it self gains missing,
    Preserves self (planned.reports.detection.closed_loop it g s f m id self gains missing) := by
  apply planned.reports.detection.closed_loop.fixpoint_induct g s f m id
    (motive := fun loop => ∀ it self gains missing, Preserves self (loop it self gains missing))
  · frame_admissible
  intro loop ih it self gains missing
  dsimp only
  repeat' first | apply ih | apply detect | notice_step

theorem closed : ∀ g s f m id self gains,
    Preserves self (planned.reports.detection.closed g s f m id self gains) := by
  intro g s f m id self gains
  unfold planned.reports.detection.closed
  repeat' first | apply closedLoop | notice_step

set_option maxHeartbeats 1400000 in
theorem step : ∀ state g s f m v self,
    Preserves self (planned.reports.detection.State.step state g s f m v self) := by
  intro state g s f m v self
  unfold planned.reports.detection.State.step
  repeat' first
    | apply imported | apply targets | apply closed | apply expression | apply grace | notice_step

theorem detectionLoop (g s f m) : ∀ self state,
    Preserves self (planned.reports.detection.Reports.detects_loop self g s f m state) := by
  apply planned.reports.detection.Reports.detects_loop.fixpoint_induct g s f m
    (motive := fun loop => ∀ self state, Preserves self (loop self state))
  · frame_admissible
  intro loop ih self state
  dsimp only
  repeat' first | apply ih | apply step | notice_step

theorem detection : ∀ self g s f m root decided z,
    Preserves self (planned.reports.detection.Reports.detects self g s f m (root,decided) z) := by
  intro self g s f m root decided z
  unfold planned.reports.detection.Reports.detects
  repeat' first | apply detectionLoop | notice_step

end RustM4.Planned.Reporting.Pass
