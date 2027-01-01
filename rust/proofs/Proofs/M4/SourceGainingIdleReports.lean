import Proofs.M4.IdleReports
import Proofs.M4.PlannedEvidence

/-! No scheduled root, for the code with the planned changes. The detection
gives back the original diagnostic buffer and the meter as they were. -/

namespace RustM4.Planned.Configured.Idle

open Aeneas.Std katlang_kernel RustM2

theorem detection (r : reports.Reports) (g : graph.Graph) (s : scope.Scopes)
    (f : «structure».Facts) (map : overlay.Map) (flag : Bool) (z : budget.Meter) :
    planned.reports.detection.Reports.detects r g s f map (none,flag) z = .ok (r,z) := by
  obtain ⟨_,new,blank⟩ := Stack.fresh reports.detection.Step
  obtain ⟨_,one,_⟩ := Stack.fresh (Usize × «structure».gain.Check)
  obtain ⟨_,two,_⟩ := Stack.fresh Usize
  simp only [planned.reports.detection.Reports.detects,new,bind_ok,scope.Index.new,catalog.Catalog.new,
    planned.«structure».gain.Gains.new,«structure».gain.Evidence.new,budget.Meter.apart,
    planned.«structure».gain.Uses.new,one,two,uncurry_apply_pair]
  rw [planned.reports.detection.Reports.detects_loop.eq_def]
  simp [planned.«structure».gain.Gains.stopped,core.option.Option.is_none,blank.nil]

end RustM4.Planned.Configured.Idle
