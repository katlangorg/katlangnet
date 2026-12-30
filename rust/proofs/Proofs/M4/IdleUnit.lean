import Proofs.M4.IdlePartition
import Proofs.M4.IdleSystem

/-! A declared selection unit with no keys has no equation
components or failed regions. It performs no work, including
during the recovery pass over failed components. -/

namespace RustM4.Configured.Idle

open Aeneas.Std katlang_kernel RustM2

variable {g : graph.Graph} {s : scope.Scopes} {f v : «structure».Facts}
  {l : «structure».solve.Layers} {m : budget.Meter}

open signature.components signature.regions

theorem regions {p : Partition} (nil : p.groups = alloc.vec.Vec.new _)
    (sys : signature.System) :
    Regions.new p sys = .ok ⟨alloc.vec.Vec.new _,alloc.vec.Vec.new _,false⟩ := by
  have stop := exhausted (end_vec (Vec signature.Key))
  simp only [Regions.new,nil,core.slice.Slice.iter,bind_ok]
  rw [Regions.new_loop0,stop]
  simp only [bind_ok,uncurry_apply_pair]
  rw [Regions.new_loop1,stop]
  simp

theorem empty_unit (a : signature.Selection) (g : graph.Graph) (s : scope.Scopes)
    (r : signature.rounds.Reading) (m : budget.Meter) :
    signature.select.Selection.unit a g s r noKeys m = .ok (a,g,r,m) := by
  obtain ⟨d,start,nil⟩ := domain a.system
  obtain ⟨p,detail,zero⟩ := partition nil a.system (Array.to_slice (Aeneas.Std.Array.empty Bool)) true
  simp only [signature.select.Selection.unit,start,lift,bind_ok,detail,regions zero]
  rw [signature.select.Selection.unit_loop0]
  simp only [fetch,zero]
  simp [Regions.collect,core.slice.Slice.iter]
  rw [signature.select.Selection.unit_loop1,exhausted (end_vec Region)]
  simp

theorem survey (a : signature.Selection) (g : graph.Graph) (s : scope.Scopes)
    (f : «structure».Facts) (map : overlay.Map) (m : budget.Meter) :
    signature.equations.Selection.survey a g s f map noKeys m = .ok (a,m) := by
  rw [signature.equations.Selection.survey,
    SharedSlice.Insts.CoreIterTraitsCollectIntoIteratorSharedIter.into_iter,bind_ok,
    signature.equations.Selection.survey_loop,exhausted (end_vec signature.Key)]
  simp

theorem copy : signature.select.copy noKeys = .ok (alloc.vec.Vec.new _) := by
  rw [signature.select.copy,signature.select.append,
    SharedSlice.Insts.CoreIterTraitsCollectIntoIteratorSharedIter.into_iter,bind_ok,
    signature.select.append_loop,exhausted (end_vec signature.Key)]
  simp

end RustM4.Configured.Idle
