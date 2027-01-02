import Proofs.M4.IdlePartition
import Proofs.M4.IdleTurn

/-! No scheduled root or rewrite issue. The three generated
reporting phases preserve the original diagnostic buffer.
The empty range records completion of the first unit. -/

namespace RustM4.Configured.Idle

open Aeneas.Std katlang_kernel RustM2

variable {g : graph.Graph} {s : scope.Scopes} {f v : «structure».Facts}
  {l : «structure».solve.Layers} {m : budget.Meter}

variable {a : signature.Selection}

theorem detection (r : reports.Reports) (g : graph.Graph) (s : scope.Scopes)
    (f : «structure».Facts) (map : overlay.Map) (flag : Bool) (z : budget.Meter) :
    reports.detection.Reports.detection r g s f map (none,flag) z = .ok (r,z) := by
  obtain ⟨_,new,blank⟩ := Stack.fresh reports.detection.Step
  obtain ⟨_,one,_⟩ := Stack.fresh (Usize × «structure».gain.Check)
  obtain ⟨_,two,_⟩ := Stack.fresh Usize
  simp only [reports.detection.Reports.detection,new,bind_ok,scope.Index.new,catalog.Catalog.new,
    «structure».gain.Gains.new,«structure».gain.Evidence.new,budget.Meter.apart,
    «structure».gain.Uses.new,one,two,uncurry_apply_pair]
  rw [reports.detection.Reports.detection_loop.eq_def]
  simp [«structure».gain.Gains.stopped,core.option.Option.is_none,blank.nil]

theorem selection (r : reports.Reports) (g : graph.Graph) (empty : s.order.val = [])
    (range : a.ranges = recorded) :
    reports.Reports.selection r g s a = .ok r := by
  simp only [reports.Reports.selection,core.slice.Slice.iter,bind_ok]
  rw [reports.Reports.selection_loop,exhausted (order_end empty)]
  simp [reports.Reports.refusals,signature.Selection.range,fetch,range,recorded,singleton]
  rw [reports.Reports.refusals_loop]
  simp

theorem cursor (empty : s.order.val = []) (g : graph.Graph) (map : overlay.Map) :
    ∃ c, completion.Completion.new s = .ok c ∧
      completion.Completion.next c g s map = .ok (none,c) := by
  obtain ⟨_,new,blank⟩ := Stack.fresh completion.Step
  simp [completion.Completion.new,new,fetch,empty,scope.Index.new,catalog.Catalog.new]
  rw [completion.Completion.next,completion.Completion.next_loop,Stack.nil blank]
  simp

theorem formation {w : rewrite.Rewrites} (r : reports.Reports) (g : graph.Graph)
    (a : signature.Selection) (empty : s.order.val = []) (issues : w.issues = alloc.vec.Vec.new _)
    (stop : w.stopped = none) (f : «structure».Facts) (map : overlay.Map) :
    reports.formation.Reports.rewrite r g a s w f map = .ok r := by
  obtain ⟨_,start,next⟩ := cursor empty g map
  simp only [reports.formation.Reports.rewrite,scope.Index.new,catalog.Catalog.new,issues,stop,
    core.slice.Slice.iter,core.iter.traits.iterator.Iterator.enumerate.trait_default,
    core.iter.traits.iterator.Iterator.enumerate.default,bind_ok,start]
  rw [reports.formation.Reports.rewrite_loop0,end_index rewrite.forward.Fault]
  simp only [bind_ok,uncurry_apply_pair]
  rw [reports.formation.Reports.rewrite_loop1,next]
  simp

end RustM4.Configured.Idle
