import Proofs.M4.IdleReports

/-! No scheduled entries require a rewrite. A selected empty
unit records success. A structural refusal bypasses selection and
leaves the rewrite incomplete. -/

namespace RustM4.Configured.Idle

open Aeneas.Std katlang_kernel RustM2

variable {g : graph.Graph} {s : scope.Scopes} {f v : «structure».Facts}
  {l : «structure».solve.Layers} {m : budget.Meter}

variable {a : signature.Selection}

structure NoWork (r : rewrite.Rewrites) (finished : Bool) : Prop where
  done : r.complete = finished
  stopped : r.stopped = none
  issues : r.issues = alloc.vec.Vec.new _
  edits : r.applications.val = []

theorem rewrites : ∃ w, rewrite.Rewrites.empty = .ok w ∧ NoWork w false := by
  simp only [rewrite.Rewrites.empty,scope.Index.new,catalog.Table.new,catalog.Catalog.new,bind_ok]
  exact ⟨_,rfl,rfl,rfl,rfl,rfl⟩

theorem prepared_rewrite (empty : a.system.order = alloc.vec.Vec.new _)
    (g : graph.Graph) (map : overlay.Map) (s : scope.Scopes) (f : «structure».Facts)
    (m : budget.Meter) (w : rewrite.Rewrites) :
    rewrite.prepared g map s f a m w = .ok (g,map,m,w) := by
  simp only [rewrite.prepared,core.slice.Slice.iter,bind_ok,empty]
  rw [rewrite.prepared_loop,exhausted (end_vec graph.Instance)]
  simp

theorem apply_rewrite (empty : a.system.order = alloc.vec.Vec.new _) (yes : a.finished = true)
    (ok : a.interrupted = none) (ranges : a.ranges = recorded)
    (active : m.failure = none) (g : graph.Graph) (map : overlay.Map) (s : scope.Scopes)
    (f : «structure».Facts) :
    ∃ r, rewrite.apply g map s f a m = .ok (r,g,map,m) ∧ NoWork r true := by
  obtain ⟨w,start,blank⟩ := rewrites
  refine ⟨{w with complete := true},?_,rfl,blank.stopped,blank.issues,blank.edits⟩
  simp [rewrite.apply,start,yes,refusal ok ranges,prepared_rewrite empty,
    core.option.Option.is_none,active]

theorem held_rewrite (no : a.finished = false) (g : graph.Graph) (map : overlay.Map)
    (s : scope.Scopes) (f : «structure».Facts) (m : budget.Meter) :
    ∃ r, rewrite.apply g map s f a m = .ok (r,g,map,m) ∧ NoWork r false := by
  obtain ⟨w,start,blank⟩ := rewrites
  exact ⟨w,by simp [rewrite.apply,start,no],blank⟩

end RustM4.Configured.Idle
