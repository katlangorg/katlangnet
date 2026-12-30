import Proofs.M4.IdlePartition
import Proofs.M4.PreludeScope
import Proofs.M4.EagerScope

/-! Initial prelude levels already cover every body, pattern head
and occurrence. Neither completing the empty order nor checking
reports on the empty traversal changes the stored result. -/

namespace RustM4.Configured.Idle

open Aeneas.Std katlang_kernel RustM2

variable {g : graph.Graph} {s : scope.Scopes} {f v : «structure».Facts}
  {l : «structure».solve.Layers} {m : budget.Meter}

open Ownership

theorem scopes_complete {p base math} (data : Outer g p base math)
    (entry : scope.build g p none = .ok s) :
    scope.Scopes.complete s g = .ok s := by
  obtain ⟨_,build,ambient,_⟩ := no_input data
  cases Result.ok_injective (build.symm.trans entry)
  have init := ambient.initial
  obtain ⟨_,_,_,_,_,_,_,_,levels⟩ := init.levels
  have full : ¬alloc.vec.Vec.len s.levels < alloc.vec.Vec.len g.bodies := by simp [levels]
  have sites : ¬alloc.vec.Vec.len s.sites < alloc.vec.Vec.len g.nodes := by simp [init.sites]
  have flags : ¬alloc.vec.Vec.len s.indexed < alloc.vec.Vec.len g.patterns := by simp [init.flags]
  have same : scope.Scopes.extend s g = .ok s := by
    rw [scope.Scopes.extend,scope.Scopes.extend_loop0,ite_eq_right full]
    simp only [bind_ok,uncurry_apply_pair]
    rw [scope.Scopes.extend_loop1,ite_eq_right sites,bind_ok,
      scope.Scopes.extend_loop2,ite_eq_right flags,bind_ok]
  rw [scope.Scopes.complete,same,bind_ok,scope.Scopes.complete_loop]
  simp [fetch,init.order]

open reports.validation

theorem entered (empty : s.order.val = []) (r : reports.Reports) (g : graph.Graph) :
    Reports.entered r g s = .ok (alloc.vec.Vec.new _,r) := by
  obtain ⟨_,fresh,nothing⟩ := Stack.fresh scope.Inner
  simp [Reports.entered,scope.Index.new,catalog.Catalog.new,fresh,fetch,empty]
  rw [Reports.entered_loop0,Stack.nil nothing]
  simp

theorem validated (empty : s.order.val = []) (r : reports.Reports) (g : graph.Graph)
    (f : «structure».Facts) (selected : Bool) :
    Reports.validate r g s f selected = .ok r := by
  have stop := exhausted (end_vec graph.Instance)
  simp only [Reports.validate,entered empty,bind_ok,uncurry_apply_pair,Reports.collisions,
    Reports.providers,Reports.outputs,SharedSlice.Insts.CoreIterTraitsCollectIntoIteratorSharedIter.into_iter]
  rw [Reports.collisions_loop,stop]
  simp only [bind_ok,uncurry_apply_pair]
  cases selected
  · rfl
  simp only [ite_true]
  rw [Reports.providers_loop0,stop]
  simp only [bind_ok,uncurry_apply_pair]
  rw [Reports.outputs_loop,stop]
  simp

end RustM4.Configured.Idle
