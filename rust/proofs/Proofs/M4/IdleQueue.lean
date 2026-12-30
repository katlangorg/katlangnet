import Proofs.M4.TerminalMeter

/-! No scheduled bodies. The initial queue has no listeners or
entries. Cycle checking, agreement and marker retention all use
the same empty order, even when the arena contains prelude bodies. -/

namespace RustM4.Configured.Idle

open Aeneas.Std katlang_kernel RustM2

variable {g : graph.Graph} {s : scope.Scopes} {f v : «structure».Facts}
  {l : «structure».solve.Layers} {m : budget.Meter}

variable {q : «structure».solve.Queue}

theorem order_end (empty : s.order.val = []) :
    Rest ⟨alloc.vec.Vec.deref s.order,0⟩ [] := by simp [Rest,empty]

theorem queue (empty : s.order.val = []) :
    ∃ q, «structure».solve.Queue.new s = .ok q ∧
      q.entries = alloc.vec.Vec.new _ ∧ q.cursor = 0#usize := by
  have stop := exhausted (order_end empty)
  simp only [«structure».solve.Queue.new,core.slice.Slice.iter,bind_ok]
  rw [«structure».solve.Queue.new_loop0,stop]
  simp only [bind_ok,uncurry_apply_pair,scope.Index.new,catalog.Catalog.new]
  rw [«structure».solve.Queue.new_loop1,stop,bind_ok]
  exact ⟨_,rfl,rfl,rfl⟩

theorem process (empty : q.entries = alloc.vec.Vec.new _) (cursor : q.cursor = 0#usize)
    (g : graph.Graph) (s : scope.Scopes) (l : «structure».solve.Layers)
    (f : «structure».Facts) (m : budget.Meter) :
    «structure».solve.Queue.process q g s l f m = .ok (q,s,l,f,m) := by
  have next : «structure».solve.Queue.next q s = .ok (none,q) := by
    rw [«structure».solve.Queue.next,fetch,empty,cursor]
    simp
    rw [←empty,←cursor]
  rw [«structure».solve.Queue.process,«structure».solve.Queue.process_loop,next]
  simp

theorem cycles (empty : s.order.val = []) (g : graph.Graph) (f : «structure».Facts)
    (q : «structure».solve.Queue) (mode : «structure».solve.Path) :
    «structure».solve.cycles g s f q mode = .ok (f,q) := by
  have stop := exhausted (order_end empty)
  simp only [«structure».solve.cycles,core.slice.Slice.iter,bind_ok]
  rw [«structure».solve.cycles_loop0,stop]
  simp only [bind_ok,uncurry_apply_pair]
  rw [«structure».solve.cycles_loop1,stop]
  simp

theorem observe (empty : s.order.val = []) (g : graph.Graph) (f : «structure».Facts)
    (m : budget.Meter) (formation : Bool) :
    «structure».agreement.observe g s f m formation = .ok (false,f,m) := by
  simp only [«structure».agreement.observe,core.slice.Slice.iter,bind_ok]
  rw [«structure».agreement.observe_loop0,exhausted (order_end empty)]
  simp

theorem markers (empty : s.order.val = []) (l : «structure».solve.Layers)
    (g : graph.Graph) (f : «structure».Facts) (q : «structure».solve.Queue) :
    «structure».solve.Layers.keep_markers l g s f q = .ok (l,f,q) := by
  simp only [«structure».solve.Layers.keep_markers,core.slice.Slice.iter,bind_ok]
  rw [«structure».solve.Layers.keep_markers_loop,exhausted (order_end empty)]
  simp

end RustM4.Configured.Idle
