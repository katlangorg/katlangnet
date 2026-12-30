import Proofs.M4.IdleQueue
import Proofs.M4.IdleClock

/-! The solver visits all cycle modes on an empty order. The
agreement observer finds no open question, so no additional work
is scheduled and the loop never takes its back edge. -/

namespace RustM4.Configured.Idle

open Aeneas.Std katlang_kernel RustM2

variable {g : graph.Graph} {s : scope.Scopes} {f v : «structure».Facts}
  {l : «structure».solve.Layers} {m : budget.Meter}

theorem sweep {q : «structure».solve.Queue}
    (empty : s.order.val = []) (entries : q.entries = alloc.vec.Vec.new _)
    (start : q.cursor = 0#usize) (ok : Clear m) (g : graph.Graph)
    (f : «structure».Facts) (l : «structure».solve.Layers) :
    «structure».solve.run_loop0 g s f l m 0#usize q = .ok (s,f,l,m) := by
  have blank : alloc.vec.Vec.is_empty q.entries = .ok true := by rw [entries]; rfl
  rw [«structure».solve.run_loop0]
  simp only [process entries start,bind_ok,uncurry_apply_pair,ok.poll,
    ite_true,cycles empty,blank,core.option.Option.is_none,ok.active,Option.isNone,
    observe empty,markers empty,Bool.false_eq_true,ite_false]

theorem project (empty : s.order.val = []) (g : graph.Graph) (f : «structure».Facts)
    (m : budget.Meter) :
    «structure».solve.project_final g s f m = .ok (f,m) := by
  simp only [«structure».solve.project_final,core.slice.Slice.iter,bind_ok]
  rw [«structure».solve.project_final_loop0,exhausted (order_end empty)]
  simp

theorem finish (empty : s.order.val = []) (regions : s.regions.val = [])
    (ok : Clear m) (g : graph.Graph) (f : «structure».Facts) :
    «structure».solve.finish g s f m = .ok (s,{f with settled := true},m) := by
  have blank : alloc.vec.Vec.is_empty s.regions = .ok true := by
    simp [alloc.vec.Vec.is_empty,regions]
  rw [«structure».solve.finish,«structure».solve.finish_loop0,fetch]
  simp [empty,project empty,ok.active,core.option.Option.is_some,blank]

theorem inputs (empty : s.order.val = []) (g : graph.Graph) (f : «structure».Facts) :
    «structure».order.Facts.order_inputs f g s = .ok (f,s) := by
  have stop := exhausted (order_end empty)
  simp only [«structure».order.Facts.order_inputs,core.slice.Slice.iter,bind_ok]
  rw [«structure».order.Facts.order_inputs_loop0,stop]
  simp only [bind_ok,uncurry_apply_pair]
  rw [«structure».order.Facts.order_inputs_loop1,stop]
  simp only [bind_ok,uncurry_apply_pair]
  rw [«structure».order.Facts.order_inputs_loop2,fetch]
  simp [empty]

end RustM4.Configured.Idle
