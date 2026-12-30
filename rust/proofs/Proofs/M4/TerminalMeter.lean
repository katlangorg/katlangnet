import Proofs.Unicode
import Proofs.M4.Iteration

/-! A failed meter is terminal for a settlement with no scheduled
bodies. The structure table is still extended before the meter is
consulted. -/

namespace RustM4.Configured

open Aeneas.Std katlang_kernel RustM2

variable {s : scope.Scopes} {m : budget.Meter} {g : graph.Graph}
  {layers : «structure».solve.Layers} {f v : «structure».Facts}

theorem no_fresh (empty : s.order.val = []) : scope.Scopes.fresh s = .ok 0#usize := by
  have rest : Rest ⟨alloc.vec.Vec.deref s.order,0⟩ [] := by simp [Rest,empty]
  simp only [scope.Scopes.fresh,core.slice.Slice.iter,bind_ok]
  rw [scope.Scopes.fresh_loop,exhausted rest,bind_ok]
  rfl

theorem record_zero (stop : m.failure ≠ none) :
    budget.Meter.record m 0#usize = .ok (false,m) := by
  have zero : core.num.Usize.saturating_add m.entries 0#usize = m.entries := by
    apply UScalar.eq_of_val_eq
    rw [RustM3.add_val _ _ (by
      simp [Usize.max,Usize.numBits]
      exact Nat.le_sub_one_of_lt m.entries.hBounds)]
    simp
  obtain ⟨_,failed⟩ := Option.ne_none_iff_exists'.mp stop
  simp [budget.Meter.record,lift,zero,failed,core.option.Option.is_none]
  rw [←failed]

theorem settle_stopped (start : «structure».Facts.extend f g s = .ok v)
    (empty : s.order.val = []) (stop : m.failure ≠ none) :
    «structure».settle g s f layers m = .ok (s,v,layers,m) := by
  have len : alloc.vec.Vec.len s.order = 0#usize :=
    UScalar.eq_of_val_eq (by simp [empty])
  obtain ⟨_,failed⟩ := Option.ne_none_iff_exists'.mp stop
  simp [«structure».settle,start,«structure».solve.run,no_fresh empty,
    len,record_zero stop,failed,core.option.Option.is_none]

end RustM4.Configured
