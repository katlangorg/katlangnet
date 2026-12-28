import Proofs.M4.Weights

/-! A pointer to an active ancestor is a cycle. A pointer to a finished
vertex contributes its height on this path, even if the earlier path was
shallower. Numeric subtraction in the implementation is saturating. -/

namespace RustM4.Structural

open Aeneas.Std katlang_kernel Ownership RustM2

variable {g : graph.Graph} {w : preflight.Walk} {p : Part} {path : preflight.Path}
variable {n : Nat} {s : Option graph.Site}

theorem seen {i} (ok : Aligned w.slots) (hit : At w p i) :
    scope.Index.get w.slots (address p).1 (address p).2 = .ok (some i) := by
  obtain ⟨r,get,exactAt⟩ := indexed ok (address p).1 (address p).2
  rwa [(exactAt i).mpr hit] at get

theorem absent (ok : Aligned w.slots) (new : ¬∃ i, At w p i) :
    scope.Index.get w.slots (address p).1 (address p).2 = .ok none := by
  apply searchable ok
  intro i
  exact ⟨by simp,fun old => (new ⟨i,old⟩).elim⟩

theorem exceeds (w : preflight.Walk) (prior height : Usize) :
    preflight.Walk.exceeds w prior height =
      .ok (decide (w.limit.val < prior.val + height.val)) := by
  simp [preflight.Walk.exceeds,lift,UScalar.lt_equiv,RustM3.sub_val]
  split_ifs <;> simp_all <;> omega

theorem active (ok : Aligned w.slots) (hit : Measured w p none)
    (part : Charge g w.profile path.nearest p n s) {error}
    (bad : preflight.Walk.refused w g p path = .ok error) :
    preflight.Walk.enter w g p path = .ok {w with failure := some error} := by
  obtain ⟨i,slot,state⟩ := hit
  rw [preflight.Walk.enter,key,bind_ok]
  cases eq : address p with
  | mk a b =>
    have call := seen ok slot
    simp only [eq] at call
    simp [(measure part).1,call,fetch,state,bad]

theorem active_expr {j : graph.Node} (ok : Aligned w.slots) (hit : Measured w (.Expr j) none)
    (part : Charge g w.profile path.nearest (.Expr j) n s) :
    preflight.Walk.enter w g (.Expr j) path = .ok {w with failure := some (.Cycle s)} := by
  apply active ok hit part
  obtain ⟨i,slot,state⟩ := hit
  rw [preflight.Walk.refused,preflight.Walk.misfit,key,bind_ok]
  have call := seen ok slot
  simp only [address] at call
  simp [address,(measure part).1,call,fetch,state]

theorem reused (ok : Aligned w.slots) {height : Usize} (hit : Measured w p (some height))
    (part : Charge g w.profile path.nearest p n s) {error}
    (bad : preflight.Walk.refused w g p path = .ok error) :
    preflight.Walk.enter w g p path = .ok
      {w with height, failure := if path.prior.val + height.val ≤ w.limit.val
        then w.failure else some error} := by
  obtain ⟨i,slot,state⟩ := hit
  have call := seen ok slot
  rw [preflight.Walk.enter,key,bind_ok]
  cases eq : address p with
  | mk a b =>
    simp only [eq] at call
    simp [(measure part).1,call,fetch,state,exceeds,bad]
    split_ifs <;> first | rfl | omega

theorem excessive (bounded : w.limit.val < Usize.max) (ok : Aligned w.slots)
    (new : ¬∃ i, At w p i) (part : Charge g w.profile path.nearest p n s)
    (over : w.limit.val < path.prior.val + n) :
    preflight.Walk.enter w g p path = .ok { w with failure := some (.Depth w.limit s) } := by
  obtain ⟨location,m,cost,size⟩ := measure part
  have call := absent ok new
  have bad : core.num.Usize.saturating_add path.prior m > w.limit := by
    change w.limit.val < (core.num.Usize.saturating_add path.prior m).val
    rw [saturated,size]
    omega
  rw [preflight.Walk.enter,key,bind_ok]
  cases eq : address p with
  | mk a b =>
    simp only [eq] at call
    simp [location,cost,call,lift]
    intro le
    exact (Nat.not_lt.mpr le bad).elim

end RustM4.Structural
