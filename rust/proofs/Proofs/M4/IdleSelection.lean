import Proofs.M4.IdleUnit
import Proofs.M4.IdleTurn

/-! Selection takes exactly one turn on the single empty unit.
There is no call to the boundary pass, even with native operations
in the external signature table. -/

namespace RustM4.Configured.Idle

open Aeneas.Std katlang_kernel RustM2

variable {g : graph.Graph} {s : scope.Scopes} {f v : «structure».Facts}
  {l : «structure».solve.Layers} {m : budget.Meter}

variable {a : signature.Selection}

theorem init_reading (ready : Seed a) :
    ∃ r, signature.rounds.Reading.new (firstUnit a.system) = .ok r ∧
      r.rounds = 0#usize ∧ r.classifications = 0#usize := by
  simp only [signature.rounds.Reading.new,firstUnit,ready.equations,core.slice.Slice.iter,
    bind_ok]
  rw [signature.rounds.Reading.new_loop,exhausted (end_vec signature.Equation)]
  simp

theorem order (regionsAt : s.regions.val = []) (a : signature.Selection)
    (g : graph.Graph) (map : overlay.Map) :
    signature.select.Selection.order a g s map = .ok (singleton 0#usize) := by
  simp [signature.select.Selection.order,one,alloc.vec.Vec.is_empty,regionsAt]

theorem turn (blank : a.ranges = singleton (none : Range))
    (ok : a.interrupted = none) (nil : a.refusals = alloc.vec.Vec.new _)
    (keys : a.system.units = singleton (alloc.vec.Vec.new signature.Key))
    (active : m.failure = none) (g : graph.Graph) (s : scope.Scopes)
    (f : «structure».Facts) (map : overlay.Map) (r : signature.rounds.Reading) :
    signature.select.Selection.select_loop1 a g s f map m 0#usize r
      (singleton 0#usize) 0#usize = .ok ({a with ranges := recorded},g,m,r) := by
  have turnAt := record_turn blank ok nil
  have first : alloc.vec.Vec.len a.refusals = 0#usize := by rw [nil];rfl
  have next : core.num.Usize.saturating_add 0#usize 1#usize = 1#usize :=
    UScalar.eq_of_val_eq (by rw [RustM3.add_val _ _ (by have := RustM2.room; simp; omega)];simp)
  have read {α : Type} (x : α) : (alloc.vec.Vec.deref (singleton x)).val[(0#usize).val]? = some x :=
    rfl
  rw [signature.select.Selection.select_loop1]
  simp only [fetch,read,keys,bind_ok,uncurry_apply_pair,copy,survey]
  simp [empty_unit,first,active,turnAt,lift,next]
  rw [signature.select.Selection.select_loop1]
  simp [fetch,singleton]

def chosen (a : signature.Selection) :=
  {a with
    system := firstUnit a.system, ranges := recorded,
    rounds := 0#usize, classifications := 0#usize}

theorem select (ready : Seed a) (regionsAt : s.regions.val = []) (ok : Clear m)
    (g : graph.Graph) (f : «structure».Facts) (map : overlay.Map) :
    signature.select.Selection.select {a with system := firstUnit a.system} g s f map m =
      .ok (chosen a,g,m) := by
  have zero : core.num.Usize.saturating_sub (alloc.vec.Vec.len a.system.equations)
      a.system.earlier = 0#usize := by
    apply UScalar.eq_of_val_eq
    simp [RustM3.sub_val,ready.equations]
  rw [ready.earlier] at zero
  obtain ⟨r,new,rounds,classes⟩ := init_reading ready
  have first := turn (a := {a with system := firstUnit a.system,ranges := singleton none})
    rfl ready.interrupted ready.refusals rfl ok.active g s f map r
  have units : (firstUnit a.system).units = singleton (alloc.vec.Vec.new signature.Key) := rfl
  have size : (firstUnit a.system).equations = a.system.equations := rfl
  have prior : (firstUnit a.system).earlier = a.system.earlier := rfl
  simp only [signature.select.Selection.select,chosen,size,prior,lift,zero,bind_ok,scaled_zero,
    ok.allocate,uncurry_apply_pair,ite_true,new,units,core.slice.Slice.iter,ready.ranges,
    first_range,order regionsAt,ready.earlier,first,rounds,classes]

end RustM4.Configured.Idle
