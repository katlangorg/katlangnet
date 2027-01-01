import Proofs.M4.RootTour
import Proofs.M4.RootRoutes
import Proofs.M4.Stack

/-! A returned walk need not have stored all of its rows. In this
one-row example the collection begins with no work left. No access
to a node or attachment can occur after the failed charge. -/

namespace RustM4.Access.Root

open Aeneas.Std katlang_kernel RustM2

variable {it : Iter graph.Node} {n : graph.Node} {f : Flow}

theorem source_unpaid_row (g : graph.Graph) (s : scope.Scopes) (facts : «structure».Facts)
    (map : overlay.Map) (id : graph.Instance) (row : Rest it [n])
    (full : f.clock.work = f.clock.max_work) (clear : f.clock.failure = none) :
    Fields g s facts map id ∧
    ∃ z, exposure.collect.Flow.body_loop15 it f g s facts map id (some id) id = .ok z ∧
      z.clock.failure = some (.Work f.clock.max_work) ∧ z.row_slots = f.row_slots ∧
      z.sets = f.sets ∧ ¬∃ slots, Tour g s facts map id f z [n] slots := by
  refine ⟨fun x y k node call =>
    (expression id g s facts map x (id,k) node y call).keep,?_⟩
  let m := {f.clock with failure := some (.Work f.clock.max_work)}
  have first : budget.Meter.spend f.clock 1#usize = .ok (false,m) := by
    simp [budget.Meter.spend,m,full,lift,RustM3.sub_val,budget.Meter.stop,
      core.option.Option.is_none,clear]
  have fail : m.failure ≠ none := by simp [m]
  obtain ⟨_,u,bill⟩ := tick m
  obtain ⟨off,keep⟩ := ceases fail bill
  rw [off] at bill
  obtain ⟨p,new,base⟩ := Stack.fresh (graph.Node × exposure.Slot)
  obtain ⟨t,put,held⟩ := Stack.push base (n,id) (by simp; have := RustM3.spaceForSource; omega)
  obtain ⟨_,pop,_⟩ := Stack.pop held
  have expr : exposure.collect.Flow.expression {f with clock := m} g s facts map (id,id) n =
      .ok {f with clock := u} := by
    rw [exposure.collect.Flow.expression]
    change Aeneas.Std.bind (walk.Pending.new (graph.Node × exposure.Slot)) (fun work =>
      Aeneas.Std.bind (walk.Pending.push work (n,id)) (fun more =>
        exposure.collect.Flow.expression_loop more {f with clock := m} g s facts map id)) =
      .ok {f with clock := u}
    rw [new,bind_ok,put,bind_ok,exposure.collect.Flow.expression_loop,pop,bind_ok]
    simp [bill]
  obtain ⟨j,next,empty⟩ := more row
  have result : exposure.collect.Flow.body_loop15 it f g s facts map id (some id) id =
      .ok {f with clock := u} := by
    rw [exposure.collect.Flow.body_loop15,next]
    simp only [uncurry_apply_pair,bind_ok,↓reduceIte,first,Bool.false_eq_true,expr]
    rw [exposure.collect.Flow.body_loop15,exhausted empty,bind_ok]
    rfl
  refine ⟨_,result,keep,rfl,rfl,?_⟩
  rintro ⟨slots,tour⟩
  have len := congrArg List.length tour.appended
  have one := tour.called.length_eq
  simp only [List.length_append,List.length_cons,List.length_nil] at len one
  omega

/-- The row itself can be paid while the edge to its reader is refused.
The new slot is then present but has no reader. -/
theorem source_unpaid_edge {id : graph.Instance} {z : Flow} {k : Slot} {m t : budget.Meter}
    (paid : budget.Meter.spend f.clock 1#usize = .ok (true,m))
    (off : budget.Meter.spend m 1#usize = .ok (false,t))
    (made : install f id = .ok (z,k)) :
    z.clock = t ∧ z.clock.failure ≠ none ∧ z.row_slots.val = f.row_slots.val ++ [k] ∧
      z.sets.val[k.val]? = some (blank (.At id)) ∧ ¬Attached id z k := by
  rw [install,paid,bind_ok,uncurry_apply_pair,ite_eq_left rfl] at made
  obtain ⟨⟨j,g⟩,create,made⟩ := returned made
  unfold exposure.Flow.slot at create
  obtain ⟨ps,add,create⟩ := returned create
  cases Result.ok_injective create
  obtain ⟨v,push,made⟩ := returned made
  simp only [exposure.Flow.edge,off,bind_ok,uncurry_apply_pair,Bool.false_eq_true,↓reduceIte] at made
  cases Result.ok_injective made
  have tail : ps.val = f.sets.val ++ [blank (.At id)] := appended add
  have atEnd : ps.val[(alloc.vec.Vec.len f.sets).val]? = some (blank (.At id)) := by
    simp [tail]
  refine ⟨rfl,stopped off,appended push,atEnd,?_⟩
  rintro ⟨p,found,_,back⟩
  cases Option.some.inj (atEnd.symm.trans found)
  exact List.not_mem_nil back

end RustM4.Access.Root
