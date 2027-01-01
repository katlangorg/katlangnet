import Proofs.M4.SourceSheetExposureShape
import Proofs.M4.RootSlot

/-! Edges and fresh slots only record readers. The solver's queue
remains empty and the initial body filters are still in place when
collection reaches the declaration. -/

namespace RustM4.Sheet.SourceSheetExposure

open Aeneas.Std katlang_kernel RustM2 SourceSheetPrograms

open exposure (Flow Slot)

structure Quiet (a : Analysis) (f : Flow) : Prop where
  levels : f.levels.links.val = Access.physical a.program a.scopes
  work : Stack f.work []
  body : ∀ i : graph.Instance, i.val < a.program.bodies.val.length →
    ∃ p, f.sets.val[i.val]? = some p ∧ p.filter = .Outside i ∧ p.needs.val = []

variable {a : Analysis} {f z : Flow} {i : graph.Instance} {reader : Slot}

theorem Quiet.start (links : f.levels.links.val = Access.physical a.program a.scopes)
    (plan : Access.Planned a.program.bodies.val.length f) (fresh : Access.Unused f) : Quiet a f := by
  obtain ⟨ps,_,eq,⟨size,first⟩,_⟩ := plan
  refine ⟨links,fresh.empty,fun i lt => ?_⟩
  obtain ⟨k,p,id,get,form,clean⟩ := first _ lt
  have same : k = i := UScalar.eq_of_val_eq (by simpa using id)
  subst same
  exact ⟨p,by rw [eq,List.getElem?_append_left (by omega),get],form,clean.1⟩

theorem Quiet.slot {filter k} (h : Quiet a f) (call : Flow.slot f filter = .ok (k,z)) :
    Quiet a z ∧ z.clock = f.clock := by
  rw [Flow.slot] at call
  obtain ⟨v,push,call⟩ := returned call
  cases Result.ok_injective call
  refine ⟨⟨h.levels,h.work,fun i lt => ?_⟩,rfl⟩
  obtain ⟨p,get,rest⟩ := h.body i lt
  exact ⟨p,by dsimp only; rw [Access.Root.appended push,
    List.getElem?_append_left (List.getElem?_eq_some_iff.mp get).1,get],rest⟩

theorem Quiet.edge {k} (h : Quiet a f) (call : Flow.edge f k reader = .ok z) :
    Quiet a z ∧ z.clock = f.clock := by
  cases read : f.sets.val[k.val]? with
  | none =>
    have edit : core.slice.Slice.get_mut (core.slice.index.SliceIndexUsizeSlice exposure.Set)
        f.sets.slice k = .ok (f.sets.val[k.val]?,f.sets.slice.set_opt k) := RustM3.update _ _
    simp [Flow.edge,lift,alloc.vec.Vec.deref_mut,edit,read] at call
    subst z
    rw [RustM3.Slots.untouched]
    exact ⟨h,rfl⟩
  | some p =>
    obtain ⟨r,_,rfl⟩ := Access.Root.edge read call
    refine ⟨⟨h.levels,h.work,fun i lt => ?_⟩,rfl⟩
    obtain ⟨b,get,rest⟩ := h.body i lt
    simp only [RustM3.write_val]
    by_cases same : k.val = i.val
    · rw [← same] at get ⊢
      cases Option.some.inj (read.symm.trans get)
      exact ⟨_,List.getElem?_set_self (List.getElem?_eq_some_iff.mp read).1,rest⟩
    exact ⟨b,(List.getElem?_set_ne same).trans get,rest⟩

theorem Quiet.read {m} (h : Quiet a f) (call : Flow.read f a.program m reader = .ok z) :
    Quiet a z ∧ z.clock = f.clock := by
  rw [Flow.read] at call
  obtain ⟨_,_,call⟩ := returned call
  exact h.edge call

theorem Quiet.clock (h : Quiet a f) (m) : Quiet a {f with clock := m} :=
  ⟨h.levels,h.work,h.body⟩

theorem Quiet.solve (h : Quiet a f) : exposure.settle.Flow.solve f = .ok f := by
  rw [exposure.settle.Flow.solve,exposure.settle.Flow.solve_loop,h.work.nil]
  simp

/-- A use of the declaration's parameter spends one owner lookup.
The filter is tested before any allocation or enqueue. -/
theorem parameter {m r k b} (h : Quiet a f) (decl : Declaration a m i r)
    (found : scope.Scopes.completed a.scopes a.program i k = .ok (some b))
    (call : exposure.collect.Flow.parameter f a.program a.scopes i i k = .ok z) :
    Quiet a z ∧ Pays f.clock z.clock 0 1 := by
  obtain ⟨_,_,at_,_⟩ := decl.body
  obtain ⟨p,get,filter,_⟩ := h.body i (List.getElem?_eq_some_iff.mp ((Admit.body_iff ..).mp at_)).1
  rw [exposure.collect.Flow.parameter,exposure.collect.Flow.parameter_loop] at call
  obtain ⟨⟨b',t⟩,tick,call⟩ := returned call
  have port : Flow.set {f with clock := t} i = .ok p := by
    simp only [Flow.set,fetch,deref_val,get,bind_ok]
  have no := decl.outside {f with clock := t} h.levels k
  cases b' <;>
    simp only [uncurry_apply_pair,↓reduceIte,Bool.false_eq_true,found,bind_ok,
      core.option.Option.is_some,Option.isSome_some,exposure.settle.Flow.include,
      port,filter,no] at call <;>
    cases Result.ok_injective call <;> exact ⟨h.clock t,lookup tick⟩

end RustM4.Sheet.SourceSheetExposure
