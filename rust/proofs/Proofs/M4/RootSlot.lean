import Proofs.M4.SlotPlan
import Proofs.M4.QueueFrame
import Proofs.Write

/-! The read port assigned to one output occurrence. Reads keep this
port even when an identical expression is seen at a later position. -/

namespace RustM4.Access.Root

open Aeneas.Std katlang_kernel RustM2

def Attached (root : graph.Instance) (f : Flow) (k : Slot) : Prop :=
  ∃ p, f.sets.val[k.val]? = some p ∧ p.filter = .At root ∧ root ∈ p.readers.val

structure Retains (root : graph.Instance) (f z : Flow) : Prop where
  size : f.sets.val.length ≤ z.sets.val.length
  ports : ∀ k, Attached root f k → Attached root z k
  recorded : Recorded f z

structure Keeps (root : graph.Instance) (f z : Flow) : Prop extends Retains root f z where
  order : z.row_slots = f.row_slots

variable {root : graph.Instance} {f z w : Flow} {k : Slot}

theorem Retains.trans (a : Retains root f z) (b : Retains root z w) : Retains root f w :=
  ⟨le_trans a.size b.size, fun i h => b.ports i (a.ports i h),a.recorded.trans b.recorded⟩

theorem Keeps.same (root : graph.Instance) (f : Flow) : Keeps root f f :=
  ⟨⟨le_rfl,fun _ h => h,.refl _⟩,rfl⟩

theorem Keeps.trans (a : Keeps root f z) (b : Keeps root z w) : Keeps root f w :=
  ⟨a.toRetains.trans b.toRetains,b.order.trans a.order⟩

theorem appended {α : Type} {v u : Vec α} {x : α}
    (h : alloc.vec.Vec.push v x = .ok u) : u.val = v.val ++ [x] := by
  simp only [alloc.vec.Vec.push] at h
  split at h
  · cases Result.ok_injective h
    simp
  · simp at h

def install (f : Flow) (root : graph.Instance) : Result (Flow × Slot) := do
  let (k,g) ← exposure.Flow.slot f (.At root)
  let v ← alloc.vec.Vec.push g.row_slots k
  let h ← exposure.Flow.edge {g with row_slots := v} k root
  .ok (h,k)

theorem edge {p : Port} (read : f.sets.val[k.val]? = some p)
    (h : exposure.Flow.edge f k root = .ok z) :
    ∃ r : Vec Slot, r.val = p.readers.val ++ [root] ∧
      z = {f with sets := RustM3.write f.sets k {p with readers := r}} := by
  have edit : core.slice.Slice.get_mut (core.slice.index.SliceIndexUsizeSlice Port)
      f.sets.slice k = .ok (f.sets.val[k.val]?,f.sets.slice.set_opt k) := RustM3.update _ _
  simp [exposure.Flow.edge,lift,alloc.vec.Vec.deref_mut,edit,read] at h
  obtain ⟨r,push,eq⟩ := returned h
  exact ⟨r,appended push,(Result.ok_injective eq).symm⟩

theorem recorded_slot {filter : exposure.Filter}
    (call : exposure.Flow.slot f filter = .ok (k,z)) : Recorded f z := by
  unfold exposure.Flow.slot at call
  obtain ⟨v,push,eq⟩ := returned call
  cases Result.ok_injective eq
  exact Recorded.slot (appended push) rfl

theorem recorded_edge (call : exposure.Flow.edge f k root = .ok z) : Recorded f z := by
  cases get : f.sets.val[k.val]? with
  | none =>
    have edit : core.slice.Slice.get_mut (core.slice.index.SliceIndexUsizeSlice Port)
        f.sets.slice k = .ok (f.sets.val[k.val]?,f.sets.slice.set_opt k) := RustM3.update _ _
    simp [exposure.Flow.edge,lift,alloc.vec.Vec.deref_mut,edit,get] at call
    subst z
    rw [RustM3.Slots.untouched]
    exact .refl _
  | some p =>
    obtain ⟨r,_,rfl⟩ := edge get call
    exact Recorded.edge get (q := {p with readers := r}) rfl

theorem installed (h : install f root = .ok (z,k)) :
    Retains root f z ∧ k.val = f.sets.val.length ∧ Attached root z k ∧
    z.row_slots.val = f.row_slots.val ++ [k] := by
  unfold install at h
  obtain ⟨⟨i,g⟩,get,h⟩ := returned h
  obtain ⟨v,push,h⟩ := returned h
  obtain ⟨out,link,h⟩ := returned h
  cases Result.ok_injective h
  have grow := recorded_slot get
  have rows : Recorded g {g with row_slots := v} := Recorded.same rfl rfl rfl rfl rfl rfl
  have final := (grow.trans rows).trans (recorded_edge link)
  unfold exposure.Flow.slot at get
  obtain ⟨ps,add,get⟩ := returned get
  cases Result.ok_injective get
  have tail : ps.val = f.sets.val ++ [blank (.At root)] := appended add
  have atEnd : ps.val[(alloc.vec.Vec.len f.sets).val]? = some (blank (.At root)) := by
    simp [tail]
  obtain ⟨rs,read,rfl⟩ := edge atEnd link
  refine ⟨⟨by simp [RustM3.write_val,tail],?_,final⟩,by simp,?_,appended push⟩
  · rintro j ⟨p,atJ,ok,back⟩
    have lt := (List.getElem?_eq_some_iff.mp atJ).choose
    exact ⟨p,by simp [RustM3.write_val,tail,
      List.getElem?_append_left lt,atJ],ok,back⟩
  · exact ⟨{blank (.At root) with readers := rs},by simp [RustM3.write_val,tail],
      rfl,by simp [read]⟩

end RustM4.Access.Root
