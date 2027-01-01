import Proofs.M4.QueueCharges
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

/-- Both row creation and the reader edge have their own charge. An
unpaid row reuses the supplied slot until the stopped flow is retired. -/
def install (f : Flow) (root : graph.Instance) : Result (Flow × Slot) := do
  let (paid,m) ← budget.Meter.spend f.clock 1#usize
  if paid then
    let (k,g) ← exposure.Flow.slot {f with clock := m} (.At root)
    let v ← alloc.vec.Vec.push g.row_slots k
    let h ← exposure.Flow.edge {g with row_slots := v} k root
    .ok (h,k)
  else .ok ({f with clock := m},root)

/-- The clock always advances or records a stop. A reader is appended
only after successful payment and a successful lookup. -/
theorem edge_effect (call : exposure.Flow.edge f k root = .ok z) :
    ∃ b m, budget.Meter.spend f.clock 1#usize = .ok (b,m) ∧
      (((b = false ∨ f.sets.val[k.val]? = none) ∧ z = {f with clock := m}) ∨
       (b = true ∧ ∃ p r, f.sets.val[k.val]? = some p ∧
        alloc.vec.Vec.push p.readers root = .ok r ∧
        z = {f with clock := m, sets := RustM3.write f.sets k {p with readers := r}})) := by
  rw [exposure.Flow.edge] at call
  obtain ⟨⟨b,m⟩,spent,call⟩ := returned call
  refine ⟨b,m,spent,?_⟩
  simp only [uncurry_apply_pair] at call
  cases b with
  | false =>
    simp only [Bool.false_eq_true,↓reduceIte] at call
    exact .inl ⟨.inl rfl,(Result.ok_injective call).symm⟩
  | true =>
    have edit : core.slice.Slice.get_mut (core.slice.index.SliceIndexUsizeSlice Port)
        f.sets.slice k = .ok (f.sets.val[k.val]?,f.sets.slice.set_opt k) := RustM3.update _ _
    cases get : f.sets.val[k.val]? with
    | none =>
      simp [lift,alloc.vec.Vec.deref_mut,edit,get] at call
      subst z
      rw [RustM3.Slots.untouched]
      exact .inl ⟨.inr rfl,rfl⟩
    | some p =>
      simp [lift,alloc.vec.Vec.deref_mut,edit,get] at call
      obtain ⟨r,push,eq⟩ := returned call
      exact .inr ⟨rfl,p,r,rfl,push,(Result.ok_injective eq).symm⟩

theorem edge {p : Port} (read : f.sets.val[k.val]? = some p)
    (h : exposure.Flow.edge f k root = .ok z) (clean : z.clock.failure = none) :
    ∃ r : Vec Slot, r.val = p.readers.val ++ [root] ∧
      z = {f with clock := z.clock, sets := RustM3.write f.sets k {p with readers := r}} := by
  obtain ⟨b,m,bill,⟨off,rfl⟩|⟨_,q,r,get,push,rfl⟩⟩ := edge_effect h
  · rcases off with rfl|miss
    · exact (stopped bill clean).elim
    rw [read] at miss
    contradiction
  cases Option.some.inj (read.symm.trans get)
  exact ⟨r,appended push,rfl⟩

theorem recorded_slot {filter : exposure.Filter}
    (call : exposure.Flow.slot f filter = .ok (k,z)) : Recorded f z := by
  unfold exposure.Flow.slot at call
  obtain ⟨v,push,eq⟩ := returned call
  cases Result.ok_injective eq
  exact Recorded.slot (appended push) rfl

theorem recorded_edge (call : exposure.Flow.edge f k root = .ok z) : Recorded f z := by
  obtain ⟨b,m,spent,outcome⟩ := edge_effect call
  have prior : Recorded f {f with clock := m} := (Charge.spend spent).recorded
  rcases outcome with ⟨_,rfl⟩ | ⟨_,p,r,get,_,rfl⟩
  · exact prior
  exact prior.trans (Recorded.edge (f := {f with clock := m}) get (q := {p with readers := r}) rfl)

theorem installed (h : install f root = .ok (z,k)) :
    Recorded f z ∧ (z.clock.failure = none →
      Retains root f z ∧ k.val = f.sets.val.length ∧ Attached root z k ∧
      z.row_slots.val = f.row_slots.val ++ [k]) := by
  unfold install at h
  obtain ⟨⟨paid,m⟩,spent,h⟩ := returned h
  have time : Recorded f {f with clock := m} := (Charge.spend spent).recorded
  simp only [uncurry_apply_pair] at h
  cases paid with
  | false =>
    simp only [Bool.false_eq_true,↓reduceIte] at h
    cases Result.ok_injective h
    exact ⟨time,fun clear => (stopped spent clear).elim⟩
  | true =>
    rw [ite_eq_left rfl] at h
    obtain ⟨⟨i,g⟩,get,h⟩ := returned h
    obtain ⟨v,push,h⟩ := returned h
    obtain ⟨out,link,h⟩ := returned h
    cases Result.ok_injective h
    have grow := time.trans (recorded_slot get)
    have rows : Recorded g {g with row_slots := v} := Recorded.same rfl rfl rfl rfl rfl rfl
    have final := (grow.trans rows).trans (recorded_edge link)
    refine ⟨final,fun clear => ?_⟩
    unfold exposure.Flow.slot at get
    obtain ⟨ps,add,get⟩ := returned get
    cases Result.ok_injective get
    have tail : ps.val = f.sets.val ++ [blank (.At root)] := appended add
    have atEnd : ps.val[(alloc.vec.Vec.len f.sets).val]? = some (blank (.At root)) := by
      simp [tail]
    obtain ⟨rs,read,frame⟩ := edge atEnd link clear
    refine ⟨⟨?_,?_,final⟩,by simp,?_,?_⟩
    · rw [frame]
      simp [RustM3.write_val,tail]
    · rintro j ⟨p,atJ,ok,back⟩
      have lt := (List.getElem?_eq_some_iff.mp atJ).choose
      unfold Attached
      rw [frame]
      exact ⟨p,by simp [RustM3.write_val,tail,
        List.getElem?_append_left lt,atJ],ok,back⟩
    · unfold Attached
      rw [frame]
      exact ⟨{blank (.At root) with readers := rs},by simp [RustM3.write_val,tail],
        rfl,by simp [read]⟩
    rw [frame]
    exact appended push

end RustM4.Access.Root
