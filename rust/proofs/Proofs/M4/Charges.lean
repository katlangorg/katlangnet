import Proofs.M4.Columns

/-! Composition of both transposes. The only input about the propagated
sets is that each row points to one of them and that it is a set. No
assumption about the order of its requirements or their owners is needed. -/

namespace RustM4.Rows

open Aeneas.Std katlang_kernel RustM2

structure Seen (flow : exposure.Flow) (root : graph.Instance) (f : Columns) (i : Nat) : Prop where
  bound : ∀ n, (f n).length ≤ i
  unique : ∀ n, (f n).Nodup
  actual : ∀ n j, j ∈ f n ↔ j < i ∧ refers flow root j n

variable {flow : exposure.Flow} {root : graph.Instance} {f : Columns}

private theorem Seen.step {i : Nat} {xs : Needs} (seen : Seen flow root f i)
    (exactly : ∀ n, refers flow root i n = decide ((root,n) ∈ keysOf xs)) :
    Seen flow root (changed f i root xs) (i+1) := by
  constructor
  · intro n
    have := seen.bound n
    unfold changed
    split <;> simp <;> omega
  · intro n
    have fresh : i ∉ f n := fun mem => (Nat.lt_irrefl i) ((seen.actual n i).mp mem).1
    unfold changed
    split
    · simp [List.nodup_append,seen.unique]
      intro x hx eq
      exact fresh (by rwa [←eq])
    · simp [seen.unique]
  · intro n j
    by_cases h : j = i
    · subst j
      by_cases existsAt : (root,n) ∈ keysOf xs <;>
        simp [changed,existsAt,seen.actual,exactly]
    · have eq : j < i + 1 ↔ j < i := by omega
      unfold changed
      split <;> simp [h,eq,seen.actual]

private theorem located {slot : exposure.Slot} {s : exposure.Set}
    (read : flow.sets.val[slot.val]? = some s) : exposure.Flow.set flow slot = .ok s := by
  have d : (alloc.vec.Vec.deref flow.sets).val = flow.sets.val := Slice.from_val _ _
  simp [exposure.Flow.set,fetch,d,read]

abbrev across (it : Cursor exposure.Slot) (v : exposure.Flow) (id : graph.Instance)
    (keys : scope.Index Usize) (order : Slice Bucket) :=
  exposure.rows.Flow.charge_rows_loop0 it v.levels v.sets v.places v.row_slots v.bundles
    v.joined v.distinct v.accepted v.work v.clock id keys order

private theorem scan {order : Slice Bucket} {sig : List graph.Name} {keys : scope.Index Usize}
    (valid : ValidRows flow) (s : Stored order sig f) (a : Addressed keys sig)
    {it : Cursor exposure.Slot} {xs : List exposure.Slot}
    (rest : Rest it.iter xs) (seen : Seen flow root f it.count.val)
    (remaining : flow.row_slots.val.drop it.count.val = xs)
    (len : it.count.val + xs.length = flow.row_slots.val.length) :
    ∃ out g, across it flow root keys order = .ok out ∧
      Stored out sig g ∧ Seen flow root g flow.row_slots.val.length := by
  induction xs generalizing it order f with
  | nil =>
    unfold across
    rw [exposure.rows.Flow.charge_rows_loop0,last rest,bind_ok]
    simp only [List.length_nil,Nat.add_zero] at len
    exact ⟨_,_,rfl,s,by rwa [←len]⟩
  | cons slot xs ih =>
    obtain ⟨j,get,tail,count⟩ := RustM4.advance (it := it) rest (len.trans_le flow.row_slots.property)
    simp only [List.length_cons] at len
    have l : it.count.val < flow.row_slots.val.length := by omega
    rw [List.drop_eq_getElem_cons l] at remaining
    obtain ⟨atSlot,after⟩ := List.cons.inj remaining
    have read : flow.row_slots.val[it.count.val]? = some slot := by simp [l,atSlot]
    obtain ⟨set,atSet,nd⟩ := valid slot (List.mem_of_getElem? read)
    have r : Rest ⟨alloc.vec.Vec.deref set.needs,0⟩ set.needs.val := by simp [Rest]
    have room : ∀ n, (root,n) ∈ keysOf set.needs.val → (f n).length < Usize.max :=
      fun n _ => lt_of_le_of_lt (seen.bound n) (l.trans_le flow.row_slots.property)
    obtain ⟨columns,step,s'⟩ := column s a root it.count r nd room
    have seen' : Seen flow root (changed f it.count.val root set.needs.val) j.count.val := by
      rw [count]
      exact seen.step (by intro n; simp [refers,read,atSet])
    obtain ⟨out,g,run,final,all⟩ := ih s' tail seen' (by rwa [count]) (by omega)
    refine ⟨out,g,?_,final,all⟩
    unfold across at run ⊢
    rw [exposure.rows.Flow.charge_rows_loop0,get,bind_ok]
    have found := located atSet
    cases flow
    simp [found,core.slice.Slice.iter,step,run]

theorem charges {order : Slice Bucket} {sig : List graph.Name} {keys : scope.Index Usize}
    (valid : ValidRows flow) (root : graph.Instance) (s : Stored order sig (fun _ => []))
    (a : Addressed keys sig) :
    ∃ out, exposure.rows.Flow.charge_rows flow root keys order = .ok out ∧
      out.val.map (·.name) = sig ∧
      (∀ b ∈ out.val, indexed b flow.row_slots.val.length) ∧
      ∀ b ∈ out.val, ∀ j, j < flow.row_slots.val.length →
        (j ∈ b.rows.val.map UScalar.val ↔ refers flow root j b.name) := by
  let it : Cursor exposure.Slot := ⟨⟨alloc.vec.Vec.deref flow.row_slots,0⟩,0#usize⟩
  have rest : Rest it.iter flow.row_slots.val := by simp [Rest,it]
  have seen : Seen flow root (fun _ => []) it.count.val := by constructor <;> simp [it]
  obtain ⟨out,g,run,fin,full⟩ := scan valid s a rest seen (by simp [it]) (by simp [it])
  refine ⟨out,?_,fin.names,?_,?_⟩
  · simpa only [exposure.rows.Flow.charge_rows,core.slice.Slice.iter,
      core.iter.traits.iterator.Iterator.enumerate.trait_default,
      core.iter.traits.iterator.Iterator.enumerate.default,bind_ok,it,across] using run
  · intro b hb
    refine ⟨by rw [fin.rows b hb];exact full.unique b.name,?_⟩
    intro i hi
    have mem : i.val ∈ g b.name := by rw [←fin.rows b hb]; exact List.mem_map.mpr ⟨i,hi,rfl⟩
    exact ((full.actual _ _).mp mem).1
  · intro b hb j lt
    rw [fin.rows b hb,full.actual]
    simp [lt]

end RustM4.Rows
