import Proofs.M4.Index
import Proofs.M4.Transpose

/-! The first transpose. Each column names a distinct root parameter.
Processing a set of needs cannot add an index to a different name, to a
same-spelled binding in a different owner, or twice to one column. -/

namespace RustM4.Rows

open Aeneas.Std katlang_kernel RustM2

def changed (f : Columns) (i : Nat) (id : graph.Instance) (xs : Needs) : Columns :=
  fun n => f n ++ if (id,n) ∈ keysOf xs then [i] else []

structure Addressed (keys : scope.Index Usize) (sig : List graph.Name) : Prop where
  table : Ownership.Aligned keys
  distinct : sig.Nodup
  positions : ∀ n j, Ownership.Entry keys n 0#usize j ↔ sig[j.val]? = some n

structure Stored (order : Slice Bucket) (sig : List graph.Name) (f : Columns) : Prop where
  names : order.val.map (·.name) = sig
  rows : ∀ b ∈ order.val, b.rows.val.map UScalar.val = f b.name

variable {order : Slice Bucket} {sig : List graph.Name} {f : Columns} {keys : scope.Index Usize}

theorem Stored.congr (s : Stored order sig f) {g : Columns}
    (h : ∀ n ∈ sig, f n = g n) : Stored order sig g := by
  refine ⟨s.names,fun b hb => (s.rows b hb).trans (h b.name ?_)⟩
  rw [←s.names]
  exact List.mem_map.mpr ⟨b,hb,rfl⟩

private theorem address (s : Stored order sig f) {n : graph.Name} {j : Usize}
    (atName : sig[j.val]? = some n) :
    ∃ b, order.val[j.val]? = some b ∧ b.name = n ∧ b.rows.val.map UScalar.val = f n := by
  rw [←s.names,List.getElem?_map] at atName
  cases h : order.val[j.val]? with
  | none => simp [h] at atName
  | some b =>
    simp [h] at atName
    exact ⟨b,rfl,atName,by rw [←atName]; exact s.rows b (List.mem_of_getElem? h)⟩

private theorem missing (s : Stored order sig f) (a : Addressed keys sig) {n : graph.Name}
    (absent : Ownership.Exact keys n 0#usize none) : n ∉ sig := by
  intro mem
  rw [←s.names] at mem
  obtain ⟨i,get⟩ := List.mem_iff_getElem?.mp mem
  have lt := (List.getElem?_eq_some_iff.mp get).choose
  rw [List.length_map] at lt
  have below := lt.trans_le order.property
  let j := Usize.ofNatCore i (by simp [Usize.max,Usize.numBits] at below ⊢;omega)
  have read : sig[j.val]? = some n := by simpa [j,s.names] using get
  cases (absent j).mpr ((a.positions n j).mpr read)

private theorem recorded (s : Stored order sig f) (nd : sig.Nodup)
    {j : Usize} {b : Bucket} (read : order.val[j.val]? = some b)
    {v : Vec Usize} {i : Usize} (eq : v.val = b.rows.val ++ [i]) :
    Stored (order.set_opt j (some {b with rows := v})) sig
      (fun n => f n ++ if b.name = n then [i.val] else []) := by
  have update : (order.set_opt j (some {b with rows := v})).val =
      order.val.set j.val {b with rows := v} := RustM3.write_val ⟨order⟩ j _
  have lt := (List.getElem?_eq_some_iff.mp read).choose
  refine ⟨?_,?_⟩
  · rw [update,List.map_set,←s.names]
    have atKey : (order.val.map (·.name))[j.val]? = some b.name := by simp [read]
    obtain ⟨_,atKey'⟩ := List.getElem?_eq_some_iff.mp atKey
    change (order.val.map (·.name)).set j.val b.name = _
    rw [←atKey',List.set_getElem_self]
  · intro x mem
    rw [update] at mem
    obtain ⟨k,get⟩ := List.mem_iff_getElem?.mp mem
    by_cases same : j.val = k
    · subst k
      simp [lt] at get
      subst x
      simp [eq,s.rows b (List.mem_of_getElem? read)]
    · rw [List.getElem?_set_ne same] at get
      have ne : b.name ≠ x.name := by
        intro sameName
        apply same
        have atName : sig[j.val]? = some b.name := by rw [←s.names];simp [read]
        have other : sig[k]? = some b.name := by rw [←s.names];simp [get,sameName]
        exact (List.Nodup.getElem?_inj (List.getElem?_eq_some_iff.mp atName).choose nd).mp
          (atName.trans other.symm)
      simp [ne,s.rows x (List.mem_of_getElem? get)]

private theorem change (id : graph.Instance) (i : Nat) (f : Columns)
    (x : exposure.Need) (xs : Needs) (fresh : (x.owner,x.name) ∉ keysOf xs) :
    changed (changed f i id [x]) i id xs = changed f i id (x::xs) := by
  funext n
  by_cases same : (id,n) = (x.owner,x.name)
  · simp only [changed,keysOf,List.map_cons,List.map_nil,List.mem_cons,same]
    simp [keysOf] at fresh
    simpa using fresh
  · simp only [changed,keysOf,List.map_cons,List.map_nil,List.mem_cons,same]
    simp

private theorem bump (s : Stored order sig f) (a : Addressed keys sig)
    {x : exposure.Need} {id : graph.Instance} {i : Usize}
    (ok : x.owner = id) (room : (f x.name).length < Usize.max)
    {j : Usize} (entry : Ownership.Entry keys x.name 0#usize j) :
    ∃ b v, order.val[j.val]? = some b ∧ alloc.vec.Vec.push b.rows i = .ok v ∧
      Stored (order.set_opt j (some {b with rows := v})) sig (changed f i.val id [x]) := by
  obtain ⟨b,read,spelling,content⟩ := address s ((a.positions _ _).mp entry)
  obtain ⟨v,push,eq⟩ := RustM2.push b.rows i (by simpa [←content] using room)
  refine ⟨b,v,read,push,(recorded s a.distinct read eq).congr ?_⟩
  intro n _
  simp [changed,keysOf,spelling,ok,eq_comm]

theorem column (s : Stored order sig f) (a : Addressed keys sig) (id : graph.Instance)
    (i : Usize) {xs : Needs} {it : Iter exposure.Need}
    (rest : Rest it xs) (unique : (keysOf xs).Nodup)
    (room : ∀ n, (id,n) ∈ keysOf xs → (f n).length < Usize.max) :
    ∃ out, exposure.rows.Flow.charge_rows_loop0_loop0 it id keys order i = .ok (id,out) ∧
      Stored out sig (changed f i.val id xs) := by
  induction xs generalizing it order f with
  | nil =>
    rw [exposure.rows.Flow.charge_rows_loop0_loop0,exhausted rest,bind_ok]
    exact ⟨order,rfl,by rw [show changed f i.val id [] = f by funext n; simp [changed,keysOf]]; exact s⟩
  | cons x xs ih =>
    obtain ⟨j,get,tail⟩ := more rest
    obtain ⟨fresh,nd⟩ := List.nodup_cons.mp unique
    have space : ∀ n, (id,n) ∈ keysOf xs →
        (changed f i.val id [x] n).length < Usize.max := by
      intro n mem
      have ne : (id,n) ≠ (x.owner,x.name) := fun h => fresh (by change (x.owner,x.name) ∈ keysOf xs; rwa [←h])
      have bound := room n (List.mem_cons_of_mem _ mem)
      unfold changed
      rw [ite_eq_right (by simpa [keysOf] using ne),List.append_nil]
      exact bound
    rw [exposure.rows.Flow.charge_rows_loop0_loop0,get,bind_ok]
    rw [←change id i.val f x xs fresh]
    by_cases hit : x.owner = id
    · simp [hit]
      obtain ⟨res,lookup,entry⟩ := Ownership.indexed a.table x.name 0#usize
      rw [lookup,bind_ok]
      cases res with
      | none =>
        have skip := missing s a entry
        exact ih (s.congr (g := changed f i.val id [x]) (by
          intro n hn
          have ne : n ≠ x.name := by rintro rfl; contradiction
          simp [changed,keysOf,ne])) tail nd space
      | some slot =>
        have cap := room x.name (by simp [keysOf,hit])
        obtain ⟨b,v,read,push,t⟩ := bump (i := i) s a hit cap ((entry slot).mp rfl)
        obtain ⟨out,run,last⟩ := ih t tail nd space
        refine ⟨out,?_,last⟩
        have loc : core.slice.Slice.get_mut (core.slice.index.SliceIndexUsizeSlice Bucket)
            order slot = .ok (order.val[slot.val]?,order.set_opt slot) := rfl
        simp [loc,read,push,run]
    · simp [hit]
      exact ih (s.congr (g := changed f i.val id [x]) (by
        intro n _
        simp [changed,keysOf,Ne.symm hit])) tail nd space

end RustM4.Rows
