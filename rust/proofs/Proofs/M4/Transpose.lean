import Proofs.M4.Cells

/-! The second transpose in row construction. Input buckets are in
signature order. The order of the row numbers inside a bucket can be
arbitrary. There are no assumptions about the returned matrix. -/

namespace RustM4.Rows

open Aeneas.Std katlang_kernel RustM2

abbrev Bucket := exposure.rows.Bucket

def indexed (b : Bucket) (size : Nat) : Prop :=
  (b.rows.val.map UScalar.val).Nodup ∧ ∀ i ∈ b.rows.val, i.val < size

def select (bs : List Bucket) (j : Nat) : List graph.Name :=
  (bs.filter (fun b => decide (j ∈ b.rows.val.map UScalar.val))).map (·.name)

private theorem next (b : Bucket) (bs : List Bucket) (f : Contents) :
    (fun j => add f b.name b.rows.val j ++ select bs j) =
    (fun j => f j ++ select (b::bs) j) := by
  funext j
  by_cases h : j ∈ b.rows.val.map UScalar.val <;>
    simp only [add,select,List.filter_cons,h,decide_true,decide_false,Bool.false_eq_true,
      ite_true,ite_false,List.map_cons,List.append_nil,List.append_assoc,List.singleton_append]

private theorem matrix {size : Nat} {v : Cells} {first : Usize} {f : Contents}
    (t : Table v size first f) {it : Iter Bucket} {bs : List Bucket}
    (rest : Rest it bs)
    (ok : ∀ b ∈ bs, indexed b size)
    (room : ∀ j, j < size → (f j).length + bs.length ≤ Usize.max) :
    ∃ v' first', exposure.rows.transpose_loop1 it v first = .ok (v',first') ∧
      Table v' size first' (fun j => f j ++ select bs j) := by
  induction bs generalizing v first f it with
  | nil =>
    rw [exposure.rows.transpose_loop1,exhausted rest,bind_ok]
    exact ⟨v,first,rfl,by simpa [select] using t⟩
  | cons b bs ih =>
    obtain ⟨k,get,tail⟩ := more rest
    obtain ⟨nd,bounds⟩ := ok b (by simp)
    have r : Rest ⟨alloc.vec.Vec.deref b.rows,0⟩ b.rows.val := by simp [Rest]
    obtain ⟨v',first',run,step⟩ := charge b.name t r nd bounds (by
      intro i hi
      have := room i.val (bounds i hi)
      simp only [List.length_cons] at this
      omega)
    have lt : ∀ j, j < size → (add f b.name b.rows.val j).length + bs.length ≤ Usize.max := by
      intro j hj
      have := room j hj
      simp only [List.length_cons] at this
      unfold add
      split <;> simp <;> omega
    obtain ⟨out,nextRow,done,final⟩ := ih step tail
      (fun a ha => ok a (List.mem_cons_of_mem _ ha)) lt
    rw [next] at final
    refine ⟨out,nextRow,?_,final⟩
    rw [exposure.rows.transpose_loop1,get,bind_ok]
    simp [core.slice.Slice.iter,run,done]

theorem transpose (order : Slice Bucket) (size : Usize)
    (ok : ∀ b ∈ order.val, indexed b size.val) :
    ∃ v first, exposure.rows.transpose order size = .ok (v,first) ∧
      Table v size.val first (select order.val) := by
  obtain ⟨v,run,t⟩ := allocation size (alloc.vec.Vec.new _) size.val (by simp) (by simp)
  obtain ⟨out,nextRow,step,final⟩ := matrix t (rest_start _) ok
    (by intro _ _; simp)
  exact ⟨out,nextRow,by simp [exposure.rows.transpose,run,core.slice.Slice.iter,step],
    by simpa using final⟩

theorem read {v : Cells} {size : Nat} {first : Usize} {f : Contents}
    (t : Table v size first f) (j : Nat) (lt : j < size) :
    (v.val.map (·.val))[j]? = some (f j) := by
  obtain ⟨r,get,eq⟩ := t.cells j lt
  rw [List.getElem?_map,get,Option.map_some,eq]

theorem earliest {v : Cells} {size : Nat} {first : Usize} {f : Contents}
    (t : Table v size first f) (lt : first.val < size) :
    First (v.val.map (·.val)) first.val (f first.val) := by
  exact ⟨read t _ lt,t.hit lt,fun j l => (read t j (by omega)).trans (by rw [t.empty j l])⟩

theorem absent {v : Cells} {size : Nat} {first : Usize} {f : Contents}
    (t : Table v size first f) :
    size ≤ first.val ↔ ∀ j, j < size → f j = [] := by
  constructor
  · intro h j lt
    exact t.empty j (by omega)
  · intro all
    exact Nat.le_of_not_gt fun h => t.hit h (all _ h)

theorem exact_rows {v : Cells} {size : Nat} {first : Usize} {bs : List Bucket}
    (t : Table v size first (select bs)) (sig : (bs.map (·.name)).Nodup)
    (need : Nat → graph.Name → Bool)
    (cover : ∀ b ∈ bs, ∀ j, j < size → (j ∈ b.rows.val.map UScalar.val ↔ need j b.name)) :
    Required (bs.map (·.name)) need size (v.val.map (·.val)) := by
  refine ⟨sig,by simp [t.length],?_⟩
  intro i lt
  rw [read t _ lt]
  unfold select inOrder
  rw [List.filter_map]
  have eq := List.filter_congr (l := bs)
    (p := fun b => decide (i ∈ b.rows.val.map UScalar.val))
    (q := fun b => need i b.name) (fun b hb => by simp [cover b hb i lt])
  rw [eq]
  rfl

end RustM4.Rows
