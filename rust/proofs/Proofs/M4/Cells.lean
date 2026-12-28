import Proofs.M4.Iteration
import Proofs.Write
import Relations.M4.Rows

/-! A traversal of the row index of one name writes exactly one extra
entry in each selected cell. The current minimum is maintained independently
of the cell contents and equals the first nonempty position. -/

namespace RustM4.Rows

open Aeneas.Std katlang_kernel RustM2

abbrev Cells := Vec (Vec graph.Name)
abbrev Contents := Nat → List graph.Name

structure Table (v : Cells) (size : Nat) (first : Usize) (f : Contents) : Prop where
  length : v.val.length = size
  cells : ∀ j, j < size → ∃ r, v.val[j]? = some r ∧ r.val = f j
  limit : first.val ≤ size
  empty : ∀ j, j < first.val → f j = []
  hit : first.val < size → f first.val ≠ []

def add (f : Contents) (n : graph.Name) (ids : List Usize) : Contents :=
  fun j => f j ++ if j ∈ ids.map UScalar.val then [n] else []

private theorem added (f : Contents) (n : graph.Name) (i : Usize) (is : List Usize)
    (fresh : i.val ∉ is.map UScalar.val) :
    add (add f n [i]) n is = add f n (i::is) := by
  funext j
  by_cases eq : j = i.val
  · subst j
    simp [add,fresh]
  · simp [add,eq]

theorem allocation (size : Usize) (v : Cells) (left : Nat)
    (len : v.val.length + left = size.val)
    (empty : ∀ x ∈ v.val, x.val = []) :
    ∃ r, exposure.rows.transpose_loop0 size v = .ok r ∧
      Table r size.val size (fun _ => []) := by
  induction left generalizing v with
  | zero =>
    simp only [Nat.add_zero] at len
    have no : ¬alloc.vec.Vec.len v < size := by simp [UScalar.lt_equiv,len]
    refine ⟨v,by rw [exposure.rows.transpose_loop0,ite_eq_right no],
      ⟨len,?_,le_rfl,fun _ _ => rfl,by simp⟩⟩
    intro j lt
    have l : j < v.val.length := by omega
    exact ⟨_,List.getElem?_eq_getElem l,empty _ (List.getElem_mem l)⟩
  | succ left ih =>
    have yes : alloc.vec.Vec.len v < size := by simp [UScalar.lt_equiv]; omega
    have le : size.val ≤ Usize.max := by
      simp only [Usize.max,Usize.numBits]
      exact Nat.le_sub_one_of_lt size.hBounds
    have lt : v.val.length < Usize.max := by omega
    obtain ⟨u,push,eq⟩ := RustM2.push v (alloc.vec.Vec.new graph.Name) lt
    rw [exposure.rows.transpose_loop0,ite_eq_left yes,push,bind_ok]
    apply ih
    · simp [eq]
      omega
    · rw [eq]
      simp only [List.mem_append,List.mem_singleton]
      rintro x (h|rfl)
      · exact empty x h
      · rfl

def earlier (i f : Usize) : Usize := if i < f then i else f

theorem earlier_val (i f : Usize) : (earlier i f).val = min i.val f.val := by
  unfold earlier
  split
  next h => simp only [UScalar.lt_equiv] at h; exact (min_eq_left h.le).symm
  next h => simp only [UScalar.lt_equiv] at h; exact (min_eq_right (Nat.le_of_not_gt h)).symm

theorem Table.put {v : Cells} {size : Nat} {first : Usize} {f : Contents}
    (t : Table v size first f) (n : graph.Name) (i : Usize) (ok : i.val < size)
    {r : Vec graph.Name} (eq : r.val = f i.val ++ [n]) :
    Table (RustM3.write v i r) size (earlier i first) (add f n [i]) := by
  have limit := t.limit
  refine ⟨by simp [RustM3.write_val,t.length],?_,by rw [earlier_val];omega,?_,?_⟩
  · intro j lt
    by_cases same : j = i.val
    · subst j
      refine ⟨r,?_,by simp [add,eq]⟩
      simp [RustM3.write_val,show i.val < v.val.length from by rwa [t.length]]
    · obtain ⟨u,prev,val⟩ := t.cells j lt
      exact ⟨u,by simp [RustM3.write_val,Ne.symm same,prev],
        by simp [add,same,val]⟩
  · rw [earlier_val]
    intro j lt
    simp [add,show j ≠ i.val from by omega,t.empty j (by omega)]
  · rw [earlier_val]
    intro lt
    by_cases le : i.val ≤ first.val
    · simp [add,min_eq_left le]
    · have h : first.val < size := by omega
      simp [add,min_eq_right (show first.val ≤ i.val from by omega),
        show first.val ≠ i.val from by omega,t.hit h]

theorem charge (n : graph.Name) {size : Nat} {v : Cells} {first : Usize} {f : Contents}
    (t : Table v size first f) {it : Iter Usize} {ids : List Usize} (rest : Rest it ids)
    (unique : (ids.map UScalar.val).Nodup)
    (ok : ∀ i ∈ ids, i.val < size)
    (room : ∀ i ∈ ids, (f i.val).length < Usize.max) :
    ∃ v' first', exposure.rows.transpose_loop1_loop0 it v first n = .ok (v',first') ∧
      Table v' size first' (add f n ids) := by
  induction ids generalizing v first f it with
  | nil =>
    rw [exposure.rows.transpose_loop1_loop0,exhausted rest,bind_ok]
    exact ⟨v,first,rfl,by rw [show add f n [] = f by funext j; simp [add]];exact t⟩
  | cons i ids ih =>
    obtain ⟨j,get,tail⟩ := more rest
    have bound := ok i (by simp)
    obtain ⟨row,found,content⟩ := t.cells _ bound
    obtain ⟨row',push,eq⟩ := RustM2.push row n (by rw [content]; exact room i (by simp))
    have step := t.put n i bound (r := row') (by rw [eq,content])
    obtain ⟨fresh,nd⟩ := List.nodup_cons.mp unique
    have space : ∀ k ∈ ids, (add f n [i] k.val).length < Usize.max := by
      intro k hk
      have ne : k.val ≠ i.val := by
        intro same
        exact fresh (List.mem_map.mpr ⟨k,hk,same⟩)
      simpa [add,ne] using room k (List.mem_cons_of_mem _ hk)
    obtain ⟨out,next,run,final⟩ := ih step tail nd
      (fun k hk => ok _ (List.mem_cons_of_mem _ hk)) space
    rw [added _ _ _ _ fresh] at final
    refine ⟨out,next,?_,final⟩
    have location := RustM3.update v i
    simp only [alloc.vec.Vec.deref_mut] at location
    rw [exposure.rows.transpose_loop1_loop0,get,bind_ok]
    simp [lift,alloc.vec.Vec.deref_mut,location,found,push]
    unfold earlier at run
    split <;> rename_i h <;> simpa [h,RustM3.write] using run

end RustM4.Rows
