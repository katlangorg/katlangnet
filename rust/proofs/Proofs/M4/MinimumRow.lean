import Proofs.M4.Transpose
import Proofs.M4.RootSlot
import Proofs.Frames

/-! A returned transpose records the least occupied row even before
proving the provenance of the buckets. Repeated indices may append
several names. An out-of-range index cannot lower the running minimum. -/

namespace RustM4.Rows

open Aeneas.Std katlang_kernel RustM2

private theorem indices {size : Nat} {v out : Cells} {first last : Usize} {f : Contents}
    {it : Iter Usize} {ids : List Usize} {binderKey : graph.Name}
    (t : Table v size first f) (rest : Rest it ids)
    (call : exposure.rows.transpose_loop1_loop0 it v first binderKey = .ok (out,last)) :
    ∃ h, Table out size last h := by
  induction ids generalizing v first f it with
  | nil =>
    rw [exposure.rows.transpose_loop1_loop0,exhausted rest,bind_ok] at call
    obtain ⟨rfl,rfl⟩ := Prod.mk.inj (Result.ok_injective call)
    exact ⟨_,t⟩
  | cons i ids ih =>
    obtain ⟨j,get,tail⟩ := more rest
    have edit := RustM3.update v i
    simp only [alloc.vec.Vec.deref_mut] at edit
    rw [exposure.rows.transpose_loop1_loop0,get,bind_ok] at call
    by_cases valid : i.val < size
    · obtain ⟨row,found,content⟩ := t.cells _ valid
      simp only [lift,alloc.vec.Vec.deref_mut,bind_ok,uncurry_apply_pair] at call
      rw [edit,bind_ok] at call
      simp only [found,uncurry_apply_pair] at call
      obtain ⟨_,editRow,call⟩ := returned call
      obtain ⟨m,put,editRow⟩ := returned editRow
      cases Result.ok_injective editRow
      have step := t.put binderKey i valid (r := m) (by rw [Access.Root.appended put,content])
      apply ih step tail
      unfold earlier
      split <;> rename_i h <;> simp only [UScalar.lt_equiv] at h <;>
        simpa [h,RustM3.write] using call
    have absent : v.val[i.val]? = none := List.getElem?_eq_none (by rw [t.length];omega)
    have late : ¬ i.val < first.val := by
      have := t.limit
      omega
    apply ih t tail
    simpa [lift,alloc.vec.Vec.deref_mut,edit,absent,late,RustM3.Slots.untouched] using call

private theorem buckets {size : Nat} {v out : Cells} {first last : Usize} {f : Contents}
    {it : Iter Bucket} {bs : List Bucket}
    (t : Table v size first f) (rest : Rest it bs)
    (call : exposure.rows.transpose_loop1 it v first = .ok (out,last)) :
    ∃ h, Table out size last h := by
  induction bs generalizing v first f it with
  | nil =>
    rw [exposure.rows.transpose_loop1,exhausted rest,bind_ok] at call
    obtain ⟨rfl,rfl⟩ := Prod.mk.inj (Result.ok_injective call)
    exact ⟨_,t⟩
  | cons b bs ih =>
    obtain ⟨j,get,tail⟩ := more rest
    rw [exposure.rows.transpose_loop1,get,bind_ok] at call
    simp only [core.slice.Slice.iter,bind_ok] at call
    obtain ⟨⟨mid,k⟩,run,call⟩ := returned call
    have r : Rest ⟨alloc.vec.Vec.deref b.rows,0⟩ b.rows.val := by simp [Rest]
    obtain ⟨_,step⟩ := indices t r run
    exact ih step tail call

theorem minimum_row {order : Slice Bucket} {size first : Usize} {v : Cells}
    (call : exposure.rows.transpose order size = .ok (v,first))
    (inside : first.val < v.val.length) :
    v.val.length = size.val ∧ ∃ ns, First (v.val.map (·.val)) first.val ns := by
  obtain ⟨_,run,t⟩ := allocation size (alloc.vec.Vec.new _) size.val (by simp) (by simp)
  simp only [exposure.rows.transpose,run,core.slice.Slice.iter,bind_ok] at call
  obtain ⟨_,done⟩ := buckets t (rest_start order) call
  exact ⟨done.length,_,earliest done (by rwa [←done.length])⟩

end RustM4.Rows
