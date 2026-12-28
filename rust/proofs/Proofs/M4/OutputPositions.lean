import Proofs.M4.AssignmentRows
import Proofs.Frames

namespace RustM4.Ownership

open Aeneas.Std katlang_kernel RustM2

variable {l : scope.Level} {values : Slice graph.Node} {i : Usize} {xs : List graph.Node}

def cell (id : graph.Instance) (i : Usize) (n : graph.Node) : scope.Row :=
  ⟨n,id,.Output i⟩

private theorem next {x : graph.Node}
    (tail : values.val.drop i.val = x::xs) :
    values.val[i.val]? = some x ∧ (RustM3.Layout.inc i).val = i.val+1 ∧
      values.val.drop (RustM3.Layout.inc i).val = xs ∧ i.val < values.val.length := by
  have get : values.val[i.val]? = some x := by
    simpa [List.getElem?_drop] using congrArg (fun ys => ys[(0:Nat)]?) tail
  have lt := (List.getElem?_eq_some_iff.mp get).choose
  have step := RustM3.Layout.inc_val i (lt.trans_le values.property)
  exact ⟨get,step,by rw [step,←List.drop_drop,tail];rfl,lt⟩

theorem suffix (id : graph.Instance) (tail : values.val.drop i.val = xs)
    (room : l.written.val.length + xs.length ≤ Usize.max) :
    ∃ v rs, scope.Level.rows_loop1 i l id values = .ok {l with written := v} ∧
      v.val = l.written.val ++ rs ∧ Consecutive id i.val xs rs := by
  induction xs generalizing l i with
  | nil =>
    have endAt := List.getElem?_eq_none (List.drop_eq_nil_iff.mp tail)
    exact ⟨l.written,[],by rw [scope.Level.rows_loop1];simp [fetch,endAt],by simp,.endAt⟩
  | cons x xs ih =>
    obtain ⟨get,inc,after,_⟩ := next tail
    simp only [List.length_cons] at room
    obtain ⟨v,push,eq⟩ := RustM2.push l.written (cell id i x) (by omega)
    obtain ⟨w,rs,run,out,cs⟩ := ih (l := {l with written := v}) after (by simp [eq];omega)
    rw [inc] at cs
    refine ⟨w,cell id i x::rs,?_,by simp [out,eq],.next cs⟩
    rw [scope.Level.rows_loop1]
    unfold cell at push
    simp [fetch,get,push,lift]
    exact run

theorem until_holder (id : graph.Instance) (n : Usize) (tail : values.val.drop i.val = xs)
    (room : l.written.val.length + xs.length ≤ Usize.max) :
    ∃ v j rs, scope.Level.rows_loop0_loop0 l id values i n = .ok ({l with written := v},j) ∧
      v.val = l.written.val ++ rs ∧ Consecutive id i.val (xs.take (n.val-i.val)) rs ∧
      j.val = max i.val (min n.val values.val.length) ∧ rs.length + i.val = j.val := by
  induction xs generalizing l i with
  | nil =>
    have endAt := List.drop_eq_nil_iff.mp tail
    have no : ¬ i < Slice.len values := by simp [UScalar.lt_equiv,endAt]
    refine ⟨l.written,i,[],?_,by simp,by simp;exact .endAt,by omega,by simp⟩
    rw [scope.Level.rows_loop0_loop0]
    split <;> simp [no]
  | cons x xs ih =>
    by_cases earlier : i < n
    · obtain ⟨get,inc,after,lt⟩ := next tail
      have inside : i < Slice.len values := by simpa [UScalar.lt_equiv] using lt
      simp only [List.length_cons] at room
      obtain ⟨v,push,eq⟩ := RustM2.push l.written (cell id i x) (by omega)
      obtain ⟨w,j,rs,run,out,cs,bound,len⟩ := ih (l := {l with written := v}) after
        (by simp [eq];omega)
      have before : i.val < n.val := by simpa [UScalar.lt_equiv] using earlier
      refine ⟨w,j,cell id i x::rs,?_,by simp [out,eq],?_,by omega,by simp;omega⟩
      · rw [scope.Level.rows_loop0_loop0]
        unfold cell at push
        simp [earlier,inside,fetch,get,push,lift]
        exact run
      rw [show n.val-i.val = n.val-(RustM3.Layout.inc i).val+1 by omega,List.take_succ_cons]
      apply Consecutive.next
      rwa [←inc]
    have stop : n.val ≤ i.val := by simpa [UScalar.lt_equiv] using earlier
    exact ⟨l.written,i,[],by rw [scope.Level.rows_loop0_loop0];simp [earlier],by simp,
      by rw [Nat.sub_eq_zero_of_le stop,List.take_zero];exact .endAt,by omega,by simp⟩

end RustM4.Ownership
