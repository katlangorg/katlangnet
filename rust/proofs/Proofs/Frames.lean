import Proofs.Write
import Proofs.TapeWrite

/-! A reused vector implements a LIFO sequence. Storage past its
active prefix carries no information. Popping never needs a bound
on that unused suffix. Pushing changes exactly one position there
or extends an exhausted vector. -/

namespace RustM3

open Aeneas.Std katlang_kernel RustM2

structure Slots {α : Type} (v : Vec α) (i : Usize) (xs : List α) : Prop where
  size : i.val = xs.length
  data : ∃ tail, v.val = xs.reverse ++ tail

namespace Slots

variable {α : Type} {v : Vec α} {i : Usize} {xs : List α} {x : α}

theorem empty : Slots (alloc.vec.Vec.new α) 0#usize [] := ⟨by simp,[],by simp⟩

theorem untouched (v : Vec α) (i : Usize) :
    (⟨v.slice.set_opt i none⟩ : Vec α) = v := by
  apply alloc.vec.Vec.ext
  change (v.slice.set_opt i none).val = v.slice.val
  rw [Slice.set_opt_val_eq]
  generalize v.slice.val = xs, i.val = j
  induction xs generalizing j with
  | nil => rfl
  | cons u us ih => cases j <;> simp [List.set_opt,ih]

def store (v : Vec α) (i : Usize) (x : α) : Result (Vec α) :=
  match v.val[i.val]? with
  | none => alloc.vec.Vec.push ⟨v.slice.set_opt i none⟩ x
  | some _ => .ok (write v i x)

theorem more (h : Slots v i xs) (x : α) (room : xs.length < Usize.max) :
    ∃ w, store v i x = .ok w ∧ Slots w (Layout.inc i) (x::xs) := by
  have length := h.size
  have n : i.val = xs.reverse.length := by simpa using length
  have size : (Layout.inc i).val = (x::xs).length := by
    rw [Layout.inc_val i (by omega),length,List.length_cons]
  obtain ⟨tail,shape⟩ := h.data
  cases tail with
  | nil =>
    have full : v.val.length = i.val := by simp [shape,length]
    obtain ⟨w,get,eq⟩ := RustM2.push v x (by omega)
    refine ⟨w,?_,size,[],?_⟩
    · simp [store,untouched,List.getElem?_eq_none full.le,get]
    simp [eq,shape]
  | cons a rest =>
    have read : v.val[i.val]? = some a := by rw [shape,n];simp
    refine ⟨write v i x,by simp [store,read],size,rest,?_⟩
    rw [write_val,shape,n,List.set_append_right _ _ le_rfl]
    simp

def dec (i : Usize) := core.num.Usize.saturating_sub i 1#usize

theorem less (h : Slots v i (x::xs)) :
    i ≠ 0#usize ∧ v.val[(dec i).val]? = some x ∧ Slots v (dec i) xs := by
  have len := h.size
  have low : (dec i).val = xs.length := by simp [dec,sub_val,len]
  obtain ⟨tail,shape⟩ := h.data
  refine ⟨by simp [len],?_,low,x::tail,by simp [shape]⟩
  rw [shape,low,List.reverse_cons,List.append_assoc,show xs.length = xs.reverse.length by simp]
  simp

end Slots
end RustM3
