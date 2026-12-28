import Proofs.M4.ReadGuards

namespace RustM4.Support

open Aeneas.Std katlang_kernel

variable {pos : scope.Index Usize} {ks : List Key} {k i : Key}

theorem extend_pos (valid : Ownership.Aligned pos) (atIndex : Positioned pos ks)
    (len : pos.entries.val.length = ks.length) (fresh : k ∉ ks)
    (count : i.val = ks.length) (room : ks.length < Usize.max) :
    ∃ t, scope.Index.insert pos k 0#usize i = .ok (true,t) ∧ Ownership.Aligned t ∧
      Positioned t (ks ++ [k]) ∧ t.entries.val.length = ks.length + 1 := by
  obtain ⟨b,t,insert,ok,new,more⟩ := Ownership.insert valid k 0#usize i (by omega)
  have yes : b = true := new.mpr (by
    rintro ⟨j,entry⟩
    exact fresh (List.mem_of_getElem? ((atIndex k j).mp entry)))
  subst b
  obtain ⟨size,lookup⟩ := more
  refine ⟨t,insert,ok,?_,by simp [size,len]⟩
  intro x j
  rw [lookup,atIndex]
  by_cases earlier : j.val < ks.length
  · have ne : j.val ≠ i.val := by omega
    rw [List.getElem?_append_left earlier]
    simp [ne]
  rw [List.getElem?_eq_none (by omega : ks.length ≤ j.val),List.getElem?_append_right (by omega)]
  by_cases equal : j.val = i.val
  · have eq : j = i := UScalar.eq_of_val_eq equal
    subst j
    simp [count,eq_comm]
  have lt : 1 ≤ j.val - ks.length := by omega
  rw [List.getElem?_eq_none (by simpa using lt : [k].length ≤ j.val - ks.length)]
  simp [equal]

end RustM4.Support
