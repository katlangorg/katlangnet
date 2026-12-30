import Proofs.M4.Slots

/-! Both checked lists are traversed at equal length. Payment
for the next push comes from the remaining suffix even if a
previous item has already failed. A retained failure suppresses
all further calls to the item reader. -/

namespace RustM4.DeliveryProof

open Aeneas.Std katlang_kernel RustM2

theorem combined {α β : Type} (w : Slice β)
    (step : α → β → Result (core.result.Result β source.Limit))
    (loop : Cursor α → Vec β → Option source.Limit → Result (Vec β × Option source.Limit))
    (stop : ∀ i a f, Rest i.iter [] → loop i a f = .ok (a,f))
    (failed : ∀ i j x a e, core.iter.adapters.enumerate.IteratorEnumerate.next
      (core.iter.traits.iterator.IteratorSliceIter α) i = .ok (some (i.count,x),j) →
      loop i a (some e) = loop j a (some e))
    (work : ∀ i j x a y, core.iter.adapters.enumerate.IteratorEnumerate.next
      (core.iter.traits.iterator.IteratorSliceIter α) i = .ok (some (i.count,x),j) →
      w.val[i.count.val]? = some y →
      loop i a none = (do
        let r ← step x y
        match r with
        | .Ok item => do
            let a' ← alloc.vec.Vec.push a item
            loop j a' none
        | .Err e => loop j a (some e)))
    {xs : List α} {i : Cursor α} (rest : Rest i.iter xs)
    (width : i.count.val + xs.length = w.val.length)
    (valid : ∀ x ∈ xs, ∀ y, ∃ r, step x y = .ok r)
    (a : Vec β) (f : Option source.Limit) (paid : a.val.length ≤ i.count.val) :
    ∃ v, loop i a f = .ok v := by
  induction xs generalizing i a f with
  | nil => exact ⟨_,stop _ _ _ rest⟩
  | cons x xs ih =>
    obtain ⟨j,get,tail,count⟩ := RustM4.advance (it := i) rest (width.trans_le w.property)
    simp only [List.length_cons] at width
    have lt : i.count.val < w.val.length := by omega
    have len : j.count.val + xs.length = w.val.length := by omega
    have next := ih tail len (fun p mem => valid p (List.mem_cons_of_mem _ mem))
    cases f with
    | some e =>
      rw [failed _ _ _ _ _ get]
      exact next _ _ (by omega)
    | none =>
      obtain ⟨r,check⟩ := valid x (by simp) w.val[i.count.val]
      rw [work _ _ _ _ _ get (List.getElem?_eq_getElem lt),check,bind_ok]
      cases r with
      | Err => exact next _ _ (by omega)
      | Ok item =>
        obtain ⟨v,put,size⟩ := push a item (lt_of_le_of_lt paid (lt.trans_le w.property))
        simp only [put,bind_ok]
        exact next _ _ (by simp [size,count,paid])

end RustM4.DeliveryProof
