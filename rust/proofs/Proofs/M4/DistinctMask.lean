import Proofs.M4.Positions
import Proofs.M4.Refutation

namespace RustM4.Support

open Aeneas.Std katlang_kernel KatLang.SignatureCompletion

variable {a : Assignment} {ks : List Key} {v w : Marking} {xs ys : List Nat}

theorem back_class (valid : validClass ks ys) (d : ks.Nodup) :
    pick ks (positions ks ys) = ys :=
  represented d valid (back ks ys)

theorem one_mask (d : ks.Nodup) (closed : Complete a.values.val)
    (len : a.values.val.length = ks.length) (left : Extends a.values.val v)
    (right : Extends a.values.val w) : pick ks v = pick ks w := by
  refine represented d (filtered _ _) ?_
  intro j k hit
  rw [represents_pick d w j k hit]
  exact consistent closed len right left j (List.getElem?_eq_some_iff.mp hit).choose

theorem single_class (d : ks.Nodup) (closed : Complete a.values.val)
    (len : a.values.val.length = ks.length)
    (first : validClass ks xs) (second : validClass ks ys)
    (left : belongs ks a xs) (right : belongs ks a ys) : xs = ys := by
  have eq := one_mask d closed len left right
  rwa [back_class first d,back_class second d] at eq

theorem marked_as (d : ks.Nodup) (closed : Complete a.values.val)
    (len : a.values.val.length = ks.length)
    (ext : Extends a.values.val v) : Marks a (classOf (pick ks v)) 0 ks := by
  intro j k get
  have size := (List.getElem?_eq_some_iff.mp get).choose
  rw [Nat.zero_add,represents_pick d v j k get]
  exact bit_at closed (by rwa [len]) ext

theorem marked_original (closed : Complete a.values.val) (len : a.values.val.length = ks.length)
    (ext : belongs ks a xs) : Marks a (classOf xs) 0 ks := by
  intro j k get
  have size := (List.getElem?_eq_some_iff.mp get).choose
  rw [Nat.zero_add,back ks xs j k get]
  exact bit_at closed (by rwa [len]) ext

end RustM4.Support
