import Relations.M4.Marked
import Proofs.M4.Frontier

namespace RustM4.Support

open Aeneas.Std katlang_kernel

variable {s t u : Reading} {k : Key} {x : Choice} {ks : List Key} {xs : Bits}

theorem fresh_mark (s : Reading) : Marked s s [] [] :=
  ⟨rfl,⟨rfl,rfl⟩,.nil,fun _ _ => ⟨rfl,rfl⟩⟩

theorem single (left : k.val < s.classes.val.length) (right : k.val < s.unassigned.val.length)
    (x : Choice) : ∃ t, signature.rounds.Reading.fix s k x = .ok t ∧ Marked s t [k] [x] := by
  let t := {s with classes := RustM3.write s.classes k (x.getD false),
                   unassigned := RustM3.write s.unassigned k x.isNone}
  have change (w : alloc.vec.Vec Bool) : core.slice.Slice.get_mut
      (core.slice.index.SliceIndexUsizeSlice Bool) w.slice k =
      .ok (w.val[k.val]?,w.slice.set_opt k) := RustM3.update _ _
  refine ⟨t,?_,rfl,by simp [t,RustM3.write_val],.cons ?_ .nil,?_⟩
  · rcases x with _|(_|_) <;>
      simp [signature.rounds.Reading.fix,lift,alloc.vec.Vec.deref_mut,change,
        List.getElem?_eq_getElem left,List.getElem?_eq_getElem right,t,RustM3.write]
  · simp [Value,t,RustM3.write_val,left,right]
  intro j hj
  have ne : k.val ≠ j.val := fun h => hj (by simp [UScalar.eq_of_val_eq h])
  simp [t,RustM3.write_val,ne]

theorem combine (head : Marked s t [k] [x]) (tail : Marked t u ks xs) (new : k ∉ ks) :
    Marked s u (k::ks) (x::xs) := by
  refine ⟨?_,⟨tail.size.1.trans head.size.1,tail.size.2.trans head.size.2⟩,
    .cons ?_ tail.fresh,?_⟩
  · exact tail.data.trans (congrArg
      (fun r : Reading => {r with classes := u.classes,unassigned := u.unassigned}) head.data)
  · have item : Value t k x := by cases head.fresh with | cons v _ => exact v
    exact ⟨(tail.rest k new).1.trans item.1,(tail.rest k new).2.trans item.2⟩
  intro i hi
  simp at hi
  have same := head.rest i (by simp [hi.1])
  exact ⟨(tail.rest i hi.2).1.trans same.1,(tail.rest i hi.2).2.trans same.2⟩

end RustM4.Support
