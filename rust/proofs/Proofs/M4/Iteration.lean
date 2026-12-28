import Proofs.Primitives

/-! Indexed iteration in the extracted passes. The consumed prefix fixes the
next index. A successful read always comes from the same immutable slice. -/

namespace RustM4

open Aeneas.Std katlang_kernel RustM2

theorem returned {α β : Type} {x : Result α} {f : α → Result β} {v : β}
    (h : Aeneas.Std.bind x f = .ok v) : ∃ a, x = .ok a ∧ f a = .ok v := by
  cases x with
  | ret a => exact ⟨a,rfl,by simpa using h⟩
  | div | vis => simp at h

abbrev Cursor (α : Type) := core.iter.adapters.enumerate.Enumerate (Iter α)

theorem advance {α : Type} {p : α} {ps : List α} {it : Cursor α}
    (h : Rest it.iter (p::ps)) (len : it.count.val + (p::ps).length ≤ Usize.max) :
    ∃ j, core.iter.adapters.enumerate.IteratorEnumerate.next
        (core.iter.traits.iterator.IteratorSliceIter α) it =
          .ok (some (it.count,p),j) ∧ Rest j.iter ps ∧ j.count.val = it.count.val + 1 := by
  obtain ⟨k,get,hk⟩ := more h
  simp only [List.length_cons] at len
  obtain ⟨n,add,eq⟩ := RustBinder.total (Usize.add_spec (x := it.count) (y := 1#usize)
    (by simp; omega))
  exact ⟨⟨k,n⟩,by simp [core.iter.adapters.enumerate.IteratorEnumerate.next,get,add],hk,
    by simpa using eq⟩

theorem last {α : Type} {it : Cursor α} (h : Rest it.iter []) :
    core.iter.adapters.enumerate.IteratorEnumerate.next
      (core.iter.traits.iterator.IteratorSliceIter α) it = .ok (none,it) := by
  simp [core.iter.adapters.enumerate.IteratorEnumerate.next,exhausted h]

theorem fetch {α : Type} (s : Slice α) (i : Usize) :
    core.slice.Slice.get (core.slice.index.SliceIndexUsizeSlice α) s i =
      .ok (s.val[i.val]?) := by rfl

theorem pushed {α : Type} {v w : Vec α} {x : α}
    (room : v.val.length < Usize.max) (h : alloc.vec.Vec.push v x = .ok w) :
    w.val = v.val ++ [x] := by
  obtain ⟨z,done,eq⟩ := RustM2.push v x room
  cases Result.ok_injective (done.symm.trans h)
  exact eq

end RustM4
