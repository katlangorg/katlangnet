import Proofs.M4.RoundEdit

namespace RustM4.Rounds

open Aeneas.Std katlang_kernel RustM2

variable {a : Reading} {keys : Slice Key} {ks : List Key} {vs : Slice Answer}

private theorem write {it : Cursor Key} (tail : Rest it.iter ks) (ok : valid a ks)
    (distinct : ks.Nodup) (pos : it.count.val + ks.length = vs.val.length) :
    ∃ t, signature.rounds.Reading.install_loop it a vs = .ok t ∧
      Updates a t ks (vs.val.drop it.count.val) := by
  induction ks generalizing it a with
  | nil =>
    rw [signature.rounds.Reading.install_loop,last tail,bind_ok]
    exact ⟨a,rfl,by simpa [List.drop_eq_nil_of_le (by simpa using pos.ge :
      vs.val.length ≤ it.count.val)] using idle a⟩
  | cons k ks ih =>
    obtain ⟨j,step,next,count⟩ := RustM4.advance tail (pos.trans_le vs.property)
    simp only [List.length_cons] at pos
    have fits : it.count.val < vs.val.length := by omega
    obtain ⟨b,put,one⟩ := put (ok k List.mem_cons_self) vs.val[it.count.val]
    obtain ⟨free,nodup⟩ := List.nodup_cons.mp distinct
    obtain ⟨t,run,ok'⟩ := ih next (drop_first ok one.size) nodup (by omega)
    rw [count] at ok'
    refine ⟨t,?_,?_⟩
    · rw [signature.rounds.Reading.install_loop,step,bind_ok]
      simpa [fetch,List.getElem?_eq_getElem fits,put] using run
    rw [List.drop_eq_getElem_cons fits]
    exact combined one ok' free

theorem install (ok : valid a keys.val) (distinct : keys.val.Nodup)
    (size : keys.val.length = vs.val.length) :
    ∃ t, signature.rounds.Reading.install a keys vs = .ok t ∧ Updates a t keys.val vs.val := by
  let it : Cursor Key := ⟨⟨keys,0⟩,0#usize⟩
  obtain ⟨t,run,full⟩ := write (it := it) (vs := vs) (by simp [Rest,it]) ok distinct
    (by simpa [it] using size)
  refine ⟨t,?_,by simpa [it] using full⟩
  simpa [signature.rounds.Reading.install,it,core.slice.Slice.iter,
    core.iter.traits.iterator.Iterator.enumerate.trait_default,
    core.iter.traits.iterator.Iterator.enumerate.default] using run

theorem reset (ok : valid a keys.val) (distinct : keys.val.Nodup) (x : Answer) :
    ∃ t, signature.rounds.Reading.reset a keys x = .ok t ∧
      Updates a t keys.val (List.replicate keys.val.length x) := by
  let it : Iter Key := ⟨keys,0⟩
  have go : SharedSlice.Insts.CoreIterTraitsCollectIntoIteratorSharedIter.into_iter keys = .ok it := rfl
  simpa [signature.rounds.Reading.reset,go] using clear (it := it) (by simp [Rest,it]) ok distinct x

private theorem read {it} (tail : Rest it ks) (ok : valid a ks) {v : Values}
    (room : v.val.length + ks.length ≤ Usize.max) :
    ∃ z, signature.rounds.Reading.snapshot_loop it a v = .ok z ∧ z.val = v.val ++ ks.map (cell a) := by
  induction ks generalizing it v with
  | nil =>
    rw [signature.rounds.Reading.snapshot_loop,exhausted tail,bind_ok]
    exact ⟨v,rfl,by simp⟩
  | cons k ks ih =>
    obtain ⟨j,step,next⟩ := RustM2.more tail
    simp only [List.length_cons] at room
    obtain ⟨b,put,one⟩ := RustM2.push v (cell a k) (by omega)
    obtain ⟨z,run,list⟩ := ih next (drop_first ok rfl) (v := b) (by simp [one];omega)
    refine ⟨z,?_,by simp [list,one]⟩
    rw [signature.rounds.Reading.snapshot_loop,step,bind_ok]
    simpa [get (ok k List.mem_cons_self),put] using run

theorem snapshot (ok : valid a keys.val) :
    ∃ z, signature.rounds.Reading.snapshot a keys = .ok z ∧ z.val = keys.val.map (cell a) := by
  let it : Iter Key := ⟨keys,0⟩
  have go : SharedSlice.Insts.CoreIterTraitsCollectIntoIteratorSharedIter.into_iter keys = .ok it := rfl
  simpa [signature.rounds.Reading.snapshot,go] using
    read (it := it) (v := alloc.vec.Vec.new _) (by simp [Rest,it]) ok (by simp)

end RustM4.Rounds
