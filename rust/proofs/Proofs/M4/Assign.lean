import Proofs.M4.Marked

namespace RustM4.Support

open Aeneas.Std katlang_kernel RustM2

variable {a : Assignment} {s : Reading} {links : Slice Key}

theorem assign_loop {it : Cursor Key} {ks : List Key} (tail : Rest it.iter ks) (ok : space s ks)
    (distinct : ks.Nodup) (pos : it.count.val + ks.length = a.values.val.length) :
    ∃ t, signature.search.Assignment.install_loop it a s = .ok t ∧
      Marked s t ks (a.values.val.drop it.count.val) := by
  induction ks generalizing it s with
  | nil =>
    rw [signature.search.Assignment.install_loop,last tail,bind_ok]
    exact ⟨s,rfl,by simpa [List.drop_eq_nil_of_le (by simpa using pos.ge :
      a.values.val.length ≤ it.count.val)] using fresh_mark s⟩
  | cons k ks ih =>
    obtain ⟨j,step,next,count⟩ := RustM4.advance tail (pos.trans_le a.values.property)
    simp only [List.length_cons] at pos
    have fits : it.count.val < a.values.val.length := by omega
    obtain ⟨left,right⟩ := ok k List.mem_cons_self
    obtain ⟨u,put,one⟩ := single left right a.values.val[it.count.val]
    obtain ⟨free,nodup⟩ := List.nodup_cons.mp distinct
    have remains : space u ks := by
      intro i hi
      rw [one.size.1,one.size.2]
      exact ok i (List.mem_cons_of_mem k hi)
    obtain ⟨t,run,ok'⟩ := ih next remains nodup (by omega)
    rw [count] at ok'
    refine ⟨t,?_,?_⟩
    · rw [signature.search.Assignment.install_loop,step,bind_ok]
      simpa [fetch,List.getElem?_eq_getElem fits,put] using run
    rw [List.drop_eq_getElem_cons fits]
    exact combine one ok' free

theorem assign (ok : space s links.val) (distinct : links.val.Nodup)
    (size : links.val.length = a.values.val.length) :
    ∃ t, signature.search.Assignment.install a links s = .ok t ∧
      Marked s t links.val a.values.val := by
  let it : Cursor Key := ⟨⟨links,0⟩,0#usize⟩
  obtain ⟨t,run,full⟩ := assign_loop (it := it) (a := a) (by simp [Rest,it]) ok distinct
    (by simpa [it] using size)
  refine ⟨t,?_,by simpa [it] using full⟩
  simpa [signature.search.Assignment.install,core.slice.Slice.iter,
    core.iter.traits.iterator.Iterator.enumerate.trait_default,
    core.iter.traits.iterator.Iterator.enumerate.default,it] using run

end RustM4.Support
