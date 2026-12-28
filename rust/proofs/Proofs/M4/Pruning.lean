import Relations.M4.Pruning
import Proofs.M4.Advice

namespace RustM4.Support

open Aeneas.Std katlang_kernel RustM2

variable {a b : Assignment} {s : Reading} {links : Slice Key}

theorem lost_at (a b : Assignment) (i : Usize) :
    signature.search.Assignment.removed a i b = .ok (dropped a b i.val) := by
  simp [signature.search.Assignment.removed,signature.search.Assignment.is,fetch,dropped]
  rcases a.values.val[i.val]? with _|(_|(_|_)) <;>
    rcases b.values.val[i.val]? with _|(_|(_|_)) <;> simp

theorem disproved_loop {it : Cursor Key} {ks : List Key} (tail : Rest it.iter ks)
    (room : it.count.val + ks.length ≤ Usize.max) (valid : ∀ k ∈ ks, k.val < s.cells.val.length)
    (a b : Assignment) :
    signature.search.Assignment.refuted_loop it a s b =
      .ok (disproved a b s it.count.val ks) := by
  induction ks generalizing it with
  | nil =>
    rw [signature.search.Assignment.refuted_loop,last tail,bind_ok]
    rfl
  | cons k ks ih =>
    obtain ⟨j,step,next,pos⟩ := advance tail room
    obtain ⟨wait,o,waiting,read,actual⟩ := observed (valid k List.mem_cons_self)
    have again := ih next (by simp only [List.length_cons] at room;omega)
      (fun x mem => valid x (List.mem_cons_of_mem k mem))
    rw [pos] at again
    rw [signature.search.Assignment.refuted_loop,step,bind_ok,disproved]
    cases gone : dropped a b it.count.val
    · simp [lost_at,gone,again]
    cases wait
    · cases o with
      | none => simp [lost_at,gone,again,waiting,read,actual]
      | some x =>
        have nonempty : signature.rounds.nonempty x = .ok (flag x) := rfl
        cases status : flag x <;> simp [lost_at,gone,again,waiting,read,actual,nonempty,status]
    simp [lost_at,gone,again,waiting,actual]

theorem disproved_test (valid : ∀ k ∈ links.val, k.val < s.cells.val.length) (a b : Assignment) :
    signature.search.Assignment.refuted a links s b = .ok (disproved a b s 0 links.val) := by
  let it : Cursor Key := ⟨⟨links,0⟩,0#usize⟩
  have rest : Rest it.iter links.val := by simp [Rest,it]
  have room : it.count.val + links.val.length ≤ Usize.max := by simp [it]
  simpa [signature.search.Assignment.refuted,core.slice.Slice.iter,
    core.iter.traits.iterator.Iterator.enumerate.trait_default,
    core.iter.traits.iterator.Iterator.enumerate.default,it] using disproved_loop rest room valid a b

end RustM4.Support
