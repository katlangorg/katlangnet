import Relations.M4.Columns
import Proofs.M4.Synchronous
import Proofs.Write

namespace RustM4.Rounds

open Aeneas.Std katlang_kernel RustM2

variable {a b d : Reading} {k : Key} {ks : List Key} {x : Answer} {xs : List Answer}

theorem get (bound : k.val < a.cells.val.length) :
    signature.rounds.Reading.get a k = .ok (cell a k) := by
  simp [signature.rounds.Reading.get,fetch,cell,List.getElem?_eq_getElem bound]

theorem put (bound : k.val < a.cells.val.length) (x : Answer) :
    ∃ b, signature.rounds.Reading.set a k x = .ok b ∧ Updates a b [k] [x] := by
  have edit : core.slice.Slice.get_mut
      (core.slice.index.SliceIndexUsizeSlice Answer) a.cells.slice k =
      .ok (a.cells.val[k.val]?,a.cells.slice.set_opt k) := RustM3.update _ _
  refine ⟨{a with cells := RustM3.write a.cells k x},?_,?_,?_,?_,rfl,rfl,rfl,rfl,rfl⟩
  · simp [signature.rounds.Reading.set,lift,alloc.vec.Vec.deref_mut,edit,
      List.getElem?_eq_getElem bound,RustM3.write]
  · simp [RustM3.write_val]
  · intro j rest
    have ne : k.val ≠ j.val := fun eq => rest (by rw [eqval.mpr eq];simp)
    simp [cell,RustM3.write_val,ne]
  · simp [cell,RustM3.write_val,bound]

theorem idle (r : Reading) : Updates r r [] [] := ⟨rfl,fun _ _ => rfl,rfl,rfl,rfl,rfl,rfl,rfl⟩

theorem combined (one : Updates a b [k] [x]) (rest : Updates b d ks xs)
    (distinct : k ∉ ks) : Updates a d (k::ks) (x::xs) := by
  refine ⟨rest.size.trans one.size,?_,?_,rest.classes.trans one.classes,
    rest.waiting.trans one.waiting,rest.unresolved.trans one.unresolved,
    rest.rounds.trans one.rounds,rest.count.trans one.count⟩
  · intro j absent
    simp at absent
    exact (rest.rest j absent.2).trans (one.rest j (by simp [absent.1]))
  have head : cell b k = x := by simpa using one.written
  simp [rest.written,rest.rest k distinct,head]

theorem drop_first (bounds : valid a (k::ks)) (eq : b.cells.val.length = a.cells.val.length) :
    valid b ks := fun j h => by rw [eq]; exact bounds _ (List.mem_cons_of_mem k h)

theorem clear {it} (tail : Rest it ks) (bounds : valid a ks) (distinct : ks.Nodup) (x : Answer) :
    ∃ t, signature.rounds.Reading.reset_loop it a x = .ok t ∧
      Updates a t ks (List.replicate ks.length x) := by
  induction ks generalizing it a with
  | nil =>
    rw [signature.rounds.Reading.reset_loop,exhausted tail,bind_ok]
    exact ⟨a,rfl,idle a⟩
  | cons k ks ih =>
    obtain ⟨j,step,next⟩ := RustM2.more tail
    obtain ⟨b,store,one⟩ := put (bounds k List.mem_cons_self) x
    obtain ⟨free,nodup⟩ := List.nodup_cons.mp distinct
    obtain ⟨t,run,ok⟩ := ih next (drop_first bounds one.size) nodup
    refine ⟨t,?_,by simpa [List.replicate_succ] using combined one ok free⟩
    rw [signature.rounds.Reading.reset_loop,step,bind_ok]
    simpa [store] using run

end RustM4.Rounds
