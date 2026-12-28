import Relations.M4.Partial
import Proofs.M4.Iteration

namespace RustM4.Support

open Aeneas.Std katlang_kernel RustM2

private theorem copy_loop {it} {xs : List Choice} {v : Vec Choice}
    (tail : Rest it xs) (bound : v.val.length + xs.length ≤ Usize.max) :
    ∃ z, signature.search.Assignment.copy_loop it v = .ok z ∧
      z.val = v.val ++ xs.map (id) := by
  induction xs generalizing it v with
  | nil =>
    rw [signature.search.Assignment.copy_loop,exhausted tail,bind_ok]
    exact ⟨v,rfl,by simp⟩
  | cons x xs ih =>
    obtain ⟨j,step,next⟩ := RustM2.more tail
    simp only [List.length_cons] at bound
    obtain ⟨u,put,append⟩ := RustM2.push v x (by omega)
    obtain ⟨z,run,list⟩ := ih next (v := u) (by simp [append]; omega)
    refine ⟨z,?_,by simp [list,append]⟩
    rw [signature.search.Assignment.copy_loop,step,bind_ok]
    simpa [put] using run

private theorem reduced_loop {it} {xs : List Choice} {v : Vec Choice}
    (tail : Rest it xs) (bound : v.val.length + xs.length ≤ Usize.max) :
    ∃ z, signature.search.Assignment.reduced_loop it v = .ok z ∧
      z.val = v.val ++ xs.map (release) := by
  induction xs generalizing it v with
  | nil =>
    rw [signature.search.Assignment.reduced_loop,exhausted tail,bind_ok]
    exact ⟨v,rfl,by simp⟩
  | cons x xs ih =>
    obtain ⟨j,step,next⟩ := RustM2.more tail
    simp only [List.length_cons] at bound
    obtain ⟨u,put,append⟩ := RustM2.push v ((release) x) (by omega)
    obtain ⟨z,run,list⟩ := ih next (v := u) (by simp [append]; omega)
    refine ⟨z,?_,by simp [list,append]⟩
    rw [signature.search.Assignment.reduced_loop,step,bind_ok]
    cases x with
    | none => simp [release] at put; simp [put,run]
    | some b => cases b <;> simp [release] at put <;> simp [put,run]

private theorem new_loop {it} {xs : List Key} {v : Vec Choice}
    (tail : Rest it xs) (bound : v.val.length + xs.length ≤ Usize.max) :
    ∃ z, signature.search.Assignment.new_loop it v = .ok z ∧
      z.val = v.val ++ xs.map (fun _ : Key => (none : Choice)) := by
  induction xs generalizing it v with
  | nil =>
    rw [signature.search.Assignment.new_loop,exhausted tail,bind_ok]
    exact ⟨v,rfl,by simp⟩
  | cons x xs ih =>
    obtain ⟨j,step,next⟩ := RustM2.more tail
    simp only [List.length_cons] at bound
    obtain ⟨u,put,append⟩ := RustM2.push v ((fun _ : Key => (none : Choice)) x) (by omega)
    obtain ⟨z,run,list⟩ := ih next (v := u) (by simp [append]; omega)
    refine ⟨z,?_,by simp [list,append]⟩
    rw [signature.search.Assignment.new_loop,step,bind_ok]
    simpa [put] using run

theorem copied (a : Assignment) : signature.search.Assignment.copy a = .ok a := by
  let it : Iter Choice := ⟨alloc.vec.Vec.deref a.values,0⟩
  have rest : Rest it a.values.val := by simp [Rest,it]
  obtain ⟨z,run,list⟩ := copy_loop rest (v := alloc.vec.Vec.new _) (by simp)
  have eq : z = a.values := by
    apply alloc.vec.Vec.ext
    simpa using list
  subst z
  simp [signature.search.Assignment.copy,core.slice.Slice.iter,it] at run ⊢
  simp [run]

theorem reduced (a : Assignment) :
    ∃ b, signature.search.Assignment.reduced a = .ok b ∧ b.values.val.length = a.values.val.length ∧
      ∀ v, Extends b.values.val v ↔ Within a.values.val v := by
  let it : Iter Choice := ⟨alloc.vec.Vec.deref a.values,0⟩
  have rest : Rest it a.values.val := by simp [Rest,it]
  obtain ⟨z,run,list⟩ := reduced_loop rest (v := alloc.vec.Vec.new _) (by simp)
  refine ⟨⟨z⟩,?_,by simp [list],?_⟩
  · simp [signature.search.Assignment.reduced,core.slice.Slice.iter]
    simp [it] at run
    simp [run]
  intro v
  change Extends z.val v ↔ Within a.values.val v
  have atZ : z.val = a.values.val.map release := by simpa using list
  rw [atZ]
  constructor
  · intro h i read
    apply h
    simp [read,release]
  intro h i b read
  rw [List.getElem?_map] at read
  obtain ⟨x,orig,e⟩ := Option.map_eq_some_iff.mp read
  cases x with
  | none => cases e
  | some t => cases t <;> cases e; exact h i orig

theorem initial (links : Slice Key) :
    ∃ a, signature.search.Assignment.new links = .ok a ∧
      a.values.val = List.replicate links.val.length none ∧ ∀ v, Extends a.values.val v := by
  let it : Iter Key := ⟨links,0⟩
  have rest : Rest it links.val := by simp [Rest,it]
  obtain ⟨z,run,list⟩ := new_loop rest (v := alloc.vec.Vec.new _) (by simp)
  have eq : z.val = List.replicate links.val.length none := by simpa using list
  refine ⟨⟨z⟩,?_,eq,?_⟩
  · have go : SharedSlice.Insts.CoreIterTraitsCollectIntoIteratorSharedIter.into_iter links = .ok it := rfl
    simp [signature.search.Assignment.new,go,run]
  intro v i b atI
  simp [eq,List.getElem?_replicate] at atI

end RustM4.Support
