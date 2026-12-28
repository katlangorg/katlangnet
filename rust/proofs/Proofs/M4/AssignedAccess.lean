import Proofs.M4.AssignedPattern

namespace RustM4.Written.Keys

open Aeneas.Std katlang_kernel RustM2 Structural

variable {g : graph.Graph} {acc : Slice host.Access} {s : admission.written.Shapes}
  {l : Labels} {k : catalog.Key} {n : Nat}

theorem depth (p : Option Usize)
    (room : k.symbols.val.length + (wire p).length ≤ Usize.max) :
    ∃ r, admission.written.optional k p = .ok r ∧ r.symbols.val = k.symbols.val ++ wire p ∧
      r.coefficients = k.coefficients := by
  cases p with
  | none =>
    obtain ⟨v,push,eq⟩ := RustM2.push k.symbols 0#usize (by simpa [wire] using room)
    exact ⟨{k with symbols := v},by simp [admission.written.optional,push],eq,rfl⟩
  | some i =>
    obtain ⟨v,add,eq,nums⟩ := pair k 1#usize i (by simpa [wire] using room)
    exact ⟨v,by simpa only [admission.written.optional,admission.written.tag] using add,eq,nums⟩

theorem namesLoop {xs : List graph.Name} {it} {v : alloc.vec.Vec Usize}
    (tail : Rest it xs) (space : v.val.length + xs.length ≤ Usize.max) :
    ∃ r, admission.written.metadata_loop0 it v = .ok r ∧ r.val = v.val ++ xs := by
  induction xs generalizing it v with
  | nil => exact ⟨v,by rw [admission.written.metadata_loop0,exhausted tail,bind_ok];rfl,by simp⟩
  | cons i xs ih =>
    obtain ⟨j,get,rest⟩ := RustM2.more tail
    simp only [List.length_cons] at space
    obtain ⟨u,put,eq⟩ := RustM2.push v i (by omega)
    obtain ⟨r,run,same⟩ := ih (v := u) rest (by simp [eq];omega)
    refine ⟨r,?_,by simp [same,eq]⟩
    rw [admission.written.metadata_loop0,get,bind_ok]
    simp [put,run]

theorem detailsLoop {xs : List host.Requirement} {it}
    (tail : Rest it xs)
    (space : k.symbols.val.length + (xs.flatMap detail).length ≤ Usize.max) :
    ∃ r, admission.written.metadata_loop1 it k = .ok r ∧
      admission.written.metadata_loop2 it k = .ok r ∧
      r.symbols.val = k.symbols.val ++ xs.flatMap detail ∧ r.coefficients = k.coefficients := by
  induction xs generalizing it k with
  | nil =>
    exact ⟨k,by rw [admission.written.metadata_loop1,exhausted tail,bind_ok];rfl,
      by rw [admission.written.metadata_loop2,exhausted tail,bind_ok];rfl,by simp,rfl⟩
  | cons p xs ih =>
    obtain ⟨j,get,rest⟩ := RustM2.more tail
    simp only [List.flatMap_cons,List.length_append,detail,List.length_cons] at space
    obtain ⟨v,put,eq⟩ := RustM2.push k.symbols p.name (by omega)
    obtain ⟨w,add,word,nums⟩ := depth (k := {k with symbols := v}) p.depth (by simp [eq];omega)
    obtain ⟨u,run,other,same,kinds⟩ := ih (k := w) rest
      (by simp [word,eq,-List.length_flatMap];omega)
    refine ⟨u,?_,?_,by simp [same,word,eq,detail],kinds.trans nums⟩
    · rw [admission.written.metadata_loop1,get,bind_ok]
      simp [put,add,run]
    rw [admission.written.metadata_loop2,get,bind_ok]
    simp [put,add,other]

end RustM4.Written.Keys
