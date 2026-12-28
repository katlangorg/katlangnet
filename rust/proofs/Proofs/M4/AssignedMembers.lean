import Proofs.M4.AssignedMetadata

namespace RustM4.Written.Keys

open Aeneas.Std katlang_kernel RustM2 Structural

variable {g : graph.Graph} {acc : Slice host.Access} {s : admission.written.Shapes}
  {l : Labels} {k : catalog.Key} {n : Nat}

theorem blockWidth (b : graph.Algorithm) : (blockCode b).length ≤ 4 := by
  cases h : b.parent <;> simp [blockCode,h,wire]

theorem membersLoop {xs : List graph.Member} {es : List Arc} {it} (tail : Rest it xs)
    (edges : List.Forall₂ (memberEdge g) xs es)
    (space : k.symbols.val.length + (xs.map (entryCost acc)).sum ≤ Usize.max) :
    ∃ r, admission.written.declarations_loop it g acc k = .ok r ∧
      r.symbols.val = k.symbols.val ++ xs.flatMap (declaration g acc) ∧
      r.coefficients = k.coefficients := by
  induction edges generalizing it k with
  | nil =>
    rw [admission.written.declarations_loop,exhausted tail,bind_ok]
    exact ⟨k,rfl,by simp,rfl⟩
  | @cons m _ ms _ edge _ ih =>
    obtain ⟨p,b,read,refers,_⟩ := edge
    obtain ⟨j,get,rest⟩ := RustM2.more tail
    simp only [List.map_cons,List.sum_cons,entryCost] at space
    obtain ⟨v,push,eq⟩ := RustM2.push k.symbols p.name (by omega)
    obtain ⟨w,flag,word⟩ := RustM2.push v (if p.public then 1#usize else 0#usize) (by simp [eq];omega)
    obtain ⟨u,put,code,nums⟩ := metaCode (acc := acc) (k := {k with symbols := w}) m
      (by simp [word,eq];omega)
    obtain ⟨t,pack,size,same⟩ := block (k := u) refers (by simp [code,word,eq];omega)
    have width := blockWidth b
    obtain ⟨r,run,suffix,final⟩ := ih (k := t) rest (by simp [size,code,word,eq];omega)
    refine ⟨r,?_,?_,final.trans (same.trans nums)⟩
    · rw [admission.written.declarations_loop,get,bind_ok]
      have prop := (Admit.property_iff g _ _).mpr read
      cases pub : p.public <;> simp [pub] at flag <;> simp [prop,pub,push,flag,put,pack,run]
    simp [suffix,size,code,word,eq,declaration,read,parentage,refers]

theorem memberKey {i : graph.Instance} {a : graph.Algorithm} {es}
    (read : g.bodies.val[i.val]? = some a)
    (edges : List.Forall₂ (memberEdge g) a.properties.val es) (room : Room g acc)
    (s : admission.written.Shapes) :
    ∃ k, admission.written.declarations g acc i = .ok k ∧ Described g acc s 3#usize i k := by
  have enough := room.declarations _ (List.mem_of_getElem? read)
  obtain ⟨k,build,words,nums⟩ := membersLoop (k := blank) (acc := acc)
    (rest_start (alloc.vec.Vec.deref a.properties)) (by simpa only [deref_val] using edges)
    (by simpa [blank] using enough)
  refine ⟨k,?_,?_⟩
  · simp [admission.written.declarations,newKey,(Admit.body_iff g i a).mpr read,
      core.slice.Slice.iter,build]
  intro l _
  simp [description,fields,read,words,nums,blank]

end RustM4.Written.Keys
