import Proofs.M4.AssignedPattern

namespace RustM4.Written.Keys

open Aeneas.Std katlang_kernel RustM2 Structural

variable {g : graph.Graph} {acc : Slice host.Access} {s : admission.written.Shapes}
  {l : Labels} {k : catalog.Key} {n : Nat}

theorem patternsLoop {xs : List graph.Pattern} {it} (tail : Rest it xs)
    (ok : Catalogued s) (h : ∀ p ∈ xs, AvailablePart g s (subgroup p).part)
    (space : k.symbols.val.length + 2 * xs.length ≤ Usize.max)
    (numbers : k.coefficients.val.length + xs.length ≤ Usize.max) :
    ∃ r, admission.written.Shapes.visit_loop1 it s k = .ok r ∧
      ∀ l, Marked s l → r.symbols.val = k.symbols.val ++ (patternFields l xs).1 ∧
        r.coefficients.val = k.coefficients.val ++ (patternFields l xs).2 := by
  induction xs generalizing it k with
  | nil =>
    rw [admission.written.Shapes.visit_loop1,exhausted tail,bind_ok]
    exact ⟨k,rfl,by simp [patternFields]⟩
  | cons p xs ih =>
    obtain ⟨j,get,rest⟩ := RustM2.more tail
    simp only [List.length_cons] at space numbers
    obtain ⟨v,read,initial⟩ := patternStep (k := k) ok (h p (by simp)) (by omega) (by omega)
    obtain ⟨w,assign⟩ := assigned ok
    obtain ⟨width,count⟩ := initial w assign
    have cost := slotCost w p
    obtain ⟨r,run,suffix⟩ := ih (k := v) rest (fun a mem => h a (List.mem_cons_of_mem _ mem))
      (by rw [width,List.length_append];omega) (by rw [count,List.length_append];omega)
    refine ⟨r,?_,?_⟩
    · rw [admission.written.Shapes.visit_loop1,get,bind_ok]
      simp [read,run]
    intro l valid
    obtain ⟨before,nums⟩ := initial l valid
    obtain ⟨after,all⟩ := suffix l valid
    simp [patternFields] at after all ⊢
    simp [after,all,before,nums]

theorem groupVisit {p : graph.Patterns} {xs : alloc.vec.Vec graph.Pattern}
    (ok : Sound g acc s) (room : Limit s (2+n)) (size : Room g acc)
    (get : g.patterns.val[p.val]? = some xs)
    (children : Scheduled g s (xs.val.map subgroup)) : Completed g acc s (.Patterns p) n := by
  have source : graph.Graph.items g p = .ok (alloc.vec.Vec.deref xs) := by
    simp [graph.Graph.items,fetch,get]
  have read : ∀ i ∈ xs.val, AvailablePart g s (subgroup i).part :=
    fun i hi => children (subgroup i) (List.mem_map_of_mem hi)
  have length := size.patterns _ (List.mem_of_getElem? get)
  have tail : Rest ⟨alloc.vec.Vec.deref xs,0⟩ xs.val := by
    simpa only [deref_val] using rest_start (alloc.vec.Vec.deref xs)
  obtain ⟨k,build,words⟩ := patternsLoop (k := blank) tail ok.catalog read (by simpa [blank])
    (by simp [blank])
  have desc : Described g acc s 2#usize p k := by
    intro l marked
    obtain ⟨v,t⟩ := words l marked
    simp [description,fields,get,v,t,blank]
  obtain ⟨t,put,all,space,keep,known⟩ := remember ok (smaller room (m := 1+n) (by omega)) desc
  exact ⟨t,by simp [admission.written.Shapes.visit,newKey,source,
    SharedSlice.Insts.CoreIterTraitsCollectIntoIteratorSharedIter.into_iter,build,put],
    all,space,keep,known⟩

end RustM4.Written.Keys
