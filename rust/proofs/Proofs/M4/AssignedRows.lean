import Proofs.M4.AssignedStep

namespace RustM4.Written.Keys

open Aeneas.Std katlang_kernel RustM2 Structural

variable {g : graph.Graph} {acc : Slice host.Access} {s : admission.written.Shapes}
  {l : Labels} {k : catalog.Key} {n : Nat}

def Completed (g : graph.Graph) (a : Slice host.Access) (s : admission.written.Shapes)
    (p : Part) (n : Nat) :=
  ∃ t, admission.written.Shapes.visit s g a p = .ok t ∧
    Sound g a t ∧ Limit t n ∧ Includes s t ∧ AvailablePart g t p

theorem rowLoop {xs : List graph.Node} {it} (tail : Rest it xs)
    (ok : Catalogued s) (h : ∀ i ∈ xs, Known s 0#usize i)
    (space : k.symbols.val.length + xs.length ≤ Usize.max) :
    ∃ r, admission.written.Shapes.visit_loop0 it s k = .ok r ∧
      r.coefficients = k.coefficients ∧
      ∀ l, Marked s l → r.symbols.val = k.symbols.val ++ xs.map (l 0#usize) := by
  induction xs generalizing it k with
  | nil =>
    rw [admission.written.Shapes.visit_loop0,exhausted tail,bind_ok]
    exact ⟨k,rfl,rfl,by simp⟩
  | cons i xs ih =>
    obtain ⟨j,get,rest⟩ := RustM2.more tail
    obtain ⟨v,entry⟩ := h i (by simp)
    have read := node ok.addresses entry
    simp only [List.length_cons] at space
    obtain ⟨out,add,size⟩ := RustM2.push k.symbols v (by omega)
    obtain ⟨r,run,same,words⟩ := ih (k := {k with symbols := out}) rest
      (fun a mem => h a (List.mem_cons_of_mem _ mem)) (by simp [size];omega)
    refine ⟨r,?_,same,?_⟩
    · rw [admission.written.Shapes.visit_loop0,get,bind_ok]
      simp [read,add,run]
    intro l valid
    simp [words l valid,size,valid _ _ _ entry]

theorem rowVisit {r : graph.Rows} {xs : alloc.vec.Vec graph.Node} (b : Bool)
    (ok : Sound g acc s) (room : Limit s (2+n)) (get : g.rows.val[r.val]? = some xs)
    (children : Scheduled g s (xs.val.map rowEdge)) : Completed g acc s (.Rows r b) n := by
  have source : graph.Graph.bundle_items g r = .ok (alloc.vec.Vec.deref xs) := by
    simp [graph.Graph.bundle_items,fetch,get]
  have read : ∀ i ∈ xs.val, Known s 0#usize i :=
    fun i hi => children (rowEdge i) (List.mem_map_of_mem hi)
  have start := rest_start (alloc.vec.Vec.deref xs)
  rw [deref_val] at start
  obtain ⟨k,build,other,words⟩ := rowLoop (k := blank) start ok.catalog read (by simp [blank])
  have desc : Described g acc s 1#usize r k := by
    intro l marked
    simp [description,fields,get,words l marked,other,blank]
  obtain ⟨t,put,all,space,keep,known⟩ := remember ok (smaller room (m := 1+n) (by omega)) desc
  exact ⟨t,by simp [admission.written.Shapes.visit,newKey,source,
    SharedSlice.Insts.CoreIterTraitsCollectIntoIteratorSharedIter.into_iter,build,put],
    all,space,keep,known⟩

end RustM4.Written.Keys
