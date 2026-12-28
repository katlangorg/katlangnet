import Proofs.M4.AssignedTerm

namespace RustM4.Written.Keys

open Aeneas.Std katlang_kernel RustM2 Structural

variable {g : graph.Graph} {acc : Slice host.Access} {s : admission.written.Shapes}
  {l : Labels} {k : catalog.Key} {n : Nat}

theorem steps {xs : List graph.Link} {it} (tail : Rest it xs)
    (ok : Catalogued s) (h : ∀ i ∈ xs, Known s 0#usize i.operand)
    (space : k.symbols.val.length + 2 * xs.length ≤ Usize.max) :
    ∃ r, admission.written.Shapes.expression_loop it s k = .ok r ∧
      r.coefficients = k.coefficients ∧
      ∀ l, Marked s l → r.symbols.val = k.symbols.val ++ xs.flatMap (step l) := by
  induction xs generalizing it k with
  | nil =>
    rw [admission.written.Shapes.expression_loop,exhausted tail,bind_ok]
    exact ⟨k,rfl,rfl,by simp⟩
  | cons i xs ih =>
    obtain ⟨j,get,rest⟩ := RustM2.more tail
    obtain ⟨v,entry⟩ := h i (by simp)
    have read := node ok.addresses entry
    simp only [List.length_cons] at space
    obtain ⟨out,add,size,taken⟩ := pair k (operator i.op) v (by omega)
    obtain ⟨r,run,same,words⟩ := ih (k := out) rest
      (fun a mem => h a (List.mem_cons_of_mem _ mem)) (by simp [size];omega)
    refine ⟨r,?_,same.trans taken,?_⟩
    · rw [admission.written.Shapes.expression_loop,get,bind_ok]
      simp [lift,op,read,add,run]
    intro l valid
    simp [words l valid,size,valid _ _ _ entry,step]

theorem compareTerm {i : graph.Node} {e : graph.Expression} {first link paths}
    (read : g.nodes.val[i.val]? = some e) (kind : e.term = .Comparison first link)
    (ok : Catalogued s) (room : Room g acc)
    (edges : Ownership.children g e.term = some paths)
    (ready : Scheduled g s (termEdges e.term paths)) :
    Expression s g i e.term := by
  rw [kind] at edges ready ⊢
  simp only [Ownership.children] at edges
  obtain ⟨xs,get,rfl⟩ := Option.map_eq_some_iff.mp edges
  have start : Known s 0#usize first :=
    ready (rowEdge first) (by simp [termEdges,Ownership.tagged])
  have later : ∀ x ∈ xs.val, Known s 0#usize x.operand := by
    intro x h
    apply ready (rowEdge x.operand)
    exact List.mem_map.mpr ⟨Ownership.tagged .Operand x.operand,
      List.mem_cons_of_mem _ (List.mem_map_of_mem h),rfl⟩
  obtain ⟨y,atY⟩ := start
  obtain ⟨key,init,eq,nums⟩ := two 18#usize y
  have width := room.comparisons _ (List.mem_of_getElem? get)
  obtain ⟨r,run,c,t⟩ := steps (k := key)
    (rest_start (alloc.vec.Vec.deref xs)) ok (by simpa only [deref_val] using later)
    (by simpa [eq] using width)
  refine ⟨r,?_,?_⟩
  · simp [admission.written.Shapes.expression,newKey,(Admit.expr_iff g _ _).mpr read,
      kind,node ok.addresses atY,init,fetch,get,core.slice.Slice.iter,run]
  intro l marked
  simp [fields,term,get,c,nums,t l marked,eq,marked _ _ _ atY]

end RustM4.Written.Keys
