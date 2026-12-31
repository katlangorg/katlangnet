import Proofs.M4.SourceCopyKeys

/-! A selected copy may encounter pending children. The comparison
writer needs their records, but no label for an unfinished body.
All expression, row and pattern lookups still require earlier labels. -/

namespace RustM4.Clauses.CopyKeys

open Aeneas.Std katlang_kernel RustM2 Written Written.Keys Structural

variable {g : graph.Graph} {s : admission.written.Shapes} {n : Nat}
  {acc : Slice host.Access} {p : Part} {es : List Arc}

private theorem other {t : graph.Term} {xs : List Ownership.Address}
    (ordinary : ∀ i, t ≠ .Block i) (ready : Ready g s (termEdges t xs)) :
    Scheduled g s (termEdges t xs) := by
  intro e hit
  have excluded : ∀ i, e.part ≠ .Body i := by
    intro i
    cases t with
    | Block => exact (ordinary _ rfl).elim
    | Dot =>
      simp only [termEdges,List.mem_cons,List.mem_map] at hit
      rcases hit with rfl | rfl | ⟨_,_,rfl⟩ <;> nofun
    | Call | Select =>
      simp only [termEdges,List.mem_cons,List.not_mem_nil,or_false] at hit
      rcases hit with rfl | rfl <;> nofun
    | Capture | List => cases List.mem_singleton.mp hit; nofun
    | _ =>
      obtain ⟨_,_,rfl⟩ := List.mem_map.mp hit
      nofun
  have prior := ready e hit
  cases h : e.part <;> rw [h] at prior
  case Body => exact (excluded _ h).elim
  all_goals exact prior

private theorem node {i : graph.Node} {e : graph.Expression} {paths}
    (read : g.nodes.val[i.val]? = some e)
    (ok : Catalogued s) (bounds : Room g acc) (room : Limit s (2+n))
    (edges : Ownership.children g e.term = some paths)
    (ready : Ready g s (termEdges e.term paths)) : Filled g acc s (.Expr i) n := by
  have key : ∃ k, admission.written.Shapes.expression s g i = .ok k := by
    by_cases nested : ∃ j, e.term = .Block j
    · obtain ⟨j,eq⟩ := nested
      have inside : ∃ b, g.bodies.val[j.val]? = some b :=
        ready (bare (.Body j)) (by simp [eq,termEdges])
      obtain ⟨a,get⟩ := inside
      obtain ⟨k,build,_⟩ := block_key (g := g) (i := i) (a := a) ⟨e,j,read,eq,get⟩ s
      exact ⟨k,build⟩
    have ordinary : ∀ i, e.term ≠ .Block i := fun j eq => nested ⟨j,eq⟩
    obtain ⟨k,build,_⟩ := expression read ok bounds edges (other ordinary ready)
      (fun j eq => (ordinary j eq).elim)
    exact ⟨k,build⟩
  obtain ⟨k,build⟩ := key
  obtain ⟨t,write,rest⟩ := put ok (smaller room (m := 1+n) (by omega)) 0#usize i k
  exact ⟨t,by simp [admission.written.Shapes.visit,build,write],rest⟩

theorem visit (read : Children g true p es)
    (ok : Catalogued s) (bounds : Room g acc) (room : Limit s (2+n))
    (ready : Ready g s es) : Filled g acc s p n := by
  cases read with
  | body get edges _ => exact body get edges ok bounds room ready
  | level => exact ⟨s,rfl,ok,smaller room (by omega),Includes.same _,True.intro⟩
  | expr get edges => exact node get ok bounds room edges ready
  | @head j =>
    exact ⟨s,rfl,ok,smaller room (by omega),Includes.same _,ready (bare (.Patterns j)) (by simp)⟩
  | @rows r xs flag get =>
    have source : graph.Graph.bundle_items g r = .ok (alloc.vec.Vec.deref xs) := by
      simp [graph.Graph.bundle_items,fetch,get]
    have known : ∀ i ∈ xs.val, Known s 0#usize i :=
      fun i hi => ready (rowEdge i) (List.mem_map_of_mem hi)
    have start := rest_start (alloc.vec.Vec.deref xs)
    rw [deref_val] at start
    obtain ⟨k,build,_⟩ := rowLoop (k := blank) start ok known (by simp [blank])
    obtain ⟨t,write,rest⟩ := put ok (smaller room (m := 1+n) (by omega)) 1#usize r k
    exact ⟨t,by simp [admission.written.Shapes.visit,newKey,source,
      SharedSlice.Insts.CoreIterTraitsCollectIntoIteratorSharedIter.into_iter,build,write],rest⟩
  | @patterns r xs get =>
    have source : graph.Graph.items g r = .ok (alloc.vec.Vec.deref xs) := by
      simp [graph.Graph.items,fetch,get]
    have known : ∀ x ∈ xs.val, AvailablePart g s (subgroup x).part :=
      fun x hx => ready (subgroup x) (List.mem_map_of_mem hx)
    have length := bounds.patterns _ (List.mem_of_getElem? get)
    have tail : Rest ⟨alloc.vec.Vec.deref xs,0⟩ xs.val := by
      simpa only [deref_val] using rest_start (alloc.vec.Vec.deref xs)
    obtain ⟨k,build,_⟩ := patternsLoop (k := blank) tail ok known (by simpa [blank])
      (by simp [blank])
    obtain ⟨t,write,rest⟩ := put ok (smaller room (m := 1+n) (by omega)) 2#usize r k
    exact ⟨t,by simp [admission.written.Shapes.visit,newKey,source,
      SharedSlice.Insts.CoreIterTraitsCollectIntoIteratorSharedIter.into_iter,build,write],rest⟩

end RustM4.Clauses.CopyKeys
