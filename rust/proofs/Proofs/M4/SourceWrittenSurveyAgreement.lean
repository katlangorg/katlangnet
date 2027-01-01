import Proofs.M4.SourceWrittenSurveyRoots

/-! Agreement for two visits. A fallback has a prescribed role. For
any other key the visits must come from the same root, then the same
deterministic trace, where the key pays for at most one position. -/

namespace RustM4.Configured.SourceWrittenSurvey

open Aeneas.Std katlang_kernel Ownership SourceFinalSurvey

variable {b : Analysis} {x : Run b} {m : Roles.Inputs} {l : scope.Level}
  {i : graph.Instance} {n y : graph.Node} {a z : signature.Role}
  {xs : List Roles.Read} {d : Forest x.first.program}

private def Walk (x : Run b) (m : Roles.Inputs) (i : graph.Instance) (l : scope.Level)
    (n : graph.Node) (xs : List Roles.Read) : Prop :=
  ∃ p e, x.map.places.val[n.val]? = some p ∧ x.picked.nodes.val[p.detected.val]? = some e ∧
    Roles.Path x.picked (priorRefs x) m [.Visit p.detected
      (Roles.row x.picked (priorRefs x) i l (output x.picked i) p.detected e.term)] xs

private theorem walk_of {rs} {p : Roles.Read}
    (used : Roles.Uses x.picked (priorRefs x) m i l (output x.picked i) rs xs)
    (inside : p ∈ xs) :
    ∃ r ∈ rs, ∃ ys, Walk x m i l r.value ys ∧ p ∈ ys := by
  induction used with
  | none => cases inside
  | next src _ read walk _ ih =>
    rcases List.mem_append.mp inside with before | more
    · exact ⟨_,List.mem_cons_self,_,⟨_,_,src,read,walk⟩,before⟩
    obtain ⟨r,hit,ys,steps,mem⟩ := ih more
    exact ⟨r,List.mem_cons_of_mem _ hit,ys,steps,mem⟩

private theorem origin {p : Roles.Read} (seen : InBody x.picked (priorRefs x) m p) :
    ∃ i : graph.Instance, ∃ l n xs, b.scopes.levels.val[i.val]? = some l ∧
      n ∈ starts l ∧ Walk x m i l n xs ∧ p ∈ xs := by
  obtain ⟨i,l,_,hit,used,inside⟩ := seen
  obtain ⟨r,row,ys,walk,mem⟩ := walk_of used inside
  exact ⟨i,l,_,ys,hit,List.mem_map_of_mem row,walk,mem⟩

private theorem paid (h : Roots x d) (hit : b.scopes.levels.val[i.val]? = some l)
    (mem : n ∈ starts l) (steps : Walk x m i l n xs) (k : Key) :
    Context.Spent ⟨x.picked,x.map,priorRefs x,m,d.aside,k⟩ (d.cost k n) xs := by
  obtain ⟨here,free,_,depth,deep⟩ := h.start _ (List.mem_of_getElem? hit) _ mem
  obtain ⟨p,e,place,_,walk⟩ := steps
  obtain ⟨_,at_,_,same⟩ := h.copies.own n deep.low
  cases Option.some.inj (place.symm.trans at_)
  have copy := h.copies.outputs n p.detected depth deep ⟨p,place,same.symm⟩
  have visit := copy here ⟨x.picked,x.map,priorRefs x,m,d.aside,k⟩ rfl
    (SourceLocating.Steady.refl _).origins (.refl _)
  obtain ⟨ys,zs,eq,spent,tail⟩ := visit _ (fun h => (free h).elim) (ts := []) walk
  cases tail
  rwa [eq,List.append_nil]

private theorem index {levels : List scope.Level} {j k : Nat} {u : scope.Level}
    (once : (levels.flatMap starts).Nodup)
    (read : levels[j]? = some l) (read' : levels[k]? = some u)
    (mem : n ∈ starts l) (mem' : n ∈ starts u) : j = k := by
  induction levels generalizing j k with
  | nil => simp at read
  | cons a levels ih =>
    rw [List.flatMap_cons,List.nodup_append'] at once
    cases j <;> cases k <;> simp only [List.getElem?_cons_zero,List.getElem?_cons_succ,
      Option.some.injEq] at read read'
    · rfl
    · subst l
      exact (once.2.2 mem (List.mem_flatMap.mpr ⟨_,List.mem_of_getElem? read',mem'⟩)).elim
    · subst u
      exact (once.2.2 mem' (List.mem_flatMap.mpr ⟨_,List.mem_of_getElem? read,mem⟩)).elim
    exact congrArg Nat.succ (ih once.2.1 read read')

private theorem single (less : (xs.map Prod.fst).count y ≤ 1) (one : (y,a) ∈ xs)
    (two : (y,z) ∈ xs) : a = z := by
  induction xs with
  | nil => contradiction
  | cons p xs ih =>
    by_cases same : p.1 = y
    · rw [List.map_cons,same,List.count_cons_self] at less
      have absent : y ∉ xs.map Prod.fst := List.count_eq_zero.mp (by omega)
      have ha := (List.mem_cons.mp one).resolve_right (fun mem => absent (List.mem_map_of_mem mem))
      have hz := (List.mem_cons.mp two).resolve_right (fun mem => absent (List.mem_map_of_mem mem))
      exact (Prod.mk.inj (ha.trans hz.symm)).2
    exact ih (by simpa [same] using less)
      ((List.mem_cons.mp one).resolve_left (fun eq => same (congrArg Prod.fst eq.symm)))
      ((List.mem_cons.mp two).resolve_left (fun eq => same (congrArg Prod.fst eq.symm)))

private theorem key_at {k : Key} (h : Roots x d) (hit : b.scopes.levels.val[i.val]? = some l)
    (mem : n ∈ starts l) (steps : Walk x m i l n xs) (seen : (y,a) ∈ xs)
    (tag : Ticket x.map y k) (free : ¬d.aside k.1.val) :
    Claim d.up d.aside k n ∧ (xs.map Prod.fst).count y ≤ 1 := by
  have le := (paid h hit mem steps k).bound y tag free
  change _ ≤ fee d.up d.aside k n at le
  by_cases yes : Claim d.up d.aside k n
  · rw [paid_fee yes] at le
    exact ⟨yes,le⟩
  rw [no_fee yes] at le
  exact (List.count_eq_zero.mp (by omega : (xs.map Prod.fst).count y = 0)
    (List.mem_map_of_mem seen)).elim

theorem coherent (x : Run b) (m : Roles.Inputs) : Coherent x.picked (priorRefs x) m := by
  intro y a z one two
  obtain ⟨d,h⟩ := from_run x
  obtain ⟨i,l,n,xs,read,mem,walk,first⟩ := origin one
  obtain ⟨j,u,o,ys,read',mem',walk',last⟩ := origin two
  obtain ⟨k,tag,left⟩ := (paid h read mem walk (y,false)).tags _ first
  obtain ⟨k',tag',right⟩ := (paid h read' mem' walk' k).tags _ last
  cases tag.unique tag'
  by_cases side : d.aside k.1.val
  · exact (left side).trans (right side).symm
  obtain ⟨own,le⟩ := key_at h read mem walk first tag side
  obtain ⟨own',_⟩ := key_at h read' mem' walk' last tag side
  obtain ⟨_,_,⟨_,body⟩,_⟩ := h.start _ (List.mem_of_getElem? read) n mem
  obtain ⟨_,_,⟨_,body'⟩,_⟩ := h.start _ (List.mem_of_getElem? read') o mem'
  cases roots body body' own own'
  cases UScalar.eq_of_val_eq (index h.once read read' mem mem')
  cases Option.some.inj (read.symm.trans read')
  obtain ⟨_,_,place,get,path⟩ := walk
  obtain ⟨_,_,place',get',path'⟩ := walk'
  cases Option.some.inj (place.symm.trans place')
  cases Option.some.inj (get.symm.trans get')
  cases (survey_step% uses_unique path_unique) path path'
  exact single le first last

end RustM4.Configured.SourceWrittenSurvey
