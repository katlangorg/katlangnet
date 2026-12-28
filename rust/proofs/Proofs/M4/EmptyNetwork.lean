import Proofs.M4.Setup

namespace RustM4.Access

open Aeneas.Std katlang_kernel Ownership RustM2

variable {n : Nat} {f : Flow} {paths : Site}

def graphAt (f : Flow) (paths : Site) : Network :=
  ⟨f.levels,paths,f.sets.val,f.distinct,f.row_slots.val⟩

theorem Planned.every (h : Planned n f) (sz : f.levels.links.val.length = n)
    (p : Port) (mem : p ∈ f.sets.val) : Clean p ∧ ValidFilter f.levels p.filter := by
  obtain ⟨ps,qs,layout,⟨size,left⟩,count,_,right⟩ := h
  rw [layout,List.mem_append] at mem
  rcases mem with a|b
  · obtain ⟨j,look⟩ := List.mem_iff_getElem?.mp a
    have lt := (List.getElem?_eq_some_iff.mp look).choose
    obtain ⟨i,_,loc,eq,level,clean⟩ := left j (lt.trans_eq size)
    rw [look] at eq
    cases Option.some.inj eq
    exact ⟨clean,by rw [level];simp [ValidFilter,sz,loc];omega⟩
  obtain ⟨j,look⟩ := List.mem_iff_getElem?.mp b
  have lt := (List.getElem?_eq_some_iff.mp look).choose
  obtain ⟨i,_,c,x,o,loc,_,_,_,_,one,two,three,hc,hx,ho,cc,cx,co⟩ :=
    right (j/3) (by omega)
  have bound : i.val < f.levels.links.val.length := by omega
  rcases show j = j/3*3 ∨ j = j/3*3+1 ∨ j = j/3*3+2 by omega with h|h|h
  · rw [h,one] at look
    cases Option.some.inj look
    exact ⟨cc,by rw [hc];exact bound⟩
  · rw [h,two] at look
    cases Option.some.inj look
    exact ⟨cx,by rw [hx];exact bound⟩
  rw [h,three] at look
  cases Option.some.inj look
  exact ⟨co,by rw [ho];trivial⟩

theorem Unused.initialize (h : Planned n f) (sz : f.levels.links.val.length = n)
    (tree : Tree f.levels paths) (blank : Unused f) :
    Routed (graphAt f paths) ∧ Frontier (graphAt f paths) f [] := by
  have clear (i : Slot) (p : Port) (read : f.sets.val[i.val]? = some p) :=
    h.every sz p (List.mem_of_getElem? read)
  have noNeed : ∀ i x, ¬ Holds f.sets.val i x := by
    rintro i x ⟨p,read,mem⟩
    simp [(clear i p read).1.1] at mem
  have noKey : ∀ x k, ¬ Known f.distinct x k := by
    simp [Known,Entry,blank.codes]
  constructor
  · refine ⟨tree,?_,fun i p read => (clear i p read).2,?_,?_,?_⟩
    · simp [graphAt,blank.rows]
    · rintro i j ⟨p,read,mem⟩
      simp [(clear i p read).1.2] at mem
    · exact fun i x bad => (noNeed i x bad).elim
    exact fun x _ k bad => (noKey x k bad).elim
  refine ⟨⟨⟨rfl,rfl,rfl,blank.known,blank.seen,?_,?_,?_,?_,?_,by simp [blank.tests]⟩,
    blank.empty,by simp,by simp⟩,fun _ _ h => h,fun i x bad => (noNeed i x bad).elim⟩
  · exact fun _ p read => ⟨p,read,rfl,rfl⟩
  · intro i p read
    simp [(clear i p read).1.1]
  · exact fun _ x k bad => (noKey x k bad).elim
  · exact fun _ _ held => .seed held
  simp [blank.tests]

end RustM4.Access
