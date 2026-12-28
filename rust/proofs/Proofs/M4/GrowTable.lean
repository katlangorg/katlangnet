import Proofs.M4.InspectionTable

namespace RustM4.Structural

open Aeneas.Std katlang_kernel Ownership

variable {d : Diagram} {w t : Walk} {path : Trail} {p : Part}

theorem enroll (memo : Memo d w path) (mem : p ∈ d.nodes) (empty : ¬∃ i, At w p i)
    (ok : Consistent t) (index : Aligned t.slots)
    (append : t.heights.val = w.heights.val ++ [none])
    (update : ∀ r i, At t r i ↔ At w r i ∨ (r = p ∧ i = alloc.vec.Vec.len w.heights)) :
    Memo d t (p::path) := by
  obtain ⟨xs,distinct,inside,len,known⟩ := memo.registered
  have fresh : p ∉ xs := fun h => empty ((known p).mp h)
  refine ⟨ok,index,⟨p::xs,List.nodup_cons.mpr ⟨fresh,distinct⟩,?_,?_,?_⟩,?_,?_⟩
  · intro r hr
    rcases List.mem_cons.mp hr with rfl|prior
    · exact mem
    exact inside _ prior
  · simp [len,append]
  · intro r
    rw [List.mem_cons,known]
    constructor
    · rintro (eq|⟨i,hit⟩)
      · exact ⟨_,(update _ _).mpr (.inr ⟨eq,rfl⟩)⟩
      exact ⟨i,(update _ _).mpr (.inl hit)⟩
    rintro ⟨i,hit⟩
    rcases (update _ _).mp hit with old|⟨same,_⟩
    · exact .inr ⟨i,old⟩
    exact .inl same
  · intro r hr
    rcases List.mem_cons.mp hr with rfl|prior
    · exact ⟨_,(update _ _).mpr (.inr ⟨rfl,rfl⟩),by simp [append]⟩
    obtain ⟨i,atI,get⟩ := memo.active r prior
    exact ⟨i,(update _ _).mpr (.inl atI),by
      rwa [append,List.getElem?_append_left (memo.ok.bounds _ _ _ atI)]⟩
  rintro r v ⟨i,entry,get⟩
  rcases (update _ _).mp entry with old|⟨rfl,rfl⟩
  · rw [append,List.getElem?_append_left (memo.ok.bounds _ _ _ old)] at get
    have right := memo.exactAt r v ⟨i,old,get⟩
    cases v
    · exact List.mem_cons_of_mem _ right
    exact right
  have same : v = none := by simpa [append,eq_comm] using get
  subst v
  exact List.mem_cons_self

end RustM4.Structural
