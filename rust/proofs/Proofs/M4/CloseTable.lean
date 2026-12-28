import Proofs.M4.InspectionTable

namespace RustM4.Structural

open Aeneas.Std katlang_kernel

variable {d : Diagram} {w : Walk} {path : Trail} {f : preflight.Frame}

theorem close_table (memo : Memo d w (f.part::path)) (distinct : f.part ∉ path)
    (slot : At w f.part f.slot) (exactHeight : ExactHeight d f.part (completed w f).height.val) :
    Memo d (completed w f) path := by
  have inside := memo.ok.bounds _ _ _ slot
  have unaffected (p : Part) (other : p ≠ f.part) (i : Usize) (atI : At w p i) :
      (completed w f).heights.val[i.val]? = w.heights.val[i.val]? := by
    have ne : f.slot.val ≠ i.val := by
      intro eq
      have same := UScalar.eq_of_val_eq eq
      subst i
      have hit := memo.ok.distinct _ _ _ _ _ atI slot
      exact other (injective (Prod.ext hit.1 hit.2))
    simp [completed,RustM3.write_val,ne]
  have len : (completed w f).heights.val.length = w.heights.val.length := by
    simp [completed,RustM3.write_val]
  refine ⟨⟨by rw [len];exact memo.ok.length,?_,memo.ok.distinct⟩,memo.index,?_,?_,?_⟩
  · intro i j k atK
    rw [len]
    exact memo.ok.bounds _ _ _ atK
  · obtain ⟨xs,nodup,sub,size,entries⟩ := memo.registered
    exact ⟨xs,nodup,sub,size.trans len.symm,entries⟩
  · intro p mem
    have other : p ≠ f.part := fun eq => distinct (eq ▸ mem)
    obtain ⟨i,atI,get⟩ := memo.active p (List.mem_cons_of_mem _ mem)
    exact ⟨i,atI,(unaffected p other i atI).trans get⟩
  rintro p v ⟨i,atI,get⟩
  by_cases same : p = f.part
  · subst p
    have eq := unique_slot memo atI slot
    subst i
    have endAt : v = some (completed w f).height := by
      simpa [completed,RustM3.write_val,inside,eq_comm] using get
    subst v
    exact exactHeight
  rw [unaffected p same i atI] at get
  have prior := memo.exactAt p v ⟨i,atI,get⟩
  cases v
  · exact (List.mem_cons.mp prior).resolve_left same
  exact prior

end RustM4.Structural
