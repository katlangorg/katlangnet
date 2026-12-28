import Relations.M4.Merging
import Proofs.M4.Merge
import Proofs.M4.Weights

namespace RustM4.Access

open Aeneas.Std katlang_kernel RustM2

variable {g : graph.Graph} {x y z : List Requirement} {w : Nat}
variable {v out : Vec Requirement} {i n width : Usize}

theorem Blocks.perm (h : Blocks g w x y) : y.Perm x := by
  induction h with
  | empty => exact .nil
  | next _ _ weave _ ih => exact (permute weave).append ih

theorem Ordered.perm (h : Ordered g w x y) : y.Perm x := by
  induction h with
  | done => exact .refl _
  | step _ blocks _ ih => exact ih.trans blocks.perm

private theorem smaller (i n : Usize) :
    ∃ k, exposure.settle.smaller i n = .ok k ∧ k.val = min i.val n.val := by
  by_cases lt : i.val < n.val
  · exact ⟨i,by simp [exposure.settle.smaller,UScalar.lt_equiv,lt],(Nat.min_eq_left lt.le).symm⟩
  exact ⟨n,by simp [exposure.settle.smaller,UScalar.lt_equiv,lt],(Nat.min_eq_right (by omega)).symm⟩

private theorem join {mid hi total : Nat} {xs : List Requirement}
    (len : total = xs.length) (start : i.val ≤ total)
    (m : mid = min (i.val+w) total) (h : hi = min (mid+w) total)
    (inter : Interleave g (sectionOf xs i.val mid) (sectionOf xs mid hi) z)
    (rest : Blocks g w (xs.drop hi) y) : Blocks g w (xs.drop i.val) (z ++ y) := by
  have two : sectionOf xs i.val mid ++ sectionOf xs mid hi ++ xs.drop hi =
      xs.drop i.val := by
    rw [split_at (by omega) (by omega)]
    have part : sectionOf xs hi total = xs.drop hi := by simp [sectionOf,len]
    rw [←part,split_at (by omega) (by omega)]
    simp [sectionOf,len]
  rw [←two]
  refine .next ?_ ?_ inter rest
  · rw [two,size (by omega),List.length_drop];omega
  · rw [List.length_append,size (by omega),List.length_drop];omega

theorem blocks (g : graph.Graph) (len : n.val = v.val.length)
    (positive : 0 < width.val) (lo : i.val ≤ n.val) (filled : out.val.length = i.val) :
    ∃ u ys, exposure.settle.sort_loop0_loop0 g v n width out i = .ok u ∧
      u.val = out.val ++ ys ∧ Blocks g width.val (v.val.drop i.val) ys := by
  generalize e : n.val-i.val = k
  induction k using Nat.strong_induction_on generalizing i out with
  | ind k ih =>
    rw [exposure.settle.sort_loop0_loop0]
    by_cases active : i.val < n.val
    · obtain ⟨mid,first,part⟩ := smaller (core.num.Usize.saturating_add i width) n
      obtain ⟨hi,last,tail⟩ := smaller (core.num.Usize.saturating_add mid width) n
      rw [Structural.saturated] at part tail
      have limit := v.property
      have m : mid.val = min (i.val + width.val) n.val := by omega
      have h : hi.val = min (mid.val + width.val) n.val := by omega
      have fit : hi.val ≤ (alloc.vec.Vec.deref v).val.length := by simp;omega
      obtain ⟨u,zs,mergePair,exactList,inter⟩ := merge (v := out) (i := i) (j := mid) (mid := mid)
        g (by omega) le_rfl (by omega) fit (by omega)
      simp only [deref_val] at inter
      have count := (permute inter).length_eq
      rw [List.length_append,size (by omega),size (by omega)] at count
      have used : u.val.length = hi.val := by rw [exactList,List.length_append];omega
      obtain ⟨t,ys,run,eq,rest⟩ := ih (n.val-hi.val) (by omega) (out := u) (i := hi)
        (by omega) used rfl
      refine ⟨t,zs++ys,?_,by rw [eq,exactList,List.append_assoc],join len lo m h inter rest⟩
      simp [UScalar.lt_equiv,active,lift,first,last,exposure.settle.merge,mergePair,run]
    refine ⟨out,[],?_,by simp,?_⟩
    · simp [UScalar.lt_equiv,active]
    rw [List.drop_eq_nil_of_le (by omega)]
    exact .empty

end RustM4.Access
