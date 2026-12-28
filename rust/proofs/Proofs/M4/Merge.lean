import Proofs.M4.Pick

namespace RustM4.Access

open Aeneas.Std katlang_kernel RustM2

variable {i mid j hi : Usize} {l : Slice Requirement} {g : graph.Graph}
variable {v w : Vec Requirement} {a : Requirement}

abbrev succ (n : Usize) := core.num.Usize.saturating_add n 1#usize

theorem succ_val {x : Usize} (lt : x.val < Usize.max) : (succ x).val = x.val+1 := by
  simpa using RustM3.add_val x 1#usize (by simp;omega)

private theorem nextLeft (active : i.val < mid.val)
    (decide : exposure.settle.take_right g l i mid j hi = .ok false)
    (found : l.val[i.val]? = some a) (push : alloc.vec.Vec.push v a = .ok w) :
    exposure.settle.merge_loop g l v mid hi i j = exposure.settle.merge_loop g l w mid hi (succ i) j := by
  rw [exposure.settle.merge_loop,ite_eq_left (show i < mid by simpa [UScalar.lt_equiv] using active)]
  simp [decide,lift,fetch,found,push]

private theorem nextRight (active : j.val < hi.val)
    (decide : exposure.settle.take_right g l i mid j hi = .ok true)
    (found : l.val[j.val]? = some a) (push : alloc.vec.Vec.push v a = .ok w) :
    exposure.settle.merge_loop g l v mid hi i j = exposure.settle.merge_loop g l w mid hi i (succ j) := by
  rw [exposure.settle.merge_loop]
  split <;> simp [UScalar.lt_equiv,active,decide,lift,fetch,found,push]

theorem merge (g : graph.Graph) (left : i.val ≤ mid.val)
    (between : mid.val ≤ j.val) (right : j.val ≤ hi.val) (limit : hi.val ≤ l.val.length)
    (space : v.val.length + (mid.val-i.val) + (hi.val-j.val) ≤ Usize.max) :
    ∃ out zs, exposure.settle.merge_loop g l v mid hi i j = .ok out ∧
      out.val = v.val ++ zs ∧ Interleave g (sectionOf l.val i.val mid.val) (sectionOf l.val j.val hi.val) zs := by
  generalize e : (mid.val-i.val) + (hi.val-j.val) = k
  induction k using Nat.strong_induction_on generalizing v i j with
  | ind k ih =>
    by_cases active : i.val < mid.val ∨ j.val < hi.val
    · obtain ⟨side,which,choice,available⟩ := pick g left between right limit active
      have bound := between.trans (right.trans limit)
      cases side
      · change i.val < mid.val at available
        have lt := available.trans_le bound
        have low := succ_val (available.trans_le (show mid.val ≤ Usize.max by scalar_tac))
        obtain ⟨w,push,eq⟩ := RustM2.push v l.val[i.val] (by omega)
        obtain ⟨u,zs,run,added,rest⟩ := ih ((mid.val-(succ i).val)+(hi.val-j.val))
          (by omega) (v := w) (i := succ i) (j := j) (by omega) between right
          (by rw [eq];simp;omega) rfl
        rw [low] at rest
        rw [head available bound] at choice ⊢
        exact ⟨u,_,(nextLeft available which (List.getElem?_eq_getElem lt) push).trans run,
          by simp [added,eq],choseLeft choice rest⟩
      change j.val < hi.val at available
      have lt := available.trans_le limit
      have low := succ_val (available.trans_le (show hi.val ≤ Usize.max by scalar_tac))
      obtain ⟨w,push,eq⟩ := RustM2.push v l.val[j.val] (by omega)
      obtain ⟨u,zs,run,added,rest⟩ := ih ((mid.val-i.val)+(hi.val-(succ j).val))
        (by omega) (v := w) (i := i) (j := succ j) left (by omega) (by omega)
        (by rw [eq];simp;omega) rfl
      rw [low] at rest
      rw [head available limit] at choice ⊢
      exact ⟨u,_,(nextRight available which (List.getElem?_eq_getElem lt) push).trans run,
        by simp [added,eq],choseRight choice rest⟩
    have iz : i.val = mid.val := by omega
    have jz : j.val = hi.val := by omega
    refine ⟨v,[],?_,by simp,?_⟩
    · rw [exposure.settle.merge_loop]
      simp [UScalar.lt_equiv,iz,jz]
    rw [iz,jz,empty,empty]; exact .empty

end RustM4.Access
