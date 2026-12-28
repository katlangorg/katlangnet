import Proofs.M4.Schedule

namespace RustM4.Ownership

open Aeneas.Std katlang_kernel RustM2

variable {w : Work} {ts : List scope.Task} {g : graph.Graph} {i : Usize}
variable {a : graph.Algorithm} {family : graph.Instance}

theorem branch_prefix (s : scope.Scopes) (p : prelude.Prelude)
    (family parent : graph.Instance) (arms : Vec graph.Arm)
    (stack : Stack w ts) (bound : i.val ≤ arms.val.length)
    (room : ts.length + i.val ≤ Usize.max) :
    ∃ z steps, scope.Builder.branches_loop ⟨s,w,p⟩ family parent arms i = .ok ⟨s,z,p⟩ ∧
        Stack z (steps ++ ts) ∧ BranchTasks family parent (arms.val.take i.val) steps := by
  generalize eq : i.val = n at *
  induction n generalizing w ts i with
  | zero =>
    have zero : i = 0#usize := UScalar.eq_of_val_eq eq
    subst i
    exact ⟨w,[],by rw [scope.Builder.branches_loop];simp,
      by simpa using stack,by simp [BranchTasks]⟩
  | succ n ih =>
    have nonzero : (i != 0#usize) = true := by simp [bne_iff_ne,eq]
    have index : (dec i).val = n := by simp [dec,RustM3.sub_val,eq]
    have lt : n < arms.val.length := by omega
    let arm := arms.val[n]
    let t := branchTask family parent (dec i) arm
    have read : arms.val[(dec i).val]? = some arm := by simp [index,arm]
    obtain ⟨u,put,stack'⟩ := stack.push t (by omega)
    obtain ⟨z,steps,run,ok,len,earlier⟩ := ih stack' index (by omega) (by simp;omega)
    simp [lt.le] at len
    refine ⟨z,steps ++ [t],?_,by simpa using ok,by simp [len,bound],?_⟩
    · rw [scope.Builder.branches_loop,ite_eq_left nonzero]
      unfold t branchTask dec at put
      unfold dec at read
      simp [lift,fetch,read,put]
      exact run
    intro k a hit
    have within := (List.getElem?_eq_some_iff.mp hit).choose
    rw [List.length_take] at within
    by_cases prior : k.val < n
    · rw [List.getElem?_append_left (prior.trans_eq len.symm)]
      apply earlier
      simpa [prior,show k.val < n+1 by omega] using hit
    have same : k = dec i := UScalar.eq_of_val_eq (by omega)
    subst k
    simp [index,lt] at hit
    subst a
    simp [index,len,t,arm]

theorem queue_branches (s : scope.Scopes) (p : prelude.Prelude)
    (parent : graph.Instance) (body : g.bodies.val[family.val]? = some a)
    (stack : Stack w ts) (room : ts.length + a.arms.val.length ≤ Usize.max) :
    ∃ z steps, scope.Builder.branches ⟨s,w,p⟩ g family parent = .ok ⟨s,z,p⟩ ∧
      Stack z (steps ++ ts) ∧ BranchTasks family parent a.arms.val steps := by
  have bound : (alloc.vec.Vec.len a.arms).val = a.arms.val.length := by simp
  obtain ⟨z,steps,run,ok,spec⟩ := branch_prefix s p family parent a.arms stack bound.le
    (by rwa [bound])
  refine ⟨z,steps,?_,ok,by simpa [bound] using spec⟩
  rw [scope.Builder.branches,(Admit.body_iff g _ _).mpr body,bind_ok]
  exact run

end RustM4.Ownership
