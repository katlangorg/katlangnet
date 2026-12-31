import Proofs.M4.SourceDeclJobs
import Proofs.M4.SourceProjectionJobs
import Proofs.M4.SourceAssignmentPrefix

/-! A holder contributes the translated written body. Only its
projections and their private expressions grow the job count.
Both observations use the same return from the assignment. -/

namespace RustM4.SourceAdmission.SourceBranches.Expansion

open Aeneas.Std katlang_kernel SourceImage.Discovery Lowering SourceDeclaredJobs

variable {g h : graph.Graph} {r : lower.Region}
  {t : Slice U16} {tree : raw.Tree} {owner : graph.Instance} {cut left : Nat}

theorem assignment {i j : Usize} {id : raw.Patterns} {body : raw.Body} {ms : List graph.Member}
    (empty : Ownership.containsRows g 0#usize []) (low : owner.val < cut)
    (bound : cut ≤ g.bodies.val.length)
    (step : Lowering.Entered r t tree owner (.Assignment i j id body) g h ms left) :
    Pass cut r g h [.body body] ms := by
  have read := List.getElem?_eq_getElem (low.trans_le bound)
  obtain ⟨k,p,v,b,m,nodes,count,rows,get,props,call,member,edge⟩ :=
    source_assignment_prefix read step
  have post := later step.growth low (by simp [writes])
  have zero : Ownership.containsRows k 0#usize [] := by
    unfold Ownership.containsRows at empty ⊢
    rwa [rows]
  obtain ⟨a,ns,seen,order,emit⟩ := source_projection_jobs zero get call
  obtain ⟨u,stored,same⟩ := step.growth.order _ _ read
  have eq : u = a := Option.some.inj (stored.symm.trans seen)
  subst u
  rw [order,props,ite_eq_left rfl,List.append_assoc,List.singleton_append] at same
  have agree : m :: ns = ms := List.append_cancel_left same
  subst ms
  refine ⟨post,?_⟩
  intro z tail
  have keep := tail.grow
  obtain ⟨xs,actual,balance,once,new⟩ :=
    emit z keep.nodes keep.rows keep.members (tail.projection (g := k) (by rwa [count]))
  have more : Emits r z [] ns xs := by
    refine ⟨actual,?_⟩
    exact List.Perm.map here (List.Perm.symm balance)
  have first := Emits.one (r := r) (b := body) (keep.members _ _ member) edge
  refine ⟨xs,by simpa using first.join more,once,?_⟩
  intro x mem
  obtain ⟨fresh,upper⟩ := new _ mem
  refine ⟨?_,upper⟩
  cases x <;> simp only [Since,nodes,count] at fresh ⊢ <;> exact fresh

end RustM4.SourceAdmission.SourceBranches.Expansion
