import Proofs.M4.MemberPublication
import Proofs.M4.Cache
import Proofs.M4.Incoming
import Proofs.M4.BudgetRoutes
import Proofs.M4.Priority

/-! Source admission reuses the candidate graph after appending the
wrapper. Even when a branch is pending there is no incoming host token,
parent activation or submitted access vector on this path. -/

namespace RustM4.SourceAdmission

open Aeneas.Std katlang_kernel

variable {g h : graph.Graph} {id : graph.Instance} {v : admission.Verdict}

theorem wrapped (call : admission.check_root g id = .ok (v,h))
    (empty : h.levels.val = []) :
    ∃ (i : graph.Node) (acc : Slice host.Access), i.val = g.nodes.val.length ∧
      i.val + 1 = h.nodes.val.length ∧
      h.nodes.val[i.val]? = some ⟨.Block id,none,none⟩ ∧
      h = {g with nodes := h.nodes} ∧ acc.val = [] ∧
      admission.check_program h acc (.Expression i) = .ok (v,h) := by
  obtain ⟨size,nodes,shape,_⟩ := Access.admission_frame call
  have same : h.levels = g.levels := by
    apply alloc.vec.Vec.ext
    rw [empty]
    exact (List.eq_nil_of_length_eq_zero (by rw [← size,empty]; rfl)).symm
  rw [same] at shape
  unfold admission.check_root graph.Graph.expression at call
  obtain ⟨⟨i,u⟩,added,call⟩ := returned call
  obtain ⟨ns,push,added⟩ := returned added
  obtain ⟨rfl,rfl⟩ := Prod.mk.inj (Result.ok_injective added)
  have eq : h.nodes = ns := by
    apply alloc.vec.Vec.ext
    exact nodes.trans (Host.pushedAny push).symm
  have frame := shape
  rw [eq] at frame
  let acc := Array.to_slice (Aeneas.Std.Array.empty host.Access)
  refine ⟨alloc.vec.Vec.len g.nodes,acc,rfl,?_,?_,shape,rfl,?_⟩
  · simp [nodes]
  · simp [nodes]
  rw [frame] at call ⊢
  simpa only [uncurry_apply_pair,lift,bind_ok,acc] using call

theorem no_parents {i : graph.Node} {acc : Slice host.Access}
    (empty : g.levels.val = [])
    (call : admission.check_program g acc (.Expression i) = .ok (v,g)) :
    (∃ err, preflight.check g (.Expr i) preflight.MAX_DEPTH .Evaluation = .ok (.Err err) ∧
      v = .Structure err) ∨
    (∃ height, ∃ ps : Slice graph.Parent, preflight.check g (.Expr i) preflight.MAX_DEPTH .Evaluation = .ok (.Ok height) ∧
      ps.val = ([] : List graph.Parent) ∧ admission.provenance.verify g ps = .ok none ∧
      Admit.Checked g acc (.Expression i) ps v) := by
  let parents := alloc.vec.Vec.new graph.Parent
  let ps := alloc.vec.Vec.deref parents
  have blank : ps.val = [] := by simp [ps,parents]
  have fetchParents : admission.order.parents g (.Expr i) = .ok parents := by
    simp [admission.order.parents,alloc.vec.Vec.is_empty,alloc.vec.Vec.length,empty,parents]
  have encoding : Host.Encoding g.levels.val := by simp [Host.Encoding,empty]
  have clean : Host.Clean g := by
    intro p b bad
    unfold admission.provenance.invalid at bad
    obtain ⟨_,read,_⟩ := returned bad
    simp [graph.Graph.level,fetch,empty] at read
  obtain ⟨flag,check,misplaced⟩ := Host.incoming (g := g) ps (by simp [blank])
  have clear : flag = false := Bool.eq_false_iff.mpr fun bad => by
    have := misplaced.mp bad
    simp [blank] at this
  subst flag
  rw [admission.check_program,Admit.part,bind_ok] at call
  obtain ⟨result,pre,call⟩ := returned call
  cases result with
  | Err err => exact .inl ⟨err,pre,(Prod.mk.inj (Result.ok_injective call)).1.symm⟩
  | Ok height =>
    refine .inr ⟨height,ps,pre,blank,Host.verify_clean encoding clean ps (by simp [blank]),?_⟩
    change admission.provenance.incoming g (alloc.vec.Vec.deref parents) = _ at check
    simp only [Admit.start,fetchParents,bind_ok,check,Bool.false_eq_true,↓reduceIte,
      Host.identified encoding] at call
    obtain ⟨_,decided,call⟩ := returned call
    cases (Prod.mk.inj (Result.ok_injective call)).1
    exact Admit.checked_iff.mp decided

end RustM4.SourceAdmission
