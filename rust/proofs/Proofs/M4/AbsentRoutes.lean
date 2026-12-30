import Proofs.M4.AbsentAdd

/-! The count lemmas apply to arbitrary expressions and singleton
lists. For the structural proof check that the operand was allocated
before publishing the list, as the helper construction requires. -/

namespace RustM4.Configured.Absent

open Aeneas.Std katlang_kernel

variable {g h j : graph.Graph} {n m k l i p : Nat}

theorem Routed.inserted {node t site}
    (call : graph.Graph.expression g t site = .ok (node,h))
    (ok : Term g ⟨t,site,site⟩) (shape : Projection g t) :
    Routed g h 1 1 ∧ node.val < h.nodes.val.length := by
  obtain ⟨step,active,longer⟩ := Growth.inserted call ok
  refine ⟨⟨step,?_⟩,active⟩
  unfold graph.Graph.expression at call
  obtain ⟨v,push,call⟩ := returned call
  obtain ⟨rfl,rfl⟩ := Prod.mk.inj (Result.ok_injective call)
  refine ⟨longer,le_rfl,le_rfl,Lowering.Keeps.append _ (Host.pushedAny push),
    Lowering.Keeps.refl _,?_,fun _ seen => .inl seen⟩
  intro x seen
  change x ∈ v.val at seen
  rw [Host.pushedAny push,List.mem_append,List.mem_singleton] at seen
  rcases seen with old|rfl
  · exact .inl old
  right
  cases shape with
  | read => exact .read
  | block valid => exact .block valid
  | call funId row => exact .call (funId.trans_le longer) row

theorem Routed.single {node row} (call : graph.Graph.single g node = .ok (row,h))
    (valid : node.val < g.nodes.val.length) :
    Routed g h 0 2 ∧ row.val < h.rows.val.length ∧
      ∃ v, h.rows.val[row.val]? = some v ∧ v.val = [node] := by
  obtain ⟨step,active,pair,_⟩ := Growth.single call
  refine ⟨⟨step,?_⟩,active,pair⟩
  unfold graph.Graph.single at call
  obtain ⟨xs,one,call⟩ := returned call
  unfold graph.Graph.bundle at call
  obtain ⟨v,push,call⟩ := returned call
  obtain ⟨rfl,rfl⟩ := Prod.mk.inj (Result.ok_injective call)
  refine ⟨le_rfl,by simp [Host.pushedAny push],le_rfl,Lowering.Keeps.refl _,
    Lowering.Keeps.append _ (Host.pushedAny push),fun _ seen => .inl seen,?_⟩
  intro ys seen
  change ys ∈ v.val at seen
  rw [Host.pushedAny push,List.mem_append,List.mem_singleton] at seen
  rcases seen with old|rfl
  · exact .inl old
  right
  simpa [Host.pushedAny one] using valid

end RustM4.Configured.Absent
