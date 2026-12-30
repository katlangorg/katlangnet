import Proofs.M4.AbsentChains
import Proofs.M4.Weights
import Proofs.M4.ImportDeclarations

/-! The declaration pass can edit the kind, arms, properties or
deconstruction tag of a body. Track the complete record at one earlier
index through those updates, not just its published head. -/

namespace RustM4.SourceImage.Imported

open Aeneas.Std katlang_kernel RustM2 Lowering

variable {g h : graph.Graph} {i : Nat} {x : graph.Algorithm}
  {j : graph.Instance} {r : lower.Region}

def Stored (i : Nat) (x : graph.Algorithm) (g : graph.Graph) : Prop :=
  g.bodies.val[i]? = some x

theorem offset {n} (call : lower.Region.body r n = .ok j) : r.bodies.val ≤ j.val := by
  simp [lower.Region.body,lift] at call
  subst j
  rw [Structural.saturated]
  have hi : r.bodies.val ≤ Usize.max := by
    simp only [Usize.max,Usize.numBits]
    exact Nat.le_sub_one_of_lt r.bodies.hBounds
  omega

namespace Stored

theorem names (old : Stored i x g) (n : graph.Names) : Stored i x {g with names := n} := old

theorem fresh (old : Stored i x g) {k} (call : graph.Graph.slot g k = .ok (j,h)) :
    Stored i x h ∧ i < j.val := by
  have inside := (List.getElem?_eq_some_iff.mp old).choose
  have here := (SlotCount.slot call).1
  simp only [graph.Graph.slot,graph.Graph.fresh,lift,bind_ok] at call
  obtain ⟨v,push,call⟩ := returned call
  obtain ⟨_,rfl⟩ := Prod.mk.inj (Result.ok_injective call)
  refine ⟨?_,by rwa [here]⟩
  change v.val[i]? = some x
  rw [Host.pushedAny push,List.getElem?_append_left inside]
  exact old

theorem revised (old : Stored i x g) {a back} (call : graph.Graph.edit g j = .ok (a,back))
    (v : graph.Algorithm) (past : i < j.val) : Stored i x (back v) := by
  cases get : g.bodies.val[j.val]? with
  | none =>
    have atKey : core.slice.Slice.get_mut
        (core.slice.index.SliceIndexUsizeSlice graph.Algorithm) g.bodies.slice j =
        .ok (g.bodies.val[j.val]?,g.bodies.slice.set_opt j) := RustM3.update _ _
    simp [graph.Graph.edit,lift,alloc.vec.Vec.deref_mut,atKey,get] at call
  | some a =>
    obtain ⟨rfl,rfl⟩ := Prod.mk.inj (Result.ok_injective (call.symm.trans (edit get)))
    simpa [Stored,put,RustM3.write_val,past.ne'] using old

theorem declared (old : Stored i x g) {p m} (call : graph.Graph.declare g p = .ok (m,h))
    (past : i < p.owner.val) : Stored i x h := by
  unfold graph.Graph.declare at call
  obtain ⟨u,_,call⟩ := returned call
  obtain ⟨⟨a,_⟩,atId,call⟩ := returned call
  obtain ⟨v,_,call⟩ := returned call
  obtain ⟨_,rfl⟩ := Prod.mk.inj (Result.ok_injective call)
  have first : Stored i x {g with members := u} := old
  exact first.revised atId {a with properties := v} past

end Stored

end RustM4.SourceImage.Imported
