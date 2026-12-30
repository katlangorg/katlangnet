import Proofs.M4.ScopeCensus
import Proofs.M4.WiringStable

/-! Each successful declaration extends the member vector and
one property vector together. Other edits keep both counts. -/

namespace RustM4.Ownership

open Aeneas.Std katlang_kernel

def propertyCount (a : graph.Algorithm) := a.properties.val.length

def Distributed (g : graph.Graph) : Prop :=
  total propertyCount g.bodies.val = g.members.val.length

end RustM4.Ownership

namespace RustM4.Configured.Absent.Wiring

open Aeneas.Std katlang_kernel Lowering Ownership

variable {g h : graph.Graph} {i : graph.Instance} {a : graph.Algorithm}
  {back : graph.Algorithm → graph.Graph}

theorem revised_count (call : graph.Graph.edit g i = .ok (a,back)) (x : graph.Algorithm) :
    total propertyCount (back x).bodies.val + propertyCount a =
      total propertyCount g.bodies.val + propertyCount x ∧ (back x).members = g.members := by
  cases get : g.bodies.val[i.val]? with
  | none =>
    have atKey : core.slice.Slice.get_mut
        (core.slice.index.SliceIndexUsizeSlice graph.Algorithm) g.bodies.slice i =
        .ok (g.bodies.val[i.val]?,g.bodies.slice.set_opt i) := RustM3.update _ _
    simp [graph.Graph.edit,lift,alloc.vec.Vec.deref_mut,atKey,get] at call
  | some old =>
    obtain ⟨rfl,rfl⟩ := Prod.mk.inj (Result.ok_injective (call.symm.trans (Lowering.edit get)))
    exact ⟨by simpa only [put,RustM3.write_val] using change_total propertyCount get x,rfl⟩

theorem declared_count {p m} (call : graph.Graph.declare g p = .ok (m,h))
    (ok : Distributed g) : Distributed h := by
  unfold graph.Graph.declare at call
  obtain ⟨u,add,call⟩ := returned call
  obtain ⟨⟨x,_⟩,atId,call⟩ := returned call
  obtain ⟨v,push,call⟩ := returned call
  obtain ⟨_,rfl⟩ := Prod.mk.inj (Result.ok_injective call)
  obtain ⟨sum,table⟩ := revised_count atId {x with properties := v}
  unfold Distributed
  rw [table]
  change _ = u.val.length
  have one : u.val.length = g.members.val.length + 1 := by simp [Host.pushedAny add]
  have two : propertyCount {x with properties := v} = propertyCount x + 1 := by
    simp [propertyCount,Host.pushedAny push]
  rw [two] at sum
  change _ + propertyCount x = total propertyCount g.bodies.val + (propertyCount x + 1) at sum
  rw [show total propertyCount g.bodies.val = g.members.val.length from ok,
    Nat.add_comm (propertyCount x) 1,←Nat.add_assoc,←one] at sum
  exact Nat.add_right_cancel sum

theorem blank_count (props : ∀ a ∈ g.bodies.val, a.properties.val = [])
    (empty : g.members.val = []) : Distributed g := by
  unfold Distributed Ownership.total
  rw [empty,List.length_nil]
  generalize g.bodies.val = xs at props ⊢
  induction xs with
  | nil => rfl
  | cons a xs ih =>
    obtain ⟨head,tail⟩ := List.forall_mem_cons.mp props
    simp [ih tail,show propertyCount a = 0 by simp [propertyCount,head]]

end RustM4.Configured.Absent.Wiring
