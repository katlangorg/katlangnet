import Proofs.M4.Edits
import Proofs.M4.Builder

/-! Changes to the addressed body table at the graph primitives. -/

namespace RustM4.Lowering.SlotCount

open Aeneas.Std katlang_kernel

variable {g u : graph.Graph} {i : graph.Instance}

theorem slot {k} (run : graph.Graph.slot g k = .ok (i,u)) :
    i.val = g.bodies.val.length ∧ u.bodies.val.length = g.bodies.val.length + 1 := by
  simp only [graph.Graph.slot,graph.Graph.fresh,lift,bind_ok] at run
  obtain ⟨_,push,run⟩ := returned run
  obtain ⟨rfl,rfl⟩ := Prod.mk.inj (Result.ok_injective run)
  exact ⟨rfl,by simp [Host.pushedAny push]⟩

theorem update_count {a back} (run : graph.Graph.edit g i = .ok (a,back))
    (x : graph.Algorithm) : (back x).bodies.val.length = g.bodies.val.length := by
  cases get : g.bodies.val[i.val]? with
  | none =>
    have getAt : core.slice.Slice.get_mut
        (core.slice.index.SliceIndexUsizeSlice graph.Algorithm) g.bodies.slice i =
        .ok (g.bodies.val[i.val]?,g.bodies.slice.set_opt i) := RustM3.update _ _
    simp [graph.Graph.edit,lift,alloc.vec.Vec.deref_mut,getAt,get] at run
  | some b =>
    obtain ⟨rfl,rfl⟩ := Prod.mk.inj (Result.ok_injective (run.symm.trans (edit get)))
    simp [put,RustM3.write_val]

theorem declaration {p m} (run : graph.Graph.declare g p = .ok (m,u)) :
    u.bodies.val.length = g.bodies.val.length := by
  unfold graph.Graph.declare at run
  obtain ⟨_,_,run⟩ := returned run
  obtain ⟨⟨a,back⟩,atId,run⟩ := returned run
  obtain ⟨v,_,run⟩ := returned run
  obtain ⟨_,rfl⟩ := Prod.mk.inj (Result.ok_injective run)
  exact update_count atId {a with properties := v}

theorem signature {q xs} (run : graph.Graph.signature g xs = .ok (q,u)) :
    u.bodies = g.bodies := by
  unfold graph.Graph.signature at run
  obtain ⟨_,_,run⟩ := returned run
  obtain ⟨_,_,run⟩ := returned run
  obtain ⟨_,rfl⟩ := Prod.mk.inj (Result.ok_injective run)
  rfl

theorem scalar {n x p} (run : graph.Graph.expression g x p = .ok (n,u)) :
    u.bodies = g.bodies := by
  unfold graph.Graph.expression at run
  obtain ⟨_,_,run⟩ := returned run
  obtain ⟨_,rfl⟩ := Prod.mk.inj (Result.ok_injective run)
  rfl

theorem single {n v} (run : graph.Graph.single g n = .ok (v,u)) :
    u.bodies = g.bodies := by
  unfold graph.Graph.single at run
  obtain ⟨_,_,run⟩ := returned run
  unfold graph.Graph.bundle at run
  obtain ⟨_,_,run⟩ := returned run
  obtain ⟨_,rfl⟩ := Prod.mk.inj (Result.ok_injective run)
  rfl

end RustM4.Lowering.SlotCount
