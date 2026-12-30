import Proofs.M4.WiringCount

/-! No caller module table means no clause is marked for later
selection. Appending and editing generated bodies cannot introduce
a pending body or a module owner. -/

namespace RustM4.Configured.Absent.Wiring

open Aeneas.Std katlang_kernel RustM2 Lowering
open Ownership (Distributed)

variable {g h v : graph.Graph} {i j : graph.Instance} {a : graph.Algorithm}
  {back : graph.Algorithm → graph.Graph} {r : lower.Region}

def LocalBody (a : graph.Algorithm) : Prop := a.pending = false ∧ a.module = none

def LocalBodies (g : graph.Graph) : Prop := ∀ a ∈ g.bodies.val, LocalBody a

structure EagerStep (g h : graph.Graph) : Prop extends Full g h where
  localBodies : LocalBodies g → LocalBodies h
  counted : Distributed g → Distributed h

theorem EagerStep.trans (one : EagerStep g h) (two : EagerStep h v) : EagerStep g v :=
  ⟨one.toFull.trans two.toFull,two.localBodies ∘ one.localBodies,two.counted ∘ one.counted⟩

theorem EagerStep.refl (g) : EagerStep g g := ⟨.refl _,id,id⟩

theorem EagerStep.names (g : graph.Graph) (w : graph.Names) : EagerStep g {g with names := w} :=
  ⟨.names _ _,id,id⟩

theorem EagerStep.slot {k} (call : graph.Graph.slot g k = .ok (i,h)) (head : Direct k) :
    EagerStep g h ∧ i.val < h.bodies.val.length := by
  obtain ⟨step,inside⟩ := Full.slot call head
  simp only [graph.Graph.slot,graph.Graph.fresh,lift,bind_ok] at call
  obtain ⟨v,push,call⟩ := returned call
  cases Result.ok_injective call
  refine ⟨⟨step,?_,?_⟩,inside⟩
  · intro prior b hit
    change b ∈ v.val at hit
    rw [Host.pushedAny push,List.mem_append,List.mem_singleton] at hit
    rcases hit with seen|rfl
    · exact prior _ seen
    exact ⟨rfl,rfl⟩
  intro prior
  change Ownership.total Ownership.propertyCount v.val = g.members.val.length
  simpa [Ownership.total,Ownership.propertyCount,Host.pushedAny push] using
    (show Ownership.total Ownership.propertyCount g.bodies.val = g.members.val.length from prior)

theorem EagerStep.signature {ps k} (call : graph.Graph.signature g ps = .ok (k,h))
    (ok : Vector g.patterns.val.length ps) :
    EagerStep g h ∧ k.val < h.patterns.val.length := by
  obtain ⟨step,inside⟩ := Full.signature call ok
  rw [graph.Graph.signature] at call
  obtain ⟨_,_,call⟩ := returned call
  obtain ⟨_,_,call⟩ := returned call
  cases Result.ok_injective call
  exact ⟨⟨step,id,id⟩,inside⟩

private theorem update (call : graph.Graph.edit g i = .ok (a,back)) (x : graph.Algorithm)
    (keep : LocalBody a → LocalBody x) (ok : LocalBodies g) : LocalBodies (back x) := by
  cases get : g.bodies.val[i.val]? with
  | none =>
    have atKey : core.slice.Slice.get_mut
        (core.slice.index.SliceIndexUsizeSlice graph.Algorithm) g.bodies.slice i =
        .ok (g.bodies.val[i.val]?,g.bodies.slice.set_opt i) := RustM3.update _ _
    simp [graph.Graph.edit,lift,alloc.vec.Vec.deref_mut,atKey,get] at call
  | some old =>
    obtain ⟨rfl,rfl⟩ := Prod.mk.inj (Result.ok_injective (call.symm.trans (Lowering.edit get)))
    intro t mem
    obtain ⟨k,read⟩ := List.mem_iff_getElem?.mp mem
    by_cases eq : i.val = k
    · subst k
      cases Option.some.inj (read.symm.trans (put_self get x))
      exact keep (ok _ (List.mem_of_getElem? get))
    have kept : g.bodies.val[k]? = some t := by
      simpa [put,RustM3.write_val,eq] using read
    exact ok _ (List.mem_of_getElem? kept)

theorem EagerStep.revise (call : graph.Graph.edit g i = .ok (a,back)) (x : graph.Algorithm)
    (keep : LocalBody a → LocalBody x) (same : x.properties = a.properties)
    (fields : Body g.bodies.val.length g.patterns.val.length a →
      Body g.bodies.val.length g.patterns.val.length x) : EagerStep g (back x) :=
  ⟨Full.revise call x fields,update call x keep,fun ok => by
    obtain ⟨eq,table⟩ := revised_count call x
    rw [show Ownership.propertyCount x = Ownership.propertyCount a by
      simp [Ownership.propertyCount,same]] at eq
    unfold Distributed
    rw [Nat.add_right_cancel eq,table]
    exact ok⟩

theorem EagerStep.declared {p m} (call : graph.Graph.declare g p = .ok (m,h))
    (valid : p.body.val < g.bodies.val.length) : EagerStep g h := by
  refine ⟨Full.declared call valid,?_,declared_count call⟩
  unfold graph.Graph.declare at call
  obtain ⟨_,_,call⟩ := returned call
  obtain ⟨⟨x,_⟩,edit,call⟩ := returned call
  obtain ⟨v,_,call⟩ := returned call
  cases Result.ok_injective call
  exact update edit {x with properties := v} (fun h => h)

theorem EagerStep.expression {t site n} (call : graph.Graph.expression g t site = .ok (n,h)) :
    EagerStep g h := by
  have step := Full.expression call
  unfold graph.Graph.expression at call
  obtain ⟨_,_,call⟩ := returned call
  cases Result.ok_injective call
  exact ⟨step,id,id⟩

theorem EagerStep.single {n rows} (call : graph.Graph.single g n = .ok (rows,h)) :
    EagerStep g h := by
  have step := Full.single call
  unfold graph.Graph.single at call
  obtain ⟨_,_,call⟩ := returned call
  unfold graph.Graph.bundle at call
  obtain ⟨_,_,call⟩ := returned call
  cases Result.ok_injective call
  exact ⟨step,id,id⟩

end RustM4.Configured.Absent.Wiring
