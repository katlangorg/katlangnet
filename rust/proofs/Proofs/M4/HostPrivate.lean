import Proofs.M4.HostStorage

namespace RustM4.Host.Storage

open Aeneas.Std katlang_kernel Structural RustM2

variable {g : graph.Graph} {p : Part} {n : Nat}

variable {u : graph.Graph} {i : graph.Instance} {a : graph.Algorithm}
  {back : graph.Algorithm → graph.Graph}

def Safe (n : Nat) (a : graph.Algorithm) :=
  a.pending = false ∧ ∀ m ∈ a.properties.val, m.val < n

def Owned (g : graph.Graph) :=
  0 < g.patterns.val.length ∧ ∀ b ∈ g.bodies.val, Safe g.members.val.length b

theorem edited_body (edit : graph.Graph.edit g i = .ok (a,back)) (b : graph.Algorithm)
    (prior : Owned g) (applyAt : Safe g.members.val.length a → Safe g.members.val.length b) :
    Owned (back b) := by
  cases get : g.bodies.val[i.val]? with
  | none =>
    have getAt : core.slice.Slice.get_mut
        (core.slice.index.SliceIndexUsizeSlice graph.Algorithm) g.bodies.slice i =
        .ok (g.bodies.val[i.val]?,g.bodies.slice.set_opt i) := RustM3.update _ _
    simp [graph.Graph.edit,lift,alloc.vec.Vec.deref_mut,getAt,get] at edit
  | some x =>
    obtain ⟨rfl,rfl⟩ := Prod.mk.inj (Result.ok_injective (edit.symm.trans (Lowering.edit get)))
    refine ⟨prior.1,?_⟩
    intro y mem
    simp only [Lowering.put,RustM3.write_val] at mem
    rcases List.mem_or_eq_of_mem_set mem with old|rfl
    · exact prior.2 _ old
    exact applyAt (prior.2 _ (List.mem_of_getElem? get))

theorem append_body (prior : Owned g) {k}
    (slot : graph.Graph.slot g k = .ok (i,u)) : Owned u := by
  simp only [graph.Graph.slot,graph.Graph.fresh,lift,bind_ok] at slot
  obtain ⟨_,add,h⟩ := returned slot
  obtain ⟨_,rfl⟩ := Prod.mk.inj (Result.ok_injective h)
  refine ⟨prior.1,?_⟩
  intro b mem
  rw [pushedAny add,List.mem_append,List.mem_singleton] at mem
  rcases mem with prev|rfl
  · exact prior.2 _ prev
  simp [Safe]

theorem signature {ps k} (h : graph.Graph.signature g ps = .ok (k,u))
    (prior : Owned g) : Owned u := by
  rw [graph.Graph.signature] at h
  obtain ⟨_,_,h⟩ := returned h
  obtain ⟨_,add,h⟩ := returned h
  obtain ⟨_,rfl⟩ := Prod.mk.inj (Result.ok_injective h)
  refine ⟨?_,prior.2⟩
  simp [pushedAny add]

end RustM4.Host.Storage
