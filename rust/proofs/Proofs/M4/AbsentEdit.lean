import Proofs.M4.AbsentAdditions

/-! Checked edits keep both row addresses unless a freshly
allocated single-row output replaces the old one. -/

namespace RustM4.Configured.Absent

open Aeneas.Std katlang_kernel RustM2 modules

variable {g : graph.Graph} {s u : Walk} {xs ys : List Visit} {x : Visit}
  {i : Usize} {n : graph.Node} {b : graph.Instance} {o : Option graph.Node}

open Host.Storage (cells)
open Lowering
variable {h : graph.Graph} {a : graph.Algorithm} {back : graph.Algorithm → graph.Graph}

theorem Growth.fresh {k} (call : graph.Graph.slot g k = .ok (b,h)) : Routed g h 3 1 := by
  simp only [graph.Graph.slot,graph.Graph.fresh,lift,bind_ok] at call
  obtain ⟨v,push,call⟩ := returned call
  obtain ⟨rfl,rfl⟩ := Prod.mk.inj (Result.ok_injective call)
  refine ⟨?_,.same rfl rfl (by simp [Host.pushedAny push])⟩
  refine ⟨⟨?_,fun safe => ⟨safe.blank,?_,?_⟩⟩,?_,?_,rfl,rfl⟩
  · simp [size,Host.pushedAny push]
    omega
  · intro x hit
    change x ∈ v.val at hit
    rw [Host.pushedAny push,List.mem_append,List.mem_singleton] at hit
    rcases hit with seen|rfl
    · exact safe.rows x seen
    exact ⟨safe.blank,safe.blank⟩
  · intro e mem
    exact (safe.terms e mem).tables rfl rfl rfl
  · simp [cells,Host.pushedAny push]
    omega
  intro p bound x hit
  change x ∈ v.val at hit
  rw [Host.pushedAny push,List.mem_append,List.mem_singleton] at hit
  rcases hit with seen|rfl
  · exact Nat.le_succ_of_le (bound x seen)
  exact Nat.zero_le _

theorem fresh {k} (call : graph.Graph.slot g k = .ok (b,h)) : Frame g h 3 :=
  (Growth.fresh call).toFrame

theorem Growth.revise {k : Nat} (call : graph.Graph.edit g b = .ok (a,back)) (v : graph.Algorithm)
    (fields : Safe g → Route g a → Route g v)
    (cost : fanout v ≤ fanout a + k) : Routed g (back v) 0 k := by
  cases get : g.bodies.val[b.val]? with
  | none =>
    have atKey : core.slice.Slice.get_mut
        (core.slice.index.SliceIndexUsizeSlice graph.Algorithm) g.bodies.slice b =
        .ok (g.bodies.val[b.val]?,g.bodies.slice.set_opt b) := RustM3.update _ _
    simp [graph.Graph.edit,lift,alloc.vec.Vec.deref_mut,atKey,get] at call
  | some old =>
    obtain ⟨rfl,rfl⟩ := Prod.mk.inj (Result.ok_injective (call.symm.trans (edit get)))
    refine ⟨?_,.same rfl rfl (by simp [put_length])⟩
    refine ⟨⟨?_,fun safe => ⟨safe.blank,?_,?_⟩⟩,?_,?_,rfl,rfl⟩
    · unfold size
      rw [put_length]
      exact le_rfl
    · intro t mem
      obtain ⟨k,read⟩ := List.mem_iff_getElem?.mp mem
      by_cases eq : b.val = k
      · subst k
        cases Option.some.inj (read.symm.trans (put_self get v))
        exact fields safe (safe.rows _ (List.mem_of_getElem? get))
      have kept : g.bodies.val[k]? = some t := by
        simpa [put,RustM3.write_val,eq] using read
      exact safe.rows _ (List.mem_of_getElem? kept)
    · intro e mem
      exact (safe.terms e mem).tables rfl rfl rfl
    · unfold cells
      rw [put_length]
      exact Nat.le_add_right _ _
    intro n bound t mem
    obtain ⟨i,read⟩ := List.mem_iff_getElem?.mp mem
    by_cases eq : b.val = i
    · subst i
      cases Option.some.inj (read.symm.trans (put_self get v))
      exact cost.trans (Nat.add_le_add_right (bound _ (List.mem_of_getElem? get)) _)
    have kept : g.bodies.val[i]? = some t := by
      simpa [put,RustM3.write_val,eq] using read
    exact (bound _ (List.mem_of_getElem? kept)).trans (Nat.le_add_right _ _)

theorem revise (call : graph.Graph.edit g b = .ok (a,back)) (v : graph.Algorithm)
    (fields : Safe g → Route g a → Route g v) : Frame g (back v) 0 :=
  (Growth.revise (k := fanout v) call v fields (Nat.le_add_left _ _)).toFrame

theorem modify_body (call : graph.Graph.edit g b = .ok (a,back)) (v : graph.Algorithm)
    (op : v.opens = a.opens) (out : v.output = a.output) : Frame g (back v) 0 :=
  revise call v fun _ old => by unfold Route; rw [op,out]; exact old

theorem Growth.fields {k : Nat} (call : graph.Graph.edit g b = .ok (a,back))
    (v : graph.Algorithm) (op : v.opens = a.opens) (out : v.output = a.output)
    (cost : fanout v ≤ fanout a + k) : Routed g (back v) 0 k :=
  Growth.revise call v (fun _ old => by unfold Route; rw [op,out]; exact old) cost

theorem Growth.declared {p m} (call : graph.Graph.declare g p = .ok (m,h)) : Routed g h 0 1 := by
  unfold graph.Graph.declare at call
  obtain ⟨u,_,call⟩ := returned call
  obtain ⟨⟨x,_⟩,atId,call⟩ := returned call
  obtain ⟨v,push,call⟩ := returned call
  obtain ⟨_,rfl⟩ := Prod.mk.inj (Result.ok_injective call)
  have old : Routed g {g with members := u} 0 0 :=
    ⟨⟨.same rfl rfl rfl rfl,le_rfl,fun ok => ok,rfl,rfl⟩,.same rfl rfl le_rfl⟩
  apply old.trans (l := 1) (m := 0)
  exact Growth.fields atId {x with properties := v} rfl rfl (by
    simp [fanout,Host.pushedAny push];omega)

theorem declared {p m} (call : graph.Graph.declare g p = .ok (m,h)) : Frame g h 0 :=
  (Growth.declared call).toFrame

theorem Growth.signature {params id} (call : graph.Graph.signature g params = .ok (id,h)) :
    Routed g h 0 2 := by
  rw [graph.Graph.signature] at call
  obtain ⟨_,_,call⟩ := returned call
  obtain ⟨_,push,call⟩ := returned call
  obtain ⟨_,rfl⟩ := Prod.mk.inj (Result.ok_injective call)
  refine ⟨?_,.same rfl rfl le_rfl⟩
  refine ⟨.same rfl rfl rfl rfl,?_,fun ok a m => (ok a m).trans (Nat.le_add_right _ _),rfl,rfl⟩
  simp [cells,Host.pushedAny push]
  omega

theorem signature {params id} (call : graph.Graph.signature g params = .ok (id,h)) :
    Frame g h 0 :=
  (Growth.signature call).toFrame

end RustM4.Configured.Absent
