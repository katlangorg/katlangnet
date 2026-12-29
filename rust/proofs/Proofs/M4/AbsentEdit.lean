import Proofs.M4.AbsentWorkload

/-! Checked edits keep both row addresses unless a freshly
allocated single-row output replaces the old one. -/

namespace RustM4.Configured.Absent

open Aeneas.Std katlang_kernel RustM2 modules

variable {g : graph.Graph} {s u : Walk} {xs ys : List Visit} {x : Visit}
  {i : Usize} {n : graph.Node} {b : graph.Instance} {o : Option graph.Node}

open Lowering
variable {h : graph.Graph} {a : graph.Algorithm} {back : graph.Algorithm → graph.Graph}

theorem fresh {k} (call : graph.Graph.slot g k = .ok (b,h)) : Frame g h 3 := by
  simp only [graph.Graph.slot,graph.Graph.fresh,lift,bind_ok] at call
  obtain ⟨v,push,call⟩ := returned call
  obtain ⟨rfl,rfl⟩ := Prod.mk.inj (Result.ok_injective call)
  refine ⟨?_,fun safe => ⟨safe.blank,?_,?_⟩⟩
  · simp [size,Host.pushedAny push]
    omega
  · intro x hit
    change x ∈ v.val at hit
    rw [Host.pushedAny push,List.mem_append,List.mem_singleton] at hit
    rcases hit with seen|rfl
    · exact safe.rows x seen
    exact ⟨safe.blank,safe.blank⟩
  intro e mem
  exact (safe.terms e mem).tables rfl rfl rfl

theorem revise (call : graph.Graph.edit g b = .ok (a,back)) (v : graph.Algorithm)
    (fields : Safe g → Route g a → Route g v) : Frame g (back v) 0 := by
  cases get : g.bodies.val[b.val]? with
  | none =>
    have atKey : core.slice.Slice.get_mut
        (core.slice.index.SliceIndexUsizeSlice graph.Algorithm) g.bodies.slice b =
        .ok (g.bodies.val[b.val]?,g.bodies.slice.set_opt b) := RustM3.update _ _
    simp [graph.Graph.edit,lift,alloc.vec.Vec.deref_mut,atKey,get] at call
  | some old =>
    obtain ⟨rfl,rfl⟩ := Prod.mk.inj (Result.ok_injective (call.symm.trans (edit get)))
    refine ⟨?_,fun safe => ⟨safe.blank,?_,?_⟩⟩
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
    intro e mem
    exact (safe.terms e mem).tables rfl rfl rfl

theorem modify_body (call : graph.Graph.edit g b = .ok (a,back)) (v : graph.Algorithm)
    (op : v.opens = a.opens) (out : v.output = a.output) : Frame g (back v) 0 :=
  revise call v fun _ old => by unfold Route; rw [op,out]; exact old

theorem declared {p m} (call : graph.Graph.declare g p = .ok (m,h)) : Frame g h 0 := by
  unfold graph.Graph.declare at call
  obtain ⟨u,_,call⟩ := returned call
  obtain ⟨⟨x,_⟩,atId,call⟩ := returned call
  obtain ⟨v,_,call⟩ := returned call
  obtain ⟨_,rfl⟩ := Prod.mk.inj (Result.ok_injective call)
  have old : Frame g {g with members := u} 0 := .same rfl rfl rfl rfl
  exact old.trans (modify_body atId {x with properties := v} rfl rfl)

theorem signature {params id} (call : graph.Graph.signature g params = .ok (id,h)) :
    Frame g h 0 := by
  rw [graph.Graph.signature] at call
  obtain ⟨_,_,call⟩ := returned call
  obtain ⟨_,_,call⟩ := returned call
  obtain ⟨_,rfl⟩ := Prod.mk.inj (Result.ok_injective call)
  exact .same rfl rfl rfl rfl

end RustM4.Configured.Absent
