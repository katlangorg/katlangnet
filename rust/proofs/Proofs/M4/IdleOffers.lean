import Proofs.Write
import Proofs.M4.ScopeCensus

/-! Initially all declaring lists are empty. Each member can add
at most one owner, even when two words coincide. -/

namespace RustM4.Configured.Idle

open Aeneas.Std katlang_kernel RustM2

abbrev Table := «structure».opens.Offers

structure OfferSpace (g : graph.Graph) (o : Table) (n : Nat) : Prop where
  size : o.declaring.val.length = g.names.words.val.length
  width : ∀ v ∈ o.declaring.val, v.val.length ≤ n

variable {g : graph.Graph} {o : Table} {n : Nat}

theorem OfferSpace.weaken (space : OfferSpace g o n) {k : Nat} (le : n ≤ k) :
    OfferSpace g o k :=
  ⟨space.size,fun v mem => (space.width v mem).trans le⟩

theorem OfferSpace.declare (space : OfferSpace g o n)
    (i : graph.Name) (low : i.val < g.names.words.val.length)
    (room : n < Usize.max) (owner : graph.Instance) :
    ∃ t, «structure».opens.Offers.declare o i owner = .ok t ∧ OfferSpace g t (n+1) := by
  have inside : i.val < o.declaring.val.length := by rwa [space.size]
  let xs := o.declaring.val[i.val]
  have atKey : o.declaring.val[i.val]? = some xs := List.getElem?_eq_getElem inside
  have width := space.width xs (List.getElem_mem inside)
  obtain ⟨v,push,add⟩ := RustM2.push xs owner (width.trans_lt room)
  have changeAt : core.slice.Slice.get_mut
      (core.slice.index.SliceIndexUsizeSlice (Vec graph.Instance)) o.declaring.slice i =
      .ok (o.declaring.val[i.val]?,o.declaring.slice.set_opt i) := RustM3.update _ _
  let next := {o with declaring := RustM3.write o.declaring i v}
  refine ⟨next,?_,?_,?_⟩
  · simp [«structure».opens.Offers.declare,lift,alloc.vec.Vec.deref_mut,changeAt,atKey,push]
    rfl
  · simp [next,RustM3.write_val,space.size]
  simp only [next,RustM3.write_val]
  apply Ownership.all_set (P := fun w : Vec graph.Instance => w.val.length ≤ n+1)
  · exact fun w hit => (space.width w hit).trans (Nat.le_succ _)
  simp [add,width]

theorem offer_loop (g : graph.Graph) (o : Table)
    (low : o.declaring.val.length ≤ g.names.words.val.length)
    (empty : ∀ v ∈ o.declaring.val, v.val.length ≤ 0) :
    ∃ t : Table, «structure».opens.Offers.extend_loop o g =
        .ok (t.declaring,t.provided,t.answers) ∧ OfferSpace g t 0 := by
  rw [«structure».opens.Offers.extend_loop]
  by_cases lt : o.declaring.val.length < g.names.words.val.length
  · have less : alloc.vec.Vec.len o.declaring < alloc.vec.Vec.len g.names.words := by simpa using lt
    obtain ⟨v,push,more⟩ := RustM2.push o.declaring (alloc.vec.Vec.new graph.Instance)
      (lt.trans_le g.names.words.property)
    have size : v.val.length = o.declaring.val.length + 1 := by simp [more]
    have none : ∀ w ∈ v.val, w.val.length ≤ 0 := by
      intro w hit
      rw [more,List.mem_append,List.mem_singleton] at hit
      rcases hit with seen|rfl
      · exact empty w seen
      exact le_rfl
    obtain ⟨t,run,ok⟩ := offer_loop g {o with declaring := v}
      (show v.val.length ≤ g.names.words.val.length by omega) none
    rw [ite_eq_left less,push,bind_ok]
    exact ⟨t,run,ok⟩
  have no : ¬alloc.vec.Vec.len o.declaring < alloc.vec.Vec.len g.names.words := by simpa using lt
  exact ⟨o,by rw [ite_eq_right no],by omega,empty⟩
termination_by g.names.words.val.length - o.declaring.val.length
decreasing_by omega

theorem offer_table (g : graph.Graph) (start : o.declaring.val = []) :
    ∃ t, «structure».opens.Offers.extend o g = .ok t ∧ OfferSpace g t 0 := by
  obtain ⟨t,run,ok⟩ := offer_loop g o (by simp [start]) (by simp [start])
  exact ⟨t,by simp [«structure».opens.Offers.extend,run],ok⟩

end RustM4.Configured.Idle
