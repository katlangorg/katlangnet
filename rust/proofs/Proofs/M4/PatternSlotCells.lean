import Proofs.M4.PatternSlotFlow
import Proofs.M4.AssignmentRepair

/-! A repair may change the binder in a slot. Only list and sequence
patterns store nested addresses. Replacing a binder cannot add one. -/

namespace RustM4.ParserRoom.PatternSlots

open Aeneas.Std katlang_kernel RustM3 parser

open RustM2

variable {a b : raw.Tree} {i j : Usize}

private theorem access_cell {α : Type} (v : Vec α) (i : Usize) :
    core.slice.Slice.get_mut (core.slice.index.SliceIndexUsizeSlice α) v.slice i =
      .ok (v.val[i.val]?,v.slice.set_opt i) := RustM3.update _ _

theorem parameters (call : raw.Tree.parameters a = .ok (i,b)) :
    Keeps a b ∧ i.val < b.patterns.val.length := by
  obtain ⟨step,_,names⟩ := Targets.parameters call
  refine ⟨⟨step.size,?_⟩,names.bound⟩
  rw [raw.Tree.parameters] at call
  obtain ⟨v,push,call⟩ := returned call
  cases Result.ok_injective call
  intro old
  constructor
  · intro xs hit
    change xs ∈ v.val at hit
    rw [Host.pushedAny push,List.mem_append,List.mem_singleton] at hit
    rcases hit with seen|rfl
    · exact fun _ mem => (old.nested _ seen _ mem).later step.size
    simp [alloc.vec.Vec.new]
  exact fun _ seen _ mem => (old.groups _ seen _ mem).trans_le step.size

private theorem update {u v : Vec raw.Pattern} (hit : a.patterns.val[i.val]? = some u)
    (all : (∀ x ∈ u.val, Nested a.patterns.val.length x) →
      ∀ x ∈ v.val, Nested a.patterns.val.length x) :
    Keeps a {a with patterns := write a.patterns i v} := by
  have eq : (write a.patterns i v).val.length = a.patterns.val.length := by simp [write_val]
  refine ⟨eq.ge,fun old => ?_⟩
  constructor
  · have done := slot_update (P := fun ps : Vec raw.Pattern =>
        ∀ x ∈ ps.val, Nested a.patterns.val.length x) (v := a.patterns) (x := v) (i := i)
      old.nested (all (old.nested u (List.mem_of_getElem? hit)))
    change ∀ ps ∈ (write a.patterns i v).val, ∀ x ∈ ps.val, Nested (write a.patterns i v).val.length x
    rw [eq];exact done
  change ∀ c ∈ a.groups.val, Group (write a.patterns i v).val.length c
  rw [eq];exact old.groups

theorem rebind {x} (call : raw.Tree.rebind a i j x = .ok b) : Keeps a b := by
  simp only [raw.Tree.rebind,lift,alloc.vec.Vec.deref_mut,access_cell,bind_ok,uncurry_apply_pair] at call
  cases hit : a.patterns.val[i.val]? with
  | none => simp [hit] at call
  | some u =>
    simp only [hit] at call
    cases found : u.val[j.val]? with
    | none => simp [found] at call
    | some old =>
      rw [found] at call
      cases Result.ok_injective call
      apply update (i := i) hit
      exact fun prior => slot_update (P := Nested _) (i := j) (x := raw.Pattern.Bind x) prior trivial

theorem append {x} (call : raw.Tree.push_pattern a i x = .ok b)
    (ok : Nested a.patterns.val.length x) : Keeps a b := by
  simp only [raw.Tree.push_pattern,lift,alloc.vec.Vec.deref_mut,access_cell,bind_ok,uncurry_apply_pair] at call
  cases hit : a.patterns.val[i.val]? with
  | none => simp [hit] at call
  | some u =>
    rw [hit] at call
    obtain ⟨v,push,call⟩ := returned call
    cases Result.ok_injective call
    apply update (i := i) (v := v) hit
    intro prior y mem
    rw [Host.pushedAny push,List.mem_append,List.mem_singleton] at mem
    rcases mem with seen|rfl
    · exact prior _ seen
    exact ok

end RustM4.ParserRoom.PatternSlots
