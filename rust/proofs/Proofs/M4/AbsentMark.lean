import Proofs.M4.Stack

/-! The first-visit test changes exactly one false bit on a hit.
The visitor never charges the same body or expression twice, even
in a graph with repeated edges. -/

namespace RustM4.Configured.Absent

open Aeneas.Std katlang_kernel RustM2 modules

variable {g : graph.Graph} {s u : Walk} {xs ys : List Visit} {x : Visit}
  {i : Usize} {n : graph.Node} {b : graph.Instance} {o : Option graph.Node}

open RustM3

def unseen (v : Vec Bool) := v.val.count false

private theorem flip {flags : List Bool} {j : Nat} (hit : flags[j]? = some false) :
    (flags.set j true).count false + 1 = flags.count false := by
  induction flags generalizing j with
  | nil => simp at hit
  | cons h t ih =>
    cases j with
    | zero =>
      simp at hit
      subst h
      simp
    | succ j =>
      have dec := ih (j := j) (by simpa using hit)
      cases h <;> simp at dec ⊢ <;> omega

inductive Mark (v : Vec Bool) (k : Usize) : Bool → Vec Bool → Prop where
  | skip : v.val[k.val]? ≠ some false → Mark v k false v
  | hit : v.val[k.val]? = some false → Mark v k true (write v k true)

theorem marked (v : Vec Bool) (k : Usize) :
    ∃ a t, modules.first v.slice k = .ok (a,t) ∧ Mark v k a ⟨t⟩ := by
  have edit : core.slice.Slice.get_mut (core.slice.index.SliceIndexUsizeSlice Bool)
      v.slice k = .ok (v.val[k.val]?,v.slice.set_opt k) := RustM3.update _ _
  simp only [modules.first,edit,bind_ok,uncurry_apply_pair]
  cases hit : v.val[k.val]? with
  | none =>
    refine ⟨_,_,rfl,?_⟩
    rw [Slots.untouched]
    exact .skip (by simp [hit])
  | some a =>
    cases a with
    | false => exact ⟨_,_,rfl,.hit hit⟩
    | true =>
      refine ⟨_,_,rfl,?_⟩
      have eq : write v k true = v := by
        apply alloc.vec.Vec.ext
        obtain ⟨le,atKey⟩ := List.getElem?_eq_some_iff.mp hit
        rw [write_val,←atKey,List.set_getElem_self]
      change Mark v k false (write v k true)
      rw [eq]
      exact .skip (by simp [hit])

theorem Mark.exact {v w k} (h : Mark v k true w) :
    k.val < v.val.length ∧ w.val.length = v.val.length ∧ unseen w + 1 = unseen v := by
  cases h with
  | hit read =>
    refine ⟨(List.getElem?_eq_some_iff.mp read).choose,by simp [write_val],?_⟩
    unfold unseen
    rw [write_val]
    exact flip read

theorem Mark.same {v w k} (h : Mark v k false w) : w = v := by cases h;rfl

end RustM4.Configured.Absent
