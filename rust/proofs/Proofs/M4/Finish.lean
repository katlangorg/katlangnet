import Proofs.M4.Reserve

/-! Finishing an inspection updates its own memo slot, without dropping
any earlier active or completed vertex. The evaluator discounts a pending
placeholder, but follows its parent. The source walk includes the body. -/

namespace RustM4.Structural

open Aeneas.Std katlang_kernel Ownership RustM2

variable {g : graph.Graph} {w : preflight.Walk} {f : preflight.Frame}

def Outgoing (g : graph.Graph) (_q : Profile) (f : preflight.Frame)
    (edge : Option preflight.edges.Edge) : Prop :=
  preflight.edges.child g f.part f.next false = .ok edge

def completed (w : preflight.Walk) (f : preflight.Frame) : preflight.Walk :=
  let height := core.num.Usize.saturating_add f.weight f.longest
  { w with heights := RustM3.write w.heights f.slot (some height), height }

private theorem updated {i : Usize} (h : w.heights.val[i.val]? = some none) :
    core.slice.Slice.get_mut (core.slice.index.SliceIndexUsizeSlice (Option Usize))
      w.heights.slice i = .ok (some none,w.heights.slice.set_opt i) := by
  rw [← h]
  exact RustM3.update _ _

theorem finish (endAt : Outgoing g w.profile f none)
    (openSlot : w.heights.val[f.slot.val]? = some none) :
    preflight.Walk.next w g f = .ok (completed w f) := by
  have edit := updated openSlot
  unfold Outgoing at endAt
  simp [preflight.Walk.next,endAt,lift,alloc.vec.Vec.deref_mut,edit,completed,RustM3.write]

theorem height (valid : Consistent w) (slot : At w f.part f.slot)
    (openSlot : w.heights.val[f.slot.val]? = some none)
    (endAt : Outgoing g w.profile f none) (room : f.weight.val + f.longest.val ≤ Usize.max) :
    ∃ t, preflight.Walk.next w g f = .ok t ∧ Consistent t ∧
      t.height.val = f.weight.val + f.longest.val ∧ Measured t f.part (some t.height) ∧
      ∀ p h, p ≠ f.part → Measured w p h → Measured t p h := by
  have bounds := (List.getElem?_eq_some_iff.mp openSlot).choose
  refine ⟨_,finish endAt openSlot,⟨?_,?_,valid.distinct⟩,RustM3.add_val _ _ room,
    ⟨_,slot,?_⟩,?_⟩
  · simp [completed,RustM3.write_val,valid.length]
  · intro i j k seen
    simp only [completed,RustM3.write_val,List.length_set]
    exact valid.bounds i j k seen
  · simp [completed,RustM3.write_val,bounds]
  rintro p h other ⟨i,key,get⟩
  have ne : f.slot.val ≠ i.val := by
    intro eq
    have same := UScalar.eq_of_val_eq eq
    subst i
    exact other (injective (Prod.ext (valid.distinct _ _ _ _ _ key slot).1
      (valid.distinct _ _ _ _ _ key slot).2))
  refine ⟨i,key,?_⟩
  simp [completed,RustM3.write_val,ne,get]

end RustM4.Structural
