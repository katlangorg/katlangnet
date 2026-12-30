import Proofs.M4.SourceBranchInitial

/-! A summary write must preserve the branch row and link at its own
slot. Reference edits and updates to indices leave all slots alone. -/

namespace RustM4.SourceAdmission.BranchRows

open Aeneas.Std katlang_kernel Ownership Access.Root
open katlang_kernel.«structure» Lookup.Census

variable {g : graph.Graph} {f t : Facts}

private theorem slot {j a} : Facts.summary f j = .ok a ↔ f.summaries.val[j.val]? = some a := by
  delta Facts.summary
  cases h : f.summaries.val[j.val]? <;> simp [fetch,h]

theorem same (h : BranchRows g f) (eq : t.summaries = f.summaries) : BranchRows g t := by
  intro j b read kind y get
  exact h j b read kind y (slot.mpr (by rw [← eq]; exact slot.mp get))

theorem reference {i x back} (h : BranchRows g f)
    (write : Facts.at f i = .ok (x,back)) (v : Reference) : BranchRows g (back v) := by
  have fresh : References f f := rfl
  have stored := fresh.write write v
  unfold References at stored
  exact h.same (by rw [stored])

theorem put {i a back} (h : BranchRows g f) (write : Facts.edit f i = .ok (a,back))
    (v : Summary) (preserve : (a.row = none ∧ a.link = .Calculation) →
      v.row = none ∧ v.link = .Calculation) : BranchRows g (back v) := by
  obtain ⟨hit,store⟩ := edited write v
  have low := (List.getElem?_eq_some_iff.mp hit).choose
  intro j b read kind y get
  rw [slot,store] at get
  change (RustM3.write f.summaries i v).val[j.val]? = some y at get
  rw [RustM3.write_val] at get
  by_cases equal : i.val = j.val
  · have eq := UScalar.eq_of_val_eq equal
    subst j
    simp [low] at get
    subst y
    exact preserve (h i b read kind a (slot.mpr hit))
  rw [List.getElem?_set_ne equal] at get
  exact h j b read kind y (slot.mpr get)

theorem other {i a back} (h : BranchRows g f) (write : Facts.edit f i = .ok (a,back))
    (v : Summary) (outside : ∀ b, g.bodies.val[i.val]? = some b → b.kind ≠ .Branch) :
    BranchRows g (back v) := by
  obtain ⟨_,store⟩ := edited write v
  intro j b read kind y get
  rw [slot,store] at get
  change (RustM3.write f.summaries i v).val[j.val]? = some y at get
  have ne : i.val ≠ j.val := by
    intro eq
    cases UScalar.eq_of_val_eq eq
    exact outside b read kind
  rw [RustM3.write_val,List.getElem?_set_ne ne] at get
  exact h j b read kind y (slot.mpr get)

end RustM4.SourceAdmission.BranchRows
