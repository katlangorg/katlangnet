import Proofs.M4.SubmittedPatterns
import Relations.M4.NativeContents

/-! Native arguments arrive without coordinates. Registration assigns
the actual pattern vector and the ordinal inside that vector. Use the
same allocation proof that covers host submissions. -/

namespace RustM4.SourceImage.Allocation

open Aeneas.Std katlang_kernel Host.Input

abbrev Argument := List U16 × graph.Mode

variable {g u : graph.Graph} {args : List Argument} {v : RustM2.Vec graph.Pattern}

theorem incoming {x : List U16} {n : graph.Name} (atName : Words.Spells g.names n (.text x))
    (mode : graph.Mode) :
    ∃ p, prelude.parameter n mode = .ok p ∧ Formal g (x,mode) p :=
  ⟨_,rfl,n,atName,rfl⟩

private theorem asItems {ps : List graph.Pattern}
    (raw : List.Forall₂ (Formal g) args ps) :
    ∃ xs : List Item, ps = xs.map (item .New) := by
  induction raw with
  | nil => exact ⟨[],rfl⟩
  | @cons a p _ _ head _ ih =>
    obtain ⟨n,_,rfl⟩ := head
    obtain ⟨xs,rfl⟩ := ih
    exact ⟨(.Bind n a.2,none)::xs,rfl⟩

theorem numbered (raw : List.Forall₂ (Formal g) args v.val)
    (room : g.patterns.val.length < Usize.max) :
    ∃ id h, ∃ xs : List Item, graph.Graph.signature g v = .ok (id,h) ∧
      v.val = xs.map (item .New) ∧ Signature g h id xs := by
  obtain ⟨xs,eq⟩ := asItems raw
  obtain ⟨id,h,run,holds⟩ := allocatePatterns g xs eq room
  exact ⟨id,h,xs,run,eq,holds⟩

private theorem disjoint {x : Item} {a : Argument} {id i : Usize}
    (raw : Formal g a (item .New x)) {b : Argument} :
    ¬ Formal u b (item (.Formal id i) x) := by
  obtain ⟨n,_,eq⟩ := raw
  rintro ⟨m,_,bad⟩
  rcases x with ⟨head,span⟩
  cases head <;> simp [item,kind] at eq bad

/-- A nonempty signature can never be checked at publication with the
predicate for the vector entering registration, even under a different
name table or a different proposed parameter list. -/
theorem stage_mismatch {a : Argument}
    (raw : List.Forall₂ (Formal g) (a::args) v.val)
    (room : g.patterns.val.length < Usize.max) :
    ∃ id h ps, graph.Graph.signature g v = .ok (id,h) ∧
      h.patterns.val[id.val]? = some ps ∧
      ∀ u bs, ¬ List.Forall₂ (Formal u) bs ps.val := by
  obtain ⟨id,h,xs,run,eq,_,pos,ps,stored,placed⟩ := numbered raw room
  refine ⟨id,h,ps,run,by simp [pos,stored],?_⟩
  intro u bs later
  rw [eq] at raw
  cases xs with
  | nil => cases raw
  | cons x xs =>
    cases raw with
    | cons first _ =>
      generalize ps.val = ys at placed later
      generalize 0 = k at placed
      cases placed with
      | next more =>
        cases later with
        | cons bad _ => exact disjoint first bad

end RustM4.SourceImage.Allocation
