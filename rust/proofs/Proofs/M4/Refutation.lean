import Proofs.M4.Support

namespace RustM4.Support

open Aeneas.Std katlang_kernel KatLang.SignatureCompletion RustM2

variable {a b : Assignment} {s : Reading} {c : Cells}
variable {m before : Marking} {links : Slice Key}

def adjudicate (refuted : Bool) (x : Votes.Ground) : Option Bool :=
  if refuted then some true else if let .Undetermined := x then none else some false

theorem judgment (c : Cells) (ks : List Nat) :
    adjudicate (ks.any (stillCalculation c)) (outcome c ks false) =
      refutedWithout c ks := by
  cases h : ks.any (stillCalculation c) <;> cases u : ks.any (undecidedLink c) <;>
    cases e : ks.isEmpty <;> simp [adjudicate,outcome,refutedWithout,h,u,e]

/-- At each completed trial the two extracted detectors give exactly
the reference support test, including the unknown case. The unchanged
trial, which removes no member, contributes no objection. -/
theorem one (valid : Accounts s c links.val)
    (now : Marks a m 0 links.val) (old : Marks b before 0 links.val) :
    ∃ r v, signature.search.Assignment.refuted a links s b = .ok r ∧
      signature.search.Assignment.counterfactual a links s b = .ok v ∧
      adjudicate r v = refutedWithout c (lost before m links.val) ∧
      (lost before m links.val = [] → v = .Grounded) := by
  let it : Cursor Key := ⟨⟨links,0⟩,0#usize⟩
  have rest : Rest it.iter links.val := by simp [Rest,it]
  have room : it.count.val + links.val.length ≤ Usize.max := by simp [it]
  have r := rejected rest room valid now old
  have v := counter rest room valid now old false
  refine ⟨_,_,?_,?_,judgment c (lost before m links.val),?_⟩
  · simpa [signature.search.Assignment.refuted,core.slice.Slice.iter,
      core.iter.traits.iterator.Iterator.enumerate.trait_default,
      core.iter.traits.iterator.Iterator.enumerate.default,it] using r
  · simpa [signature.search.Assignment.counterfactual,core.slice.Slice.iter,
      core.iter.traits.iterator.Iterator.enumerate.trait_default,
      core.iter.traits.iterator.Iterator.enumerate.default,it] using v
  intro empty
  rw [empty]
  rfl

theorem removedSet {n : Nat} :
    n ∈ lost before m links.val ↔
      n ∈ links.val.map UScalar.val ∧ before n = true ∧ m n = false := by
  simp [lost,loss]

end RustM4.Support
