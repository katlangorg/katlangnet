import Proofs.M4.Objections

namespace RustM4.Support

open Aeneas.Std katlang_kernel

variable {a : Assignment} {xs ys : SearchSpace} {p q : Goal}
variable {f : Marking → Grade} {g input answer : Grade} {size : Nat}

theorem raises {x : Grade} (scan : Scan size p xs ys (some a))
    (seen : ∀ v, Extends a.values.val v → f v = x) (t : Grade) :
    Raises (compatible p xs) f t ↔ x = t ∨ Raises (compatible p ys) f t := by
  constructor
  · rintro ⟨v,h,e⟩
    rcases (scan.covers v).mp h with old | ⟨b,eq,fit⟩
    · exact .inr ⟨v,old,e⟩
    cases Option.some.inj eq
    exact .inl ((seen v fit).symm.trans e)
  rintro (rfl | ⟨v,h,e⟩)
  · obtain ⟨v,h⟩ := extend a
    exact ⟨v,scan.hit h,seen v h⟩
  exact ⟨v,(scan.covers v).mpr (.inl h),e⟩

theorem Verdict.finish (scan : Scan size p xs ys none) (clean : input ≠ .Unsupported) :
    Verdict (compatible p xs) f input input := by
  constructor <;> simp [Raises,scan.none,clean]

theorem Verdict.refusal (scan : Scan size p xs ys (some a))
    (seen : ∀ v, Extends a.values.val v → f v = .Unsupported) :
    Verdict (compatible p xs) f input .Unsupported := by
  constructor <;> simp [raises scan seen]

theorem Verdict.pass (scan : Scan size p xs ys (some a))
    (seen : ∀ v, Extends a.values.val v → f v = .Grounded)
    (tail : Verdict (compatible p ys) f input answer) :
    Verdict (compatible p xs) f input answer := by
  constructor <;> simp [raises scan seen,tail.bad,tail.unknown]

theorem Verdict.uncertain (scan : Scan size p xs ys (some a))
    (seen : ∀ v, Extends a.values.val v → f v = .Undetermined)
    (tail : Verdict (compatible p ys) f .Undetermined answer) :
    Verdict (compatible p xs) f input answer := by
  constructor <;> simp [raises scan seen,tail.bad,tail.unknown]

theorem Verdict.unique (h : Verdict q f input g) (j : Verdict q f input answer) : g = answer := by
  have bad := h.bad.trans j.bad.symm
  have unclear := h.unknown.trans j.unknown.symm
  cases g <;> cases answer <;> simp_all

end RustM4.Support
