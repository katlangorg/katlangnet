import Relations.M4.Scan
import Proofs.M4.AdvanceSearch

namespace RustM4.Support

open Aeneas.Std katlang_kernel

variable {size : Nat} {xs ys zs : SearchSpace} {p : Goal} {ans : Option Assignment}

theorem Scan.empty : Scan size p [] [] none :=
  ⟨trivial,by simp [Separate],by simp [Keeps],by simp,by simp⟩

theorem Scan.found {a} (h : AdvancesOnce size p xs ys (some a)) :
    Scan size p xs ys (some a) := by
  refine ⟨h.width,h.distinct,h.covers,by simp,?_⟩
  intro b hit
  exact ⟨(h.emitted b hit).2.1,(h.emitted b hit).2.2,h.decreases⟩

theorem Scan.again (step : AdvancesOnce size p xs ys none) (next : Scan size p ys zs ans) :
    Scan size p xs zs ans := by
  refine ⟨next.width,next.distinct,?_,next.endAt,?_⟩
  · intro v
    simpa [step.covers v] using next.covers v
  intro a hit
  have done := next.emitted a hit
  exact ⟨done.1,done.2.1,done.2.2.trans step.decreases⟩

theorem Scan.none (h : Scan size p xs ys .none) : ∀ v, ¬compatible p xs v := by
  intro v
  rw [h.covers,h.endAt rfl];simp [compatible,Contains]

theorem Scan.remove {a} (h : Scan size p xs ys (some a)) (v : Marking) :
    compatible p ys v ↔ compatible p xs v ∧ ¬Extends a.values.val v := by
  have sep := List.pairwise_cons.mp h.distinct
  rw [h.covers]
  constructor
  · intro fit
    obtain ⟨b,hb,assigned⟩ := fit.2
    exact ⟨.inl fit,fun ext => sep.1 b hb v ext assigned⟩
  · rintro ⟨old,no⟩
    exact old.resolve_right (by simpa using no)

theorem Scan.hit {a} (h : Scan size p xs ys (some a)) {v : Marking}
    (fit : Extends a.values.val v) : compatible p xs v :=
  (h.covers v).mpr (.inr ⟨a,rfl,fit⟩)

end RustM4.Support
