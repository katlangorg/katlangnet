import Relations.Observation

/-! Functional dependencies of the measured M3 calls. The comparison
relation constructs no binding, no supply and no evaluation result. -/

namespace RustM2

open Aeneas.Std katlang_kernel

theorem FragmentPlan.unique {t d a b} (x : FragmentPlan t d a) (y : FragmentPlan t d b) :
    a = b := by
  cases x <;> cases y <;> simp_all

set_option maxHeartbeats 800000 in
theorem Projected.unique {t a b} (x : Projected t a) (y : Projected t b) : a = b := by
  have det : ∀ {d u v}, FragmentPlan t d u → FragmentPlan t d v → u = v :=
    fun p q => FragmentPlan.unique p q
  cases x <;> cases y <;> grind [Result.ok_injective]

end RustM2
