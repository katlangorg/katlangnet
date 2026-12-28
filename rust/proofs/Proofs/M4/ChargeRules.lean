import Proofs.M4.ChargeLimits

/-! A charge stops validation independently of the language rules.
No first fault of an algorithm can itself be a charge. -/

namespace RustM4.HostRules

open Aeneas.Std katlang_kernel

variable {g : graph.Graph} {keep : graph.Instance → Bool} {v : admission.Verdict}

private theorem family_ne (title : Option graph.Name) (cs : List Clause) (reason : budget.Stop) :
    grouped title cs ≠ some (.Limit reason) := by
  unfold grouped
  split
  · simp
  split
  · simp [refuse]
  split_ifs <;> simp [refuse]

private theorem break_ne {i path n result}
    (h : Breaks g keep i path n result) (reason : budget.Stop) :
    result ≠ some (.Limit reason) := by
  cases h with
  | ordinary =>
    unfold ordinary
    split_ifs <;> simp [refuse]
  | family => exact family_ne _ _ _
  | native | shape => simp [refuse]
  | @chain _ _ out _ _ _ _ => cases out <;> simp [refuse]

theorem Judges.no_limit {fs} (h : Judges g keep fs v) (reason : budget.Stop) :
    v ≠ .Limit reason := by
  induction h with
  | done => simp
  | pass _ _ _ ih => exact ih
  | fault h =>
    cases h with
    | body _ _ broken =>
      intro eq
      exact break_ne broken reason (congrArg some eq)

theorem Judges.limits {fs} {m : Meter} (h : Judges g keep fs v)
    (paid : Account g m) (clear : m.failure = none) : Limits g v :=
  ⟨iff_of_false (h.no_limit _) (paid.within clear),
    fun reason eq => (h.no_limit reason eq).elim⟩

end RustM4.HostRules
