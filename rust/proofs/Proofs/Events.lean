import Proofs.Operand

/-! Trace algebra. An unsuccessful nullary attempt ends this phase at the first failing written position. -/

namespace RustM2

open KatLang katlang_kernel

namespace Execution

abbrev Phase := Aeneas.Std.Usize → evaluation.Event

def success (zero : Bool) (a : syntax.Argument) : Prop := zero = true ∨ isCall a = false

def visit (phase : Phase) (zero : Bool) (a : syntax.Argument) : List evaluation.Event :=
  let i := a.expression.span.start
  phase i :: (if zero && isCall a then [.Body i] else [])

variable {zero : Bool} {a : syntax.Argument} {xs : ArgsList}

theorem visit_length (phase : Phase) (zero : Bool) (a : syntax.Argument) :
    (visit phase zero a).length ≤ 2 := by
  unfold visit
  split <;> simp

theorem bad_next (h : success zero a) (xs : ArgsList) :
    firstBad zero (a::xs) = firstBad zero xs := by
  rcases h with yes|yes <;> simp [firstBad,yes]

theorem try_next (h : success zero a) (xs : ArgsList) :
    attempted zero (a::xs) = a :: attempted zero xs := by
  rcases h with yes|yes
  · simp [attempted,yes]
  · cases zero <;> simp [attempted,yes]

theorem visits_next (h : success zero a) (phase : Phase) (xs : ArgsList) :
    visits phase zero (a::xs) = visit phase zero a ++ visits phase zero xs := by
  rw [visits,try_next h]
  rfl

theorem bad_here (h : ¬success zero a) (xs : ArgsList) :
    firstBad zero (a::xs) = some a := by
  simp [success] at h
  simp [firstBad,h]

theorem try_here (h : ¬success zero a) (xs : ArgsList) :
    attempted zero (a::xs) = [a] := by
  simp [success] at h
  simp [attempted,h]

theorem visits_here (h : ¬success zero a) (phase : Phase) (xs : ArgsList) :
    visits phase zero (a::xs) = [phase a.expression.span.start] := by
  rw [visits,try_here h]
  simp [success] at h
  simp [h]

theorem attempts_sublist (zero : Bool) (xs : ArgsList) : (attempted zero xs).Sublist xs := by
  induction xs with
  | nil => cases zero <;> simp [attempted]
  | cons a xs ih =>
    by_cases h : success zero a
    · rw [try_next h]
      exact ih.cons_cons _
    · rw [try_here h]
      simp

theorem visits_length (phase : Phase) (zero : Bool) (xs : ArgsList) :
    (visits phase zero xs).length ≤ 2 * xs.length := by
  induction xs with
  | nil => cases zero <;> simp [visits,attempted]
  | cons a xs ih =>
    by_cases h : success zero a
    · rw [visits_next h,List.length_append,List.length_cons]
      have := visit_length phase zero a
      omega
    · rw [visits_here h]
      simp; omega

@[simp] theorem none_bad (zero : Bool) : firstBad zero [] = none := by cases zero <;> rfl
@[simp] theorem no_attempts (zero : Bool) : attempted zero [] = [] := by cases zero <;> rfl
@[simp] theorem no_visits (phase : Phase) (zero : Bool) : visits phase zero [] = [] := by
  rw [visits,no_attempts]; rfl

end Execution
end RustM2
