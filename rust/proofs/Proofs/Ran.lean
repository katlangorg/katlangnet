import Proofs.Projection.Terms
import Relations.Reports
import Proofs.Blocking

/-! Execution cannot invent a syntax rejection. An application retains its actual parameter and argument vectors. -/

namespace RustM3.Projection

open Aeneas.Std katlang_kernel RustM2 RustM3.Fragment

variable {t : Text} {a : syntax.Application}

theorem accepted {r}
    (h : elaboration.application t a = .ok (.Ok r)) :
    ∃ p, r = .Accepted p ∧ Ran (.Application a) p := by
  rw [elaboration.application] at h
  obtain ⟨b,_,h⟩ := bind_value h
  cases b with
  | true => simp at h
  | false =>
    simp only [Bool.false_eq_true,↓reduceIte] at h
    obtain ⟨b,_,h⟩ := bind_value h
    cases b with
    | false => simp at h
    | true =>
      simp only [↓reduceIte] at h
      obtain ⟨b,_,h⟩ := bind_value h
      cases b with
      | false => simp at h
      | true =>
        simp only [↓reduceIte] at h
        obtain ⟨sig,_,h⟩ := bind_value h
        cases sig with
        | Err => simp at h
        | Ok tags =>
          obtain ⟨body,_,h⟩ := bind_value h
          cases body with
          | Err => simp at h
          | Ok row =>
            obtain ⟨layout,_,h⟩ := bind_value h
            cases layout with
            | Err => simp at h
            | Ok info =>
              obtain ⟨minimum,_,h⟩ := bind_value h
              simp at h
              subst r
              exact ⟨_,rfl,rfl,rfl,rfl,rfl⟩

theorem executed {p r} (h : evaluation.execute p = .ok (.Ok r)) :
    ∀ e, r.answer ≠ .Malformed e := by
  rw [evaluation.execute] at h
  obtain ⟨s,_,h⟩ := bind_value h
  cases p with
  | Literal =>
    obtain ⟨v,_,h⟩ := bind_value h
    simp at h
    subst r
    simp
  | Call =>
    obtain ⟨⟨answer,state⟩,_,h⟩ := bind_value h
    cases answer with
    | Ok => simp at h;subst r;simp
    | Err f => cases f <;> simp at h;subst r;simp

end RustM3.Projection
