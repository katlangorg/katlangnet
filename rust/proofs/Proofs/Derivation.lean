import Relations.Inference

/-! Composition and uniqueness of finite grammar derivations. -/

namespace RustM3.Grammar

open Aeneas.Std katlang_kernel RustM2 RustM3.Syntax

variable {σ α β : Type} {N : Type → Type 1} {g : Rules σ N}
  {p : Premises σ N α} {s t : σ} {a : α} {y z : Conclusion σ α}

theorem unique (h : Derives g p s y) (other : Derives g p s z) : y = z := by
  induction h <;> cases other
  all_goals first | rfl | solve | grind only

theorem thenDo {f : α → Premises σ N β} {r : Conclusion σ β}
    (h : Derives g p s (.endOf t a)) (next : Derives g (f a) t r) :
    Derives g (p >>= f) s r := by
  change Derives _ (join _ _) _ _
  generalize eq : Conclusion.endOf t a = y at h
  induction h
  case value => cases eq; exact next
  case stop => contradiction
  case view ih => exact .view (ih next eq)
  case pass ih => exact .pass (ih next eq)
  case use child _ _ ih => exact .use child (ih next eq)
  case blocked => contradiction

theorem terminate {f : α → Premises σ N β}
    (h : Derives g p s (.halted t)) : Derives g (p >>= f) s (.halted t) := by
  change Derives _ (join _ _) _ _
  generalize eq : (Conclusion.halted t : Conclusion σ α) = y at h
  induction h
  case value => contradiction
  case stop => cases eq; exact .stop _
  case view ih => exact .view (ih eq)
  case pass ih => exact .pass (ih eq)
  case use child _ _ ih => exact .use child (ih eq)
  case blocked child _ => cases eq; exact .blocked child

theorem ask {n : N α} (h : Derives g (g n) s y) : Derives g (part n) s y := by
  cases y with
  | endOf _ _ => exact .use h (.value _ _)
  | halted _ => exact .blocked h

theorem now (s : σ) : Derives g see s (.endOf s s) := .view (.value _ _)
theorem changeTo (s t : σ) : Derives g (give t) s (.endOf t ()) := .pass (.value _ _)

end RustM3.Grammar
