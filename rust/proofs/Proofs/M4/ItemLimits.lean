import Proofs.M4.Items

/-! The projection checks on one item can refuse its shape or binding.
None of them can introduce an invariant limit, even when supplied with
a graph and worksheet that disagree. -/

namespace RustM4.Items

open Aeneas.Std katlang_kernel

theorem constant_limit {t w} : projection.constant t w ≠ .ok (.Err .Invariant) := by
  intro h
  cases t <;> cases w <;> simp [projection.constant] at h
  split at h <;> simp at h

theorem parameter_limit {p w} : projection.parameter p w ≠ .ok (.Err .Invariant) := by
  intro h
  rw [projection.parameter] at h
  cases kind : p.kind <;> simp [kind] at h
  rename_i b
  cases site : p.written with
  | none => simp [site] at h
  | some =>
    cases m : b.mode <;> simp [site,m] at h
    all_goals
      obtain ⟨flag,_,h⟩ := returned h
      cases flag <;> simp at h
      cases c : w.collecting <;> simp [c] at h

set_option maxHeartbeats 2400000 in
theorem expression_limit {a m n w role} :
    projection.expression a m n w role ≠ .ok (.Err .Invariant) := by
  intro h
  rw [projection.expression] at h
  obtain ⟨e,_,h⟩ := returned h
  cases extent : e.extent with
  | none => simp [extent] at h
  | some =>
    simp only [extent] at h
    obtain ⟨flag,_,h⟩ := returned h
    cases flag <;> simp only [Bool.false_eq_true,↓reduceIte] at h
    · simp at h
    cases term : w.term with
    | Literal =>
      simp only [term] at h
      obtain ⟨r,get,h⟩ := returned h
      cases r with
      | Ok => simp at h
      | Err e =>
        cases Result.ok_injective h
        exact constant_limit get
    | Reference =>
      cases role <;> simp [term] at h
      obtain ⟨_,_,h⟩ := returned h
      cases route : e.term <;> simp [route] at h
      obtain ⟨o,_,h⟩ := returned h
      cases o with
      | none => simp at h
      | some =>
        obtain ⟨ref,_,h⟩ := returned h
        cases resolution : ref.resolution <;> simp [resolution] at h
        obtain ⟨original,_,h⟩ := returned h
        cases form : original.term <;> simp [form] at h
        split at h
        case isFalse => simp at h
        split at h
        case isFalse => simp at h
        obtain ⟨_,_,h⟩ := returned h
        split at h <;> simp at h
    | Nullary =>
      cases role <;> simp [term] at h
      cases route : e.term <;> simp [route] at h
      obtain ⟨b,_,h⟩ := returned h
      cases b <;> simp at h
      obtain ⟨_,_,h⟩ := returned h
      split at h <;> simp at h

theorem slot_limit {a m n w} : projection.slot a m n w ≠ .ok (.Err .Invariant) := by
  intro h
  rw [projection.slot] at h
  obtain ⟨_,_,h⟩ := returned h
  obtain ⟨⟨inner,spread⟩,_,h⟩ := returned h
  by_cases eq : spread = w.spread
  · simp [eq] at h
    obtain ⟨r,get,h⟩ := returned h
    cases r with
    | Ok => simp at h
    | Err =>
      cases Result.ok_injective h
      exact expression_limit get
  simp [eq] at h

end RustM4.Items
