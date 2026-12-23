import Proofs.ReadUnique
import Relations.Messages
import Proofs.Notices

/-! Recovered syntax fixes the meaning and severity of every message. -/

namespace RustM3.Storage

open Aeneas.Std katlang_kernel RustM2 diagnostics

variable {t : raw.Tree} {d : raw.Document} {p : Problem} {a b : Detail}

theorem sameDetail (h : Refers t p a) (g : Refers t p b) : a = b := by
  cases h <;> cases g
  all_goals first
    | rfl
    | contradiction
    | solve | congr 1; first | apply nodeUnique <;> assumption | apply patternsUnique <;> assumption
    | solve | congr 2; apply nodeUnique <;> assumption

theorem sameMessage {r m n} (h : ReportOf t r m) (g : ReportOf t r n) : m = n := by
  cases h with
  | recorded a =>
    cases g with
    | recorded b => rw [sameDetail a b]

theorem present {s} (h : Corresponds d s) : s.isSome = d.root.isSome := by
  unfold Corresponds at h
  split at h <;> simp_all

theorem sameRoot {x y} (h : Corresponds d x) (g : Corresponds d y) : x = y := by
  cases hx : d.root <;> cases x <;> cases y <;> simp [Corresponds,hx] at *
  apply scopeUnique <;> assumption

theorem remembers {ds ms} (h : List.Forall₂ (ReportOf t) ds ms) :
    ds.any errorBit = ms.any isError := by
  induction h with
  | nil => rfl
  | cons h _ ih =>
    cases h with
    | @recorded _ _ sev _ _ => cases sev <;> simp [errorBit,isError,ih]

end RustM3.Storage
