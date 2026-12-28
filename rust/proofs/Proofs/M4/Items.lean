import Proofs.M4.Iteration

/-! No change in written literals, extents, collecting marks or explicit
spreads is possible at the handoff. The proof follows both the syntax
and the rewritten graph even for fabricated input records. -/

namespace RustM4.Items

open Aeneas.Std katlang_kernel

theorem same {site : graph.Site} {span : source.Span}
    (h : projection.same (some site) span = .ok true) : site.span = span := by
  simp only [projection.same] at h
  obtain ⟨b,_,h⟩ := returned h
  cases b <;> simp at h
  split at h
  next first =>
    simp at h
    rcases span with ⟨x,y⟩
    exact (by rw [←show site.span.start = x from first,←show site.span.end = y from h])
  simp at h

theorem literal {t v w} (h : projection.constant t v = .ok (.Ok w)) : w = v := by
  cases t <;> cases v <;> simp [projection.constant] at h
  · split at h <;> simp_all
  exact h.symm

theorem parameter {p w y} (h : projection.parameter p w = .ok (.Ok y)) : y = w := by
  rw [projection.parameter] at h
  cases kind : p.kind <;> simp [kind] at h
  rename_i b
  cases site : p.written with
  | none => simp [site] at h
  | some s =>
    cases m : b.mode <;> simp [site,m] at h
    all_goals
      obtain ⟨flag,read,h⟩ := returned h
      cases flag <;> simp at h
      have stable := same read
      rcases w with ⟨n,c⟩
      cases c <;> simp [stable] at h
      exact h.symm

set_option maxHeartbeats 2400000 in
theorem expression {a m n w role y}
    (h : projection.expression a m n w role = .ok (.Ok y)) : y = w := by
  rw [projection.expression] at h
  obtain ⟨e,_,h⟩ := returned h
  cases extent : e.extent with
  | none => simp [extent] at h
  | some s =>
    simp only [extent] at h
    obtain ⟨flag,read,h⟩ := returned h
    cases flag <;> simp only [Bool.false_eq_true,↓reduceIte] at h
    · simp at h
    have stable := same read
    rw [stable] at h
    cases term : w.term with
    | Literal v =>
      simp only [term] at h
      obtain ⟨r,get,h⟩ := returned h
      cases r with
      | Err => simp at h
      | Ok v' =>
        rw [literal get] at h
        simp at h
        rw [←term] at h
        exact h.symm
    | Reference _ =>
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
        rw [←term] at h
        exact h.symm
    | Nullary _ =>
      cases role <;> simp [term] at h
      cases route : e.term <;> simp [route] at h
      obtain ⟨b,_,h⟩ := returned h
      cases b <;> simp at h
      obtain ⟨_,_,h⟩ := returned h
      split at h <;> simp at h
      rw [←term] at h
      exact h.symm

theorem slot {a m n w y} (h : projection.slot a m n w = .ok (.Ok y)) : y = w := by
  rw [projection.slot] at h
  obtain ⟨_,_,h⟩ := returned h
  obtain ⟨⟨inner,spread⟩,_,h⟩ := returned h
  change (if spread != w.spread then Result.ok (core.result.Result.Err source.Limit.Syntax)
    else (do
      let r ← projection.expression a m inner w.expression true
      match r with
      | .Ok value => Result.ok (core.result.Result.Ok (syntax.Argument.mk value spread))
      | .Err e => Result.ok (core.result.Result.Err e))) = Result.ok (core.result.Result.Ok y) at h
  by_cases eq : spread = w.spread
  · simp [eq] at h
    obtain ⟨r,get,h⟩ := returned h
    cases r with
    | Err => simp at h
    | Ok value =>
      simpa [expression get] using h.symm
  simp [eq] at h

end RustM4.Items
