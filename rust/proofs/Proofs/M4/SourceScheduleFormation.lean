import Proofs.M4.SourceScheduleRuntime

/-! The marker chase and the run-time row test are disjoint. A hoisted
summary or one with an input never needs either traversal. -/

namespace RustM4.Configured.Schedule

open Aeneas.Std katlang_kernel «structure»

def NeededRow (g : graph.Graph) (f : Facts) (v : Summary) : Prop :=
  v.hoisted = false → v.held_marker = false → v.has_input = false →
    ∀ n, v.row = some n → RuntimeRow g f n

theorem formation_read {g : graph.Graph} {f : Facts} {i : graph.Instance} {v : Summary}
    (stored : f.summaries.val[i.val]? = some v)
    (chains : Markers g f) (needed : NeededRow g f v) :
    ∃ k ep, queries.Facts.formation f g i = .ok (k,ep) := by
  rw [queries.Facts.formation,Lookup.summary stored,bind_ok]
  cases raised : v.hoisted
  case true => exact ⟨_,_,rfl⟩
  cases held : v.held_marker <;> cases row : v.row <;> cases input : v.has_input <;>
    simp only [Bool.false_eq_true,↓reduceIte] <;> try exact ⟨_,_,rfl⟩
  · have ok := needed raised held input _ row
    obtain ⟨b,now⟩ := runtime_read ok false
    obtain ⟨c,later⟩ := runtime_read ok true
    cases v.link <;> simp only [bind_ok,uncurry_apply_pair,now,later] <;>
      split <;> exact ⟨_,_,rfl⟩
  exact marker_read chains stored held input row

end RustM4.Configured.Schedule
