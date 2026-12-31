import Proofs.M4.SourceScheduleLinks

/-! Discharge the operation in Markers using graph addresses. Only
unreturned lone rows can enter the written lookup. -/

namespace RustM4.Configured.Schedule

open Aeneas.Std katlang_kernel «structure»

def MarkerRows (g : graph.Graph) (f : Facts) : Prop :=
  ∀ (i : graph.Instance) t, f.summaries.val[i.val]? = some t →
    t.held_marker = true → t.has_input = false → ∀ n, t.row = some n →
      ∃ e, graph.Graph.expr g n = .ok e ∧
        (t.returned = false → ∃ r, f.references.val[n.val]? = some r ∧
          SuccessorRow g f e r ∧
          ∀ j b c u v, e.term = .Dot j b c u v → RuntimeLink g f i n)

theorem markers {g : graph.Graph} {f : Facts} (bounds : Endpoints f)
    (rows : MarkerRows g f) : Markers g f := by
  intro i t stored held empty n row
  obtain ⟨e,read,unsettled⟩ := rows i t stored held empty n row
  change Follows f _
  rw [queries.Facts.successor,Lookup.summary stored,bind_ok]
  cases done : t.returned
  case true =>
    simp only [ite_true,read,bind_ok]
    cases e.term <;> try exact ⟨_,rfl,by simp [Linked]⟩
    case Dot _ b _ _ _ =>
      by_cases named : b = f.prelude.algorithm <;> simp only [named,↓reduceIte] <;>
        exact ⟨_,rfl,by simp [Linked]⟩
  obtain ⟨r,entry,safe,dot⟩ := unsettled done
  obtain ⟨o,call,low⟩ := known_read read entry safe
  simp only [Bool.false_eq_true,↓reduceIte,call,bind_ok]
  cases o
  case some j => exact follows_target bounds (low j rfl)
  have names := safe.names
  unfold Identifies at names
  simp only [Roles.reference entry,read,bind_ok]
  cases eq : e.term <;> rw [eq] at names <;>
    simp only [bind_ok,Bool.false_eq_true,↓reduceIte] <;>
    try exact follows_name (g := g) (r := r) (n := n) bounds names
  exact follows_dot (r := r) bounds names
    (follows_runtime stored row read (dot _ _ _ _ _ eq))

end RustM4.Configured.Schedule
