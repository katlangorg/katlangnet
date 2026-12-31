import Proofs.M4.Priority
import Proofs.M4.Index

/-! A call that returns, composed along the extracted program. The next
step still sees which value came back. The reads below need only an
address inside the stored table. -/

namespace RustM4.Configured.SourceScheduledTables

open Aeneas.Std katlang_kernel RustM2

def Halts {α : Type} (m : Result α) : Prop := ∃ x, m = .ok x

theorem Halts.value {α : Type} (x : α) : Halts (.ok x) := ⟨x,rfl⟩

theorem Halts.after {α β : Type} {m : Result α} {k : α → Result β} {x : α} (run : m = .ok x)
    (rest : Halts (k x)) : Halts (Aeneas.Std.bind m k) := by
  rw [run,bind_ok]
  exact rest

theorem Halts.next {α β : Type} {m : Result α} {k : α → Result β} (first : Halts m)
    (rest : ∀ x, m = .ok x → Halts (k x)) : Halts (Aeneas.Std.bind m k) := by
  obtain ⟨x,run⟩ := first
  exact .after run (rest x run)

/-- Values, known calls, one bind or one case split. -/
scoped macro "halt_step" : tactic => `(tactic|
  first
  | exact Halts.value _
  | assumption
  | (refine Halts.next ?_ (fun _ _ => ?_) <;> try dsimp only)
  | split
  | dsimp only
  | exact ⟨_,rfl⟩)

variable {g : graph.Graph} {s : scope.Scopes} {i : graph.Instance}

theorem level_iff (l : scope.Level) :
    scope.Scopes.level s i = .ok l ↔ s.levels.val[i.val]? = some l := by
  simp only [scope.Scopes.level,fetch,deref_val,bind_ok]
  cases s.levels.val[i.val]? <;> simp

theorem level_halts (low : i.val < s.levels.val.length) : Halts (scope.Scopes.level s i) :=
  ⟨_,(level_iff ..).mpr (List.getElem?_eq_getElem low)⟩

theorem get_halts {α : Type} (xs : Slice α) (i : Usize) :
    Halts (core.slice.Slice.get (core.slice.index.SliceIndexUsizeSlice α) xs i) :=
  ⟨_,fetch ..⟩

theorem rows_halt {r : graph.Rows} (low : r.val < g.rows.val.length) :
    Halts (graph.Graph.bundle_items g r) := by
  simp [Halts,graph.Graph.bundle_items,fetch,List.getElem?_eq_getElem low]

theorem only_halts {r : graph.Rows} (low : r.val < g.rows.val.length) :
    Halts (graph.Graph.only g r) := by
  have items := rows_halt low
  unfold graph.Graph.only
  repeat' first | exact get_halts _ _ | halt_step

theorem site_halts (s : scope.Scopes) (n : graph.Node) : Halts (scope.Scopes.site s n) := by
  unfold scope.Scopes.site
  repeat' first | exact get_halts _ _ | halt_step

theorem first_order (s : scope.Scopes) :
    scope.Scopes.first s = .ok (s.order.val[(0#usize : Usize).val]?) := by
  simp only [scope.Scopes.first,fetch,deref_val,bind_ok]
  cases s.order.val[(0#usize : Usize).val]? <;> rfl

end RustM4.Configured.SourceScheduledTables
