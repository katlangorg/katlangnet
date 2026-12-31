import Proofs.M4.SourceScheduledCycles
import Proofs.M4.SourceScheduleListeners

/-! Any one cycle pass wakes only registered readers. It may add
entries even on the last visit, so we keep the actual positions,
listener table and cursor for the next pass. -/

namespace RustM4.Configured.Schedule

open Aeneas.Std katlang_kernel
open katlang_kernel.«structure» katlang_kernel.«structure».solve

theorem Listeners.cycles {g : graph.Graph} {s : scope.Scopes} {mode : Path}
    {V : graph.Instance → Prop} {P : Facts → Prop}
    (ordered : ∀ i ∈ s.order.val, V i)
    (level : ∀ i, V i → i.val < s.levels.val.length)
    (slot : ∀ i, V i → ∀ k, scope.Scopes.place s i = .ok (some k) →
      k.val < s.order.val.length)
    (read : ∀ f, P f → ∀ i, V i → ∀ k, scope.Scopes.place s i = .ok (some k) →
      i.val < f.summaries.val.length)
    (step : ∀ f, P f → ∀ i, V i → ∀ k, scope.Scopes.place s i = .ok (some k) →
      ∃ n, successor f g i mode = .ok n ∧ ∀ x, n = some x → V x.body)
    (write : ∀ f, P f → ∀ i, V i → ∀ k, scope.Scopes.place s i = .ok (some k) →
      ∀ a back, Facts.edit f i = .ok (a,back) →
        P (back {a with endpoint := .Refused}) ∧
        P (back {a with surface := .Known i}) ∧
        P (back {a with direct := .Known i}) ∧
        P (back {a with extent := .Endless}) ∧
        P (back {a with returned := true}))
    {f q m} (facts : P f) (listeners : Listeners s q m)
    (room : Positions q ≤ Usize.max) :
    ∃ h u, solve.cycles g s f q mode = .ok (h,u) ∧ P h ∧ Listeners s u m ∧
      Positions u = Positions q ∧ u.cursor = q.cursor ∧
      u.waiting.val.length = q.waiting.val.length ∧
      u.listeners = q.listeners ∧ u.registered = q.registered := by
  refine source_scheduled_cycles
    (Q := fun t => Listeners s t m ∧ Positions t = Positions q ∧ t.cursor = q.cursor ∧
      t.waiting.val.length = q.waiting.val.length ∧
      t.listeners = q.listeners ∧ t.registered = q.registered)
    ordered level slot read step write ?_ facts ⟨listeners,rfl,rfl,rfl,rfl,rfl⟩
  rintro t ⟨good,same,cursor,flags,rows,keys⟩ i valid k _
  obtain ⟨u,changed,next,places,atEnd,held,back,entries⟩ :=
    good.wake (level i valid) (same.trans_le room)
  exact ⟨u,changed,next,places.trans same,atEnd.trans cursor,held.trans flags,
    back.trans rows,entries.trans keys⟩

end RustM4.Configured.Schedule
