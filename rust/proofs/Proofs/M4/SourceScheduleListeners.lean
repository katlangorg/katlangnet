import Proofs.M4.SourceScheduledNotify
import Proofs.M4.SourceScheduleDrain

/-! The two notification calls after a visit has settled. A refused
allocation still returns an index and may still wake the readers.
Only the next paid visit needs a bound on the cost of the new keys. -/

namespace RustM4.Configured.Schedule

open Aeneas.Std katlang_kernel Ownership
open katlang_kernel.«structure».solve

/-- Address and charge requirements for reading a queue. -/
structure Listeners (s : scope.Scopes) (q : Queue) (m : budget.Meter) : Prop where
  read : ∀ a ∈ q.entries.val, a.val < s.levels.val.length
  rows : ∀ row ∈ q.listeners.val, row.val.length ≤ q.registered.entries.val.length ∧
    ∀ a ∈ row.val, a.val < s.levels.val.length
  keys : Aligned q.registered
  paid : m.failure = none → 4 * q.registered.entries.val.length ≤ m.storage.val

variable {s : scope.Scopes} {q : Queue} {m : budget.Meter} {i : graph.Instance}

theorem Listeners.wake (h : Listeners s q m) (valid : i.val < s.levels.val.length)
    (room : Positions q ≤ Usize.max) :
    ∃ z, Queue.changed q s i = .ok z ∧ Listeners s z m ∧ Positions z = Positions q ∧
      z.cursor = q.cursor ∧ z.waiting.val.length = q.waiting.val.length ∧
      z.listeners = q.listeners ∧ z.registered = q.registered := by
  obtain ⟨z,run,cursor,flags,rows,keys,read,same⟩ :=
    source_scheduled_changed valid h.read (fun row mem => (h.rows row mem).2) room
  refine ⟨z,run,⟨read,?_,?_,?_⟩,same,cursor,flags,rows,keys⟩
  · rw [rows,keys]
    exact h.rows
  · rw [keys]
    exact h.keys
  · rw [keys]
    exact h.paid

/-- The suffix of the funded visit in `drain`. Its caller supplies the
new addresses and the meter after successful settlement. -/
theorem Listeners.notify (h : Listeners s q m) {d : Changes}
    (valid : i.val < s.levels.val.length)
    (read : ∀ a ∈ d.dependencies.val, a.val < s.levels.val.length)
    (slots : ∀ a ∈ d.dependencies.val, a ≠ i →
      ∀ k, scope.Scopes.place s a = .ok (some k) → k.val < q.listeners.val.length)
    (clean : m.failure = none) (room : Positions q ≤ Usize.max) :
    ∃ w c, Queue.subscribe q s i d m = .ok (w,c) ∧
      ∃ z, (if d.changed then Queue.changed w s i else Result.ok w) = .ok z ∧
        Listeners s z c ∧ Positions z = Positions q ∧
        z.cursor = q.cursor ∧ z.waiting.val.length = q.waiting.val.length ∧
        z.listeners.val.length = q.listeners.val.length ∧
        c.max_work = m.max_work ∧ c.work = m.work ∧ c.max_storage = m.max_storage ∧
        m.storage.val ≤ c.storage.val := by
  obtain ⟨w,c,run,cap,count,limit,cost,entries,cursor,flags,size,keys,rows,paid⟩ :=
    source_scheduled_subscribe valid read slots h.rows h.keys (h.paid clean) clean
  have next : Listeners s w c := ⟨by rw [entries]; exact h.read,rows,keys,paid⟩
  have same : Positions w = Positions q := by unfold Positions; rw [entries,flags]
  refine ⟨w,c,run,?_⟩
  cases d.changed with
  | false => exact ⟨w,rfl,next,same,cursor,by rw [flags],size,cap,count,limit,cost⟩
  | true =>
    obtain ⟨z,wake,good,places,atEnd,held,back,_⟩ := next.wake valid (same.trans_le room)
    exact ⟨z,wake,good,places.trans same,atEnd.trans cursor,by rw [held,flags],
      by rw [back,size],cap,count,limit,cost⟩

end RustM4.Configured.Schedule
