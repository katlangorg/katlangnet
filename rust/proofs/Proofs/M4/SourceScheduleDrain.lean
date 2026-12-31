import Proofs.M4.SourceScheduledProcess
import Proofs.M4.SourceScheduleRoom

/-! Lift the local invariant through every visit. The work charge
restores room before notification, even when the last visit neither
subscribes nor wakes a reader. -/

namespace RustM4.Configured.Schedule
open Aeneas.Std katlang_kernel
open katlang_kernel.«structure» katlang_kernel.«structure».solve

theorem drain {g : graph.Graph}
    {P : Queue → scope.Scopes → Layers → Facts → budget.Meter → Prop}
    (read : ∀ q s l f m, P q s l f m →
      ∀ i ∈ q.entries.val, i.val < s.levels.val.length)
    (work : ∀ q s l f m, P q s l f m →
      ∀ i u, Queue.next q s = .ok (some i,u) →
      ∀ level, scope.Scopes.level s i = .ok level →
      ∀ cost, budget.scale (core.num.Usize.saturating_add
        (alloc.vec.Vec.len level.occurrences) 1#usize) 3#usize = .ok cost →
      ∀ paid, budget.Meter.spend m cost = .ok (true,paid) →
      Room u paid → Positions u ≤ Usize.max →
      ∀ left, budget.Meter.unread paid = .ok left →
      ∀ seed, Changes.new left = .ok seed →
      ∃ v t e d, Layers.step l g s f i seed = .ok (v,t,e,d) ∧
        ∀ charged, Changes.settle d paid = .ok (true,charged) →
          ∃ w c, Queue.subscribe u t i d charged = .ok (w,c) ∧
            ∃ z, (if d.changed then Queue.changed w t i else Result.ok w) = .ok z ∧
              P z t v e c ∧ Positions z = Positions u)
    {q s l f m} (start : P q s l f m) (room : Room q m) :
    ∃ z t v e c, Queue.process q g s l f m = .ok (z,t,v,e,c) ∧
      c.max_work = m.max_work ∧ m.work.val ≤ c.work.val ∧
      (c.failure = none →
        ∃ u, (P u t v e c ∧ Room u c) ∧ Queue.next u t = .ok (none,z) ∧
          z.entries.val = [] ∧ z.cursor = 0#usize) := by
  refine source_scheduled_process (g := g)
    (P := fun q s l f m => P q s l f m ∧ Room q m)
    (fun q s l f m h => read q s l f m h.1) ?_ ⟨start,room⟩
  intro q s l f m inv i u next level found cost scale paid pay left unread seed new
  obtain ⟨credit,bound⟩ := room_release inv.2 (next_positions next) scale pay
  obtain ⟨v,t,e,d,visit,after⟩ :=
    work q s l f m inv.1 i u next level found cost scale paid pay credit bound left unread seed new
  refine ⟨v,t,e,d,visit,?_⟩
  intro charged settle
  obtain ⟨w,c,subscribe,z,changed,keep,amount⟩ := after charged settle
  refine ⟨w,c,subscribe,z,changed,keep,?_⟩
  obtain ⟨_,_,chargedAt,same,_⟩ := SourceScheduledProcess.settle d paid
  cases Result.ok_injective (chargedAt.symm.trans settle)
  have spent := same.trans (SourceScheduledProcess.subscribe subscribe)
  unfold Room at credit ⊢
  rwa [spent.cap,spent.count,amount]

end RustM4.Configured.Schedule
