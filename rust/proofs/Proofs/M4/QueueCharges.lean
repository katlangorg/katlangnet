import Proofs.M4.Issued
import Proofs.M4.ChargeStep

namespace RustM4.Access

open Aeneas.Std katlang_kernel

/-- Only the allocation counter is used by the queue invariant.
Other work may advance it without enqueuing a new ticket. -/
def Charge (m t : budget.Meter) : Prop :=
  t.failure = none → m.failure = none ∧ t.max_storage = m.max_storage ∧
    m.storage.val ≤ t.storage.val

variable {m t u : budget.Meter} {b : Bool} {k : Usize}

theorem Charge.same (m : budget.Meter) : Charge m m :=
  fun h => ⟨h,rfl,le_rfl⟩

theorem Charge.trans (a : Charge m t) (b : Charge t u) : Charge m u := by
  intro clear
  obtain ⟨h,cap,last⟩ := b clear
  obtain ⟨clean,limit,first⟩ := a h
  exact ⟨clean,cap.trans limit,first.trans last⟩

theorem Charge.spend (run : budget.Meter.spend m 1#usize = .ok (b,t)) : Charge m t := by
  intro clean
  cases b
  · exact (stopped run clean).elim
  obtain ⟨_,same,fixed,_⟩ := Access.step run
  have good : m.failure = none := by
    by_contra bad
    cases (ceases bad run).1
  exact ⟨good,fixed,by rw [same]⟩

theorem Charge.read (run : budget.Meter.read m k = .ok (b,t)) : Charge m t := by
  intro clean
  simp only [budget.Meter.read,lift,bind_ok] at run
  split at run
  · cases h : m.failure <;>
      simp [budget.Meter.stop,h,core.option.Option.is_none] at run <;>
      obtain ⟨_,rfl⟩ := run <;> simp [h] at clean
  · simp only [bind_ok] at run
    cases Result.ok_injective run
    exact ⟨clean,rfl,le_rfl⟩

theorem Charge.allocate (run : budget.Meter.allocate m k = .ok (b,t)) : Charge m t := by
  intro clear
  have initial : m.failure = none := by
    by_contra bad
    obtain ⟨v,done,eq⟩ := Resources.unchanged m k bad
    cases Result.ok_injective (run.symm.trans done)
    exact bad (eq.symm.trans clear)
  simp only [budget.Meter.allocate,lift,bind_ok] at run
  split at run
  · simp only [budget.Meter.stop,initial,core.option.Option.is_none,Option.isNone,eq_self,
      ite_true,bind_ok] at run
    cases Result.ok_injective run
    exact ⟨initial,rfl,le_rfl⟩
  · rename_i fits
    simp only [bind_ok] at run
    cases Result.ok_injective run
    have cap : m.max_storage.val ≤ Usize.max := by
      simp only [Usize.max,Usize.numBits]
      exact Nat.le_sub_one_of_lt m.max_storage.hBounds
    have old : m.storage.val ≤ Usize.max := by
      simp only [Usize.max,Usize.numBits]
      exact Nat.le_sub_one_of_lt m.storage.hBounds
    have free : k.val ≤ m.max_storage.val - m.storage.val := by
      simpa [RustM3.sub_val] using fits
    refine ⟨initial,rfl,?_⟩
    change m.storage.val ≤ (core.num.Usize.saturating_add m.storage k).val
    rw [RustM3.add_val _ _ (by omega)]
    exact Nat.le_add_right _ _

theorem Charge.query {facts arena s i n answer}
    (run : «structure».queries.Facts.finished facts arena s i n m = .ok (answer,t)) :
    Charge m t := by
  unfold «structure».queries.Facts.finished at run
  obtain ⟨o,_,run⟩ := returned run
  rcases o with _|(_|_)
  · obtain ⟨_,_,run⟩ := returned run
    obtain ⟨_,_,run⟩ := returned run
    obtain ⟨⟨_,c⟩,_,run⟩ := returned run
    obtain ⟨⟨_,u⟩,done,run⟩ := returned run
    cases Result.ok_injective run
    unfold «structure».solve.Changes.settle at done
    obtain ⟨⟨b,_⟩,read,done⟩ := returned done
    cases b
    · cases Result.ok_injective done; exact Charge.read read
    · obtain ⟨_,_,done⟩ := returned done
      exact (Charge.read read).trans (Charge.allocate done)
  · cases Result.ok_injective run; exact Charge.same _
  · cases Result.ok_injective run; exact Charge.same _

theorem Charge.recorded {x : Flow} (bill : Charge x.clock t) :
    Recorded x { x with clock := t } := by
  intro ok
  obtain ⟨good,cap,earlier⟩ := bill ok
  refine ⟨good,rfl,?_⟩
  intro xs h
  exact ⟨xs,h.keys,h.index,h.counts,h.stored,h.known,h.distinct,
    h.fit.trans earlier,by rw [cap]; exact h.storage,h.stack,h.length.trans earlier,
    h.queued,h.numbered,h.ticket,h.count⟩

end RustM4.Access
