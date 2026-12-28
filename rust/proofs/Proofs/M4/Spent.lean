import Proofs.M4.Captured
import Proofs.M4.Originate

namespace RustM4.Access

open Aeneas.Std katlang_kernel Ownership RustM2

def available (f : Flow) : Nat := f.clock.max_reads.val - f.clock.reads.val

def debit (f : Flow) (k : Usize) : Flow := {f with clock := {f.clock with reads := k}}

def denied (f : Flow) : Flow :=
  {f with clock := {f.clock with failure := some (.Reads f.clock.max_reads)}}

theorem attempt (f : Flow) (clear : f.clock.failure = none) (room : 0 < available f) :
    ∃ k, budget.Meter.read f.clock 1#usize = .ok (true,(debit f k).clock) ∧
      k.val = f.clock.reads.val + 1 ∧ available (debit f k) + 1 = available f := by
  unfold available at room
  have max : f.clock.max_reads.val ≤ Usize.max := by
    simp only [Usize.max,Usize.numBits]
    exact Nat.le_sub_one_of_lt f.clock.max_reads.hBounds
  have test : f.clock.max_reads.val - f.clock.reads.val ≠ 0 := Nat.ne_of_gt room
  have size := RustM3.add_val f.clock.reads 1#usize (by simp;omega)
  change (core.num.Usize.saturating_add f.clock.reads 1#usize).val = f.clock.reads.val + 1 at size
  refine ⟨_,?_,size,?_⟩
  · simp [budget.Meter.read,lift,RustM3.sub_val,test,core.option.Option.is_none,clear,debit]
  simp [available,debit,size]
  omega

theorem limit (f : Flow) (clear : f.clock.failure = none) (stop : available f = 0) :
    budget.Meter.read f.clock 1#usize = .ok (false,(denied f).clock) := by
  unfold available at stop
  simp [budget.Meter.read,lift,RustM3.sub_val,stop,core.option.Option.is_none,clear,
    budget.Meter.stop,denied]

theorem Collecting.debit {f : Flow} {paths : Site} {xs : List Job} (h : Collecting f paths xs)
    (k : Usize) : Collecting (Access.debit f k) paths xs := by
  have c := h.progress
  refine ⟨⟨h.route,⟨⟨rfl,rfl,rfl,c.keys,c.index,c.address,c.counts,c.stored,c.sound,c.fit,c.storage⟩,c.stack,c.length,c.tasks⟩,h.waiting,h.numbered,h.ticket⟩,h.count⟩

end RustM4.Access
