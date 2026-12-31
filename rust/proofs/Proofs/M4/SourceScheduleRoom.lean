import Proofs.M4.HostMeasure
import Proofs.M4.HostMeter
import Proofs.M4.Credit
import Proofs.M4.SourceScheduledQueueLoops

/-! Advancing the queue releases at most one waiting position. Each
successful visit pays at least three work units, even if the cost
saturates. This leaves space for every possible notification, including
a final one after a refused subscription. -/

namespace RustM4.Configured.Schedule

open Aeneas.Std katlang_kernel RustM2
open katlang_kernel.«structure».solve

def Positions (q : Queue) : Nat := q.entries.val.length + q.waiting.val.count false

def Room (q : Queue) (m : budget.Meter) : Prop :=
  3 * Positions q + (m.max_work.val - m.work.val) ≤ 3 * Usize.max

theorem room_start {q : Queue} {s : scope.Scopes} (part : q.entries.val.Sublist s.order.val)
    (flags : q.waiting.val.length = s.order.val.length)
    (small : 3 * s.order.val.length ≤ Usize.max) (m : budget.Meter) : Room q m := by
  have one := part.length_le
  have two : q.waiting.val.count false ≤ q.waiting.val.length := List.count_le_length
  have last : m.max_work.val ≤ Usize.max := by
    simp only [Usize.max,Usize.numBits]
    exact Nat.le_sub_one_of_lt m.max_work.hBounds
  unfold Room Positions
  omega

private theorem charged_three {n cost : Usize} {m paid : budget.Meter}
    (scale : budget.scale (core.num.Usize.saturating_add n 1#usize) 3#usize = .ok cost)
    (pay : budget.Meter.spend m cost = .ok (true,paid)) :
    paid.max_work = m.max_work ∧ m.work.val + 3 ≤ paid.work.val ∧
      paid.work.val ≤ m.max_work.val := by
  obtain ⟨_,eq,val⟩ := HostRules.Cost.scaled (core.num.Usize.saturating_add n 1#usize) 3#usize
  rw [Result.ok_injective (eq.symm.trans scale)] at val
  have positive := Rounds.positive n
  have bound := RustM2.room
  have three : (3#usize).val = 3 := rfl
  have low : 3 ≤ cost.val := by rw [three] at val; omega
  have more := Rounds.paid pay (by omega)
  have enough : m.work.val + cost.val ≤ m.max_work.val := by
    by_contra insufficient
    have no : m.max_work.val - m.work.val < cost.val := by omega
    cases h : m.failure <;>
      simp [budget.Meter.spend,lift,RustM3.sub_val,no,budget.Meter.stop,
        core.option.Option.is_none,h] at pay
  obtain ⟨_,_,accepted,advance,_,live⟩ := HostRules.charged m cost
  cases Result.ok_injective (accepted.symm.trans pay)
  obtain ⟨_,run,size,_⟩ := Resources.move (advance.clean (live.mp rfl)) enough
  cases (Prod.mk.inj (Result.ok_injective (run.symm.trans pay))).2
  exact ⟨more.fixed,by omega,more.bounded⟩

private theorem clear (xs : List Bool) (n : Nat) :
    (xs.set n false).count false ≤ xs.count false + 1 := by
  induction xs generalizing n with
  | nil => simp
  | cons h t ih =>
    cases n with
    | zero => cases h <;> simp
    | succ n =>
      have step := ih n
      simp only [List.set_cons_succ,List.count_cons]
      omega

theorem next_positions {q u : Queue} {s : scope.Scopes} {i : graph.Instance}
    (call : Queue.next q s = .ok (some i,u)) : Positions u ≤ Positions q + 1 := by
  rw [Queue.next,fetch,deref_val,bind_ok] at call
  cases read : q.entries.val[q.cursor.val]? with
  | none => simp [read] at call
  | some j =>
    simp only [read,lift,bind_ok] at call
    obtain ⟨seat,_,call⟩ := returned call
    cases seat with
    | none =>
      have eq := (Prod.mk.inj (Result.ok_injective call)).2
      subst u
      exact Nat.le_succ _
    | some k =>
      have edit : core.slice.Slice.get_mut (core.slice.index.SliceIndexUsizeSlice Bool)
          q.waiting.slice k = .ok (q.waiting.val[k.val]?,q.waiting.slice.set_opt k) :=
        RustM3.update _ _
      simp only [alloc.vec.Vec.deref_mut,bind_ok,uncurry_apply_pair,edit] at call
      cases flag : q.waiting.val[k.val]? with
      | none =>
        simp only [flag,RustM3.Slots.untouched] at call
        have eq := (Prod.mk.inj (Result.ok_injective call)).2
        subst u
        exact Nat.le_succ _
      | some b =>
        rw [flag] at call
        have eq := (Prod.mk.inj (Result.ok_injective call)).2
        rw [← eq]
        change q.entries.val.length + (RustM3.write q.waiting k false).val.count false ≤
          Positions q + 1
        rw [RustM3.write_val]
        have one := clear q.waiting.val k.val
        unfold Positions
        omega

theorem room_release {q u : Queue} {n cost : Usize} {m paid : budget.Meter}
    (room : Room q m) (freed : Positions u ≤ Positions q + 1)
    (scale : budget.scale (core.num.Usize.saturating_add n 1#usize) 3#usize = .ok cost)
    (pay : budget.Meter.spend m cost = .ok (true,paid)) :
    Room u paid ∧ Positions u ≤ Usize.max := by
  obtain ⟨cap,used,bound⟩ := charged_three scale pay
  unfold Room at *
  rw [cap]
  omega

end RustM4.Configured.Schedule
