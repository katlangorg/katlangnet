import Proofs.M4.SourceScheduledProcess
import Proofs.M4.SourceScheduledSettlementEnrolled

/-! The exact charges of one visit. A paid visit adds its cost to the work
count, and a settled one adds three places for every kept answer. -/

namespace RustM4.Configured.SourceScheduledSettlement

open Aeneas Aeneas.Std Result katlang_kernel RustM2 Ownership HostRules
open katlang_kernel.«structure».solve

variable {s : scope.Scopes} {i : graph.Instance} {q w : Queue} {m u : budget.Meter}

private theorem granted_flag {m u : budget.Meter}
    (run : (.ok (core.option.Option.is_none m.failure,m) : Result (Bool × budget.Meter)) =
      .ok (true,u)) : m.failure = none ∧ m = u := by
  have last := Result.ok_injective run
  simp only [Prod.mk.injEq] at last
  refine ⟨?_,last.2⟩
  cases failed : m.failure with
  | none => rfl
  | some _ => simp [failed] at last

theorem spent {n : Usize} (run : budget.Meter.spend m n = .ok (true,u)) :
    m.failure = none ∧ u.failure = none ∧ u.storage = m.storage ∧
      u.max_storage = m.max_storage ∧ u.work.val = m.work.val + n.val ∧
      u.max_work = m.max_work := by
  rw [budget.Meter.spend] at run
  obtain ⟨free,sub,run⟩ := returned run
  cases Result.ok_injective sub
  obtain ⟨v,step,run⟩ := returned run
  obtain ⟨clean,rfl⟩ := granted_flag run
  split at step
  · exact ((stopped step).1 clean).elim
  next small =>
  have small : ¬ n.val > (core.num.Usize.saturating_sub m.max_work m.work).val := small
  rw [RustM3.sub_val] at small
  have high : m.max_work.val ≤ Usize.max := by scalar_tac
  have here : m.work.val ≤ Usize.max := by scalar_tac
  have sum : (core.num.Usize.saturating_add m.work n).val = m.work.val + n.val :=
    RustM3.add_val _ _ (by omega)
  obtain ⟨_,add,step⟩ := returned step
  cases Result.ok_injective add
  split at step
  · cases Result.ok_injective step
    exact ⟨clean,clean,rfl,rfl,sum,rfl⟩
  split at step
  · exact ((stopped step).1 clean).elim
  · cases Result.ok_injective step
    exact ⟨clean,clean,rfl,rfl,sum,rfl⟩

private theorem looked {b : Bool} {n : Usize} (run : budget.Meter.read m n = .ok (b,u)) :
    u.storage = m.storage ∧ u.max_storage = m.max_storage := by
  rw [budget.Meter.read] at run
  obtain ⟨_,_,run⟩ := returned run
  obtain ⟨v,step,run⟩ := returned run
  have last := Result.ok_injective run
  simp only [Prod.mk.injEq] at last
  obtain ⟨_,rfl⟩ := last
  split at step
  · rw [budget.Meter.stop] at step
    cases failed : m.failure <;> simp [failed] at step <;> subst step <;> exact ⟨rfl,rfl⟩
  obtain ⟨_,_,step⟩ := returned step
  cases Result.ok_injective step
  exact ⟨rfl,rfl⟩

theorem settled {d : Changes} (run : Changes.settle d m = .ok (true,u))
    (limit : m.max_storage.val ≤ 16777216) (room : m.storage.val ≤ m.max_storage.val) :
    u.failure = none ∧ u.max_storage = m.max_storage ∧ u.work = m.work ∧
      u.storage.val = m.storage.val + 3*d.kept.val ∧ u.storage.val ≤ u.max_storage.val := by
  obtain ⟨_,_,again,same,_⟩ := SourceScheduledProcess.settle d m
  cases Result.ok_injective (again.symm.trans run)
  rw [Changes.settle] at run
  obtain ⟨⟨b,m'⟩,read,run⟩ := returned run
  obtain ⟨one,two⟩ := looked read
  cases b with
  | false => simp at run
  | true =>
    simp only [uncurry_apply_pair,↓reduceIte] at run
    obtain ⟨n,scale,run⟩ := returned run
    obtain ⟨n',scale',eq⟩ := Cost.scaled d.kept 3#usize
    cases Result.ok_injective (scale.symm.trans scale')
    rw [show (3#usize : Usize).val = 3 from rfl] at eq
    obtain ⟨_,clean,_,small⟩ := allocated run
    obtain ⟨fits,top,grow⟩ := kept_storage run (by rw [one,two]; exact room)
    have total := grow rfl
    have : 16777216 < Usize.max := by scalar_tac
    rw [one] at total small
    rw [two] at small
    exact ⟨clean,top.trans two,same.count,by omega,fits⟩

/-- A step of the queue reads one of its entries. -/
theorem advanced (run : Queue.next q s = .ok (some i,w)) : i ∈ q.entries.val ∧
    w.entries = q.entries ∧ w.listeners = q.listeners ∧ w.registered = q.registered := by
  rw [Queue.next] at run
  obtain ⟨o,read,run⟩ := returned run
  rw [fetch] at read
  cases Result.ok_injective read
  rw [deref_val] at run
  cases known : q.entries.val[q.cursor.val]? with
  | none => simp [known] at run
  | some a =>
    simp only [known] at run
    obtain ⟨_,_,run⟩ := returned run
    obtain ⟨seat,_,run⟩ := returned run
    have mem := List.mem_of_getElem? known
    cases seat with
    | none =>
      cases Result.ok_injective run
      exact ⟨mem,rfl,rfl,rfl⟩
    | some k =>
      obtain ⟨⟨_,_⟩,_,run⟩ := returned run
      obtain ⟨⟨flag,_⟩,_,run⟩ := returned run
      cases flag <;> cases Result.ok_injective run <;> exact ⟨mem,rfl,rfl,rfl⟩

end RustM4.Configured.SourceScheduledSettlement
