import Proofs.M4.ExtentKeys
import Proofs.M4.SourceScheduledSettlementLimits

/-! The queue mentions only bodies of the order. A visit registers the
visited body and wakes registered ones, so no other body is ever scheduled.
Storage never passes its limit, even when a registration is refused. -/

namespace RustM4.Configured.SourceScheduledSettlement

open Aeneas Aeneas.Std Result katlang_kernel RustM2 Ownership Access.Root Lookup.Census
open katlang_kernel.«structure».solve

variable {s : scope.Scopes} {i : graph.Instance} {o : List graph.Instance}
  {m u : budget.Meter}

/-- Entries and listeners come from one list of bodies. -/
structure Enrolled (o : List graph.Instance) (q : Queue) : Prop where
  entries : ∀ a ∈ q.entries.val, a ∈ o
  rows : ∀ row ∈ q.listeners.val, ∀ a ∈ row.val, a ∈ o

theorem Enrolled.schedule {q z : Queue} (h : Enrolled o q) (mem : i ∈ o)
    (run : Queue.schedule q s i = .ok z) : Enrolled o z := by
  rw [Queue.schedule] at run
  obtain ⟨p,_,run⟩ := returned run
  cases p with
  | none =>
    cases Result.ok_injective run
    exact h
  | some k =>
    obtain ⟨⟨_,_⟩,_,run⟩ := returned run
    obtain ⟨⟨slot,_⟩,_,run⟩ := returned run
    cases slot with
    | none =>
      cases Result.ok_injective run
      exact ⟨h.entries,h.rows⟩
    | some b =>
      simp only [uncurry_apply_pair] at run
      split at run
      · cases Result.ok_injective run
        exact ⟨h.entries,h.rows⟩
      obtain ⟨v,push,run⟩ := returned run
      cases Result.ok_injective run
      refine ⟨fun a hit => ?_,h.rows⟩
      simp only [appended push,List.mem_append,List.mem_singleton] at hit
      rcases hit with old | rfl
      · exact h.entries a old
      · exact mem

private theorem wake_loop (k : Usize) : ∀ (q : Queue) (j : Usize), Enrolled o q →
    Returns (fun r => Enrolled o ⟨r.1,r.2.1,r.2.2.1,r.2.2.2.1,r.2.2.2.2⟩)
      (Queue.changed_loop q s k j) := by
  apply Queue.changed_loop.fixpoint_induct s k
    (motive := fun loop => ∀ (q : Queue) (j : Usize), Enrolled o q →
      Returns (fun r => Enrolled o ⟨r.1,r.2.1,r.2.2.1,r.2.2.2.1,r.2.2.2.2⟩) (loop q j))
  · frame_admissible
  intro loop ih q j h x run
  obtain ⟨row,read,run⟩ := returned run
  rw [fetch] at read
  cases Result.ok_injective read
  rw [deref_val] at run
  cases known : q.listeners.val[k.val]? with
  | none =>
    simp only [known] at run
    cases Result.ok_injective run
    exact h
  | some list =>
    simp only [known] at run
    obtain ⟨reader,read,run⟩ := returned run
    rw [fetch] at read
    cases Result.ok_injective read
    rw [deref_val] at run
    cases next : list.val[j.val]? with
    | none =>
      simp only [next] at run
      cases Result.ok_injective run
      exact h
    | some a =>
      simp only [next] at run
      obtain ⟨z,step,run⟩ := returned run
      obtain ⟨_,_,run⟩ := returned run
      exact ih z _ (h.schedule (h.rows _ (List.mem_of_getElem? known) a (List.mem_of_getElem? next))
        step) _ run

theorem Enrolled.changed {q z : Queue} (h : Enrolled o q) (mem : i ∈ o)
    (run : Queue.changed q s i = .ok z) : Enrolled o z := by
  rw [Queue.changed] at run
  obtain ⟨w,step,run⟩ := returned run
  have next := h.schedule mem step
  obtain ⟨p,_,run⟩ := returned run
  cases p with
  | none =>
    cases Result.ok_injective run
    exact next
  | some k =>
    obtain ⟨⟨_,_,_,_,_⟩,loop,run⟩ := returned run
    cases Result.ok_injective run
    exact wake_loop k w _ next _ loop

/-- A refused request keeps the storage, a granted one stays in bounds. -/
theorem kept_storage {b : Bool} {n : Usize} (run : budget.Meter.allocate m n = .ok (b,u))
    (room : m.storage.val ≤ m.max_storage.val) : u.storage.val ≤ u.max_storage.val ∧
      u.max_storage = m.max_storage ∧ (b = true → u.storage.val = m.storage.val + n.val) := by
  rw [budget.Meter.allocate] at run
  obtain ⟨free,sub,run⟩ := returned run
  cases Result.ok_injective sub
  obtain ⟨v,step,run⟩ := returned run
  have last := Result.ok_injective run
  simp only [Prod.mk.injEq] at last
  obtain ⟨flag,rfl⟩ := last
  split at step
  · rw [budget.Meter.stop] at step
    cases failed : m.failure <;> simp [failed] at step <;> subst step <;>
      refine ⟨room,rfl,fun yes => ?_⟩ <;> simp [← flag,failed] at yes
  next small =>
  have small : ¬ n.val > (core.num.Usize.saturating_sub m.max_storage m.storage).val := small
  rw [RustM3.sub_val] at small
  obtain ⟨_,add,step⟩ := returned step
  cases Result.ok_injective add
  cases Result.ok_injective step
  have high : m.max_storage.val ≤ Usize.max := by scalar_tac
  have sum : (core.num.Usize.saturating_add m.storage n).val = m.storage.val + n.val :=
    RustM3.add_val _ _ (by omega)
  exact ⟨by dsimp only; omega,rfl,fun _ => sum⟩

theorem Enrolled.subscribe {q w : Queue} {d : Changes} (h : Enrolled o q) (mem : i ∈ o)
    (room : m.storage.val ≤ m.max_storage.val) (run : Queue.subscribe q s i d m = .ok (w,u)) :
    Enrolled o w ∧ u.storage.val ≤ u.max_storage.val := by
  have loop : ∀ (xs : List graph.Instance) (it : Iter graph.Instance) (q : Queue)
      (m : budget.Meter), Rest it xs → Enrolled o q → m.storage.val ≤ m.max_storage.val →
      Queue.subscribe_loop it q s i m = .ok (w,u) →
      Enrolled o w ∧ u.storage.val ≤ u.max_storage.val := by
    intro xs
    induction xs with
    | nil =>
      intro it q m pending h room run
      rw [Queue.subscribe_loop.eq_def,exhausted pending,bind_ok] at run
      cases Result.ok_injective run
      exact ⟨h,room⟩
    | cons x xs ih =>
      intro it q m pending h room run
      obtain ⟨next,get,later⟩ := RustM2.more pending
      rw [Queue.subscribe_loop.eq_def,get,bind_ok] at run
      simp only [uncurry_apply_pair] at run
      split at run
      case isFalse => exact ih next q m later h room run
      obtain ⟨p,_,run⟩ := returned run
      cases p with
      | none => exact ih next q m later h room run
      | some k =>
        obtain ⟨⟨fresh,t⟩,_,run⟩ := returned run
        cases fresh with
        | false =>
          simp only [uncurry_apply_pair,Bool.false_eq_true,↓reduceIte] at run
          exact ih next {q with registered := t} m later ⟨h.entries,h.rows⟩ room run
        | true =>
          have edit : core.slice.Slice.get_mut (core.slice.index.SliceIndexUsizeSlice
              (alloc.vec.Vec graph.Instance)) q.listeners.slice k =
                .ok (q.listeners.val[k.val]?,q.listeners.slice.set_opt k) := RustM3.update _ _
          have same := RustM3.Slots.untouched q.listeners k
          simp only [uncurry_apply_pair,↓reduceIte,lift,bind_ok,alloc.vec.Vec.deref_mut,edit] at run
          cases known : q.listeners.val[k.val]? with
          | none =>
            simp only [known] at run
            rw [same] at run
            exact ih next {q with registered := t} m later ⟨h.entries,h.rows⟩ room run
          | some list =>
            have old := h.rows list (List.mem_of_getElem? known)
            have writes : ∀ x : alloc.vec.Vec graph.Instance, (∀ a ∈ x.val, a ∈ o) →
                ∀ row ∈ (RustM3.write q.listeners k x).val, ∀ a ∈ row.val, a ∈ o := by
              intro x ok row hit
              rw [RustM3.write_val] at hit
              rcases List.mem_or_eq_of_mem_set hit with before | rfl
              · exact h.rows row before
              · exact ok
            simp only [known] at run
            obtain ⟨⟨b,m'⟩,pay,run⟩ := returned run
            have fits := (kept_storage pay room).1
            simp only [uncurry_apply_pair] at run
            cases b with
            | true =>
              simp only [↓reduceIte] at run
              obtain ⟨x,push,run⟩ := returned run
              refine ih next {q with listeners := RustM3.write q.listeners k x, registered := t} m'
                later ⟨h.entries,writes x fun a hit => ?_⟩ fits run
              rw [appended push] at hit
              rcases List.mem_append.mp hit with before | new
              · exact old a before
              · cases List.mem_singleton.mp new
                exact mem
            | false =>
              simp only [Bool.false_eq_true,↓reduceIte] at run
              cases Result.ok_injective run
              exact ⟨⟨h.entries,writes list old⟩,fits⟩
  rw [Queue.subscribe] at run
  obtain ⟨it,iter,run⟩ := returned run
  obtain ⟨it',same,pending⟩ := finishes (iter_runs d.dependencies)
  cases Result.ok_injective (iter.symm.trans same)
  exact loop _ it q m pending h room run

end RustM4.Configured.SourceScheduledSettlement
