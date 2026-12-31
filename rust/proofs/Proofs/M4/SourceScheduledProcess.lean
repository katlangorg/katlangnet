import Proofs.M4.Credit
import Proofs.M4.HostMeasure

/-! Drain the active queue. Waking listeners can grow it and an entry can
repeat, so its length gives no bound. A funded visit spends at least one
unit of work, which leaves less under the cap at every further read, even
after a refused subscription. An exit on a refused charge leaves a failure
in the meter. A clean return has therefore read past the last entry of a
queue on which the invariant holds. -/

namespace RustM4.Configured

open Aeneas.Std katlang_kernel RustM2
open katlang_kernel.«structure» katlang_kernel.«structure».solve

namespace SourceScheduledProcess

variable {m t : budget.Meter}

private theorem refused {o : Option budget.Stop} (no : core.option.Option.is_none o = false) :
    o ≠ none := by
  rintro rfl
  cases no

private theorem stop (m : budget.Meter) (why : budget.Stop) :
    ∃ t, budget.Meter.stop m why = .ok t ∧ Rounds.SameWork m t := by
  unfold budget.Meter.stop
  dsimp only
  split <;> exact ⟨_,rfl,rfl,rfl⟩

private theorem read (m : budget.Meter) (k : Usize) :
    ∃ b t, budget.Meter.read m k = .ok (b,t) ∧ Rounds.SameWork m t ∧
      (b = false → t.failure ≠ none) := by
  unfold budget.Meter.read
  simp only [lift,bind_ok]
  split
  · obtain ⟨t,run,same⟩ := stop m (.Reads m.max_reads)
    rw [run,bind_ok]
    exact ⟨_,t,rfl,same,refused⟩
  · rw [bind_ok]
    exact ⟨_,_,rfl,⟨rfl,rfl⟩,refused⟩

private theorem allocate (m : budget.Meter) (k : Usize) :
    ∃ b t, budget.Meter.allocate m k = .ok (b,t) ∧ Rounds.SameWork m t ∧
      (b = false → t.failure ≠ none) := by
  unfold budget.Meter.allocate
  simp only [lift,bind_ok]
  split
  · obtain ⟨t,run,same⟩ := stop m (.Storage m.max_storage)
    rw [run,bind_ok]
    exact ⟨_,t,rfl,same,refused⟩
  · rw [bind_ok]
    exact ⟨_,_,rfl,⟨rfl,rfl⟩,refused⟩

/-- Settlement always returns. It charges reads and storage only, and a
refusal leaves a failure. -/
theorem settle (d : Changes) (m : budget.Meter) :
    ∃ b t, Changes.settle d m = .ok (b,t) ∧ Rounds.SameWork m t ∧
      (b = false → t.failure ≠ none) := by
  obtain ⟨b,t,run,same,no⟩ := read m d.reads
  unfold Changes.settle
  rw [run,bind_ok]
  cases b with
  | false => exact ⟨false,t,rfl,same,no⟩
  | true =>
    obtain ⟨cost,scale,_⟩ := HostRules.Cost.scaled d.kept 3#usize
    obtain ⟨b,u,run,next,no⟩ := allocate t cost
    refine ⟨b,u,?_,same.trans next,no⟩
    simp only [uncurry_apply_pair,ite_true]
    rw [scale,bind_ok,run]

/-- On either answer the cap is fixed and the work count does not drop. A
refusal leaves a failure. -/
theorem spend (m : budget.Meter) (k : Usize) :
    ∃ b t, budget.Meter.spend m k = .ok (b,t) ∧ t.max_work = m.max_work ∧
      m.work.val ≤ t.work.val ∧ (b = false → t.failure ≠ none) := by
  have grows : m.work.val ≤ (core.num.Usize.saturating_add m.work k).val := by
    have bound : m.work.val ≤ Usize.max := by
      simp only [Usize.max,Usize.numBits]
      exact Nat.le_sub_one_of_lt m.work.hBounds
    rw [Structural.saturated]
    omega
  unfold budget.Meter.spend
  simp only [lift,bind_ok]
  split
  · obtain ⟨t,run,same⟩ := stop m (.Work m.max_work)
    rw [run,bind_ok]
    exact ⟨_,t,rfl,same.cap,by rw [same.count],refused⟩
  split
  · rw [bind_ok]
    exact ⟨_,_,rfl,rfl,grows,refused⟩
  split
  · obtain ⟨t,run,same⟩ := stop {m with work := core.num.Usize.saturating_add m.work k} .Cancelled
    rw [run,bind_ok]
    exact ⟨_,t,rfl,same.cap,by rw [same.count]; exact grows,refused⟩
  · rw [bind_ok]
    exact ⟨_,_,rfl,rfl,grows,refused⟩

private theorem subscriptions {it : Iter graph.Instance} {xs : List graph.Instance}
    (tail : Rest it xs) {q w : Queue} {s : scope.Scopes} {i : graph.Instance}
    (run : Queue.subscribe_loop it q s i m = .ok (w,t)) : Rounds.SameWork m t := by
  induction xs generalizing it q m with
  | nil =>
    unfold Queue.subscribe_loop at run
    rw [exhausted tail,bind_ok] at run
    cases Result.ok_injective run
    exact ⟨rfl,rfl⟩
  | cons dep xs ih =>
    obtain ⟨_,step,rest⟩ := more tail
    unfold Queue.subscribe_loop at run
    rw [step,bind_ok] at run
    simp only [uncurry_apply_pair] at run
    split at run
    · obtain ⟨o,_,run⟩ := returned run
      cases o with
      | none => exact ih rest run
      | some k =>
        obtain ⟨⟨fresh,_⟩,_,run⟩ := returned run
        cases fresh
        · exact ih rest run
        obtain ⟨⟨_,_⟩,_,run⟩ := returned run
        obtain ⟨⟨o,_⟩,_,run⟩ := returned run
        cases o with
        | none => exact ih rest run
        | some list =>
          obtain ⟨b,u,paid,same,_⟩ := allocate m 4#usize
          simp only [uncurry_apply_pair] at run
          rw [paid,bind_ok] at run
          cases b
          · cases Result.ok_injective run
            exact same
          · obtain ⟨_,_,run⟩ := returned run
            exact same.trans (ih rest run)
    · exact ih rest run

/-- Registering readers charges storage only, even when a registration is
refused and the remaining dependencies are left out. -/
theorem subscribe {q w : Queue} {s : scope.Scopes} {i : graph.Instance} {d : Changes}
    (run : Queue.subscribe q s i d m = .ok (w,t)) : Rounds.SameWork m t := by
  unfold Queue.subscribe at run
  simp only [core.slice.Slice.iter,bind_ok] at run
  exact subscriptions (rest_start (alloc.vec.Vec.deref d.dependencies)) run

/-- Either the cursor is past the entries and the queue is reset, or its
entry is returned and has a level. The read returns with or without a
waiting slot for that entry. -/
theorem next {q : Queue} {s : scope.Scopes}
    (read : ∀ i ∈ q.entries.val, i.val < s.levels.val.length) :
    (∃ z, Queue.next q s = .ok (none,z) ∧ z.entries.val = [] ∧ z.cursor = 0#usize) ∨
      ∃ i u level, Queue.next q s = .ok (some i,u) ∧ scope.Scopes.level s i = .ok level := by
  unfold Queue.next
  dsimp only
  rw [fetch,deref_val,bind_ok]
  cases get : q.entries.val[q.cursor.val]? with
  | none => exact .inl ⟨_,rfl,rfl,rfl⟩
  | some i =>
    have low := read i (List.mem_of_getElem? get)
    have level : scope.Scopes.level s i = .ok s.levels.val[i.val] := by
      unfold scope.Scopes.level
      dsimp only
      rw [fetch,deref_val,bind_ok,List.getElem?_eq_getElem low]
    obtain ⟨o,place⟩ : ∃ o, scope.Scopes.place s i = .ok o := by
      unfold scope.Scopes.place
      simp only [level,lift,bind_ok]
      split <;> exact ⟨_,rfl⟩
    refine .inr ⟨i,?_⟩
    simp only [lift,bind_ok]
    rw [place,bind_ok]
    cases o with
    | none => exact ⟨_,_,rfl,level⟩
    | some k =>
      have edit : core.slice.Slice.get_mut (core.slice.index.SliceIndexUsizeSlice Bool)
          q.waiting.slice k = .ok (q.waiting.val[k.val]?,q.waiting.slice.set_opt k) :=
        RustM3.update _ _
      simp only [alloc.vec.Vec.deref_mut,uncurry_apply_pair]
      rw [edit,bind_ok]
      cases q.waiting.val[k.val]? <;> exact ⟨_,_,rfl,level⟩

end SourceScheduledProcess

/-- `P` holds just before each read of the queue. The premise `work` covers
one funded visit, from its charge to the next read. It assumes nothing
about the iterations that follow. -/
theorem source_scheduled_process {g : graph.Graph}
    {P : Queue → scope.Scopes → Layers → Facts → budget.Meter → Prop}
    (read : ∀ q s l f m, P q s l f m →
      ∀ i ∈ q.entries.val, i.val < s.levels.val.length)
    (work : ∀ q s l f m, P q s l f m →
      ∀ i u, Queue.next q s = .ok (some i,u) →
      ∀ level, scope.Scopes.level s i = .ok level →
      ∀ cost, budget.scale (core.num.Usize.saturating_add
        (alloc.vec.Vec.len level.occurrences) 1#usize) 3#usize = .ok cost →
      ∀ paid, budget.Meter.spend m cost = .ok (true,paid) →
      ∀ left, budget.Meter.unread paid = .ok left →
      ∀ seed, Changes.new left = .ok seed →
      ∃ v t e d, Layers.step l g s f i seed = .ok (v,t,e,d) ∧
        ∀ charged, Changes.settle d paid = .ok (true,charged) →
          ∃ w c, Queue.subscribe u t i d charged = .ok (w,c) ∧
            ∃ z, (if d.changed then Queue.changed w t i else Result.ok w) = .ok z ∧
              P z t v e c)
    {q s l f m} (start : P q s l f m) :
    ∃ z t v e c, Queue.process q g s l f m = .ok (z,t,v,e,c) ∧
      c.max_work = m.max_work ∧ m.work.val ≤ c.work.val ∧
      (c.failure = none →
        ∃ u, P u t v e c ∧ Queue.next u t = .ok (none,z) ∧
          z.entries.val = [] ∧ z.cursor = 0#usize) := by
  unfold Queue.process
  induction fuel : m.max_work.val - m.work.val using Nat.strongRecOn
    generalizing q s l f m with
  | ind n ih =>
    obtain ⟨z,done,clear,first⟩ | ⟨i,u,level,taken,get⟩ :=
      SourceScheduledProcess.next (read _ _ _ _ _ start)
    · refine ⟨z,s,l,f,m,?_,rfl,le_rfl,fun _ => ⟨q,start,done,clear,first⟩⟩
      unfold Queue.process_loop
      rw [done,bind_ok]
      rfl
    obtain ⟨cost,scale,amount⟩ := HostRules.Cost.scaled (core.num.Usize.saturating_add
      (alloc.vec.Vec.len level.occurrences) 1#usize) 3#usize
    have positive : 0 < cost.val := by
      have one := Rounds.positive (alloc.vec.Vec.len level.occurrences)
      have room := RustM2.room
      have three : (3#usize).val = 3 := rfl
      rw [amount,three]
      omega
    obtain ⟨b,paid,charge,cap,grows,no⟩ := SourceScheduledProcess.spend m cost
    unfold Queue.process_loop
    rw [taken,bind_ok]
    simp only [uncurry_apply_pair,lift,bind_ok]
    rw [get,bind_ok,scale,bind_ok,charge,bind_ok]
    cases b with
    | false => exact ⟨u,s,l,f,paid,rfl,cap,grows,fun clean => (no rfl clean).elim⟩
    | true =>
      have progress := Rounds.paid charge positive
      obtain ⟨left,unread⟩ : ∃ left, budget.Meter.unread paid = .ok left := by
        unfold budget.Meter.unread
        dsimp only
        split <;> exact ⟨_,rfl⟩
      obtain ⟨seed,fresh⟩ : ∃ seed, Changes.new left = .ok seed := ⟨_,rfl⟩
      obtain ⟨v,t,e,d,step,more⟩ := work q s l f m start i u taken level get cost scale
        paid charge left unread seed fresh
      obtain ⟨b,charged,settled,same,no⟩ := SourceScheduledProcess.settle d paid
      simp only [uncurry_apply_pair,ite_true]
      rw [unread,bind_ok,fresh,bind_ok,step,bind_ok]
      simp only [uncurry_apply_pair]
      rw [settled,bind_ok]
      cases b with
      | false =>
        exact ⟨u,t,v,e,charged,rfl,same.cap.trans cap,by rw [same.count]; exact grows,
          fun clean => (no rfl clean).elim⟩
      | true =>
        obtain ⟨w,c,registered,z,wake,again⟩ := more charged settled
        have frame := same.trans (SourceScheduledProcess.subscribe registered)
        have before := progress.increases
        have within := progress.bounded
        obtain ⟨z',t',v',e',c',run,cap',grows',final⟩ :=
          ih (c.max_work.val - c.work.val) (by
            rw [frame.count,frame.cap,progress.fixed]
            omega) again rfl
        refine ⟨z',t',v',e',c',?_,cap'.trans (frame.cap.trans cap),
          (by rw [frame.count] at grows'; omega),final⟩
        simp only [uncurry_apply_pair,ite_true]
        rw [registered,bind_ok]
        simp only [uncurry_apply_pair]
        cases changed : d.changed
        · rw [changed] at wake
          cases Result.ok_injective wake
          exact run
        · rw [changed] at wake
          simp only [ite_true] at wake ⊢
          rw [wake,bind_ok]
          exact run

end RustM4.Configured
