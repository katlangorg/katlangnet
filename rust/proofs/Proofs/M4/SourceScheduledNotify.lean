import Proofs.M4.HostMeter
import Proofs.M4.Index
import Proofs.M4.Meter

/-! Notification after a funded visit. Every new listener has a new
registered key, so the paid storage bounds the index and each row of
readers. Raising a flag and adding an entry happen together, which
fixes the sum of the entries and the lowered flags. -/

namespace RustM4.Configured

open Aeneas.Std katlang_kernel RustM2 Ownership
open katlang_kernel.«structure».solve

namespace SourceScheduledNotify

variable {q : Queue} {s : scope.Scopes} {i : graph.Instance}

/-- The lookup answers for every stored level. A body that an earlier
operation settled has no place in this one. -/
private theorem placed (valid : i.val < s.levels.val.length) :
    ∃ o, scope.Scopes.place s i = .ok o := by
  unfold scope.Scopes.place
  simp only [scope.Scopes.level,fetch,deref_val,List.getElem?_eq_getElem valid,bind_ok,lift]
  split <;> exact ⟨_,rfl⟩

private theorem restored {α : Type} {v : Vec α} {k : Usize} {x : α}
    (read : v.val[k.val]? = some x) : RustM3.write v k x = v := by
  obtain ⟨low,rfl⟩ := List.getElem?_eq_some_iff.mp read
  exact alloc.vec.Vec.ext _ _ (by rw [RustM3.write_val,List.set_getElem_self])

/-- Four more units are added exactly, or the refusal is recorded. -/
private theorem charge {m : budget.Meter} (clean : m.failure = none) :
    ∃ b n f, budget.Meter.allocate m 4#usize =
        .ok (b,{m with storage := n, failure := f}) ∧ m.storage.val ≤ n.val ∧
      if b then f = none ∧ n.val = m.storage.val + 4 else f ≠ none := by
  by_cases room : m.storage.val + 4 ≤ m.max_storage.val
  · obtain ⟨t,run,pure,cost,_,same⟩ := Resources.fits (amount := 4#usize) clean room
    change t.storage.val = m.storage.val + 4 at cost
    exact ⟨true,t.storage,t.failure,by rw [run,same],by omega,pure,cost⟩
  have over : m.max_storage.val - m.storage.val < 4 := by omega
  exact ⟨false,m.storage,some (.Storage m.max_storage),
    by simp [budget.Meter.allocate,lift,RustM3.sub_val,over,budget.Meter.stop,clean,
      core.option.Option.is_none],le_rfl,by simp⟩

/-- No row outgrows the table of registered keys. -/
private def Rows (s : scope.Scopes) (ls : Vec (Vec graph.Instance)) (t : scope.Index Unit) :
    Prop :=
  ∀ row ∈ ls.val, row.val.length ≤ t.entries.val.length ∧
    ∀ a ∈ row.val, a.val < s.levels.val.length

private theorem Rows.append {ls : Vec (Vec graph.Instance)} {t u : scope.Index Unit}
    {k : Usize} {list : Vec graph.Instance} (rows : Rows s ls t)
    (valid : i.val < s.levels.val.length)
    (size : u.entries.val.length = t.entries.val.length + 1)
    (low : k.val < ls.val.length) (add : list.val = ls.val[k.val].val ++ [i]) :
    Rows s (RustM3.write ls k list) u := by
  intro row mem
  rw [RustM3.write_val] at mem
  rcases List.mem_or_eq_of_mem_set mem with mem|rfl
  · exact ⟨(rows row mem).1.trans (by omega),(rows row mem).2⟩
  have old := rows _ (List.getElem_mem low)
  refine ⟨by simp [add,size,old.1],fun a mem => ?_⟩
  rw [add,List.mem_append,List.mem_singleton] at mem
  rcases mem with mem|rfl
  · exact old.2 a mem
  · exact valid

private theorem registrations (valid : i.val < s.levels.val.length)
    {deps : List graph.Instance} :
    ∀ {it : Iter graph.Instance} {q : Queue} {m : budget.Meter}, Rest it deps →
      (∀ a ∈ deps, a.val < s.levels.val.length) →
      (∀ a ∈ deps, a ≠ i → ∀ k, scope.Scopes.place s a = .ok (some k) →
        k.val < q.listeners.val.length) →
      Rows s q.listeners q.registered → Aligned q.registered →
      4 * q.registered.entries.val.length ≤ m.storage.val → m.failure = none →
      ∃ ls u n f, Queue.subscribe_loop it q s i m =
          .ok ({q with listeners := ls, registered := u},{m with storage := n, failure := f}) ∧
        m.storage.val ≤ n.val ∧ ls.val.length = q.listeners.val.length ∧ Aligned u ∧
        Rows s ls u ∧ (f = none → 4 * u.entries.val.length ≤ n.val) := by
  induction deps with
  | nil =>
    intro it q m tail _ _ rows keys paid _
    rw [Queue.subscribe_loop,exhausted tail,bind_ok]
    exact ⟨q.listeners,q.registered,m.storage,m.failure,rfl,le_rfl,rfl,keys,rows,fun _ => paid⟩
  | cons a deps ih =>
    intro it q m tail read slots rows keys paid clean
    obtain ⟨next,step,rest⟩ := more tail
    have later := fun b h => read b (List.mem_cons_of_mem a h)
    have places := fun b h => slots b (List.mem_cons_of_mem a h)
    have skip := ih rest later places rows keys paid clean
    rw [Queue.subscribe_loop,step,bind_ok]
    simp only [uncurry_apply_pair]
    split
    next different =>
      obtain ⟨o,found⟩ := placed (read a List.mem_cons_self)
      rw [found,bind_ok]
      cases o with
      | none => exact skip
      | some k =>
        have fits := HostRules.storage_bound m
        have space := RustM2.room
        obtain ⟨fresh,u,insert,sorted,_,grown⟩ := Ownership.insert keys a i () (by omega)
        dsimp only
        rw [insert,bind_ok]
        simp only [uncurry_apply_pair]
        cases fresh with
        | false =>
          subst grown
          exact skip
        | true =>
          have low := slots a List.mem_cons_self (by simpa using different) k found
          have old := List.getElem?_eq_getElem low
          have edit : core.slice.Slice.get_mut (core.slice.index.SliceIndexUsizeSlice
              (Vec graph.Instance)) q.listeners.slice k =
              .ok (q.listeners.val[k.val]?,q.listeners.slice.set_opt k) := RustM3.update _ _
          have size : u.entries.val.length = q.registered.entries.val.length + 1 := by
            simp [grown.1]
          obtain ⟨b,n,f,pay,more,result⟩ := charge clean
          simp only [ite_true,lift,alloc.vec.Vec.deref_mut,bind_ok,uncurry_apply_pair,edit,old,
            pay]
          cases b with
          | false =>
            have back : (⟨q.listeners.slice.set_opt k (some q.listeners.val[k.val])⟩ :
                Vec (Vec graph.Instance)) = q.listeners := restored old
            simp only [Bool.false_eq_true,ite_false,back]
            exact ⟨q.listeners,u,n,f,rfl,more,rfl,sorted,
              fun row mem => ⟨(rows row mem).1.trans (by omega),(rows row mem).2⟩,
              fun clear => (result clear).elim⟩
          | true =>
            obtain ⟨clear,cost⟩ := result
            have short := (rows _ (List.getElem_mem low)).1
            obtain ⟨list,push,add⟩ := RustM2.push q.listeners.val[k.val] i (by omega)
            simp only [ite_true,push,bind_ok]
            have same : (RustM3.write q.listeners k list).val.length =
                q.listeners.val.length := by simp [RustM3.write_val]
            obtain ⟨ls,t,n',f',run,grow,length,good⟩ := ih
              (q := {q with listeners := RustM3.write q.listeners k list, registered := u})
              (m := {m with storage := n, failure := f}) rest later
              (by simpa only [same] using places) (rows.append valid size low add) sorted
              (by change 4 * u.entries.val.length ≤ n.val; omega) clear
            exact ⟨ls,t,n',f',run,more.trans grow,length.trans same,good⟩
    next => exact skip

/-- Each raised flag gives exactly one entry. -/
private structure Woken (s : scope.Scopes) (q : Queue) (v : Vec graph.Instance)
    (w : Vec Bool) : Prop where
  size : w.val.length = q.waiting.val.length
  stored : ∀ a ∈ v.val, a.val < s.levels.val.length
  space : v.val.length + w.val.count false =
    q.entries.val.length + q.waiting.val.count false

private theorem scheduled (valid : i.val < s.levels.val.length)
    (read : ∀ a ∈ q.entries.val, a.val < s.levels.val.length)
    (room : q.entries.val.length + q.waiting.val.count false ≤ Usize.max) :
    ∃ v w, Queue.schedule q s i = .ok {q with entries := v, waiting := w} ∧
      Woken s q v w := by
  have idle : Woken s q q.entries q.waiting := ⟨rfl,read,rfl⟩
  obtain ⟨o,found⟩ := placed valid
  unfold Queue.schedule
  rw [found,bind_ok]
  cases o with
  | none => exact ⟨_,_,rfl,idle⟩
  | some k =>
    have edit : core.slice.Slice.get_mut (core.slice.index.SliceIndexUsizeSlice Bool)
        q.waiting.slice k = .ok (q.waiting.val[k.val]?,q.waiting.slice.set_opt k) :=
      RustM3.update _ _
    simp only [lift,alloc.vec.Vec.deref_mut,bind_ok,uncurry_apply_pair,edit]
    cases flag : q.waiting.val[k.val]? with
    | none =>
      simp only [RustM3.Slots.untouched]
      exact ⟨_,_,rfl,idle⟩
    | some b =>
      cases b with
      | true =>
        have back : (⟨q.waiting.slice.set_opt k (some true)⟩ : Vec Bool) = q.waiting :=
          restored flag
        simp only [ite_true,back]
        exact ⟨_,_,rfl,idle⟩
      | false =>
        obtain ⟨low,down⟩ := List.getElem?_eq_some_iff.mp flag
        have lowered : 0 < q.waiting.val.count false :=
          List.count_pos_iff.mpr (down ▸ List.getElem_mem low)
        obtain ⟨v,push,add⟩ := RustM2.push q.entries i (by omega)
        simp only [Bool.false_eq_true,ite_false,push,bind_ok]
        refine ⟨v,RustM3.write q.waiting k true,rfl,by simp [RustM3.write_val],fun a mem => ?_,?_⟩
        · rw [add,List.mem_append,List.mem_singleton] at mem
          rcases mem with mem|rfl
          · exact read a mem
          · exact valid
        · rw [add,RustM3.write_val,List.count_set low,down]
          simp
          omega

/-- An index below the length of a row leaves room for the next one. -/
private theorem readers (k : Usize) (n : Nat) : ∀ {j : Usize} {q : Queue},
    Usize.max - j.val = n → (∀ a ∈ q.entries.val, a.val < s.levels.val.length) →
    (∀ row ∈ q.listeners.val, ∀ a ∈ row.val, a.val < s.levels.val.length) →
    q.entries.val.length + q.waiting.val.count false ≤ Usize.max →
    ∃ v w, Queue.changed_loop q s k j = .ok (v,w,q.cursor,q.listeners,q.registered) ∧
      Woken s q v w := by
  induction n using Nat.strong_induction_on with
  | _ n ih =>
    intro j q left read rows room
    rw [Queue.changed_loop]
    simp only [fetch,deref_val,bind_ok]
    cases row : q.listeners.val[k.val]? with
    | none => exact ⟨_,_,rfl,rfl,read,rfl⟩
    | some list =>
      simp only
      cases reader : list.val[j.val]? with
      | none => exact ⟨_,_,rfl,rfl,read,rfl⟩
      | some a =>
        have low := (List.getElem?_eq_some_iff.mp reader).choose
        have size := list.property
        have valid := rows list (List.mem_of_getElem? row) a (List.mem_of_getElem? reader)
        obtain ⟨v,w,call,first⟩ := scheduled valid read room
        have next : (core.num.Usize.saturating_add j 1#usize).val = j.val + 1 :=
          RustM3.add_val j 1#usize (by change j.val + 1 ≤ _; omega)
        simp only [call,bind_ok,lift]
        obtain ⟨x,y,run,rest⟩ := ih (Usize.max - (j.val + 1)) (by omega) (by rw [next])
          (q := {q with entries := v, waiting := w}) first.stored rows
          (first.space.trans_le room)
        exact ⟨x,y,run,rest.size.trans first.size,rest.stored,rest.space.trans first.space⟩

end SourceScheduledNotify

open SourceScheduledNotify

/-- Subscribing always returns. A key stays unpaid only when the
allocation was refused, and the meter then holds the failure. -/
theorem source_scheduled_subscribe {q : Queue} {s : scope.Scopes} {i : graph.Instance}
    {d : Changes} {m : budget.Meter}
    (valid : i.val < s.levels.val.length)
    (read : ∀ a ∈ d.dependencies.val, a.val < s.levels.val.length)
    (slots : ∀ a ∈ d.dependencies.val, a ≠ i →
      ∀ k, scope.Scopes.place s a = .ok (some k) → k.val < q.listeners.val.length)
    (rows : ∀ row ∈ q.listeners.val, row.val.length ≤ q.registered.entries.val.length ∧
      ∀ a ∈ row.val, a.val < s.levels.val.length)
    (keys : Aligned q.registered)
    (paid : 4 * q.registered.entries.val.length ≤ m.storage.val)
    (clean : m.failure = none) :
    ∃ w c, Queue.subscribe q s i d m = .ok (w,c) ∧
      c.max_work = m.max_work ∧ c.work = m.work ∧ c.max_storage = m.max_storage ∧
      m.storage.val ≤ c.storage.val ∧
      w.entries = q.entries ∧ w.cursor = q.cursor ∧ w.waiting = q.waiting ∧
      w.listeners.val.length = q.listeners.val.length ∧ Aligned w.registered ∧
      (∀ row ∈ w.listeners.val, row.val.length ≤ w.registered.entries.val.length ∧
        ∀ a ∈ row.val, a.val < s.levels.val.length) ∧
      (c.failure = none → 4 * w.registered.entries.val.length ≤ c.storage.val) := by
  obtain ⟨ls,u,n,f,run,grow,length,good⟩ := registrations valid
    (it := ⟨alloc.vec.Vec.deref d.dependencies,0⟩) (by simp [Rest]) read slots rows keys paid clean
  unfold Queue.subscribe
  simp only [core.slice.Slice.iter,bind_ok]
  exact ⟨_,_,run,rfl,rfl,rfl,grow,rfl,rfl,rfl,length,good⟩

/-- Waking a body and its readers always returns. Every new entry uses
up one lowered flag, so a missing slot or a repeated reader adds none. -/
theorem source_scheduled_changed {q : Queue} {s : scope.Scopes} {i : graph.Instance}
    (valid : i.val < s.levels.val.length)
    (read : ∀ a ∈ q.entries.val, a.val < s.levels.val.length)
    (rows : ∀ row ∈ q.listeners.val, ∀ a ∈ row.val, a.val < s.levels.val.length)
    (room : q.entries.val.length + q.waiting.val.count false ≤ Usize.max) :
    ∃ z, Queue.changed q s i = .ok z ∧ z.cursor = q.cursor ∧
      z.waiting.val.length = q.waiting.val.length ∧ z.listeners = q.listeners ∧
      z.registered = q.registered ∧
      (∀ a ∈ z.entries.val, a.val < s.levels.val.length) ∧
      z.entries.val.length + z.waiting.val.count false =
        q.entries.val.length + q.waiting.val.count false := by
  obtain ⟨v,w,call,first⟩ := scheduled valid read room
  obtain ⟨o,found⟩ := placed valid
  unfold Queue.changed
  rw [call,bind_ok,found,bind_ok]
  cases o with
  | none => exact ⟨_,rfl,rfl,first.size,rfl,rfl,first.stored,first.space⟩
  | some k =>
    obtain ⟨x,y,run,rest⟩ := readers k _ (j := 0#usize) (q := {q with entries := v, waiting := w})
      rfl first.stored rows (first.space.trans_le room)
    dsimp only
    rw [run,bind_ok]
    exact ⟨_,rfl,rfl,rest.size.trans first.size,rfl,rfl,rest.stored,rest.space.trans first.space⟩

end RustM4.Configured
