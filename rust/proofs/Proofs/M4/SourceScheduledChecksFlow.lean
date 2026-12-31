import Proofs.M4.SourceScheduledChecksReads
import Proofs.M4.PublishMembers
import Proofs.M4.RowInputs

/-! The solver of the exposure flow, running or stopped. Every fact that
enters a table is paid by two units of storage, so no table outgrows its
index. The clock pays for each step, and a stopped clock ends the loops.
The stored slots, the levels and the row slots stay. -/

namespace RustM4.Configured.SourceScheduledChecks

open Aeneas Aeneas.Std Result katlang_kernel RustM2 Ownership Access
open SourceScheduledSettlement (returns finishes via push_runs pop_runs)

variable {g : graph.Graph} {s : scope.Scopes} {paths : Site} {f t : Access.Flow}

/-- What one clock call leaves. -/
structure Ticked (m u : budget.Meter) (paid : Bool) : Prop where
  flag : paid = true ↔ u.failure = none
  open' : paid = true → m.failure = none
  storage : u.storage = m.storage

/-- The work that the clock still grants. -/
def left (m : budget.Meter) : Nat := m.max_work.val - m.work.val

/-- The reads that the clock still grants. -/
def unread (m : budget.Meter) : Nat := m.max_reads.val - m.reads.val

private theorem flagged (u : budget.Meter) :
    core.option.Option.is_none u.failure = true ↔ u.failure = none := by
  cases u.failure <;> simp [core.option.Option.is_none]

theorem halted (m : budget.Meter) (why : budget.Stop) :
    ∃ u, budget.Meter.stop m why = .ok u ∧ u.failure ≠ none ∧ u.storage = m.storage ∧
      u.max_work = m.max_work ∧ u.work = m.work ∧ unread u = unread m := by
  rw [budget.Meter.stop]
  cases failed : m.failure <;> simp [failed,unread]

theorem spend_runs (m : budget.Meter) :
    budget.Meter.spend m 1#usize ⦃ paid u => Ticked m u paid ∧ left u ≤ left m ∧
      (paid = true → left u < left m) ∧ unread u = unread m ⦄ := by
  have one : (1#usize : Usize).val = 1 := rfl
  unfold budget.Meter.spend
  simp only [lift,bind_ok]
  split
  · obtain ⟨u,run,bad,same,most,used,seen⟩ := halted m (.Work m.max_work)
    rw [run]
    simp only [bind_ok]
    refine returns rfl ⟨⟨flagged u,fun yes => ((bad ((flagged u).mp yes)).elim),same⟩,
      by simp [left,most,used],fun yes => ((bad ((flagged u).mp yes)).elim),seen⟩
  · next free =>
    have fits : m.work.val + 1 ≤ m.max_work.val := by
      have := RustM3.sub_val m.max_work m.work
      have : ¬ (1#usize : Usize).val > (core.num.Usize.saturating_sub m.max_work m.work).val := by
        scalar_tac
      omega
    have top : m.max_work.val ≤ Usize.max := by scalar_tac
    have next : (core.num.Usize.saturating_add m.work 1#usize).val = m.work.val + 1 := by
      rw [RustM3.add_val _ _ (by omega)]
      rfl
    cases limit : m.cancel_at with
    | none =>
      simp only [bind_ok]
      refine returns rfl ⟨⟨flagged _,fun yes => (flagged _).mp yes,rfl⟩,?_,fun _ => ?_,rfl⟩ <;>
        simp only [left,next] <;> omega
    | some n =>
      dsimp only
      split
      · obtain ⟨u,run,bad,same,most,used,seen⟩ := halted
          {m with work := core.num.Usize.saturating_add m.work 1#usize} .Cancelled
        rw [limit] at run
        rw [run]
        simp only [bind_ok]
        refine returns rfl ⟨⟨flagged u,fun yes => ((bad ((flagged u).mp yes)).elim),same⟩,
          ?_,fun yes => ((bad ((flagged u).mp yes)).elim),seen⟩
        simp only [left,most,used,next]
        omega
      · simp only [bind_ok]
        refine returns rfl ⟨⟨flagged _,fun yes => (flagged _).mp yes,rfl⟩,?_,fun _ => ?_,rfl⟩ <;>
          simp only [left,next] <;> omega

theorem allocate_runs (m : budget.Meter) :
    budget.Meter.allocate m 2#usize ⦃ paid u => (paid = true ↔ u.failure = none) ∧
      (paid = true → u.storage.val = m.storage.val + 2 ∧ m.failure = none) ∧ left u = left m ∧ unread u = unread m ⦄ := by
  have two : (2#usize : Usize).val = 2 := rfl
  unfold budget.Meter.allocate
  simp only [lift,bind_ok]
  split
  · obtain ⟨u,run,bad,_,most,used,seen⟩ := halted m (.Storage m.max_storage)
    rw [run]
    simp only [bind_ok]
    exact returns rfl ⟨flagged u,fun yes => ((bad ((flagged u).mp yes)).elim),
      by simp [left,most,used],seen⟩
  · next free =>
    have fits : m.storage.val + 2 ≤ m.max_storage.val := by
      have := RustM3.sub_val m.max_storage m.storage
      have : ¬ (2#usize : Usize).val >
          (core.num.Usize.saturating_sub m.max_storage m.storage).val := by scalar_tac
      omega
    have top : m.max_storage.val ≤ Usize.max := by scalar_tac
    simp only [bind_ok]
    refine returns rfl ⟨flagged _,fun yes => ⟨?_,(flagged _).mp yes⟩,rfl,rfl⟩
    change (core.num.Usize.saturating_add m.storage 2#usize).val = _
    rw [RustM3.add_val _ _ (by omega)]
    rfl

/-- A flow whose handles are stored and whose tables are paid. Only a
running clock has to cover the whole table of accepted facts. -/
structure Flowing (g : graph.Graph) (s : scope.Scopes) (paths : Site) (f : Access.Flow) :
    Prop where
  tree : Tree f.levels paths
  links : f.levels.links.val = physical g s
  places : f.places.val.length = g.bodies.val.length
  slots : g.bodies.val.length ≤ f.sets.val.length
  located : ∀ w ∈ f.places.val, w.consult.val < f.sets.val.length ∧
    w.crossed.val < f.sets.val.length ∧ w.opened.val < f.sets.val.length
  filters : ∀ p ∈ f.sets.val, ValidFilter f.levels p.filter
  readers : ∀ p ∈ f.sets.val, ∀ j ∈ p.readers.val, j.val < f.sets.val.length
  rows : ∀ j ∈ f.row_slots.val, j.val < f.sets.val.length
  keys : Aligned f.distinct
  index : Aligned f.accepted
  needs : ∀ (i : Slot) p, f.sets.val[i.val]? = some p → p.needs.val.Nodup ∧
    p.needs.val.length ≤ f.accepted.entries.val.length ∧
      ∀ n ∈ p.needs.val, ∃ k, Known f.distinct n k ∧ Entry f.accepted i k ()
  numbered : ∀ a j, Known f.distinct a j → j.val < f.distinct.entries.val.length
  ticket : ∀ i k, Entry f.accepted i k () → k.val < f.distinct.entries.val.length
  count : f.distinct.entries.val.length ≤ f.accepted.entries.val.length
  small : f.accepted.entries.val.length < Usize.max
  charged : f.clock.failure = none → 2 * f.accepted.entries.val.length ≤ f.clock.storage.val
  work : SourceScheduledSettlement.Stack (fun x : Job => x.1.val < f.sets.val.length)
    f.accepted.entries.val.length f.work

/-- What the solver never changes. -/
structure Carries (f t : Access.Flow) : Prop where
  levels : t.levels = f.levels
  places : t.places = f.places
  slots : t.row_slots = f.row_slots
  size : t.sets.val.length = f.sets.val.length
  bundles : t.bundles = f.bundles
  joined : t.joined = f.joined
  spent : left t.clock ≤ left f.clock
  seen : unread t.clock ≤ unread f.clock
  readers : ∀ p ∈ t.sets.val, ∃ q ∈ f.sets.val, p.readers = q.readers

private theorem stays (f : Access.Flow) :
    ∀ p ∈ f.sets.val, ∃ q ∈ f.sets.val, p.readers = q.readers := fun p hit => ⟨p,hit,rfl⟩

theorem Carries.trans {u : Access.Flow} (a : Carries f t) (b : Carries t u) : Carries f u :=
  ⟨b.levels.trans a.levels,b.places.trans a.places,b.slots.trans a.slots,b.size.trans a.size,
    b.bundles.trans a.bundles,b.joined.trans a.joined,b.spent.trans a.spent,
    b.seen.trans a.seen,fun p hit => by
      obtain ⟨q,here,one⟩ := b.readers p hit
      obtain ⟨r,there,two⟩ := a.readers q here
      exact ⟨r,there,one.trans two⟩⟩

private theorem once {α : Type} {x : scope.Index α} (h : Aligned x) {i j v w}
    (one : Entry x i j v) (two : Entry x i j w) : v = w := by
  obtain ⟨o,_,exact'⟩ := indexed h i j
  exact Option.some.inj (((exact' v).mpr one).symm.trans ((exact' w).mpr two))

theorem Flowing.clocked (h : Flowing g s paths f) {m : budget.Meter}
    (same : m.storage = f.clock.storage) (back : m.failure = none → f.clock.failure = none) :
    Flowing g s paths {f with clock := m} := by
  have paid : m.failure = none → 2 * f.accepted.entries.val.length ≤ m.storage.val := by
    rw [same]
    exact fun clear => h.charged (back clear)
  exact {h with charged := paid}

theorem slot_runs {i : Slot} (low : i.val < f.sets.val.length) :
    exposure.Flow.set f i ⦃ p => f.sets.val[i.val]? = some p ⦄ := by
  refine returns (x := f.sets.val[i.val]) ?_ (List.getElem?_eq_getElem low)
  simp [exposure.Flow.set,fetch,List.getElem?_eq_getElem low]

private theorem key_runs (h : Flowing g s paths f) (n : Need) :
    exposure.settle.Flow.key f n ⦃ k u => ∃ v, u = {f with distinct := v} ∧ Aligned v ∧
      Known v n k ∧ (∀ a j, Known f.distinct a j → Known v a j) ∧
      (∀ a j, Known v a j → j.val < v.entries.val.length) ∧ (v.entries.val.length = f.distinct.entries.val.length ∨
        v.entries.val.length = f.distinct.entries.val.length + 1 ∧
          k.val = f.distinct.entries.val.length) ⦄ := by
  obtain ⟨o,run,exact'⟩ := indexed h.keys n.owner n.name
  unfold exposure.settle.Flow.key
  dsimp only
  rw [run,bind_ok]
  cases o with
  | some k =>
    have known := (exact' k).mp rfl
    exact returns rfl ⟨f.distinct,rfl,h.keys,known,fun _ _ old => old,h.numbered,.inl rfl⟩
  | none =>
    have room : f.distinct.entries.val.length < Usize.max := h.count.trans_lt h.small
    obtain ⟨fresh,v,add,ok,new,rest⟩ :=
      insert h.keys n.owner n.name (alloc.vec.Vec.len f.distinct.entries) room
    have fresh : fresh = true := new.mpr (by
      rintro ⟨y,old⟩
      cases (exact' y).mpr old)
    subst fresh
    simp only [↓reduceIte] at rest
    obtain ⟨size,entry⟩ := rest
    have len : (alloc.vec.Vec.len f.distinct.entries).val = f.distinct.entries.val.length := by simp
    refine returns (x := (alloc.vec.Vec.len f.distinct.entries,{f with distinct := v})) ?_
      ⟨v,rfl,ok,(entry ..).mpr (.inr ⟨rfl,rfl,rfl⟩),fun a j old => (entry ..).mpr (.inl old),?_,?_⟩
    · simp [scope.Index.len,add]
    · intro a j old
      rw [size,List.length_append,List.length_singleton]
      rcases (entry ..).mp old with old | ⟨_,_,rfl⟩
      · exact Nat.lt_succ_of_lt (h.numbered _ _ old)
      · rw [len]
        exact Nat.lt_succ_self _
    · exact .inr ⟨by simp [size],len⟩

private theorem pushed (h : Flowing g s paths f) {i : Slot} {p : Port}
    (read : f.sets.val[i.val]? = some p) {n : Need} {k : Usize} {v : scope.Index Usize}
    {a : scope.Index Unit} {m : budget.Meter} {w : walk.Pending Job} {ns : Vec Need}
    (keys : Aligned v) (known : Known v n k) (more : ∀ b j, Known f.distinct b j → Known v b j)
    (numbered : ∀ b j, Known v b j → j.val < v.entries.val.length)
    (wide : f.distinct.entries.val.length ≤ v.entries.val.length)
    (size : v.entries.val.length ≤ f.distinct.entries.val.length + 1)
    (index : Aligned a) (len : a.entries.val.length = f.accepted.entries.val.length + 1)
    (entry : ∀ x y z, Entry a x y z ↔ Entry f.accepted x y z ∨ (x = i ∧ y = k))
    (new : ¬Entry f.accepted i k ()) (small : a.entries.val.length < Usize.max)
    (eq : ns.val = p.needs.val ++ [n]) (paid : m.storage.val = f.clock.storage.val + 2)
    (clear : f.clock.failure = none)
    (work : SourceScheduledSettlement.Stack (fun x : Job => x.1.val < f.sets.val.length)
      a.entries.val.length w) :
    Flowing g s paths {f with
      sets := RustM3.write f.sets i {p with needs := ns}
      distinct := v, accepted := a, work := w, clock := m} := by
  have low := (List.getElem?_eq_some_iff.mp read).choose
  have mem := List.mem_of_getElem? read
  have sets : (RustM3.write f.sets i {p with needs := ns}).val =
      f.sets.val.set i.val {p with needs := ns} := RustM3.write_val ..
  have length : (RustM3.write f.sets i {p with needs := ns}).val.length =
      f.sets.val.length := by rw [sets,List.length_set]
  have inside : ∀ q ∈ (RustM3.write f.sets i {p with needs := ns}).val,
      ∃ r ∈ f.sets.val, q.filter = r.filter ∧ q.readers = r.readers := by
    intro q hit
    rw [sets] at hit
    rcases List.mem_or_eq_of_mem_set hit with old | rfl
    · exact ⟨q,old,rfl,rfl⟩
    · exact ⟨p,mem,rfl,rfl⟩
  constructor
  · exact h.tree
  · exact h.links
  · exact h.places
  · dsimp only; rw [length]; exact h.slots
  · dsimp only; rw [length]; exact h.located
  · intro q hit
    obtain ⟨r,old,same,_⟩ := inside q hit
    rw [same]
    exact h.filters r old
  · intro q hit
    obtain ⟨r,old,_,same⟩ := inside q hit
    dsimp only
    rw [same,length]
    exact h.readers r old
  · dsimp only; rw [length]; exact h.rows
  · exact keys
  · exact index
  · intro j q hit
    dsimp only at hit ⊢
    rw [sets] at hit
    by_cases here : i.val = j.val
    · cases (show i = j by scalar_tac)
      rw [List.getElem?_set_self low] at hit
      cases Option.some.inj hit
      obtain ⟨one,two,three⟩ := h.needs i p read
      dsimp only
      rw [eq,len]
      refine ⟨List.nodup_append.mpr ⟨one,by simp,?_⟩,by simp [two],?_⟩
      · intro x old y last
        cases List.mem_singleton.mp last
        rintro rfl
        obtain ⟨c,seen,held⟩ := three _ old
        cases once keys (more _ _ seen) known
        exact new held
      · intro x hit
        rcases List.mem_append.mp hit with old | last
        · obtain ⟨c,seen,held⟩ := three _ old
          exact ⟨c,more _ _ seen,(entry ..).mpr (.inl held)⟩
        · cases List.mem_singleton.mp last
          exact ⟨k,known,(entry ..).mpr (.inr ⟨rfl,rfl⟩)⟩
    · rw [List.getElem?_set_ne here] at hit
      obtain ⟨one,two,three⟩ := h.needs j q hit
      refine ⟨one,by omega,fun x old => ?_⟩
      obtain ⟨c,seen,held⟩ := three _ old
      exact ⟨c,more _ _ seen,(entry ..).mpr (.inl held)⟩
  · exact numbered
  · intro x j held
    rcases (entry ..).mp held with old | ⟨_,rfl⟩
    · exact (h.ticket _ _ old).trans_le wide
    · exact numbered _ _ known
  · dsimp only; have := h.count; omega
  · exact small
  · intro _
    dsimp only
    have := h.charged clear
    omega
  · dsimp only; rw [length]; exact work

/-- One fact enters one slot, unless the slot refuses it or has it. -/
theorem Flowing.include_runs (h : Flowing g s paths f)
    (room : f.accepted.entries.val.length + 1 < Usize.max)
    {i : Slot} (low : i.val < f.sets.val.length) (n : Need) :
    exposure.settle.Flow.include f i n ⦃ t => Flowing g s paths t ∧ Carries f t ∧
      t.accepted.entries.val.length ≤ f.accepted.entries.val.length + 1 ⦄ := by
  have still : Carries f f := ⟨rfl,rfl,rfl,rfl,rfl,rfl,le_rfl,le_rfl,stays _⟩
  unfold exposure.settle.Flow.include
  go slot_runs low as p read
  rw [accepts h.tree (h.filters p (List.mem_of_getElem? read)),bind_ok]
  cases pass : allowed paths f.levels p.filter n with
  | false => exact returns rfl ⟨h,still,Nat.le_succ _⟩
  | true =>
  simp only [↓reduceIte]
  obtain ⟨⟨k,u⟩,run,v,rfl,keys,known,more,numbered,size⟩ := finishes (key_runs h n)
  rw [run,bind_ok]
  simp only [uncurry_apply_pair]
  obtain ⟨fresh,a,add,index,new,rest⟩ := insert h.index i k () h.small
  rw [add,bind_ok]
  simp only [uncurry_apply_pair]
  cases fresh with
  | false =>
    simp only [Bool.false_eq_true,↓reduceIte] at rest ⊢
    subst a
    have old : Entry f.accepted i k () := by
      by_contra none_
      exact Bool.false_ne_true (new.mpr fun ⟨_,hit⟩ => none_ hit)
    have same : v.entries.val.length = f.distinct.entries.val.length := by
      rcases size with same | ⟨_,at_⟩
      · exact same
      · have := h.ticket _ _ old
        omega
    refine returns rfl ⟨?_,⟨rfl,rfl,rfl,rfl,rfl,rfl,le_rfl,le_rfl,stays _⟩,Nat.le_succ _⟩
    exact {h with
      keys := keys
      needs := fun j q hit => by
        obtain ⟨one,two,three⟩ := h.needs j q hit
        exact ⟨one,two,fun x mem => by
          obtain ⟨c,seen,held⟩ := three x mem
          exact ⟨c,more _ _ seen,held⟩⟩
      numbered := numbered
      ticket := fun x j held => (h.ticket x j held).trans_eq same.symm
      count := same.le.trans h.count }
  | true =>
    simp only [↓reduceIte] at rest ⊢
    obtain ⟨len,entry⟩ := rest
    have len : a.entries.val.length = f.accepted.entries.val.length + 1 := by simp [len]
    have absent : ¬Entry f.accepted i k () := fun hit => (new.mp rfl) ⟨_,hit⟩
    have small : a.entries.val.length < Usize.max := by omega
    obtain ⟨⟨yes,m⟩,run,ended,cost,same⟩ := finishes (allocate_runs f.clock)
    rw [run,bind_ok]
    simp only [uncurry_apply_pair]
    cases yes with
    | false =>
      simp only [Bool.false_eq_true,↓reduceIte]
      refine returns rfl ⟨?_,⟨rfl,rfl,rfl,rfl,rfl,rfl,same.1.le,same.2.le,stays _⟩,len.le⟩
      exact {h with
        keys := keys
        index := index
        needs := fun j q hit => by
          obtain ⟨one,two,three⟩ := h.needs j q hit
          exact ⟨one,by dsimp only; omega,fun x mem => by
            obtain ⟨c,seen,held⟩ := three x mem
            exact ⟨c,more _ _ seen,(entry ..).mpr (.inl held)⟩⟩
        numbered := numbered
        ticket := fun x j held => by
          rcases (entry ..).mp held with old | ⟨_,rfl,_⟩
          · have := h.ticket _ _ old
            dsimp only
            omega
          · exact numbered _ _ known
        count := by have := h.count; dsimp only; omega
        small := small
        charged := fun off => absurd (ended.mpr off) Bool.false_ne_true
        work := h.work.weaken (by dsimp only; omega) }
    | true =>
      simp only [↓reduceIte]
      have write : core.slice.Slice.get_mut (core.slice.index.SliceIndexUsizeSlice Port)
          f.sets.slice i = .ok (f.sets.val[i.val]?,f.sets.slice.set_opt i) := RustM3.update _ _
      obtain ⟨ns,push,eq⟩ := RustM2.push p.needs n
        ((h.needs i p read).2.1.trans_lt h.small)
      obtain ⟨w,task,stack⟩ := finishes (push_runs h.work h.small (y := (i,n)) low)
      refine returns (x := {f with
        sets := RustM3.write f.sets i {p with needs := ns}
        distinct := v, accepted := a, work := w, clock := m}) ?_
        ⟨pushed h read keys known more numbered (by omega) (by omega) index len (by simpa using entry) absent small
          eq (cost rfl).1 (cost rfl).2 (by rw [len]; exact stack),
        ⟨rfl,rfl,rfl,by simp [RustM3.write_val],rfl,rfl,same.1.le,same.2.le,fun q hit => by
          rw [RustM3.write_val] at hit
          rcases List.mem_or_eq_of_mem_set hit with old | rfl
          · exact ⟨q,old,rfl⟩
          · exact ⟨p,List.mem_of_getElem? read,rfl⟩⟩,len.le⟩
      simp [lift,alloc.vec.Vec.deref_mut,write,read,push,task,RustM3.write]

/-- Every reader of a slot is offered the fact. The clock pays for each. -/
private theorem spread_runs (from_ : Slot) (n : Need) (k : Nat) :
    ∀ (f : Access.Flow) (j : Usize), Flowing g s paths f → from_.val < f.sets.val.length →
      left f.clock < k →
        exposure.settle.Flow.propagate_loop f from_ n j ⦃ t => Flowing g s paths t ∧
          Carries f t ⦄ := by
  induction k with
  | zero => exact fun _ _ _ _ bound => absurd bound (Nat.not_lt_zero _)
  | succ k ih =>
    intro f j h low bound
    rw [exposure.settle.Flow.propagate_loop.eq_def]
    go slot_runs low as p read
    simp only [fetch,deref_val,bind_ok]
    cases next : p.readers.val[j.val]? with
    | none => exact returns rfl ⟨h,⟨rfl,rfl,rfl,rfl,rfl,rfl,le_rfl,le_rfl,stays _⟩⟩
    | some r =>
    dsimp only
    obtain ⟨⟨yes,m⟩,run,tick,less,strict,seen⟩ := finishes (spend_runs f.clock)
    rw [run,bind_ok]
    simp only [uncurry_apply_pair]
    have kept := h.clocked tick.storage fun off => tick.open' (tick.flag.mpr off)
    cases yes
    case false =>
      simp only [Bool.false_eq_true,↓reduceIte]
      exact returns rfl ⟨kept,⟨rfl,rfl,rfl,rfl,rfl,rfl,less,seen.le,stays _⟩⟩
    simp only [↓reduceIte]
    have here := h.readers p (List.mem_of_getElem? read) r (List.mem_of_getElem? next)
    have room : f.accepted.entries.val.length + 1 < Usize.max := by
      have paid := kept.charged (tick.flag.mp rfl)
      have cap : m.storage.val ≤ Usize.max := by scalar_tac
      have large := SourceScheduledSettlement.small_max
      dsimp only at paid
      omega
    go kept.include_runs room (i := r) here n as t ⟨good,same,_⟩
    simp only [lift,bind_ok]
    obtain ⟨u,last,fine,more⟩ := finishes (ih t _ good (by rw [same.size]; exact low) (by
      have one := same.spent
      have two := strict rfl
      dsimp only at one
      omega))
    refine returns last ⟨fine,?_⟩
    have first : Carries f {f with clock := m} := ⟨rfl,rfl,rfl,rfl,rfl,rfl,less,seen.le,stays _⟩
    exact first.trans (same.trans more)

private theorem settles (k : Nat) : ∀ f : Access.Flow, Flowing g s paths f →
    left f.clock < k → exposure.settle.Flow.solve_loop f ⦃ out => ∃ t, out = Access.fields t ∧
      Flowing g s paths t ∧ Carries f t ⦄ := by
  induction k with
  | zero => exact fun _ _ bound => absurd bound (Nat.not_lt_zero _)
  | succ k ih =>
    intro f h bound
    rw [exposure.settle.Flow.solve_loop.eq_def]
    obtain ⟨⟨o,w⟩,pop,stack,item⟩ := finishes (pop_runs h.work)
    rw [pop,bind_ok]
    simp only [uncurry_apply_pair]
    have kept : Flowing g s paths {f with work := w} := {h with work := stack}
    cases o with
    | none => exact returns rfl ⟨_,rfl,kept,⟨rfl,rfl,rfl,rfl,rfl,rfl,le_rfl,le_rfl,stays _⟩⟩
    | some job =>
    obtain ⟨from_,n⟩ := job
    obtain ⟨low,_⟩ := item _ rfl
    simp only [uncurry_apply_pair]
    obtain ⟨⟨yes,m⟩,run,tick,less,strict,seen⟩ := finishes (spend_runs f.clock)
    rw [run,bind_ok]
    simp only [uncurry_apply_pair]
    have ready := kept.clocked tick.storage fun off => tick.open' (tick.flag.mpr off)
    cases yes
    case false =>
      simp only [Bool.false_eq_true,↓reduceIte]
      exact returns rfl ⟨_,rfl,ready,⟨rfl,rfl,rfl,rfl,rfl,rfl,less,seen.le,stays _⟩⟩
    simp only [↓reduceIte,exposure.settle.Flow.propagate]
    go spread_runs from_ n _ _ 0#usize ready low (Nat.lt_succ_self _) as t ⟨good,same⟩
    obtain ⟨u,last,z,eq,fine,more⟩ := finishes (ih t good (by
      have one := same.spent
      have two := strict rfl
      dsimp only at one
      omega))
    refine returns last ⟨z,eq,fine,?_⟩
    have first : Carries f {f with work := w, clock := m} := ⟨rfl,rfl,rfl,rfl,rfl,rfl,less,seen.le,stays _⟩
    exact first.trans (same.trans more)

/-- The solver returns, whether it settles the flow or its clock stops. -/
theorem Flowing.solve_runs (h : Flowing g s paths f) :
    exposure.settle.Flow.solve f ⦃ t => Flowing g s paths t ∧ Carries f t ⦄ := by
  obtain ⟨_,run,t,rfl,good,same⟩ := finishes (settles _ f h (Nat.lt_succ_self _))
  exact returns (by simp [exposure.settle.Flow.solve,run,Access.fields]) ⟨good,same⟩

end RustM4.Configured.SourceScheduledChecks
