import Relations.M4.Closure
import Proofs.M4.Filters
import Proofs.M4.Index
import Proofs.M4.Stack

namespace RustM4.Access

open Aeneas.Std katlang_kernel Ownership RustM2

variable {d : Network} {i j : Slot} {n : Need} {f g : Flow} {xs ys : List Job}

theorem Reaches.key (valid : Routed d) (h : Reaches d i n) : ∃ k, Known d.keys n k := by
  induction h with
  | seed held => exact valid.keysOf _ _ held
  | transfer _ _ _ ih => exact ih

theorem Reaches.bound (valid : Routed d) (h : Reaches d i n) : i.val < d.ports.length := by
  cases h with
  | seed held =>
    obtain ⟨_,read,_⟩ := held
    exact (List.getElem?_eq_some_iff.mp read).choose
  | transfer _ edge _ => exact valid.readers _ _ edge

structure Tables (d : Network) (f : Flow) : Prop where
  links : f.levels = d.levels
  rows : f.row_slots.val = d.rows
  distinct : f.distinct = d.keys
  keys : Aligned f.distinct
  index : Aligned f.accepted
  address : ∀ i : Slot, ∀ p, d.ports[i.val]? = some p →
    ∃ q, f.sets.val[i.val]? = some q ∧ q.filter = p.filter ∧ q.readers = p.readers
  counts : ∀ i : Slot, ∀ q, f.sets.val[i.val]? = some q →
    q.needs.val.Nodup ∧ q.needs.val.length ≤ f.accepted.entries.val.length
  stored : ∀ i n k, Known d.keys n k →
    (Entry f.accepted i k () ↔ Holds f.sets.val i n)
  sound : ∀ i n, Holds f.sets.val i n → Reaches d i n
  fit : 2 * f.accepted.entries.val.length ≤ f.clock.storage.val
  storage : 2 * f.accepted.entries.val.length ≤ f.clock.max_storage.val

/-- Each accepted pair is billed two units. Neither the stored pair
count nor the length of the pending list can fill a machine word,
including at the largest representable storage limit. -/
theorem two_units {n : Nat} {amount : Usize} (paid : 2 * n ≤ amount.val) :
    n < Usize.max := by
  have bound : amount.val ≤ Usize.max := by
    simp only [Usize.max,Usize.numBits]
    exact Nat.le_sub_one_of_lt amount.hBounds
  have := RustM2.room
  omega

theorem Tables.table_room (h : Tables d f) : f.accepted.entries.val.length < Usize.max :=
  two_units h.fit

/-- A positive charge fails even if the caller's initial storage
already exceeds the cap. The subtraction saturates at zero. -/
theorem no_pair {m : budget.Meter} (clean : m.failure = none)
    (exceeds : m.max_storage.val < m.storage.val + (2#usize).val) :
    budget.Meter.allocate m 2#usize =
      .ok (false,{m with failure := some (.Storage m.max_storage)}) := by
  have test : m.max_storage.val ≤ 1 + m.storage.val := by
    simp at exceeds
    omega
  simp [budget.Meter.allocate,lift,RustM3.sub_val,test,budget.Meter.stop,clean,
    core.option.Option.is_none]

structure Current (d : Network) (f : Flow) (xs : List Job) : Prop extends Tables d f where
  stack : Stack f.work xs
  length : 2 * xs.length ≤ f.clock.storage.val
  tasks : ∀ i n, (i,n) ∈ xs → Holds f.sets.val i n

theorem Current.task_room (h : Current d f xs) : xs.length < Usize.max := two_units h.length

def ClosedAt (d : Network) (f : Flow) (i : Slot) (n : Need) : Prop :=
  ∀ j, Reads d i j → Permitted d j n → Holds f.sets.val j n

structure Frontier (d : Network) (f : Flow) (xs : List Job) : Prop extends Current d f xs where
  initial : ∀ i n, Holds d.ports i n → Holds f.sets.val i n
  pending : ∀ i n, Holds f.sets.val i n → (i,n) ∈ xs ∨ ClosedAt d f i n

theorem Frontier.fixed (ready : Frontier d f []) : Fixed d f := by
  intro i n
  refine ⟨ready.sound i n,?_⟩
  intro h
  induction h with
  | seed hold => exact ready.initial _ _ hold
  | transfer _ route allow ih =>
    exact ((ready.pending _ _ ih).resolve_left (by simp)) _ route allow

structure Adds (f : Flow) (xs : List Job) (g : Flow) (ys : List Job) : Prop where
  holds : ∀ i n, Holds f.sets.val i n → Holds g.sets.val i n
  waiting : ∀ i n, (i,n) ∈ xs → (i,n) ∈ ys
  more : ∀ i n, Holds g.sets.val i n → Holds f.sets.val i n ∨ (i,n) ∈ ys
  time : f.clock.work.val ≤ g.clock.work.val
  bound : f.clock.max_work = g.clock.max_work

theorem Adds.refl (f : Flow) (xs : List Job) : Adds f xs f xs :=
  ⟨fun _ _ h => h,fun _ _ h => h,fun _ _ h => .inl h,le_rfl,rfl⟩

theorem Adds.trans {h : Flow} {zs} (a : Adds f xs g ys) (b : Adds g ys h zs) : Adds f xs h zs := by
  refine ⟨fun i n h => b.holds i n (a.holds i n h),
    fun i n h => b.waiting i n (a.waiting i n h),?_,a.time.trans b.time,a.bound.trans b.bound⟩
  intro i n hit
  rcases b.more i n hit with held|later
  · exact (a.more i n held).imp_right (b.waiting i n)
  exact .inr later

theorem at_slot {q : Port} (read : f.sets.val[i.val]? = some q) :
    exposure.Flow.set f i = .ok q := by simp [exposure.Flow.set,fetch,read]

theorem present {q : Port} (read : f.sets.val[i.val]? = some q) :
    Holds f.sets.val i n ↔ n ∈ q.needs.val := by simp [Holds,read]

theorem key_of (valid : Tables d f) {k : Usize} (known : Known d.keys n k) :
    exposure.settle.Flow.key f n = .ok (k,f) := by
  obtain ⟨o,run,eq⟩ := indexed valid.keys n.owner n.name
  rw [valid.distinct] at eq
  rw [(eq k).mpr known] at run
  simp [exposure.settle.Flow.key,run]

end RustM4.Access
