import Proofs.M4.SourceScheduledChecksFlow
import Proofs.M4.ChildOrder

/-! The flow while the reads are collected. An edge, a slot and a shared
bundle are pushed without a charge. So the tables are counted here: `n`
bounds each of them even when the whole clock is spent, and a paid step
leaves 4096 free entries. -/

namespace RustM4.Configured.SourceScheduledChecks

open Aeneas Aeneas.Std Result katlang_kernel RustM2 Ownership Access
open SourceScheduledSettlement (returns finishes via push_runs pop_runs)

variable {g : graph.Graph} {s : scope.Scopes} {paths : Site} {f t u : Access.Flow} {c n k : Nat}

/-- Every table that grows without a charge holds at most `k` entries. -/
structure Low (f : Access.Flow) (k : Nat) : Prop where
  sets : f.sets.val.length ≤ k
  readers : ∀ p ∈ f.sets.val, p.readers.val.length ≤ k
  slots : f.row_slots.val.length ≤ k
  bundles : f.bundles.entries.val.length ≤ k
  joined : f.joined.entries.val.length ≤ k
  accepted : f.accepted.entries.val.length ≤ k

/-- The entries that the rest of the clock can still pay for. -/
def due (m : budget.Meter) : Nat := 4096 * (left m + unread m)

/-- A flow whose tables stay below `n` when the whole clock is spent. -/
structure Grows (g : graph.Graph) (s : scope.Scopes) (paths : Site) (c : Nat) (f : Access.Flow)
    (n : Nat) : Prop extends Flowing g s paths f where
  shared : Aligned f.bundles
  known : ∀ i j v, Entry f.bundles i j v → v.val < f.sets.val.length
  joint : Aligned f.joined
  low : ∃ k, Low f k ∧ k + due f.clock ≤ n
  cap : left f.clock ≤ c

/-- A later clock of the same run. -/
structure Later (m u : budget.Meter) : Prop where
  back : u.failure = none → m.failure = none
  storage : m.storage.val ≤ u.storage.val
  left : left u ≤ left m
  unread : unread u ≤ unread m

theorem Later.refl (m : budget.Meter) : Later m m := ⟨id,le_rfl,le_rfl,le_rfl⟩

theorem Later.trans {m u w : budget.Meter} (a : Later m u) (b : Later u w) : Later m w :=
  ⟨a.back ∘ b.back,a.storage.trans b.storage,b.left.trans a.left,b.unread.trans a.unread⟩

/-- The flow after a call that adds at most `n` entries. -/
structure After (g : graph.Graph) (s : scope.Scopes) (paths : Site) (c : Nat) (f : Access.Flow)
    (n : Nat) (t : Access.Flow) : Prop where
  flow : Grows g s paths c t n
  size : f.sets.val.length ≤ t.sets.val.length
  spent : left t.clock ≤ left f.clock
  seen : unread t.clock ≤ unread f.clock

theorem Low.weaken (h : Low f k) (le : k ≤ n) : Low f n :=
  ⟨h.sets.trans le,fun p hit => (h.readers p hit).trans le,h.slots.trans le,h.bundles.trans le,
    h.joined.trans le,h.accepted.trans le⟩

theorem Grows.weaken {m : Nat} (h : Grows g s paths c f n) (le : n ≤ m) :
    Grows g s paths c f m := by
  obtain ⟨k,low,fits⟩ := h.low
  exact {h with low := ⟨k,low,fits.trans le⟩}

theorem Grows.still (h : Grows g s paths c f n) : After g s paths c f n f :=
  ⟨h,le_rfl,le_rfl,le_rfl⟩

theorem After.weaken {m : Nat} (h : After g s paths c f n t) (le : n ≤ m) :
    After g s paths c f m t := ⟨h.flow.weaken le,h.size,h.spent,h.seen⟩

theorem After.then {m : Nat} (a : After g s paths c f n t) (b : After g s paths c t m u) :
    After g s paths c f m u :=
  ⟨b.flow,a.size.trans b.size,b.spent.trans a.spent,b.seen.trans a.seen⟩

theorem Grows.later (h : Grows g s paths c f n) {m : budget.Meter} (l : Later f.clock m) :
    After g s paths c f n {f with clock := m} := by
  obtain ⟨k,low,fits⟩ := h.low
  have paid : m.failure = none → 2 * f.accepted.entries.val.length ≤ m.storage.val :=
    fun clear => (h.charged (l.back clear)).trans l.storage
  have less := l.left
  have fewer := l.unread
  refine ⟨{h with
    charged := paid
    low := ⟨k,⟨low.sets,low.readers,low.slots,low.bundles,low.joined,low.accepted⟩,?_⟩
    cap := less.trans h.cap},le_rfl,less,fewer⟩
  unfold due at *
  dsimp only
  omega

/-- A paid step has 4096 entries to spend. -/
theorem Grows.paid (h : Grows g s paths c f n) {m : budget.Meter} (l : Later f.clock m)
    (strict : left m + unread m < left f.clock + unread f.clock) :
    ∃ j, j + 4096 ≤ n ∧ After g s paths c f j {f with clock := m} := by
  obtain ⟨k,low,fits⟩ := h.low
  have free : k + due m + 4096 ≤ n := by unfold due at *; omega
  obtain ⟨j,eq⟩ : ∃ j, j + 4096 = n := ⟨n-4096,by omega⟩
  refine ⟨j,eq.le,?_⟩
  have next := (h.later l).flow
  exact ⟨{next with low := ⟨k,⟨low.sets,low.readers,low.slots,low.bundles,low.joined,low.accepted⟩,
    by dsimp only; omega⟩},le_rfl,l.left,l.unread⟩

theorem Grows.spend_runs (h : Grows g s paths c f n) :
    budget.Meter.spend f.clock 1#usize ⦃ paid u => After g s paths c f n {f with clock := u} ∧
      (paid = true → u.failure = none ∧ left u < left f.clock ∧
        ∃ j, j + 4096 ≤ n ∧ After g s paths c f j {f with clock := u}) ⦄ := by
  obtain ⟨⟨yes,m⟩,run,tick,less,strict,seen⟩ :=
    finishes (SourceScheduledChecks.spend_runs f.clock)
  have l : Later f.clock m := ⟨fun off => tick.open' (tick.flag.mpr off),
    by rw [tick.storage],less,seen.le⟩
  refine returns run ⟨h.later l,fun ok => ⟨tick.flag.mp ok,strict ok,h.paid l ?_⟩⟩
  have := strict ok
  omega

theorem read_runs (m : budget.Meter) (a : Usize) :
    budget.Meter.read m a ⦃ paid u => (paid = true ↔ u.failure = none) ∧ Later m u ∧
      (paid = true → unread u + a.val ≤ unread m) ⦄ := by
  have flag (u : budget.Meter) : core.option.Option.is_none u.failure = true ↔ u.failure = none := by
    cases u.failure <;> simp [core.option.Option.is_none]
  unfold budget.Meter.read
  simp only [lift,bind_ok]
  split
  · obtain ⟨u,run,bad,same,most,used,seen⟩ := halted m (.Reads m.max_reads)
    rw [run]
    simp only [bind_ok]
    exact returns rfl ⟨flag u,⟨fun off => (bad off).elim,by rw [same],by simp [left,most,used],
      seen.le⟩,fun yes => (bad ((flag u).mp yes)).elim⟩
  · next free =>
    have fits : m.reads.val + a.val ≤ m.max_reads.val ∨ a.val = 0 := by
      have := RustM3.sub_val m.max_reads m.reads
      have : ¬ a.val > (core.num.Usize.saturating_sub m.max_reads m.reads).val := by scalar_tac
      omega
    have top : m.max_reads.val ≤ Usize.max := by scalar_tac
    have most : m.reads.val ≤ Usize.max := by scalar_tac
    have next : (core.num.Usize.saturating_add m.reads a).val = m.reads.val + a.val :=
      RustM3.add_val _ _ (by omega)
    simp only [bind_ok]
    refine returns rfl ⟨flag _,⟨id,le_rfl,le_rfl,?_⟩,fun _ => ?_⟩ <;>
      simp only [unread,next] <;> omega

theorem Grows.read_runs (h : Grows g s paths c f n) :
    budget.Meter.read f.clock 1#usize ⦃ paid u => After g s paths c f n {f with clock := u} ∧
      (paid = true → u.failure = none ∧ unread u < unread f.clock ∧
        ∃ j, j + 4096 ≤ n ∧ After g s paths c f j {f with clock := u}) ⦄ := by
  obtain ⟨⟨yes,m⟩,run,flag,l,strict⟩ :=
    finishes (SourceScheduledChecks.read_runs f.clock 1#usize)
  have one : (1#usize : Usize).val = 1 := rfl
  refine returns run ⟨h.later l,fun ok => ⟨flag.mp ok,by have := strict ok; omega,h.paid l ?_⟩⟩
  have := strict ok
  have := l.left
  omega

private theorem Grows.short (h : Grows g s paths c f n) (room : n < Usize.max) :
    ∃ k, Low f k ∧ k + due f.clock ≤ n ∧ k < Usize.max := by
  obtain ⟨k,low,fits⟩ := h.low
  exact ⟨k,low,fits,by omega⟩

/-- An edge adds one reader to one slot. -/
theorem Grows.edge_runs (h : Grows g s paths c f n) (room : n < Usize.max) {i j : Slot}
    (at_ : i.val < f.sets.val.length) (inside : j.val < f.sets.val.length) :
    exposure.Flow.edge f i j ⦃ t => After g s paths c f (n+1) t ∧
      t.sets.val.length = f.sets.val.length ∧ t.clock = f.clock ⦄ := by
  obtain ⟨k,low,fits,top⟩ := h.short room
  have write : core.slice.Slice.get_mut (core.slice.index.SliceIndexUsizeSlice Port)
      f.sets.slice i = .ok (f.sets.val[i.val]?,f.sets.slice.set_opt i) := RustM3.update _ _
  unfold exposure.Flow.edge
  simp only [lift,bind_ok,alloc.vec.Vec.deref_mut,write,uncurry_apply_pair]
  obtain ⟨p,read⟩ : ∃ p, f.sets.val[i.val]? = some p := ⟨_,List.getElem?_eq_getElem at_⟩
  rw [read]
  have mem := List.mem_of_getElem? read
  obtain ⟨w,push,eq⟩ := RustM2.push p.readers j ((low.readers p mem).trans_lt top)
  simp only [push,bind_ok]
  have sets : (RustM3.write f.sets i {p with readers := w}).val =
      f.sets.val.set i.val {p with readers := w} := RustM3.write_val ..
  have length : (RustM3.write f.sets i {p with readers := w}).val.length =
      f.sets.val.length := by rw [sets,List.length_set]
  have stored : ∀ q ∈ (RustM3.write f.sets i {p with readers := w}).val,
      q ∈ f.sets.val ∨ q = {p with readers := w} := by
    intro q hit
    rw [sets] at hit
    exact List.mem_or_eq_of_mem_set hit
  have base : Flowing g s paths {f with sets := RustM3.write f.sets i {p with readers := w}} := by
    constructor
    · exact h.tree
    · exact h.links
    · exact h.places
    · dsimp only; rw [length]; exact h.slots
    · dsimp only; rw [length]; exact h.located
    · intro q hit
      rcases stored q hit with old | rfl
      · exact h.filters q old
      · exact h.filters p mem
    · intro q hit
      dsimp only
      rw [length]
      rcases stored q hit with old | rfl
      · exact h.readers q old
      · dsimp only
        rw [eq]
        intro x mem'
        rcases List.mem_append.mp mem' with old | last
        · exact h.readers p mem x old
        · cases List.mem_singleton.mp last
          exact inside
    · dsimp only; rw [length]; exact h.rows
    · exact h.keys
    · exact h.index
    · intro x q hit
      dsimp only at hit ⊢
      rw [sets] at hit
      by_cases here : i.val = x.val
      · cases (show i = x by scalar_tac)
        rw [List.getElem?_set_self (List.getElem?_eq_some_iff.mp read).choose] at hit
        cases Option.some.inj hit
        exact h.needs i p read
      · rw [List.getElem?_set_ne here] at hit
        exact h.needs x q hit
    · exact h.numbered
    · exact h.ticket
    · exact h.count
    · exact h.small
    · exact h.charged
    · dsimp only; rw [length]; exact h.work
  refine returns (x := {f with sets := RustM3.write f.sets i {p with readers := w}}) rfl
    ⟨⟨{base with
      shared := h.shared
      known := by dsimp only; rw [length]; exact h.known
      joint := h.joint
      low := ⟨k+1,⟨by dsimp only; rw [length]; exact low.sets.trans (Nat.le_succ k),?_,
        low.slots.trans (Nat.le_succ k),low.bundles.trans (Nat.le_succ k),
        low.joined.trans (Nat.le_succ k),low.accepted.trans (Nat.le_succ k)⟩,by dsimp only; omega⟩
      cap := h.cap},by dsimp only; rw [length],le_rfl,le_rfl⟩,length,rfl⟩
  intro q hit
  rcases stored q hit with old | rfl
  · exact (low.readers q old).trans (Nat.le_succ k)
  · dsimp only
    rw [eq,List.length_append,List.length_singleton]
    exact Nat.succ_le_succ (low.readers p mem)

end RustM4.Configured.SourceScheduledChecks
