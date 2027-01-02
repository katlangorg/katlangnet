import Proofs.M4.SourceExposing
import Proofs.M4.SourceChoosingClock

/-! The flow of the metered collection. Every edge, slot and shared bundle
is paid by one unit of work before it is stored. So a unit grants two
entries of each table, and `N` bounds the tables from the start. Only
accepted facts are paid after they are stored. A running clock has paid for
all of them, and a stopped one leaves an allowance of 4096. -/

namespace RustM4.Configured.SourceCollecting

open Aeneas Aeneas.Std Result katlang_kernel RustM2 Ownership Access
open SourceScheduledSettlement (returns finishes via)
open SourceScheduledChecks

variable {g : graph.Graph} {s : scope.Scopes} {paths : Site} {F T U : Access.Flow} {N j d k : Nat}

/-- No list is longer than an address. -/
theorem listed (g : graph.Graph) : Narrow g Usize.max :=
  ⟨fun v _ => v.property,fun v _ => v.property,fun x _ => x.arms.property⟩

/-- Every table that grows with the work holds at most `k` entries. -/
structure Low (f : Access.Flow) (k : Nat) : Prop where
  sets : f.sets.val.length ≤ k
  readers : ∀ p ∈ f.sets.val, p.readers.val.length ≤ k
  slots : f.row_slots.val.length ≤ k
  bundles : f.bundles.entries.val.length ≤ k
  joined : f.joined.entries.val.length ≤ k

/-- A flow whose tables stay below `N` when the whole clock is spent. It
can take `j` more entries without a payment, and `d` more facts. -/
structure Grows (g : graph.Graph) (s : scope.Scopes) (paths : Site) (N : Nat) (f : Access.Flow)
    (j d : Nat) : Prop extends Flowing g s paths f where
  shared : Aligned f.bundles
  known : ∀ i j v, Entry f.bundles i j v → v.val < f.sets.val.length
  joint : Aligned f.joined
  low : ∃ k, Low f k ∧ k + 2 * left f.clock + j ≤ N
  room : 4 * N < Usize.max
  spare : f.accepted.entries.val.length + d ≤ Usize.max / 2 + 4096

/-- The flow after a call. -/
structure After (g : graph.Graph) (s : scope.Scopes) (paths : Site) (N : Nat) (f : Access.Flow)
    (j d : Nat) (t : Access.Flow) : Prop where
  flow : Grows g s paths N t j d
  size : f.sets.val.length ≤ t.sets.val.length
  spent : left t.clock ≤ left f.clock
  seen : unread t.clock ≤ unread f.clock

/-- Room that is not used may be given back. -/
theorem Grows.weaken {i e : Nat} (h : Grows g s paths N F j d) (le : i ≤ j) (le' : e ≤ d) :
    Grows g s paths N F i e := by
  obtain ⟨k,low,fits⟩ := h.low
  exact {h with
    low := ⟨k,low,by omega⟩
    spare := by have := h.spare; omega}

/-- A flow that no call has changed. -/
theorem Grows.still (h : Grows g s paths N F j d) : After g s paths N F j d F :=
  ⟨h,le_rfl,le_rfl,le_rfl⟩

/-- The same for the flow after a call. -/
theorem After.weaken {i e : Nat} (h : After g s paths N F j d T) (le : i ≤ j) (le' : e ≤ d) :
    After g s paths N F i e T := ⟨h.flow.weaken le le',h.size,h.spent,h.seen⟩

/-- Two calls, one after the other. -/
theorem After.then {i e : Nat} (a : After g s paths N F j d T) (b : After g s paths N T i e U) :
    After g s paths N F i e U :=
  ⟨b.flow,a.size.trans b.size,b.spent.trans a.spent,b.seen.trans a.seen⟩

/-- A running clock has paid for every accepted fact. -/
private theorem Grows.fresh (h : Grows g s paths N F j d) (clear : F.clock.failure = none) :
    Grows g s paths N F j (max d 4096) :=
  {h with
    spare := by
      have paid := h.charged clear
      have cap : F.clock.storage.val ≤ Usize.max := by scalar_tac
      have := h.spare
      omega}

/-- A later clock grants less, so the tables still fit. -/
theorem Grows.later (h : Grows g s paths N F j d) {m : budget.Meter} (l : Later F.clock m) :
    After g s paths N F j d {F with clock := m} := by
  obtain ⟨k,low,fits⟩ := h.low
  have paid : m.failure = none → 2 * F.accepted.entries.val.length ≤ m.storage.val :=
    fun clear => (h.charged (l.back clear)).trans l.storage
  have less := l.left
  exact ⟨{h with
    charged := paid
    low := ⟨k,⟨low.sets,low.readers,low.slots,low.bundles,low.joined⟩,by dsimp only; omega⟩},
    le_rfl,less,l.unread⟩

/-- `a` paid units grant `2*a` entries. -/
private theorem Grows.paid (h : Grows g s paths N F j d) {m : budget.Meter}
    (l : Later F.clock m) {a : Nat} (less : left m + a ≤ left F.clock) (clear : m.failure = none) :
    After g s paths N F (j+2*a) (max d 4096) {F with clock := m} := by
  obtain ⟨k,low,fits⟩ := h.low
  have next := (h.later l).flow.fresh clear
  exact ⟨{next with
    low := ⟨k,⟨low.sets,low.readers,low.slots,low.bundles,low.joined⟩,by dsimp only; omega⟩},
    le_rfl,l.left,l.unread⟩

/-- One payment of `a` units of work. -/
theorem spent_runs (m : budget.Meter) (a : Usize) :
    budget.Meter.spend m a ⦃ paid u => Later m u ∧ (paid = true ↔ u.failure = none) ∧
      (paid = true → left u + a.val ≤ left m) ⦄ := by
  obtain ⟨⟨b,u⟩,run,l,yes,no⟩ := finishes (SourceChoosing.spend_runs m a)
  have work := congrArg UScalar.val l.max_work
  have reads := congrArg UScalar.val l.max_reads
  have more := l.work
  have seen := l.reads
  refine returns run ⟨⟨l.clean,l.storage,?_,?_⟩,?_,?_⟩
  · unfold left
    omega
  · unfold unread
    omega
  · cases b with
    | true => exact ⟨fun _ => (yes rfl).1,fun _ => rfl⟩
    | false => exact ⟨fun h => (Bool.false_ne_true h).elim,fun h => (no rfl h).elim⟩
  · intro ok
    obtain ⟨_,eq,fits⟩ := yes ok
    unfold left
    by_cases zero : a.val = 0
    · omega
    · have := fits zero
      omega

/-- Each paid unit grants two entries, and the allowance for facts is full again. -/
theorem Grows.spend_runs (h : Grows g s paths N F j d) (a : Usize) :
    budget.Meter.spend F.clock a ⦃ paid u => After g s paths N F j d {F with clock := u} ∧
      (paid = true → left u + a.val ≤ left F.clock ∧
        After g s paths N F (j+2*a.val) (max d 4096) {F with clock := u}) ⦄ := by
  obtain ⟨⟨b,u⟩,run,l,flag,less⟩ := finishes (spent_runs F.clock a)
  exact returns run ⟨h.later l,fun ok => ⟨less ok,h.paid l (less ok) (flag.mp ok)⟩⟩

/-- A paid read fills the allowance for facts too. -/
theorem Grows.read_runs (h : Grows g s paths N F j d) :
    budget.Meter.read F.clock 1#usize ⦃ paid u => After g s paths N F j d {F with clock := u} ∧
      (paid = true → unread u < unread F.clock ∧
        After g s paths N F j (max d 4096) {F with clock := u}) ⦄ := by
  obtain ⟨⟨b,u⟩,run,flag,l,strict⟩ :=
    finishes (SourceScheduledChecks.read_runs F.clock 1#usize)
  have one : (1#usize : Usize).val = 1 := rfl
  refine returns run ⟨h.later l,fun ok => ⟨by have := strict ok; omega,?_⟩⟩
  exact h.paid l (a := 0) l.left (flag.mp ok)

private theorem Grows.short (h : Grows g s paths N F (j+1) d) :
    ∃ k, Low F k ∧ k + 2 * left F.clock + (j+1) ≤ N ∧ k < Usize.max := by
  obtain ⟨k,low,fits⟩ := h.low
  have := h.room
  exact ⟨k,low,fits,by omega⟩

/-- An edge pays for its reader and adds it to one slot. -/
theorem Grows.edge_runs (h : Grows g s paths N F j d) {i r : Slot}
    (at_ : i.val < F.sets.val.length) (inside : r.val < F.sets.val.length) :
    katlang_kernel.exposure.Flow.edge F i r ⦃ t => After g s paths N F j d t ⦄ := by
  unfold katlang_kernel.exposure.Flow.edge
  obtain ⟨⟨b,u⟩,run,plain,paid⟩ := finishes (h.spend_runs 1#usize)
  rw [run,bind_ok]
  simp only [uncurry_apply_pair]
  cases b with
  | false => exact returns rfl plain
  | true =>
  obtain ⟨_,good⟩ := paid rfl
  have one : (1#usize : Usize).val = 1 := rfl
  obtain ⟨k,low,fits,top⟩ := (good.flow.weaken (show j+1 ≤ _ by omega) le_rfl).short
  have fits : k + 2 * left u + (j+1) ≤ N := fits
  have write : core.slice.Slice.get_mut (core.slice.index.SliceIndexUsizeSlice Port)
      F.sets.slice i = .ok (F.sets.val[i.val]?,F.sets.slice.set_opt i) := RustM3.update _ _
  simp only [↓reduceIte,lift,bind_ok,alloc.vec.Vec.deref_mut,write,uncurry_apply_pair]
  obtain ⟨p,read⟩ : ∃ p, F.sets.val[i.val]? = some p := ⟨_,List.getElem?_eq_getElem at_⟩
  rw [read]
  have mem := List.mem_of_getElem? read
  obtain ⟨w,push,eq⟩ := RustM2.push p.readers r ((low.readers p mem).trans_lt top)
  simp only [push,bind_ok]
  have sets : (RustM3.write F.sets i {p with readers := w}).val =
      F.sets.val.set i.val {p with readers := w} := RustM3.write_val ..
  have length : (RustM3.write F.sets i {p with readers := w}).val.length =
      F.sets.val.length := by rw [sets,List.length_set]
  have stored : ∀ q ∈ (RustM3.write F.sets i {p with readers := w}).val,
      q ∈ F.sets.val ∨ q = {p with readers := w} := by
    intro q hit
    rw [sets] at hit
    exact List.mem_or_eq_of_mem_set hit
  have base : Flowing g s paths
      {F with sets := RustM3.write F.sets i {p with readers := w}, clock := u} := by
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
    · exact good.flow.charged
    · dsimp only; rw [length]; exact h.work
  refine returns (x := {F with sets := RustM3.write F.sets i {p with readers := w}, clock := u}) rfl
    ⟨{base with
      shared := h.shared
      known := by dsimp only; rw [length]; exact h.known
      joint := h.joint
      low := ⟨k+1,⟨by dsimp only; rw [length]; exact low.sets.trans (Nat.le_succ k),?_,
        low.slots.trans (Nat.le_succ k),low.bundles.trans (Nat.le_succ k),
        low.joined.trans (Nat.le_succ k)⟩,by dsimp only; omega⟩
      room := h.room
      spare := h.spare},by dsimp only; rw [length],plain.spent,plain.seen⟩
  intro q hit
  rcases stored q hit with old | rfl
  · exact (low.readers q old).trans (Nat.le_succ k)
  · dsimp only
    rw [eq,List.length_append,List.length_singleton]
    exact Nat.succ_le_succ (low.readers p mem)

/-- One more fact in one slot. -/
theorem Grows.include_runs (h : Grows g s paths N F j (d+1)) {i : Slot}
    (low : i.val < F.sets.val.length) (x : Need) :
    exposure.settle.Flow.include F i x ⦃ t => After g s paths N F j d t ⦄ := by
  obtain ⟨k,small,fits⟩ := h.low
  have free := h.spare
  have large := SourceScheduledSettlement.small_max
  have platform := RustM3.Driver.platform
  obtain ⟨t,run,good,same,more⟩ := finishes (h.toFlowing.include_runs (by omega) low x)
  have less := same.spent
  refine returns run ⟨{good with
    shared := by rw [same.bundles]; exact h.shared
    known := by rw [same.bundles,same.size]; exact h.known
    joint := by rw [same.joined]; exact h.joint
    low := ⟨k,⟨by rw [same.size]; exact small.sets,?_,by rw [same.slots]; exact small.slots,
      by rw [same.bundles]; exact small.bundles,by rw [same.joined]; exact small.joined⟩,by omega⟩
    room := h.room
    spare := by omega},same.size.ge,less,same.seen⟩
  intro q hit
  obtain ⟨r,old,eq⟩ := same.readers q hit
  rw [eq]
  exact small.readers r old

private def blankSlot (o : exposure.Filter) : exposure.Set :=
  ⟨o,alloc.vec.Vec.new exposure.Need,alloc.vec.Vec.new exposure.Slot⟩

/-- A new slot is empty and has no reader. -/
theorem Grows.slot_runs (h : Grows g s paths N F (j+1) d) {o : exposure.Filter}
    (ok : Access.ValidFilter F.levels o) :
    exposure.Flow.slot F o ⦃ i t => After g s paths N F j d t ∧ i.val < t.sets.val.length ⦄ := by
  obtain ⟨k,small,fits,top⟩ := h.short
  obtain ⟨w,push,eq⟩ := RustM2.push F.sets (blankSlot o) (by have := small.sets; omega)
  have length : w.val.length = F.sets.val.length + 1 := by simp [eq]
  have more : F.sets.val.length ≤ w.val.length := by omega
  have parts : ∀ q ∈ w.val, q ∈ F.sets.val ∨ q = blankSlot o := by
    intro q hit
    rw [eq] at hit
    simpa using hit
  have base : Flowing g s paths {F with sets := w} := by
    constructor
    · exact h.tree
    · exact h.links
    · exact h.places
    · exact h.slots.trans more
    · exact fun q hit => ⟨(h.located q hit).1.trans_le more,(h.located q hit).2.1.trans_le more,
        (h.located q hit).2.2.trans_le more⟩
    · intro q hit
      rcases parts q hit with old | rfl
      · exact h.filters q old
      · exact ok
    · intro q hit
      rcases parts q hit with old | rfl
      · exact fun j mem => (h.readers q old j mem).trans_le more
      · simp [blankSlot]
    · exact fun j hit => (h.rows j hit).trans_le more
    · exact h.keys
    · exact h.index
    · intro i q hit
      dsimp only at hit ⊢
      rw [eq] at hit
      by_cases old : i.val < F.sets.val.length
      · rw [List.getElem?_append_left old] at hit
        exact h.needs i q hit
      · rcases List.mem_append.mp (List.mem_of_getElem? hit) with one | one
        · rw [List.getElem?_append_right (by omega)] at hit
          have last := List.mem_of_getElem? hit
          cases List.mem_singleton.mp last
          simp [blankSlot]
        · cases List.mem_singleton.mp one
          simp [blankSlot]
    · exact h.numbered
    · exact h.ticket
    · exact h.count
    · exact h.small
    · exact h.charged
    · exact ⟨h.work.fits,h.work.size,fun y hit => (h.work.all y hit).trans_le more⟩
  refine returns (x := (alloc.vec.Vec.len F.sets,{F with sets := w}))
    (by unfold blankSlot at push; simp [exposure.Flow.slot,push])
    ⟨⟨{base with
      shared := h.shared
      known := fun i j v hit => (h.known i j v hit).trans_le more
      joint := h.joint
      low := ⟨k+1,⟨by dsimp only; have := small.sets; omega,?_,
        small.slots.trans (Nat.le_succ k),small.bundles.trans (Nat.le_succ k),
        small.joined.trans (Nat.le_succ k)⟩,by dsimp only; omega⟩
      room := h.room
      spare := h.spare},more,le_rfl,le_rfl⟩,by simp [length]⟩
  intro q hit
  rcases parts q hit with old | rfl
  · exact (small.readers q old).trans (Nat.le_succ k)
  · simp [blankSlot]

/-- A slot is stored for a bundle. -/
theorem Grows.bundled_runs (h : Grows g s paths N F (j+1) d) (i r : Usize) {x : exposure.Slot}
    (low : x.val < F.sets.val.length) :
    scope.Index.insert F.bundles i r x ⦃ _ u => After g s paths N F j d
      {F with bundles := u} ⦄ := by
  obtain ⟨k,small,fits,top⟩ := h.short
  obtain ⟨fresh,u,run,ok,_,rest⟩ := Ownership.insert h.shared i r x
    (by have := small.bundles; omega)
  refine returns run ⟨{h with
    shared := ok
    known := ?_
    low := ⟨k+1,⟨small.sets.trans (Nat.le_succ k),
      fun q hit => (small.readers q hit).trans (Nat.le_succ k),small.slots.trans (Nat.le_succ k),?_,
      small.joined.trans (Nat.le_succ k)⟩,by dsimp only; omega⟩},le_rfl,le_rfl,le_rfl⟩
  · intro a b v hit
    cases fresh with
    | false =>
      simp only [Bool.false_eq_true,↓reduceIte] at rest
      subst rest
      exact h.known a b v hit
    | true =>
      simp only [↓reduceIte] at rest
      rcases (rest.2 ..).mp hit with old | ⟨_,_,rfl⟩
      · exact h.known a b v old
      · exact low
  · dsimp only
    have := small.bundles
    cases fresh with
    | false =>
      simp only [Bool.false_eq_true,↓reduceIte] at rest
      subst rest
      omega
    | true =>
      simp only [↓reduceIte] at rest
      rw [rest.1,List.length_append,List.length_singleton]
      omega

/-- A further reader of a stored bundle is noted. -/
theorem Grows.join_runs (h : Grows g s paths N F (j+1) d) (i r : Usize) :
    scope.Index.insert F.joined i r () ⦃ _ u => After g s paths N F j d
      {F with joined := u} ⦄ := by
  obtain ⟨k,small,fits,top⟩ := h.short
  obtain ⟨fresh,u,run,ok,_,rest⟩ := Ownership.insert h.joint i r ()
    (by have := small.joined; omega)
  refine returns run ⟨{h with
    joint := ok
    low := ⟨k+1,⟨small.sets.trans (Nat.le_succ k),
      fun q hit => (small.readers q hit).trans (Nat.le_succ k),small.slots.trans (Nat.le_succ k),
      small.bundles.trans (Nat.le_succ k),?_⟩,by dsimp only; omega⟩},le_rfl,le_rfl,le_rfl⟩
  dsimp only
  have := small.joined
  cases fresh with
  | false =>
    simp only [Bool.false_eq_true,↓reduceIte] at rest
    subst rest
    omega
  | true =>
    simp only [↓reduceIte] at rest
    rw [rest.1,List.length_append,List.length_singleton]
    omega

/-- The slot of a row of the root is noted. -/
theorem Grows.row_runs (h : Grows g s paths N F (j+1) d) {x : exposure.Slot}
    (low : x.val < F.sets.val.length) :
    alloc.vec.Vec.push F.row_slots x ⦃ v => After g s paths N F j d {F with row_slots := v} ⦄ := by
  obtain ⟨k,small,fits,top⟩ := h.short
  obtain ⟨w,push,eq⟩ := RustM2.push F.row_slots x (by have := small.slots; omega)
  have rows : ∀ j ∈ w.val, j.val < F.sets.val.length := by
    intro j hit
    rw [eq] at hit
    rcases List.mem_append.mp hit with old | last
    · exact h.rows j old
    · cases List.mem_singleton.mp last
      exact low
  refine returns push ⟨{h with
    rows := rows
    low := ⟨k+1,⟨small.sets.trans (Nat.le_succ k),
      fun q hit => (small.readers q hit).trans (Nat.le_succ k),?_,
      small.bundles.trans (Nat.le_succ k),small.joined.trans (Nat.le_succ k)⟩,
      by dsimp only; omega⟩},le_rfl,le_rfl,le_rfl⟩
  have := small.slots
  simp only [eq,List.length_append,List.length_singleton]
  omega

end RustM4.Configured.SourceCollecting
