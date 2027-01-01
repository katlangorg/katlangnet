import Proofs.M4.SourceAnsweringStep

/-! A run of the queue keeps the invariant. The queue holds only bodies with a
seat, because no other body is ever scheduled. -/

namespace RustM4.Configured.SourceAnswering

open Aeneas Aeneas.Std Result katlang_kernel RustM2 Ownership Access.Root
open katlang_kernel.«structure» katlang_kernel.«structure».solve

variable {g : graph.Graph} {s t : scope.Scopes} {W : World} {f x : Facts}
  {i : graph.Instance} {q w : Queue}

/-- The seat of a body is its position in the order. -/
def Seats (s : scope.Scopes) : Prop :=
  ∀ i k, scope.Scopes.place s i = .ok (some k) → s.order.val[k.val]? = some i

/-- Every entry of the queue is a body with a seat. -/
def Queued (s : scope.Scopes) (q : Queue) : Prop := ∀ a ∈ q.entries.val, Seat s a

theorem Seats.mem (h : Seats s) (seat : Seat s i) : i ∈ s.order.val := by
  obtain ⟨k,at_⟩ := seat
  exact List.mem_of_getElem? (h i k at_)

private theorem Seats.shifted (h : Seats s) (k : Shifted s t) : Seats t := by
  obtain ⟨_,_,rfl,_⟩ := k
  exact h

private theorem Queued.shifted (h : Queued s q) (k : Shifted s t) : Queued t q := by
  obtain ⟨_,_,rfl,_⟩ := k
  exact h

theorem Queued.schedule (h : Queued s q) (run : Queue.schedule q s i = .ok w) :
    Queued s w := by
  rw [Queue.schedule] at run
  obtain ⟨p,seat,run⟩ := returned run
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
      exact h
    | some b =>
      simp only [uncurry_apply_pair] at run
      split at run
      · cases Result.ok_injective run
        exact h
      obtain ⟨v,push,run⟩ := returned run
      cases Result.ok_injective run
      intro a hit
      simp only [appended push,List.mem_append,List.mem_singleton] at hit
      rcases hit with old | rfl
      · exact h a old
      · exact ⟨k,seat⟩

private theorem wakes (k : Usize) : ∀ (q : Queue) (j : Usize), Queued s q →
    Returns (fun r => ∀ a ∈ r.1.val, Seat s a) (Queue.changed_loop q s k j) := by
  apply Queue.changed_loop.fixpoint_induct s k
    (motive := fun loop => ∀ (q : Queue) (j : Usize), Queued s q →
      Returns (fun r => ∀ a ∈ r.1.val, Seat s a) (loop q j))
  · frame_admissible
  intro loop ih q j h x run
  obtain ⟨row,_,run⟩ := returned run
  cases row with
  | none =>
    cases Result.ok_injective run
    exact h
  | some list =>
    obtain ⟨reader,_,run⟩ := returned run
    cases reader with
    | none =>
      cases Result.ok_injective run
      exact h
    | some a =>
      obtain ⟨z,step,run⟩ := returned run
      obtain ⟨_,_,run⟩ := returned run
      exact ih z _ (h.schedule step) _ run

theorem Queued.changed (h : Queued s q) (run : Queue.changed q s i = .ok w) : Queued s w := by
  rw [Queue.changed] at run
  obtain ⟨z,step,run⟩ := returned run
  have next := h.schedule step
  obtain ⟨p,_,run⟩ := returned run
  cases p with
  | none =>
    cases Result.ok_injective run
    exact next
  | some k =>
    obtain ⟨⟨_,_,_,_,_⟩,loop,run⟩ := returned run
    cases Result.ok_injective run
    exact wakes k z _ next _ loop

private theorem listens (s : scope.Scopes) (i : graph.Instance) :
    ∀ it (q : Queue) (m : budget.Meter), Returns (fun p => p.1.entries = q.entries)
      (Queue.subscribe_loop it q s i m) := by
  apply Queue.subscribe_loop.fixpoint_induct s i
    (motive := fun loop => ∀ it (q : Queue) (m : budget.Meter),
      Returns (fun p => p.1.entries = q.entries) (loop it q m))
  · frame_admissible
  intro loop ih it q m p run
  dsimp only at run
  obtain ⟨⟨o,j⟩,_,run⟩ := returned run
  cases o with
  | none => cases Result.ok_injective run; rfl
  | some dep =>
    simp only [uncurry_apply_pair] at run
    split at run
    case isFalse => exact ih j q m p run
    obtain ⟨seat,_,run⟩ := returned run
    cases seat with
    | none => exact ih j q m p run
    | some k =>
      obtain ⟨⟨fresh,_⟩,_,run⟩ := returned run
      cases fresh with
      | false =>
        simp only [uncurry_apply_pair,Bool.false_eq_true,↓reduceIte] at run
        have last := ih _ _ _ p run
        exact last
      | true =>
        simp only [uncurry_apply_pair,↓reduceIte] at run
        obtain ⟨⟨_,_⟩,_,run⟩ := returned run
        obtain ⟨⟨slot,_⟩,_,run⟩ := returned run
        cases slot with
        | none =>
          simp only [uncurry_apply_pair] at run
          have last := ih _ _ _ p run
          exact last
        | some list =>
          obtain ⟨⟨paid,_⟩,_,run⟩ := returned run
          cases paid with
          | false => cases Result.ok_injective run; rfl
          | true =>
            simp only [uncurry_apply_pair,↓reduceIte] at run
            obtain ⟨_,_,run⟩ := returned run
            have last := ih _ _ _ p run
            exact last

theorem Queued.subscribe {c : Changes} {m u : budget.Meter} (h : Queued s q)
    (run : Queue.subscribe q s i c m = .ok (w,u)) : Queued s w := by
  rw [Queue.subscribe] at run
  obtain ⟨it,_,run⟩ := returned run
  have same : w.entries = q.entries := listens s i it q m _ run
  intro a hit
  rw [same] at hit
  exact h a hit

theorem Queued.next {o : Option graph.Instance} (h : Queued s q)
    (run : Queue.next q s = .ok (o,w)) : Queued s w ∧ ∀ i, o = some i → Seat s i := by
  rw [Queue.next] at run
  obtain ⟨v,read,run⟩ := returned run
  have read := item_read read
  cases v with
  | none =>
    cases Result.ok_injective run
    exact ⟨fun _ hit => absurd hit List.not_mem_nil,nofun⟩
  | some i =>
    have mem := h i (List.mem_of_getElem? read)
    obtain ⟨_,_,run⟩ := returned run
    obtain ⟨seat,_,run⟩ := returned run
    cases seat with
    | none =>
      cases Result.ok_injective run
      exact ⟨h,fun _ eq => Option.some.inj eq ▸ mem⟩
    | some k =>
      obtain ⟨⟨_,_⟩,_,run⟩ := returned run
      obtain ⟨⟨slot,_⟩,_,run⟩ := returned run
      cases slot <;>
      · cases Result.ok_injective run
        exact ⟨h,fun _ eq => Option.some.inj eq ▸ mem⟩

/-- The state of the solver between two passes. -/
structure Live (g : graph.Graph) (s : scope.Scopes) (W : World) (f : Facts) (q : Queue) :
    Prop where
  stage : Stage g s W f
  seats : Seats s
  queued : Queued s q

private theorem drained (g : graph.Graph) : ∀ s q l f m, Live g s W f q →
    Returns (fun p => Live g p.2.1 W p.2.2.2.1 p.1 ∧ Shifted s p.2.1)
      (Queue.process_loop s q g l f m) := by
  apply Queue.process_loop.fixpoint_induct g
    (motive := fun loop => ∀ s q l f m, Live g s W f q →
      Returns (fun p => Live g p.2.1 W p.2.2.2.1 p.1 ∧ Shifted s p.2.1) (loop s q l f m))
  · frame_admissible
  intro loop ih s q l f m h p run
  dsimp only at run
  obtain ⟨⟨o,q1⟩,take,run⟩ := returned run
  obtain ⟨queued,mem⟩ := h.queued.next take
  cases o with
  | none =>
    cases Result.ok_injective run
    exact ⟨⟨h.stage,h.seats,queued⟩,.refl h.stage.inferred⟩
  | some i =>
    obtain ⟨_,_,run⟩ := returned run
    obtain ⟨_,_,run⟩ := returned run
    obtain ⟨_,_,run⟩ := returned run
    obtain ⟨⟨b,_⟩,_,run⟩ := returned run
    cases b with
    | false =>
      cases Result.ok_injective run
      exact ⟨⟨h.stage,h.seats,queued⟩,.refl h.stage.inferred⟩
    | true =>
      obtain ⟨_,_,run⟩ := returned run
      obtain ⟨c,fresh,run⟩ := returned run
      obtain ⟨⟨l1,s1,f1,d1⟩,step,run⟩ := returned run
      have empty : c.answers.val = [] := by
        rw [Changes.new] at fresh
        cases Result.ok_injective fresh
        rfl
      obtain ⟨stage,shift⟩ := h.stage.step (h.seats.mem (mem i rfl)) (mem i rfl) empty step
      have seats := h.seats.shifted shift
      have held := queued.shifted shift
      obtain ⟨⟨kept,_⟩,_,run⟩ := returned run
      cases kept with
      | false =>
        cases Result.ok_injective run
        exact ⟨⟨stage,seats,held⟩,shift⟩
      | true =>
        obtain ⟨⟨q2,_⟩,wait,run⟩ := returned run
        have waits := held.subscribe wait
        split at run
        · obtain ⟨_,wake,run⟩ := returned run
          obtain ⟨last,more⟩ := ih _ _ _ _ _ ⟨stage,seats,waits.changed wake⟩ p run
          exact ⟨last,shift.trans more⟩
        · obtain ⟨last,more⟩ := ih _ _ _ _ _ ⟨stage,seats,waits⟩ p run
          exact ⟨last,shift.trans more⟩

/-- A whole run of the queue keeps the state. -/
theorem Live.process {l l' : Layers} {m m' : budget.Meter} (h : Live g s W f q)
    (run : Queue.process q g s l f m = .ok (w,t,l',x,m')) : Live g t W x w ∧ Shifted s t :=
  drained g s q l f m h (w,t,l',x,m') run

end RustM4.Configured.SourceAnswering
