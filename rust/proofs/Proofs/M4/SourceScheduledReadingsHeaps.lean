import Proofs.M4.SourceScheduledReadingsDenials
import Proofs.M4.SourceScheduledReadingsNests

/-! The work of the walk. A task may wait at a place only if everything
below it still fits above that place. The nesting of the program bounds the
places, so the number of tasks that ever wait does not depend on the work. -/

namespace RustM4.Configured.SourceScheduledReadings

open Aeneas Aeneas.Std Result katlang_kernel RustM2 Ownership SourceScheduledSettlement
open SourceScheduledChecks
open exposure.checks (Task)

variable {α : Type} {P : Nat → α → Prop} {m c h k l : Nat} {x : walk.Pending α} {g : graph.Graph}
  {n : graph.Node}

/-- Exactly `c` values wait, and each fits its place. -/
structure Heap (P : Nat → α → Prop) (m c : Nat) (x : walk.Pending α) : Prop where
  here : x.cursor.val = c
  fits : c ≤ x.slots.val.length
  size : x.slots.val.length ≤ m
  all : ∀ j < c, ∀ y, x.slots.val[j]? = some y → P j y

theorem heap_new (P : Nat → α → Prop) (m : Nat) : Heap P m 0 ⟨alloc.vec.Vec.new α,0#usize⟩ :=
  ⟨rfl,by simp,by simp,by simp⟩

theorem Heap.push_runs (q : Heap P m c x) {y : α} (ok : P c y) (fit : c < m)
    (room : m ≤ Usize.max) : walk.Pending.push x y ⦃ z => Heap P m (c+1) z ⦄ := by
  obtain ⟨here,fits,size,all⟩ := q
  have write : core.slice.Slice.get_mut (core.slice.index.SliceIndexUsizeSlice α)
      x.slots.slice x.cursor = .ok (x.slots.val[x.cursor.val]?,x.slots.slice.set_opt x.cursor) :=
    RustM3.update _ _
  have next : (core.num.Usize.saturating_add x.cursor 1#usize).val = c + 1 := by
    rw [RustM3.add_val _ _ (by have : (1#usize : Usize).val = 1 := rfl; omega),here]
    rfl
  rcases Nat.lt_or_ge x.cursor.val x.slots.val.length with low | high
  · refine returns
      (x := ⟨RustM3.write x.slots x.cursor y,core.num.Usize.saturating_add x.cursor 1#usize⟩)
      ?_ ⟨next,?_,?_,?_⟩
    · simp [walk.Pending.push,lift,alloc.vec.Vec.deref_mut,write,List.getElem?_eq_getElem low]
      rfl
    · simp only [RustM3.write_val,List.length_set]
      omega
    · simp only [RustM3.write_val,List.length_set]
      omega
    · intro j less z hit
      simp only [RustM3.write_val,here] at hit
      rcases Nat.lt_succ_iff_lt_or_eq.mp less with old | rfl
      · rw [List.getElem?_set_ne (by omega)] at hit
        exact all j old z hit
      · rw [List.getElem?_set_self (by omega)] at hit
        cases hit
        exact ok
  · obtain ⟨v,push,eq⟩ := RustM2.push x.slots y (by omega)
    have same := RustM3.Slots.untouched x.slots x.cursor
    refine returns (x := ⟨v,core.num.Usize.saturating_add x.cursor 1#usize⟩) ?_ ⟨next,?_,?_,?_⟩
    · simp [walk.Pending.push,lift,alloc.vec.Vec.deref_mut,write,List.getElem?_eq_none high]
      rw [same,push,bind_ok]
    · simp only [eq,List.length_append,List.length_singleton]
      omega
    · simp only [eq,List.length_append,List.length_singleton]
      omega
    · intro j less z hit
      simp only [eq] at hit
      rcases Nat.lt_succ_iff_lt_or_eq.mp less with old | rfl
      · rw [List.getElem?_append_left (by omega)] at hit
        exact all j old z hit
      · rw [show j = x.slots.val.length by omega,List.getElem?_append_right le_rfl] at hit
        simp only [Nat.sub_self,List.getElem?_cons_zero] at hit
        cases hit
        exact ok

theorem Heap.pop_runs (q : Heap P m c x) :
    walk.Pending.pop x ⦃ o z => ∀ y, o = some y → ∃ d, c = d + 1 ∧ P d y ∧ Heap P m d z ⦄ := by
  obtain ⟨here,fits,size,all⟩ := q
  unfold walk.Pending.pop
  split
  · next zero => exact returns rfl (by simp)
  · next more =>
    simp only [lift,bind_ok,fetch,deref_val]
    have positive : x.cursor.val ≠ 0 := fun zero => more (by scalar_tac)
    have less : (core.num.Usize.saturating_sub x.cursor 1#usize).val = x.cursor.val - 1 := by
      rw [RustM3.sub_val]
      rfl
    refine returns rfl fun y hit => ⟨c-1,by omega,?_,?_,?_,size,fun j low => all j (by omega)⟩
    · exact all (c-1) (by omega) y (by rw [← hit,less,here])
    · exact less.trans (by rw [here])
    · change c - 1 ≤ x.slots.val.length
      omega

/-- A task over parts that nest at most `h` levels. -/
def Held (g : graph.Graph) (h : Nat) : Task → Prop
  | .Body i => Nested g h (.inl i)
  | .Expression s n => s.val < g.bodies.val.length ∧ Nested g h (.inr n)
  | .Children s n _ => s.val < g.bodies.val.length ∧ Nested g h (.inr n)
  | .Opening s n => s.val < g.bodies.val.length ∧ Nested g h (.inr n)

/-- A task fits a place if `k` more places for each level below it stay below
the top. -/
def Fits (g : graph.Graph) (m k j : Nat) (t : Task) : Prop := ∃ h, Held g h t ∧ j + 1 + k * h ≤ m

/-- Room for `u` tasks of height `h`. -/
def Room (g : graph.Graph) (m k h u : Nat) (w : walk.Pending Task) : Prop :=
  ∃ c, Heap (Fits g m k) m c w ∧ c + u + k * h ≤ m

variable {u v : Nat} {w : walk.Pending Task} {t : Task}

theorem Room.less (r : Room g m k h u w) (le : v ≤ u) : Room g m k h v w := by
  obtain ⟨c,heap,fit⟩ := r
  exact ⟨c,heap,by omega⟩

theorem Room.push_runs (r : Room g m k h (u+1) w) (cap : m ≤ Usize.max) (ok : Held g h t) :
    walk.Pending.push w t ⦃ z => Room g m k h u z ⦄ := by
  obtain ⟨c,heap,fit⟩ := r
  obtain ⟨z,run,next⟩ := finishes (heap.push_runs (y := t) ⟨h,ok,by omega⟩ (by omega) cap)
  exact returns run ⟨c+1,next,by omega⟩

/-- A popped task of height `h+1` leaves its place and `k` more for its parts. -/
theorem room_of (heap : Heap (Fits g m k) m c w) (fit : c + 1 + k * (h+1) ≤ m) :
    Room g m k h (k+1) w := ⟨c,heap,by rw [Nat.mul_succ] at fit; omega⟩

/-- The head of a nested read nests as well. -/
theorem nested_head_runs (ok : Nested g h (.inr n)) :
    exposure.crossing.head g n ⦃ m => Nested g h (.inr m) ⦄ := by
  unfold exposure.crossing.head
  induction h generalizing n with
  | zero => cases ok
  | succ h ih =>
    have whole := ok
    cases ok with
    | @node _ _ b xs read list next block =>
      rw [exposure.crossing.head_loop.eq_def,(Admit.expr_iff ..).mpr read,bind_ok]
      cases eq : b.term
      case Dot m q z o r =>
        cases o with
        | some _ => exact returns rfl whole
        | none =>
          dsimp only
          rw [eq] at list
          cases Option.some.inj list
          obtain ⟨z,run,ok⟩ := finishes (ih (next (tagged .Receiver m) (by simp)))
          exact returns run (ok.raise (Nat.le_succ h))
      all_goals exact returns rfl whole

theorem Nested.low_node (ok : Nested g h (.inr n)) : n.val < g.nodes.val.length := by
  cases ok with
  | node read _ _ _ => exact (List.getElem?_eq_some_iff.mp read).choose

theorem Nested.low_body {i : graph.Instance} (ok : Nested g h (.inl i)) :
    i.val < g.bodies.val.length := by
  cases ok with
  | body read _ _ _ _ _ => exact (List.getElem?_eq_some_iff.mp read).choose

end RustM4.Configured.SourceScheduledReadings
