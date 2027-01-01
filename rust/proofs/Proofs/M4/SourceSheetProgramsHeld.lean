import Proofs.M4.RootReturns
import Proofs.M4.Stack
import Proofs.M4.Builder

/-! A property of everything that waits on a work stack. Every pass of
the kernel keeps its tasks on such a stack. -/

namespace RustM4.Sheet.SourceSheetPrograms

open Aeneas.Std katlang_kernel RustM3

variable {α : Type} {P : α → Prop} {w u : walk.Pending α}

def Held (P : α → Prop) (w : walk.Pending α) : Prop :=
  ∀ (i : Nat) x, i < w.cursor.val → w.slots.val[i]? = some x → P x

theorem Held.new (run : walk.Pending.new α = .ok w) : Held P w := by
  cases Result.ok_injective run
  intro i x low
  simp at low

theorem Held.imp {Q : α → Prop} (h : Held P w) (f : ∀ x, P x → Q x) : Held Q w :=
  fun i x low get => f x (h i x low get)

theorem Held.pop {o} (h : Held P w) (run : walk.Pending.pop w = .ok (o,u)) :
    (∀ x, o = some x → P x) ∧ Held P u := by
  rw [walk.Pending.pop] at run
  split at run
  · cases Result.ok_injective run
    exact ⟨by simp,h⟩
  next some =>
  obtain ⟨i,lower,run⟩ := returned run
  obtain ⟨q,get,run⟩ := returned run
  cases Result.ok_injective run
  have pos : 0 < w.cursor.val := by
    rcases Nat.eq_zero_or_pos w.cursor.val with zero|pos
    · exact (some (UScalar.eq_of_val_eq (by simpa using zero))).elim
    exact pos
  have val : i.val = w.cursor.val - 1 := by
    cases Result.ok_injective lower
    simpa using sub_val w.cursor 1#usize
  refine ⟨fun x eq => h i.val x (by omega) ?_,fun j x low get => h j x (by simp only at low; omega) get⟩
  subst eq
  rw [fetch] at get
  simpa using Result.ok_injective get

theorem Held.push {x} (h : Held P w) (px : P x) (run : walk.Pending.push w x = .ok u) :
    Held P u := by
  have location := update w.slots w.cursor
  simp only [alloc.vec.Vec.deref_mut] at location
  have bump : ∀ i, i < (core.num.Usize.saturating_add w.cursor 1#usize).val → i ≤ w.cursor.val := by
    intro i low
    by_cases small : w.cursor.val + 1 ≤ Usize.max
    · rw [add_val _ _ (by simpa using small)] at low
      have : (1#usize : Usize).val = 1 := by simp
      omega
    have := w.cursor.hBounds
    have top : Usize.max ≤ w.cursor.val := by omega
    have := (core.num.Usize.saturating_add w.cursor 1#usize).hBounds
    have size : Usize.max + 1 = 2 ^ UScalarTy.Usize.numBits := by simp [Usize.max,Usize.numBits]
    omega
  cases read : w.slots.val[w.cursor.val]? with
  | none =>
    simp [walk.Pending.push,lift,alloc.vec.Vec.deref_mut,location,read,Slots.untouched] at run
    obtain ⟨v,push,run⟩ := returned run
    cases Result.ok_injective run
    have eq := _root_.RustM4.Host.pushedAny push
    intro i y low get
    have low := bump i low
    simp only [eq] at get
    have full := List.getElem?_eq_none_iff.mp read
    by_cases old : i < w.slots.val.length
    · rw [List.getElem?_append_left old] at get
      exact h i y (by omega) get
    rw [List.getElem?_append_right (by omega)] at get
    have : i - w.slots.val.length = 0 := by
      have := (List.getElem?_eq_some_iff.mp get).choose
      simpa using this
    rw [this] at get
    cases get
    exact px
  | some y =>
    simp [walk.Pending.push,lift,alloc.vec.Vec.deref_mut,location,read] at run
    subst run
    intro i z low get
    have low := bump i low
    change (write w.slots w.cursor x).val[i]? = some z at get
    rw [write_val] at get
    by_cases same : w.cursor.val = i
    · subst same
      rw [List.getElem?_set_self (List.getElem?_eq_some_iff.mp read).choose] at get
      cases get
      exact px
    rw [List.getElem?_set_ne same] at get
    exact h i z (by omega) get

end RustM4.Sheet.SourceSheetPrograms
