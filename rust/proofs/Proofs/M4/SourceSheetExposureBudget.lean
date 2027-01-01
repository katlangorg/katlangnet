import Proofs.M4.SourceSheetPrograms
import Proofs.M4.SheetLeaf
import Proofs.M4.Setup

/-! Charges on the two worksheet walks. Each loop charges once per
popped task. Pushing a task only reserves its part of the remaining sum.
These are statements about the extracted kernel, with the Aeneas models
of machine integers, vectors, slices and iterators. -/

namespace RustM4.Sheet.SourceSheetExposure

open Aeneas.Std katlang_kernel RustM2 SourceSheetPrograms

/-- The two relevant counters of a meter on the ordinary policy. -/
structure Within (m : budget.Meter) : Prop where
  cancel : m.cancel_at = none
  time : m.work.val ≤ m.max_work.val
  reads : m.reads.val ≤ m.max_reads.val

/-- Work and owner lookups left under the ordinary policy. -/
structure Room (m : budget.Meter) (w r : Nat) : Prop where
  clear : m.failure = none
  time : m.work.val + w ≤ m.max_work.val
  reads : m.reads.val + r ≤ m.max_reads.val
  cancel : m.cancel_at = none

/-- Count attempts, including the first one refused by the meter. -/
inductive Units : budget.Meter → budget.Meter → Nat → Nat → Prop where
  | zero (m) : Units m m 0 0
  | debit {m t b} : budget.Meter.spend m 1#usize = .ok (b,t) → Units m t 1 0
  | lookup {m t b} : budget.Meter.read m 1#usize = .ok (b,t) → Units m t 0 1
  | trans {m t u i j w r} : Units m t w r → Units t u i j → Units m u (w+i) (r+j)

/-- Upper bounds on the actual unit charges, even on a stopped return. -/
def Pays (m t : budget.Meter) (w r : Nat) : Prop :=
  ∃ i j, i ≤ w ∧ j ≤ r ∧ Units m t i j

variable {m t u : budget.Meter} {w r i j : Nat}

theorem Room.less (h : Room m w r) (time : i ≤ w) (reads : j ≤ r) : Room m i j :=
  ⟨h.clear,(Nat.add_le_add_left time _).trans h.time,
    (Nat.add_le_add_left reads _).trans h.reads,h.cancel⟩

theorem Pays.zero (m) : Pays m m 0 0 := ⟨_,_,le_rfl,le_rfl,.zero m⟩

theorem Pays.more (h : Pays m t w r) (time : w ≤ i) (reads : r ≤ j) : Pays m t i j := by
  obtain ⟨_,_,x,y,actual⟩ := h
  exact ⟨_,_,x.trans time,y.trans reads,actual⟩

theorem Pays.trans (h : Pays m t w r) (k : Pays t u i j) : Pays m u (w+i) (r+j) := by
  obtain ⟨_,_,x,y,one⟩ := h
  obtain ⟨_,_,a,b,two⟩ := k
  exact ⟨_,_,Nat.add_le_add x a,Nat.add_le_add y b,.trans one two⟩

theorem debit {b} (run : budget.Meter.spend m 1#usize = .ok (b,t)) : Pays m t 1 0 :=
  ⟨_,_,le_rfl,le_rfl,.debit run⟩

theorem lookup {b} (run : budget.Meter.read m 1#usize = .ok (b,t)) : Pays m t 0 1 :=
  ⟨_,_,le_rfl,le_rfl,.lookup run⟩

section
variable {α : Type} {P : α → Nat → Prop} {s u : walk.Pending α} {x : α}

/-- A successful push cannot have saturated its cursor. -/
private theorem pushed {xs} (st : Stack s xs) (call : walk.Pending.push s x = .ok u) :
    Stack u (x::xs) := by
  have room : xs.length < Usize.max := by
    by_contra! h
    have size := RustM3.Slots.size st
    have full := s.slots.property
    have noneAt : s.slots.val[s.cursor.val]? = none := List.getElem?_eq_none (by omega)
    have edit := RustM3.update s.slots s.cursor
    simp only [alloc.vec.Vec.deref_mut] at edit
    simp [walk.Pending.push,lift,alloc.vec.Vec.deref_mut,edit,noneAt,
      RustM3.Slots.untouched] at call
    obtain ⟨v,run,_⟩ := returned call
    have size' := v.property
    rw [Access.Root.appended run,List.length_append,List.length_singleton] at size'
    obtain ⟨tail,shape⟩ := RustM3.Slots.data st
    rw [shape,List.length_append,List.length_reverse] at size'
    omega
  obtain ⟨_,put,after⟩ := Stack.push st x room
  cases Result.ok_injective (put.symm.trans call)
  exact after

inductive Bill (P : α → Nat → Prop) : List α → Nat → Prop where
  | nil {n} : Bill P [] n
  | cons {x xs k j n} : P x k → Bill P xs j → k+j ≤ n → Bill P (x::xs) n

def Agenda (P : α → Nat → Prop) (s : walk.Pending α) (n : Nat) : Prop :=
  ∃ xs, Stack s xs ∧ Bill P xs n

theorem Agenda.fresh (call : walk.Pending.new α = .ok s) : Agenda P s 0 := by
  obtain ⟨_,new,empty⟩ := Stack.fresh α
  cases Result.ok_injective (new.symm.trans call)
  exact ⟨[],empty,.nil⟩

theorem Agenda.more (h : Agenda P s i) (le : i ≤ j) : Agenda P s j := by
  obtain ⟨xs,st,amt⟩ := h
  refine ⟨xs,st,?_⟩
  cases amt with
  | nil => exact .nil
  | cons one tail bound => exact .cons one tail (bound.trans le)

theorem Agenda.push (h : Agenda P s j) (one : P x i) (call : walk.Pending.push s x = .ok u) :
    Agenda P u (i+j) := by
  obtain ⟨xs,st,amt⟩ := h
  exact ⟨_,pushed st call,.cons one amt le_rfl⟩

theorem Agenda.pop (h : Agenda P s w) (call : walk.Pending.pop s = .ok (some x,u)) :
    ∃ i j, P x i ∧ Agenda P u j ∧ i+j ≤ w := by
  obtain ⟨xs,st,amt⟩ := h
  cases amt with
  | nil => simp [st.nil] at call
  | cons one tail bound =>
    obtain ⟨_,get,rest⟩ := st.pop
    cases Result.ok_injective (get.symm.trans call)
    exact ⟨_,_,one,⟨_,rest,tail⟩,bound⟩

end

end RustM4.Sheet.SourceSheetExposure
