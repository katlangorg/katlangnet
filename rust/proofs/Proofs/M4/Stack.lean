import Proofs.Frames
import Proofs.M4.Iteration

/-! The shared work stack uses the parser's verified active-prefix
representation. Slots beyond the cursor may contain arbitrary values. -/

namespace RustM4

open Aeneas.Std katlang_kernel RustM3

def Stack {α : Type} (s : walk.Pending α) (xs : List α) : Prop := Slots s.slots s.cursor xs

namespace Stack

variable {α : Type} {s : walk.Pending α} {xs : List α} {x : α}

theorem fresh (α : Type) : ∃ s, walk.Pending.new α = .ok s ∧ Stack s [] :=
  ⟨_,rfl,Slots.empty⟩

theorem push (h : Stack s xs) (x : α) (room : xs.length < Usize.max) :
    ∃ t, walk.Pending.push s x = .ok t ∧ Stack t (x::xs) := by
  obtain ⟨v,store,ok⟩ := Slots.more h x room
  have location := update s.slots s.cursor
  simp only [alloc.vec.Vec.deref_mut] at location
  refine ⟨⟨v,Layout.inc s.cursor⟩,?_,ok⟩
  unfold Slots.store at store
  cases read : s.slots.val[s.cursor.val]? with
  | none =>
    simp only [read] at store
    simp only [Slots.untouched] at store
    simp [walk.Pending.push,lift,alloc.vec.Vec.deref_mut,location,read,store,Layout.inc,
      Slots.untouched]
  | some y =>
    simp [read] at store
    subst v
    simp [walk.Pending.push,lift,alloc.vec.Vec.deref_mut,location,read,Layout.inc,write]

theorem nil (h : Stack s []) : walk.Pending.pop s = .ok (none,s) := by
  have sz : s.cursor = 0#usize := RustM2.eqval.mpr (Slots.size h)
  simp [walk.Pending.pop,sz]

theorem pop (h : Stack s (x::xs)) :
    ∃ t, walk.Pending.pop s = .ok (some x,t) ∧ Stack t xs := by
  obtain ⟨nz,get,after⟩ := Slots.less h
  refine ⟨⟨s.slots,Slots.dec s.cursor⟩,?_,after⟩
  simp only [Slots.dec] at get
  simp [walk.Pending.pop,nz,lift,fetch,get,Slots.dec]

end Stack
end RustM4
