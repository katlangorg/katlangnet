import Proofs.M4.AssignmentAttach

/-! Only the active prefix of the parser stack matters. Unrelated
callbacks may accumulate on top of it. A pattern callback carries a
write permission, while an assignment callback reserves its targets. -/

namespace RustM4.ParserRoom.Targets

open Aeneas.Std katlang_kernel RustM3 parser

variable {s u v : Stack} {a b c : raw.Tree} {x : Action} {xs : List Action}

theorem pushed (prior : Machine.Pending s xs) (call : Stack.push s x = .ok u) :
    Machine.Pending u (x :: xs) := by
  have room : s.depth.val < Usize.max := by
    have access : core.slice.Slice.get_mut (core.slice.index.SliceIndexUsizeSlice Action)
        s.slots.slice s.depth =
        .ok (s.slots.val[s.depth.val]?,s.slots.slice.set_opt s.depth) := RustM3.update _ _
    cases get : s.slots.val[s.depth.val]? with
    | some a => exact (List.getElem?_eq_some_iff.mp get).choose.trans_le s.slots.property
    | none =>
      simp [Stack.push,lift,alloc.vec.Vec.deref_mut,access,get,Slots.untouched] at call
      obtain ⟨_,push,_⟩ := returned call
      have length : s.depth.val ≤ s.slots.val.length := by
        obtain ⟨_,shape⟩ := Slots.data prior
        simp [shape,Slots.size prior]
      have eq := Nat.le_antisymm length (List.getElem?_eq_none_iff.mp get)
      simpa [eq] using push_slot push
  obtain ⟨_,put,pending⟩ := Machine.push prior x (by rw [← Slots.size prior];exact room)
  cases Result.ok_injective (put.symm.trans call)
  exact pending

def Passive (s u : Stack) := ∀ xs, Machine.Pending s xs →
  ∃ ys, Machine.Pending u ys ∧ ys.flatMap hold = xs.flatMap hold ∧ ys.flatMap uses = xs.flatMap uses

theorem Passive.refl (s : Stack) : Passive s s := fun xs prior => ⟨xs,prior,rfl,rfl⟩

theorem Passive.trans (f : Passive s u) (g : Passive u v) : Passive s v := by
  intro xs h
  obtain ⟨ys,p,e,k⟩ := f xs h
  obtain ⟨zs,q,d,l⟩ := g ys p
  exact ⟨zs,q,d.trans e,l.trans k⟩

theorem Passive.push (call : Stack.push s x = .ok u)
    (none : hold x = []) (idle : uses x = []) : Passive s u :=
  fun _ h => ⟨_,pushed h call,by rw [List.flatMap_cons,none,List.nil_append],
    by rw [List.flatMap_cons,idle,List.nil_append]⟩

theorem Guarded.exchange {ys : List Action} (h : Guarded a xs)
    (saved : ys.flatMap hold = xs.flatMap hold) (idle : ys.flatMap uses = xs.flatMap uses) :
    Guarded a ys := by
  have same : reserved a ys = reserved a xs := by rw [reserved,saved];rfl
  refine ⟨by rw [same];exact h.distinct,?_,?_⟩
  · rw [same];exact h.assigned
  intro k mem
  rw [idle] at mem
  rw [Writable,same]
  exact h.editable k mem

structure Flow (a : raw.Tree) (s : Stack) (b : raw.Tree) (u : Stack) : Prop where
  tree : Keeps a b
  stack : Passive s u

theorem Flow.refl (a s) : Flow a s a s := ⟨.refl _,.refl _⟩

theorem Flow.trans (f : Flow a s b u) (g : Flow b u c v) :
    Flow a s c v := ⟨f.tree.trans g.tree,f.stack.trans g.stack⟩

theorem Flow.carry {p q : Parser} (f : Flow p.tree p.stack q.tree q.stack) (h : Protected p) :
    Protected q := by
  obtain ⟨xs,prior,guarded⟩ := h
  obtain ⟨ys,next,saved,idle⟩ := f.stack _ prior
  exact ⟨ys,next,(guarded.keep f.tree).exchange saved idle⟩

theorem Flow.apply {p : Parser} (f : Flow a s p.tree p.stack)
    (prior : Machine.Pending s xs) (guarded : Guarded a xs) : Protected p := by
  obtain ⟨ys,next,saved,idle⟩ := f.stack _ prior
  exact ⟨ys,next,(guarded.keep f.tree).exchange saved idle⟩

end RustM4.ParserRoom.Targets
