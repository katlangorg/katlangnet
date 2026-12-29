import Proofs.M4.ParserEntries

/-! Address payloads on pending callbacks. The stack stores only the
active prefix in reverse order. A popped frame can be overwritten and
an inactive slot does not have to satisfy the invariant. -/

namespace RustM4.ParserRoom

open Aeneas.Std katlang_kernel RustM3 RustM2 parser

def SupplyName (t : Units) : expression.Supply → Prop
  | .Member _ spelling _ _ => Words.Within t spelling
  | .Call _ | .SpreadReceiver .. => True

def DelimitedName (t : Units) : expression.Delimited → Prop
  | .Group | .Block => True
  | .Arguments supply | .Trailing supply => SupplyName t supply

def ExpressionSlots (t : Units) : expression.Step → Prop
  | .List i _ | .More i _ | .Brackets _ i _ => i.val < Usize.max
  | .Body k _ _ => DelimitedName t k
  | _ => True

def BodySlots : declarations.BodyStep → Prop
  | .Property _ _ _ _ i => i.val < Usize.max
  | .Clause p => p.rows.val < Usize.max
  | .Assignment a => a.rows.val < Usize.max
  | .More o | .Target o => o.items.val < Usize.max
  | _ => True

def ActionSlots (t : Units) : Action → Prop
  | .Expr step => ExpressionSlots t step
  | .Body step => BodySlots step
  | .Pattern (.Close _ i _ _) => i.val < Usize.max
  | _ => True

def ReadyStack (t : Units) (s : Stack) : Prop :=
  ∃ xs, Machine.Pending s xs ∧ ∀ x ∈ xs, ActionSlots t x

variable {t : Units} {s u : Stack} {x : Action}

theorem ReadyStack.start (w : Driver.SourceFile) : ReadyStack w.text w.initial.stack := by
  refine ⟨_,w.start.frames,?_⟩
  intro x mem
  cases List.mem_singleton.mp mem
  exact trivial

private theorem stack_left (length : s.depth.val ≤ s.slots.val.length)
    (call : Stack.push s x = .ok u) : s.depth.val < Usize.max := by
  have edit : core.slice.Slice.get_mut (core.slice.index.SliceIndexUsizeSlice Action)
      s.slots.slice s.depth =
      .ok (s.slots.val[s.depth.val]?,s.slots.slice.set_opt s.depth) := RustM3.update _ _
  cases get : s.slots.val[s.depth.val]? with
  | some a => exact (List.getElem?_eq_some_iff.mp get).choose.trans_le s.slots.property
  | none =>
    simp [Stack.push,lift,alloc.vec.Vec.deref_mut,edit,get,Slots.untouched] at call
    obtain ⟨_,push,_⟩ := returned call
    have le := List.getElem?_eq_none_iff.mp get
    have room := push_slot push
    simpa [show s.depth.val = s.slots.val.length from by omega] using room

theorem ReadyStack.push (ok : ReadyStack t s) (call : Stack.push s x = .ok u)
    (safe : ActionSlots t x) : ReadyStack t u := by
  obtain ⟨xs,prior,seen⟩ := ok
  have room := stack_left (s := s) (by
    obtain ⟨tail,shape⟩ := Slots.data prior
    simp [shape,Slots.size prior]) call
  obtain ⟨_,put,pending⟩ := Machine.push prior x (by rw [← Slots.size prior];exact room)
  cases Result.ok_injective (put.symm.trans call)
  exact ⟨x :: xs,pending,List.forall_mem_cons.mpr ⟨safe,seen⟩⟩

theorem ReadyStack.pop (ok : ReadyStack t s) (call : Stack.pop s = .ok (some x,u)) :
    ActionSlots t x ∧ ReadyStack t u := by
  obtain ⟨xs,prior,seen⟩ := ok
  cases xs with
  | nil => rw [Machine.done prior] at call;cases Result.ok_injective call
  | cons y ys =>
    obtain ⟨_,get,pending⟩ := Machine.pop prior
    cases Result.ok_injective (get.symm.trans call)
    exact ⟨(List.forall_mem_cons.mp seen).1,ys,pending,(List.forall_mem_cons.mp seen).2⟩

end RustM4.ParserRoom
