import Proofs.M4.ExtentFrames

/-! The type of the next action says whether it may consume
the register. The balance can be prepared before the producer
runs. Only a live consumer must already have its unit. -/

namespace RustM4.ParserRoom.Extent

open Aeneas.Std katlang_kernel RustM3 parser
open Configured.Absent (Indexed Indices)
open Meter (width reserve Protected keys key)

variable {a b c : raw.Tree} {xs ys : List Action} {x : Action} {p q : Parser}
  {i j k l : Nat} {n : raw.Node} {out : raw.Bundle} {s u : parser.Stack}
  {ks ls : List Nat}

open Blocks (consumes produces Typed)
variable {r d : Bool}

theorem Tail.less (h : Tail a s d i) (le : j ≤ i) : Tail a s d j := by
  obtain ⟨xs,stack,t,saved⟩ := h
  exact ⟨xs,stack,t,saved.less le⟩

theorem Tail.pay (h : Tail a s d i) (step : Pays a b i j) : Tail b s d j := by
  obtain ⟨xs,stack,t,saved⟩ := h
  exact ⟨xs,stack,t,saved.change (step _)⟩

theorem Tail.move (h : Tail a s d i) (step : Stable a b) : Tail b s d i :=
  h.pay (step.less (by omega))

theorem Tail.push (h : Tail a s d i) {x : Action} (call : parser.Stack.push s x = .ok u)
    (before : consumes x = r) (after : produces x = d)
    (empty : key x = []) (safe : Slot a x) (le : j + pending x ≤ i) :
    Tail a u r j := by
  obtain ⟨xs,stack,t,saved⟩ := h
  exact ⟨_,Targets.pushed stack call,t.prepend before after,saved.push empty safe le⟩

theorem Tail.exit (h : Tail a s d i) (call : parser.Stack.push s .Exit = .ok u) :
    Tail a u d i := by
  obtain ⟨xs,stack,t,saved⟩ := h
  exact ⟨_,Targets.pushed stack call,by rw [Typed]; exact t,
    saved.push rfl trivial (Nat.le_refl _)⟩

theorem Tail.active (h : Tail p.tree p.stack d (coin d)) : Active p := by
  obtain ⟨xs,stack,t,saved⟩ := h
  exact ⟨xs,d,stack,saved,fun _ => t⟩

theorem Tail.stopped (h : Tail p.tree p.stack d i) (stop : p.input.stopped = true) : Active p := by
  obtain ⟨xs,stack,_,saved⟩ := h
  exact ⟨xs,false,stack,saved.less (Nat.zero_le _),by simp [stop]⟩

theorem Start.slot (h : Start p x) : Slot p.tree x := by
  obtain ⟨_,_,_,saved⟩ := h
  exact saved.slot

theorem Start.tail (h : Start p x) (none : key x = []) :
    Tail p.tree p.stack (produces x) (coin (consumes x) + pending x) := by
  obtain ⟨xs,stack,t,saved⟩ := h
  exact ⟨xs,stack,t,saved.pop none⟩

theorem Start.pop {m : Parser} (h : Active m) (live : m.input.stopped = false)
    (pop : parser.Stack.pop m.stack = .ok (some x,s)) (notExit : x ≠ .Exit) :
    Start {m with stack := s} x := by
  obtain ⟨xs,flag,stack,saved,typed⟩ := h
  cases xs with
  | nil => rw [Machine.done stack] at pop;cases Result.ok_injective pop
  | cons y ys =>
    obtain ⟨after,get,next⟩ := Machine.pop stack
    have pair := Result.ok_injective (get.symm.trans pop)
    have act : y = x := Option.some.inj (congrArg Prod.fst pair)
    have stackEq : after = s := congrArg Prod.snd pair
    subst y after
    obtain ⟨ready,t⟩ := (typed live).start notExit
    refine ⟨ys,next,t,saved.less ?_⟩
    cases truth : consumes x
    · exact Nat.zero_le _
    rw [ready truth]

end RustM4.ParserRoom.Extent
