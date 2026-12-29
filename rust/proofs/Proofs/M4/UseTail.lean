import Proofs.M4.UsePlain
import Proofs.M4.UseMembers
import Proofs.M4.UsePut

/-! States between actions. A result that can still be consumed
protects its block. All older operands have already become ordinary.
The active prefix of the parser stack determines its logical frames. -/

namespace RustM4.ParserRoom.Uses

open Aeneas.Std katlang_kernel RustM3 parser
open Blocks (direct Typed consumes produces Register)

variable {p q : Parser} {a b : raw.Tree} {s u : parser.Stack} {xs ys : List Action}
  {x : Action} {r : Option raw.Node} {c d : Bool}

def held (a : raw.Tree) (r : Option raw.Node) := r.toList.flatMap (direct a)

def Tail (a : raw.Tree) (s : parser.Stack) (ready : Bool) :=
  ∃ xs, Machine.Pending s xs ∧ Safe ⟨a,xs,[]⟩ ∧ Typed xs ready

def Carry (a : raw.Tree) (s : parser.Stack) (r : Option raw.Node) :=
  ∃ xs, Machine.Pending s xs ∧ Safe ⟨a,xs,held a r⟩ ∧ Typed xs true

def Active (p : Parser) :=
  Tail p.tree p.stack false ∨ Carry p.tree p.stack p.result

def Start (p : Parser) (x : Action) :=
  ∃ xs, Machine.Pending p.stack xs ∧ Typed xs (produces x) ∧
    Safe ⟨p.tree,x :: xs,if consumes x then held p.tree p.result else []⟩ ∧
    (consumes x = true → Register p.tree (x :: xs) p.result)

theorem one_stack (first : Machine.Pending s xs) (second : Machine.Pending s ys) : xs = ys := by
  obtain ⟨size,t,front⟩ := first
  obtain ⟨len,v,last⟩ := second
  have eq := congrArg (List.take s.depth.val) (front.symm.trans last)
  have cut : s.depth.val = xs.reverse.length := by simpa using size
  have stop : s.depth.val = ys.reverse.length := by simpa using len
  have left : (xs.reverse ++ t).take s.depth.val = xs.reverse := by rw [cut,List.take_left]
  have right : (ys.reverse ++ v).take s.depth.val = ys.reverse := by rw [stop,List.take_left]
  rw [left,right] at eq
  exact List.reverse_inj.mp eq

theorem Start.tail (h : Start p x) : Tail p.tree p.stack (produces x) := by
  obtain ⟨xs,stack,t,ok,_⟩ := h
  exact ⟨xs,stack,ok.pop.safe,t⟩

theorem Start.carry (h : Start p x) (need : consumes x = true)
    (next : produces x = true) : Carry p.tree p.stack p.result := by
  obtain ⟨xs,stack,t,ok,_⟩ := h
  rw [next] at t
  rw [ite_eq_left need] at ok
  have keep := ok.transfer (v := held p.tree p.result) (fun _ m => List.mem_append_right _ m)
  exact ⟨xs,stack,keep.safe,t⟩

theorem Tail.move (h : Tail a s c) (step : Quiet a b) : Tail b s c := by
  obtain ⟨xs,stack,ok,t⟩ := h
  exact ⟨xs,stack,(step xs ok).safe,t⟩

theorem Tail.active (h : Tail p.tree p.stack false) : Active p := .inl h

theorem Carry.active (h : Carry p.tree p.stack p.result) : Active p := .inr h

theorem Carry.tail (h : Carry a s r) : Tail a s true := by
  obtain ⟨xs,stack,ok,t⟩ := h
  exact ⟨xs,stack,ok.drop.safe,t⟩

end RustM4.ParserRoom.Uses
