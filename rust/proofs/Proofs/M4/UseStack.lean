import Proofs.M4.UseTail

/-! Scheduling passive actions can save ordinary addresses. A saved
receiver remains ordinary while its arguments are being parsed. -/

namespace RustM4.ParserRoom.Uses

open Aeneas.Std katlang_kernel RustM3 parser
open Blocks (consumes produces future reserved direct Typed Register Available)

variable {p q : Parser} {a b : raw.Tree} {s u : parser.Stack} {xs ys : List Action}
  {x : Action} {r : Option raw.Node} {c d : Bool}

theorem Tail.push (h : Tail a s d) (push : parser.Stack.push s x = .ok u)
    (before : consumes x = c) (after : produces x = d)
    (empty : future x = []) (idle : reserved a x = [])
    (valid : ∀ xs, Safe ⟨a,xs,[]⟩ → Space.frame ⟨a,xs,[]⟩ x) : Tail a u c := by
  obtain ⟨xs,stack,ok,t⟩ := h
  exact ⟨_,Targets.pushed stack push,(ok.push empty idle (valid xs ok)).safe,
    t.prepend before after⟩

theorem Tail.exit (h : Tail a s c) (push : parser.Stack.push s .Exit = .ok u) :
    Tail a u c := by
  obtain ⟨xs,stack,ok,t⟩ := h
  exact ⟨_,Targets.pushed stack push,(ok.push (x := .Exit) rfl rfl trivial).safe,by rw [Typed];exact t⟩

theorem Carry.push (h : Carry a s r) (push : parser.Stack.push s x = .ok u)
    (before : consumes x = true) (after : produces x = true)
    (empty : future x = []) (idle : reserved a x = [])
    (valid : ∀ xs, Safe ⟨a,xs,held a r⟩ → Space.frame ⟨a,xs,held a r⟩ x) :
    Carry a u r := by
  obtain ⟨xs,stack,ok,t⟩ := h
  exact ⟨_,Targets.pushed stack push,(ok.push empty idle (valid xs ok)).safe,
    t.prepend before after⟩

theorem current {n} (call : Parser.last p = .ok n) : held p.tree p.result = direct p.tree n := by
  rw [Parser.last] at call
  cases h : p.result <;> rw [h] at call
  · simp at call
  cases Result.ok_injective call
  simp [held]

theorem Start.last {n} (beginAt : Start p x) (need : consumes x = true)
    (read : Parser.last p = .ok n) :
    ∃ xs, Machine.Pending p.stack xs ∧ Typed xs (produces x) ∧
      Safe ⟨p.tree,x :: xs,direct p.tree n⟩ ∧ Available p.tree xs n := by
  obtain ⟨xs,stack,t,ok,reg⟩ := beginAt
  rw [ite_eq_left need,current read] at ok
  exact ⟨xs,stack,t,ok,((reg need).last read).drop⟩

theorem Start.consume {n out} (h : Start p x) (need : consumes x = true)
    (rest : produces x = false) (read : Parser.last p = .ok n)
    (call : raw.Tree.put p.tree out n = .ok b) :
    Tail b p.stack false := by
  obtain ⟨xs,prior,t,ok,avail⟩ := h.last need read
  rw [rest] at t
  have move := ok.transfer (v := direct p.tree n) (fun _ m => List.mem_append_right _ m)
  exact ⟨xs,prior,(move.safe.consume call avail).safe,t⟩

end RustM4.ParserRoom.Uses
