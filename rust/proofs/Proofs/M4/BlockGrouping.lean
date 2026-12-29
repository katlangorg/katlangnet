import Proofs.M4.BlockNodes

/-! A group can return its own scope or copy a sole row. In the
latter case a spread is captured, so only a direct block in a saved
row can be returned as a block. -/

namespace RustM4.ParserRoom.Blocks

open Aeneas.Std katlang_kernel RustM3 parser

variable {a b c : raw.Tree} {xs ys : List Action} {x : Action} {i j : Nat}
  {n : raw.Node} {out : raw.Bundle}

theorem group {id span start}
    (ok : Sound a (.Expr (.Body .Group id start) :: xs))
    (call : raw.Tree.group a id span = .ok (n,b)) : Value b xs n := by
  rw [raw.Tree.group] at call
  obtain ⟨s,read,call⟩ := returned call
  obtain ⟨_,_,call⟩ := returned call
  split at call
  · apply created ok.tail call _ (fun _ _ h => nomatch h)
    intro i h
    cases h
    exact ok.release (List.mem_append_left _ (.head _))
  obtain ⟨_,_,call⟩ := returned call
  split at call
  · exact created ok.tail call (fun _ h => nomatch h) fun _ _ h => nomatch h
  obtain ⟨o,onlyRow,call⟩ := returned call
  cases o
  · exact created ok.tail call (fun _ h => nomatch h) fun _ _ h => nomatch h
  obtain ⟨e,get,call⟩ := returned call
  obtain ⟨⟨f,spread⟩,copy,call⟩ := returned call
  have same : f = e.form := by
    cases h : e.form <;> simp [h] at copy <;> exact copy.1.symm
  subst f
  cases spread
  case true => exact created ok.tail call (fun _ h => nomatch h) fun _ _ h => nomatch h
  obtain ⟨_,_,call⟩ := returned call
  obtain ⟨_,_,call⟩ := returned call
  apply pushed ok.tail call
  · intro i form
    exact ok.adopt (by simp [reserved,read_body read]) onlyRow get form
  intro i p form
  change e.form = .Spread i p at form
  simp [form] at copy

end RustM4.ParserRoom.Blocks
