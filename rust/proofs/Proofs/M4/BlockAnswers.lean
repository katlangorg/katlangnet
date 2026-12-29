import Proofs.M4.BlockGrouping
import Proofs.M4.BlockScratch

/-! A returned expression is held only until the next consuming
action. Exceeding the chain limit stops dispatch before any consumer
can read a stale value. -/

namespace RustM4.ParserRoom.Blocks

open Aeneas.Std katlang_kernel RustM3 parser

open expression

variable {p q : Parser} {s : Stack} {xs : List Action} {n : raw.Node}

structure Done (s : Stack) (xs : List Action) (q : Parser) : Prop where
  stack : q.stack = s
  sound : Sound q.tree xs
  value : q.input.stopped = false → Register q.tree xs q.result

theorem Register.last (ok : Register p.tree xs p.result) (read : Parser.last p = .ok n) :
    Available p.tree xs n := by
  rw [Parser.last] at read
  cases h : p.result <;> rw [h] at read
  · simp at read
  cases Result.ok_injective read
  exact ok _ h

theorem yielded {form span chain}
    (run : expression.Parser.yield_node p form span chain = .ok q) (ok : Sound p.tree xs)
    (bare : ∀ i, form = .Block i → Free p.tree xs i.val)
    (nested : ∀ i pos, form = .Spread i pos → Available p.tree xs i) :
    Done p.stack xs q := by
  rw [expression.Parser.yield_node] at run
  obtain ⟨⟨_,_⟩,call,run⟩ := returned run
  cases Result.ok_injective run
  have v := created ok call bare nested
  exact ⟨rfl,v.1,fun _ => v.2.register⟩

theorem chained {form left depth pos}
    (run : expression.Parser.chained p form left depth pos = .ok q) (ok : Sound p.tree xs)
    (bare : ∀ i, form = .Block i → Free p.tree xs i.val)
    (nested : ∀ i atPos, form = .Spread i atPos → Available p.tree xs i) :
    Done p.stack xs q := by
  rw [expression.Parser.chained] at run
  obtain ⟨_,_,run⟩ := returned run
  split at run
  · obtain ⟨_,stop,run⟩ := returned run
    rw [reader.Reader.reject_chain] at stop
    obtain ⟨_,_,stop⟩ := returned stop
    cases Result.ok_injective stop
    cases Result.ok_injective run
    exact ⟨rfl,ok,fun h => nomatch h⟩
  obtain ⟨_,_,run⟩ := returned run
  exact yielded run ok bare nested

theorem close_brackets {lhs items pos} (ok : Sound p.tree xs)
    (run : expression.Parser.close_brackets p lhs items pos = .ok q) :
    Done p.stack xs q := by
  rw [expression.Parser.close_brackets] at run
  obtain ⟨r,_,run⟩ := returned run
  obtain ⟨_,_,run⟩ := returned run
  cases lhs <;> obtain ⟨_,_,run⟩ := returned run
  · exact yielded (p := {p with input := r}) run ok (fun _ h => nomatch h) fun _ _ h => nomatch h
  exact chained (p := {p with input := r}) run ok (fun _ h => nomatch h) fun _ _ h => nomatch h

end RustM4.ParserRoom.Blocks
