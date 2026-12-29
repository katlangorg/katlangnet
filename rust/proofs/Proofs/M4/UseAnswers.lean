import Proofs.M4.UseGroup
import Proofs.M4.UseTrace
import Proofs.M4.UseStack

/-! Yielding a result ends the handler. A failed chain limit stops
the reader, so that branch cannot publish a result to a clean run. -/

namespace RustM4.ParserRoom.Uses

open Aeneas.Std katlang_kernel RustM3 parser
open Blocks (consumes produces future reserved direct Typed Register Available)

variable {p q : Parser} {a b : raw.Tree} {s u : parser.Stack} {xs ys : List Action}
  {x : Action} {r : Option raw.Node} {c d : Bool}

open Journal (Clean stamp)
open Blocks (block)

structure Done (s : parser.Stack) (xs : List Action) (q : Parser) : Prop where
  stack : q.stack = s
  safe : Safe ⟨q.tree,xs,held q.tree q.result⟩

theorem Done.active (ans : Done s xs q) (stack : Machine.Pending s xs)
    (t : Typed xs true) : Active q := by
  rw [←ans.stack] at stack
  exact .inr ⟨xs,stack,ans.safe,t⟩

theorem held_some (a n) : held a (some n) = direct a n := by simp [held]

theorem yielded {form span chain extra}
    (run : expression.Parser.yield_node p form span chain = .ok q)
    (ok : Safe ⟨p.tree,xs,extra⟩) (use : Space.children ⟨p.tree,xs,extra⟩ form)
    (protect : block form ⊆ extra) : Done p.stack xs q := by
  rw [expression.Parser.yield_node] at run
  obtain ⟨⟨n,t⟩,call,run⟩ := returned run
  cases Result.ok_injective run
  refine ⟨rfl,?_⟩
  change Safe ⟨t,xs,held t (some n)⟩
  rw [held_some]
  exact (ok.emit call use protect).safe

theorem chained {form left depth pos}
    (run : expression.Parser.chained p form left depth pos = .ok q)
    (clean : Clean (stamp q.input)) (ok : Safe ⟨p.tree,xs,[]⟩)
    (use : Space.children ⟨p.tree,xs,[]⟩ form) (plain : block form = []) : Done p.stack xs q := by
  rw [expression.Parser.chained] at run
  obtain ⟨_,_,run⟩ := returned run
  split at run
  · obtain ⟨_,stop,run⟩ := returned run
    rw [reader.Reader.reject_chain] at stop
    obtain ⟨_,_,stop⟩ := returned stop
    cases Result.ok_injective stop
    cases Result.ok_injective run
    exact Bool.noConfusion (show true = false from clean.2)
  obtain ⟨_,_,run⟩ := returned run
  exact yielded run ok use (by rw [plain])

theorem text {f t} (run : grammar.text_form t = .ok f) (z : Space) :
    z.children f ∧ block f = [] := by
  rw [grammar.text_form] at run
  cases h : t.payload <;> rw [h] at run <;> simp at run
  subst f
  exact ⟨trivial,rfl⟩

end RustM4.ParserRoom.Uses
