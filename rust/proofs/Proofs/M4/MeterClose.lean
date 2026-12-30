import Proofs.M4.MeterCalls

/-! Closing a body either stores its value directly or constructs
a single block argument before completing the call. -/

namespace RustM4.ParserRoom.Meter

open Aeneas.Std katlang_kernel RustM3 parser Access.Root
open Journal (OnTape Tracked stamp)

variable {r v y : reader.Reader} {p q : Parser} {w : Driver.SourceFile}
  {a b c : raw.Tree} {s u : parser.Stack} {xs ys : List Action}
  {x : Action} {i j k : Nat} {n : raw.Node} {out : raw.Bundle}

theorem close_body (p : Parser) (what body start) :
    Work p.tree p.stack 6 (expression.Parser.close_body p what body start) := by
  intro q get
  rw [expression.Parser.close_body.eq_def] at get
  obtain ⟨⟨_,_⟩,_,get⟩ := returned get
  obtain ⟨r,_,get⟩ := returned get
  obtain ⟨_,_,get⟩ := returned get
  obtain ⟨_,_,get⟩ := returned get
  cases what with
  | Group =>
    obtain ⟨⟨_,_⟩,make,get⟩ := returned get
    cases Result.ok_injective get
    exact ((group make).flow p.stack).raise (by decide)
  | Block =>
    exact (node (f := .Block body) (p := { p with input := r }) (fun _ => trivial) _ get).raise (by decide)
  | Arguments supply =>
    obtain ⟨has,_,get⟩ := returned get
    obtain ⟨⟨t,rows⟩,init,get⟩ := returned get
    have cost : Spent p.tree t 3 := by
      cases has
      · obtain ⟨_,_,init⟩ := returned init
        cases Result.ok_injective init
        exact (Spent.refl _).raise (by decide)
      obtain ⟨⟨_,_⟩,make,init⟩ := returned init
      obtain ⟨⟨_,_⟩,vec,init⟩ := returned init
      obtain ⟨_,put,init⟩ := returned init
      cases Result.ok_injective init
      exact (emit make (fun _ => trivial)).trans (single vec put)
    exact (cost.flow p.stack).trans
      (finish_call {p with input := r,tree := t} supply (some rows) _ q get)
  | Trailing supply =>
    obtain ⟨⟨_,_⟩,make,get⟩ := returned get
    obtain ⟨⟨_,_⟩,vec,get⟩ := returned get
    obtain ⟨_,put,get⟩ := returned get
    have cost := (emit make (fun _ => trivial)).trans (single vec put)
    exact (cost.flow p.stack).trans (finish_call _ _ _ _ _ get)

end RustM4.ParserRoom.Meter
