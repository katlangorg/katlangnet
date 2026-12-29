import Proofs.M4.UseLaunch

/-! Entering the parser's nesting budget and allocating suspended
operands for delimiters and selectors. -/

namespace RustM4.ParserRoom.Uses.Expr

open Aeneas.Std katlang_kernel RustM3 parser Access.Root
open Journal (Clean stamp)
open Blocks (consumes produces future reserved block direct Typed Available)

variable {p q : Parser} {a b : raw.Tree} {s u : parser.Stack} {xs : List Action}
  {α : Type} {n : raw.Node}

open Blocks.Expr (rejected refused)

theorem level {flag} (call : expression.Parser.level p = .ok (flag,q))
    (ok : Tail p.tree p.stack true) :
    Tail q.tree q.stack true ∧ (flag = false → q.input.stopped = true) := by
  rw [expression.Parser.level] at call
  obtain ⟨⟨b,_⟩,entry,call⟩ := returned call
  cases b
  · cases Result.ok_injective call;exact ⟨ok,fun _ => rejected entry⟩
  obtain ⟨_,push,call⟩ := returned call
  cases Result.ok_injective call
  exact ⟨ok.exit push,by simp⟩

theorem delimited {what} (run : expression.Parser.delimited p what = .ok q)
    (prior : Machine.Pending p.stack xs) (ok : Safe ⟨p.tree,xs,[]⟩) (typed : Typed xs true)
    (inputs : Input ⟨p.tree,xs,[]⟩ what) : Valid q := by
  rw [expression.Parser.delimited] at run
  obtain ⟨⟨_,_⟩,_,run⟩ := returned run
  obtain ⟨⟨_,_⟩,_,run⟩ := returned run
  obtain ⟨⟨b,r⟩,beginAt,run⟩ := returned run
  cases b
  · cases Result.ok_injective run;exact stopped (refused beginAt)
  obtain ⟨isBlock,_,run⟩ := returned run
  obtain ⟨⟨_,_⟩,make,run⟩ := returned run
  obtain ⟨⟨i,t⟩,alloc,run⟩ := returned run
  obtain ⟨u,save,run⟩ := returned run
  have ready : Tail u.tree u.stack false := by
    rw [Parser.expression] at save
    obtain ⟨_,push,save⟩ := returned save
    cases Result.ok_injective save
    exact ⟨_,Targets.pushed prior push,ok.delimiter make alloc _ inputs,typed.prepend rfl rfl⟩
  intro _
  cases isBlock
  · exact Tail.active (Pass.begin_group u i q run ready)
  exact Tail.active (Pass.begin_block u i q run ready)

theorem brackets {lhs} (run : expression.Parser.brackets p lhs = .ok q)
    (prior : Machine.Pending p.stack xs) (ok : Safe ⟨p.tree,xs,[]⟩) (typed : Typed xs true)
    (items : ∀ i, lhs = some i → Space.node ⟨p.tree,xs,[]⟩ i) : Valid q := by
  rw [expression.Parser.brackets] at run
  obtain ⟨⟨_,_⟩,_,run⟩ := returned run
  obtain ⟨⟨b,_⟩,beginAt,run⟩ := returned run
  cases b
  · cases Result.ok_injective run;exact stopped (refused beginAt)
  obtain ⟨⟨out,_⟩,make,run⟩ := returned run
  obtain ⟨u,plan,run⟩ := returned run
  have ready : Tail u.tree u.stack false := by
    obtain ⟨step,dest⟩ := ok.bundle make
    rw [Parser.expression] at plan
    obtain ⟨_,push,plan⟩ := returned plan
    cases Result.ok_injective plan
    have move := step.safe.push (x := .Expr (.Brackets lhs out p.input.at)) rfl rfl
      ⟨fun i eq => step.node (items i eq),dest⟩
    exact ⟨_,Targets.pushed prior push,move.safe,typed.prepend rfl rfl⟩
  obtain ⟨_,_,run⟩ := returned run
  intro _
  split at run
  · cases Result.ok_injective run;exact ready.active
  exact Tail.active (Tail.list run ready)

theorem arguments {supply} (run : expression.Parser.arguments p supply = .ok q)
    (prior : Machine.Pending p.stack xs) (ok : Safe ⟨p.tree,xs,[]⟩) (typed : Typed xs true)
    (inputs : Space.supply ⟨p.tree,xs,[]⟩ supply) : Valid q := by
  rw [expression.Parser.arguments] at run
  obtain ⟨_,_,run⟩ := returned run
  split at run <;> exact delimited run prior ok typed inputs

end RustM4.ParserRoom.Uses.Expr
