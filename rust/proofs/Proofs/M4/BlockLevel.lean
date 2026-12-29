import Proofs.M4.BlockLaunch

/-! Entering a nesting level either installs an exit frame or sets
the stop flag. A refused entry never needs a fabricated value. -/

namespace RustM4.ParserRoom.Blocks.Expr

open Aeneas.Std katlang_kernel RustM3 parser Access.Root
open Targets.Pass (View)

variable {p q : Parser} {a b : raw.Tree} {s u : Stack} {xs : List Action}
  {α : Type} {n : raw.Node}

theorem rejected {r v : reader.Reader} {weight}
    (call : reader.Reader.enter r weight = .ok (false,v)) : v.stopped = true := by
  rw [reader.Reader.enter] at call
  obtain ⟨_,_,call⟩ := returned call
  split at call
  · obtain ⟨_,_,call⟩ := returned call
    cases Result.ok_injective call
    rfl
  obtain ⟨_,_,call⟩ := returned call
  cases Result.ok_injective call

theorem refused {r v : reader.Reader} {stop weight}
    (call : reader.Reader.begin r stop weight = .ok (false,v)) : v.stopped = true := by
  rw [reader.Reader.begin] at call
  obtain ⟨⟨b,_⟩,entry,call⟩ := returned call
  cases b
  · cases Result.ok_injective call;exact rejected entry
  obtain ⟨_,_,call⟩ := returned call
  cases Result.ok_injective call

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

theorem delimited (p : Parser) (what) :
    Launch p.tree p.stack (expression.Parser.delimited p what) := by
  intro q run start
  rw [expression.Parser.delimited] at run
  obtain ⟨⟨_,_⟩,_,run⟩ := returned run
  obtain ⟨⟨_,_⟩,_,run⟩ := returned run
  obtain ⟨⟨b,r⟩,beginAt,run⟩ := returned run
  cases b
  · cases Result.ok_injective run;exact Tail.stopped start (refused beginAt)
  obtain ⟨block,_,run⟩ := returned run
  obtain ⟨⟨_,_⟩,make,run⟩ := returned run
  obtain ⟨⟨i,t⟩,alloc,run⟩ := returned run
  obtain ⟨u,save,run⟩ := returned run
  have ready : Tail u.tree u.stack false := by
    obtain ⟨xs,prior,ok,typed⟩ := start
    obtain ⟨valid,blank,free⟩ := new_rows make ok
    rw [Parser.expression] at save
    obtain ⟨_,push,save⟩ := returned save
    cases Result.ok_injective save
    exact ⟨_,Targets.pushed prior push,enter valid blank free alloc _ _,typed.prepend rfl rfl⟩
  cases block
  · exact Tail.active (Pass.begin_group u i q run ready)
  exact Tail.active (Pass.begin_block u i q run ready)

theorem brackets (p : Parser) (lhs) :
    Launch p.tree p.stack (expression.Parser.brackets p lhs) := by
  intro q run start
  rw [expression.Parser.brackets] at run
  obtain ⟨⟨_,_⟩,_,run⟩ := returned run
  obtain ⟨⟨b,_⟩,beginAt,run⟩ := returned run
  cases b
  · cases Result.ok_injective run;exact Tail.stopped start (refused beginAt)
  obtain ⟨⟨_,_⟩,make,run⟩ := returned run
  obtain ⟨u,plan,run⟩ := returned run
  have ready : Tail u.tree u.stack false :=
    Tail.expr plan (start.move (bundle make).1.stable) rfl rfl rfl rfl
  obtain ⟨_,_,run⟩ := returned run
  split at run
  · cases Result.ok_injective run;exact ready.active
  exact Tail.active (Tail.list run ready)

theorem arguments (p : Parser) (supply) :
    Launch p.tree p.stack (expression.Parser.arguments p supply) := by
  unfold expression.Parser.arguments
  repeat' first | apply delimited | produce_step

end RustM4.ParserRoom.Blocks.Expr
