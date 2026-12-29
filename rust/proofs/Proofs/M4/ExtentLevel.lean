import Proofs.M4.ExtentLaunch
import Proofs.M4.ExtentPatterns

/-! Enter a nesting level or stop. Reserve the closing frame
only after allocating the delimiter. A spread member's callee
address survives on that frame. -/

namespace RustM4.ParserRoom.Extent

open Aeneas.Std katlang_kernel RustM3 parser Access.Root
open Configured.Absent (Indexed Indices)
open Meter (width reserve Protected keys key)

variable {a b c : raw.Tree} {xs ys : List Action} {x : Action} {p q : Parser}
  {i j k l : Nat} {n : raw.Node} {out : raw.Bundle} {s u : parser.Stack}
  {ks ls : List Nat}

namespace Expr

open Targets.Pass (View)
open Blocks (consumes produces)

open Pass

theorem in_scope (p : Parser) (id place) :
    Pass.Stays p.tree p.stack (declarations.Parser.scope p id place) := by
  unfold declarations.Parser.scope
  repeat' extent_step

theorem level {flag} (call : expression.Parser.level p = .ok (flag,q))
    (ok : Wait p.tree p.stack) :
    Wait q.tree q.stack ∧ (flag = false → q.input.stopped = true) := by
  rw [expression.Parser.level] at call
  obtain ⟨⟨b,_⟩,entry,call⟩ := returned call
  cases b
  · cases Result.ok_injective call;exact ⟨ok,fun _ => Blocks.Expr.rejected entry⟩
  obtain ⟨_,push,call⟩ := returned call
  cases Result.ok_injective call
  exact ⟨ok.exit push,by simp⟩

theorem delimited (p : Parser) (what) (valid : DelimitedSlot p.tree what) :
    Launch p.tree p.stack (expression.Parser.delimited p what) := by
  intro q run start
  rw [expression.Parser.delimited] at run
  obtain ⟨⟨_,_⟩,_,run⟩ := returned run
  obtain ⟨⟨_,_⟩,_,run⟩ := returned run
  obtain ⟨⟨b,r⟩,beginAt,run⟩ := returned run
  cases b
  · cases Result.ok_injective run;exact Tail.stopped start (Blocks.Expr.refused beginAt)
  obtain ⟨block,_,run⟩ := returned run
  obtain ⟨⟨_,_⟩,make,run⟩ := returned run
  obtain ⟨⟨i,t⟩,alloc,run⟩ := returned run
  obtain ⟨u,save,run⟩ := returned run
  have first := (bundle make).stable.trans (scope alloc (next_bundle make))
  have safe : DelimitedSlot t what := by
    cases what <;> first | exact trivial | exact (first []).toGrowth.supply valid
  have ready : Idle u.tree u.stack := by
    refine queue (i := 1) ?_ save rfl rfl safe le_rfl
    exact start.pay first
  cases block
  · exact Tail.active (in_scope u i .Parentheses q run ready)
  exact Tail.active (in_scope u i .Block q run ready)

theorem brackets (p : Parser) (lhs) :
    Launch p.tree p.stack (expression.Parser.brackets p lhs) := by
  intro q run start
  rw [expression.Parser.brackets] at run
  obtain ⟨⟨_,_⟩,_,run⟩ := returned run
  obtain ⟨⟨b,_⟩,beginAt,run⟩ := returned run
  cases b
  · cases Result.ok_injective run;exact Tail.stopped start (Blocks.Expr.refused beginAt)
  obtain ⟨⟨_,_⟩,make,run⟩ := returned run
  obtain ⟨u,plan,run⟩ := returned run
  have ready : Idle u.tree u.stack := by
    refine queue (i := 1) ?_ plan rfl rfl (next_bundle make) le_rfl
    exact start.pay (bundle make)
  obtain ⟨_,_,run⟩ := returned run
  split at run
  · cases Result.ok_injective run;exact ready.active
  exact Tail.active (queue ready run rfl rfl trivial le_rfl)

theorem arguments (p : Parser) (supply) (valid : SupplySlot p.tree supply) :
    Launch p.tree p.stack (expression.Parser.arguments p supply) := by
  unfold expression.Parser.arguments
  repeat' first | (apply delimited;exact valid) | extent_produce

end Expr

end RustM4.ParserRoom.Extent
