import Proofs.M4.UseBinary
import Proofs.M4.UseLevel

/-! Scheduling around unary operators. Recovery may insert a new
placeholder and immediately wrap it in a negation. -/

namespace RustM4.ParserRoom.Uses.Expr

open Aeneas.Std katlang_kernel RustM3 parser Access.Root
open Journal (Clean stamp)
open Blocks (consumes produces future reserved block direct Typed Available)

variable {p q : Parser} {a b : raw.Tree} {s u : parser.Stack} {xs : List Action}
  {α : Type} {n : raw.Node}

theorem nested {k : Bool × Parser → Result Parser}
    (stopped : ∀ u, k (false,u) = .ok u)
    (tail : ∀ u : Parser, Launch u.tree u.stack (k (true,u))) :
    Launch p.tree p.stack (Aeneas.Std.bind (expression.Parser.level p) k) := by
  intro q get ok
  obtain ⟨⟨b,u⟩,beginAt,get⟩ := returned get
  obtain ⟨next,stop⟩ := level beginAt ok
  cases b
  · rw [stopped] at get
    cases Result.ok_injective get
    exact Expr.stopped (stop rfl)
  exact tail u q get next

theorem prefix_not (p : Parser) : Launch p.tree p.stack (expression.Parser.prefix_not p) := by
  unfold expression.Parser.prefix_not
  repeat' produce_step

theorem begin_expression (p : Parser) (min) :
    Launch p.tree p.stack (expression.Parser.begin_expression p min) := by
  unfold expression.Parser.begin_expression
  apply nested
  · intro u;rfl
  intro u
  simp only [uncurry_apply_pair,↓reduceIte]
  repeat' first | apply prefix_not | produce_step

theorem inserted (p : Parser) (span op) :
    Launch p.tree p.stack (Aeneas.Std.bind (expression.Parser.placeholder p span)
      (fun u => expression.Parser.negate u op)) := by
  intro q get ok _
  obtain ⟨_,made,run⟩ := returned get
  exact recovered made run ok

theorem unary (p : Parser) : Launch p.tree p.stack (expression.Parser.unary p) := by
  unfold expression.Parser.unary
  apply nested
  · intro u;rfl
  intro u
  simp only [uncurry_apply_pair,↓reduceIte]
  repeat' first | apply inserted | produce_step

open Pass

private theorem remainder {m : Result Parser} (call : m = .ok q)
    (ok : Tail a s false) (next : Pass.Stays a s m) : Active q :=
  Tail.active (next q call ok)

theorem more {out lines} (start : Start p (.Expr (.More out lines)))
    (call : expression.Parser.more p out lines = .ok q) : Active q := by
  rw [expression.Parser.more.eq_def] at call
  obtain ⟨_,read,call⟩ := returned call
  obtain ⟨t,put,call⟩ := returned call
  have mid := start.consume rfl rfl read put
  apply remainder call mid
  repeat' silent_step

end RustM4.ParserRoom.Uses.Expr
