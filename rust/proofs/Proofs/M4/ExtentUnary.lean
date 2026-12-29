import Proofs.M4.ExtentPublished
import Proofs.M4.ExtentLevel
import Proofs.M4.ExtentOperators
import Proofs.M4.ExtentPut

/-! Unary and binary scheduling prepares consumers before
their producers. A completed list item spends its unit exactly at
the write to the designated row table. -/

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

open Path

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
    exact next.stopped (stop rfl)
  exact tail u q get next

theorem prefix_not (p : Parser) : Launch p.tree p.stack (expression.Parser.prefix_not p) := by
  unfold expression.Parser.prefix_not
  repeat' extent_produce

theorem begin_expression (p : Parser) (min) :
    Launch p.tree p.stack (expression.Parser.begin_expression p min) := by
  unfold expression.Parser.begin_expression
  apply nested
  · intro u;rfl
  intro u
  simp only [uncurry_apply_pair,↓reduceIte]
  repeat' first | apply prefix_not | extent_produce

theorem inserted (p : Parser) (span) : Stays p.tree p.stack (expression.Parser.placeholder p span) := by
  unfold expression.Parser.placeholder expression.Parser.yield_node
  repeat' extent_path

theorem unary (p : Parser) : Launch p.tree p.stack (expression.Parser.unary p) := by
  unfold expression.Parser.unary
  apply nested
  · intro u;rfl
  intro u
  simp only [uncurry_apply_pair,↓reduceIte]
  repeat' first | apply inserted | apply negate | extent_produce


open Pass

theorem more {out lines} (start : Start p (.Expr (.More out lines)))
    (call : expression.Parser.more p out lines = .ok q) : Active q := by
  rw [expression.Parser.more.eq_def] at call
  obtain ⟨_,_,call⟩ := returned call
  obtain ⟨t,put,call⟩ := returned call
  have mid : Idle t p.stack := (start.tail rfl).pay (Extent.put put)
  apply Pass.finish call mid
  repeat' extent_step

end Expr

end RustM4.ParserRoom.Extent
