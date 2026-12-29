import Proofs.M4.ExtentOperators
import Proofs.M4.ExtentLinks

/-! Consume the right operand when appending a comparison
link. A following operator schedules a fresh expression. The final
node stores the exact chain just extended. -/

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

theorem compare (p : Parser) (left prev depth op) :
    Continue p (expression.Parser.comparison p left prev depth op) := by
  intro q run start
  rw [expression.Parser.comparison.eq_def] at run
  obtain ⟨_,_,run⟩ := returned run
  obtain ⟨⟨r,t,v,c,s,o,_,_,_⟩,first,run⟩ := returned run
  have mid : Carry t s := by
    cases prev
    · obtain ⟨⟨_,u⟩,read,first⟩ := returned first
      obtain ⟨⟨_,_⟩,make,first⟩ := returned first
      obtain ⟨_,_,first⟩ := returned first
      cases Result.ok_injective first
      have move : Path.Fixed p.tree p.stack u.tree u.stack := operand _ _ _ _ read
      rw [move.stack]
      exact start.move (move.tree.trans (chain make))
    cases Result.ok_injective first
    exact start
  obtain ⟨_,_,run⟩ := returned run
  obtain ⟨⟨_,u⟩,get,run⟩ := returned run
  obtain ⟨a,add,run⟩ := returned run
  have ready : Path.Fixed t s u.tree u.stack := operand _ _ _ _ get
  obtain ⟨write,low⟩ := link add
  have wait : Wait a u.stack := by
    rw [ready.stack]
    exact (mid.move ready.tree).pay write
  obtain ⟨_,_,run⟩ := returned run
  obtain ⟨_,_,run⟩ := returned run
  obtain ⟨_,_,run⟩ := returned run
  obtain ⟨_,_,run⟩ := returned run
  split at run
  case' isTrue =>
    obtain ⟨_,_,run⟩ := returned run
    split at run
    · obtain ⟨⟨_,_⟩,_,run⟩ := returned run
      obtain ⟨j,save,run⟩ := returned run
      have pending : Wait j.tree j.stack := by
        refine queue (i := 0) ?_ save rfl rfl trivial le_rfl
        exact wait
      exact Tail.active (queue pending run rfl rfl trivial le_rfl)
  all_goals
    refine combine _ _ _ _ _ ?_ _ run wait
    exact low

end Expr

end RustM4.ParserRoom.Extent
