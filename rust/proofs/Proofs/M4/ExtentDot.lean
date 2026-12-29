import Proofs.M4.ExtentIdentifier
import Proofs.M4.ExtentCalls
import Proofs.M4.ExtentLevel

/-! On the spread route the callee is the fallback node
created by the name reader. Carry that same address into both
immediate and delimited calls. -/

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

theorem dot (p : Parser) (receiver token) :
    Continue p (expression.Parser.dot p receiver token) := by
  intro q run current
  rw [expression.Parser.dot] at run
  obtain ⟨same,_,run⟩ := returned run
  cases same
  case' false =>
    obtain ⟨decl,_,run⟩ := returned run
    cases decl
    case true =>
      obtain ⟨⟨_,_⟩,_,run⟩ := returned run
      obtain ⟨_,_,run⟩ := returned run
      obtain ⟨_,_,run⟩ := returned run
      cases Result.ok_injective run
      exact Tail.active current
  case' true =>
    obtain ⟨leads,_,run⟩ := returned run
    cases leads
    case' true =>
      obtain ⟨decl,_,run⟩ := returned run
      cases decl
      case true =>
        obtain ⟨⟨_,_⟩,_,run⟩ := returned run
        obtain ⟨_,_,run⟩ := returned run
        obtain ⟨_,_,run⟩ := returned run
        cases Result.ok_injective run
        exact Tail.active current
  all_goals
    obtain ⟨⟨o,u⟩,read,run⟩ := returned run
    obtain ⟨mid,found⟩ := dot_name read current
    cases o with
    | none => cases Result.ok_injective run; exact mid.active
    | some pair =>
      have low := found pair rfl
      rcases pair with ⟨_,_⟩
      obtain ⟨_,_,run⟩ := returned run
      obtain ⟨_,_,run⟩ := returned run
      obtain ⟨supply,route,run⟩ := returned run
      have slot : SupplySlot u.tree supply := by
        split at route <;> cases Result.ok_injective route
        · exact low
        exact trivial
      obtain ⟨_,_,run⟩ := returned run
      split at run
      · exact arguments u _ slot _ run (mid.less (Nat.zero_le _))
      exact call_result run slot trivial (mid.less (Nat.zero_le _))

theorem postfix_spread (call : expression.Parser.postfix_spread p n = .ok q)
    (current : Carry p.tree p.stack) :
    Active q := by
  rw [expression.Parser.postfix_spread] at call
  obtain ⟨_,_,call⟩ := returned call
  obtain ⟨⟨_,r⟩,_,call⟩ := returned call
  obtain ⟨_,_,call⟩ := returned call
  split at call
  · obtain ⟨_,_,call⟩ := returned call
    refine combine {p with input := r} _ _ _ _ ?_ _ call (current.less (Nat.zero_le _))
    exact trivial
  obtain ⟨_,_,call⟩ := returned call
  obtain ⟨_,_,call⟩ := returned call
  obtain ⟨_,_,call⟩ := returned call
  obtain ⟨_,_,call⟩ := returned call
  cases Result.ok_injective call
  exact Tail.active current

end Expr

end RustM4.ParserRoom.Extent
