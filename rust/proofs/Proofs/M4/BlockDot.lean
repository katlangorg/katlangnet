import Proofs.M4.BlockIdentifier
import Proofs.M4.BlockLevel

/-! A failed member lookup can leave the receiver in the register.
Starting arguments suspends that obligation. A completed call gives
a new result or a stopped reader. -/

namespace RustM4.ParserRoom.Blocks.Expr

open Aeneas.Std katlang_kernel RustM3 parser Access.Root
open Targets.Pass (View)

variable {p q : Parser} {a b : raw.Tree} {s u : Stack} {xs : List Action}
  {α : Type} {n : raw.Node}

theorem call_result {supply args span}
    (call : expression.Parser.complete_call p supply args span = .ok q)
    (current : Carry p.tree p.stack p.result) : Active q := by
  obtain ⟨_,stack,ok,t,_⟩ := current
  exact (complete_call call ok).active stack t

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
      exact Carry.active current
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
        exact Carry.active current
  all_goals
    obtain ⟨⟨o,u⟩,read,run⟩ := returned run
    have mid := dot_name read current
    cases o with
    | none => cases Result.ok_injective run; exact mid.active
    | some pair =>
      rcases pair with ⟨_,_⟩
      obtain ⟨_,_,run⟩ := returned run
      obtain ⟨_,_,run⟩ := returned run
      obtain ⟨_,_,run⟩ := returned run
      obtain ⟨_,_,run⟩ := returned run
      split at run
      · exact arguments u _ _ run mid.tail
      exact call_result run mid

theorem postfix_spread (call : expression.Parser.postfix_spread p n = .ok q)
    (current : Carry p.tree p.stack p.result) (last : Parser.last p = .ok n) :
    Active q := by
  rw [expression.Parser.postfix_spread] at call
  obtain ⟨_,_,call⟩ := returned call
  obtain ⟨⟨_,r⟩,_,call⟩ := returned call
  obtain ⟨_,_,call⟩ := returned call
  split at call
  · obtain ⟨_,_,call⟩ := returned call
    obtain ⟨xs,prior,ok,t,val⟩ := current
    have answer := chained (p := {p with input := r}) call ok (fun _ h => nomatch h)
      (fun i pos eq => by cases eq;exact val.last last)
    exact answer.active prior t
  obtain ⟨_,_,call⟩ := returned call
  obtain ⟨_,_,call⟩ := returned call
  obtain ⟨_,_,call⟩ := returned call
  obtain ⟨_,_,call⟩ := returned call
  cases Result.ok_injective call
  exact Carry.active current

theorem last_saved {step} (last : Parser.last p = .ok n)
    (call : Parser.expression p step = .ok q) : Parser.last q = .ok n := by
  rw [Parser.expression] at call
  obtain ⟨_,_,call⟩ := returned call
  cases Result.ok_injective call
  exact last

theorem strip {v}
    (call : expression.Parser.strip_spreads p n = .ok v)
    (current : Carry p.tree p.stack p.result) (last : Parser.last p = .ok n) :
    Carry p.tree p.stack (some v) := by
  obtain ⟨xs,prior,ok,t,val⟩ := current
  exact ⟨xs,prior,ok,t,(stripped p n v call (val.last last)).register⟩

end RustM4.ParserRoom.Blocks.Expr
