import Proofs.M4.UseIdentifier
import Proofs.M4.UseLevel

/-! A missing spelling retains the receiver. A member call uses its
receiver and fallback as ordinary operands, even when spread. -/

namespace RustM4.ParserRoom.Uses.Expr

open Aeneas.Std katlang_kernel RustM3 parser Access.Root
open Journal (Clean stamp)
open Blocks (consumes produces future reserved block direct Typed Available)

variable {p q : Parser} {a b : raw.Tree} {s u : parser.Stack} {xs : List Action}
  {α : Type} {n : raw.Node}

theorem dot {token} (run : expression.Parser.dot p n token = .ok q)
    (current : Carry p.tree p.stack p.result) (term : Term p xs n) : Valid q := by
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
      exact fun _ => Carry.active current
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
        exact fun _ => Carry.active current
  all_goals
    obtain ⟨⟨o,u⟩,read,run⟩ := returned run
    have mid := dot_name read current term
    cases o with
    | none => cases Result.ok_injective run; exact fun _ => Carry.active mid
    | some pair =>
      rcases pair with ⟨_,_⟩
      obtain ⟨next,fb⟩ := mid
      obtain ⟨_,_,run⟩ := returned run
      obtain ⟨_,_,run⟩ := returned run
      obtain ⟨supply,choice,run⟩ := returned run
      have use : Space.supply ⟨u.tree,xs,[]⟩ supply := by
        split at choice <;> cases Result.ok_injective choice <;> exact ⟨next.value,fb⟩
      obtain ⟨_,_,run⟩ := returned run
      split at run
      · exact arguments run next.stack next.safe next.typed use
      intro clean
      exact (complete_call run clean next.safe use trivial).active next.stack next.typed

theorem postfix_spread (call : expression.Parser.postfix_spread p n = .ok q)
    (current : Carry p.tree p.stack p.result) (term : Term p xs n) : Valid q := by
  intro clean
  rw [expression.Parser.postfix_spread] at call
  obtain ⟨_,_,call⟩ := returned call
  obtain ⟨⟨_,r⟩,_,call⟩ := returned call
  obtain ⟨_,_,call⟩ := returned call
  split at call
  · obtain ⟨_,_,call⟩ := returned call
    have answer := chained (p := {p with input := r}) call clean term.safe term.value rfl
    exact answer.active term.stack term.typed
  obtain ⟨_,_,call⟩ := returned call
  obtain ⟨_,_,call⟩ := returned call
  obtain ⟨_,_,call⟩ := returned call
  obtain ⟨_,_,call⟩ := returned call
  cases Result.ok_injective call
  exact Carry.active current

end RustM4.ParserRoom.Uses.Expr
