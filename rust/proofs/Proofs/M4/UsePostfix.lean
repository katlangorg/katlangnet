import Proofs.M4.UseDot

/-! A postfix action can retain its receiver, consume it as an
ordinary operand, or preserve it across a run of Grace markers. -/

namespace RustM4.ParserRoom.Uses.Expr

open Aeneas.Std katlang_kernel RustM3 parser Access.Root
open Journal (Clean stamp)
open Blocks (consumes produces future reserved block direct Typed Available)

variable {p q : Parser} {a b : raw.Tree} {s u : parser.Stack} {xs : List Action}
  {α : Type} {n : raw.Node}

theorem Term.postfix (term : Term p xs n)
    (call : Parser.expression p .Postfix = .ok q) : Term q (.Expr .Postfix :: xs) n := by
  rw [Parser.expression] at call
  obtain ⟨_,push,call⟩ := returned call
  cases Result.ok_injective call
  have move := term.safe.push (x := .Expr .Postfix) rfl rfl trivial
  exact ⟨Targets.pushed term.stack push,term.typed.prepend rfl rfl,move.safe,move.node term.value⟩

theorem postfix_step (start : Start p (.Expr .Postfix))
    (run : expression.Parser.postfix p = .ok q) : Valid q := by
  intro clean
  have current := start.carry rfl rfl
  rw [expression.Parser.postfix] at run
  obtain ⟨_,_,run⟩ := returned run
  split at run
  case isFalse => cases Result.ok_injective run;exact current.active
  obtain ⟨t,_,run⟩ := returned run
  obtain ⟨n,last,run⟩ := returned run
  obtain ⟨ys,term,_⟩ := take start rfl rfl last
  cases kind : t.kind <;> rw [kind] at run
  case Star =>
    obtain ⟨_,_,run⟩ := returned run
    split at run
    · obtain ⟨_,push,run⟩ := returned run
      exact postfix_spread run (current.expr push rfl rfl rfl rfl (fun _ => rfl))
        (term.postfix push) clean
    cases Result.ok_injective run;exact current.active
  case LParen | LBrace =>
    obtain ⟨_,_,run⟩ := returned run
    obtain ⟨_,_,run⟩ := returned run
    split at run
    · obtain ⟨_,push,run⟩ := returned run
      have mid := term.postfix push
      exact arguments run mid.stack mid.safe mid.typed mid.value clean
    cases Result.ok_injective run;exact current.active
  case LBracket =>
    obtain ⟨_,_,run⟩ := returned run
    split at run
    · cases Result.ok_injective run;exact current.active
    obtain ⟨_,push,run⟩ := returned run
    have mid := term.postfix push
    exact brackets run mid.stack mid.safe mid.typed
      (fun i eq => Option.some.inj eq ▸ mid.value) clean
  case Colon =>
    obtain ⟨u,push,run⟩ := returned run
    have mid := term.postfix push
    obtain ⟨⟨_,r⟩,_,run⟩ := returned run
    obtain ⟨_,remove,run⟩ := returned run
    have reduced := strip {u with input := r} _ _ remove mid.safe mid.value
    obtain ⟨_,_,run⟩ := returned run
    split at run
    case' isTrue =>
      obtain ⟨_,_,run⟩ := returned run
      obtain ⟨_,_,run⟩ := returned run
      split at run
      · obtain ⟨_,plan,run⟩ := returned run
        have wait := last_push plan mid.stack mid.typed mid.safe rfl rfl rfl rfl reduced
        exact Tail.active (Tail.expr run wait rfl rfl rfl rfl (fun _ => rfl))
    all_goals
      obtain ⟨_,err,run⟩ := returned run
      cases Result.ok_injective run
      exact False.elim (Journal.refused err clean)
  case Dot =>
    obtain ⟨u,push,run⟩ := returned run
    obtain ⟨⟨_,r⟩,_,run⟩ := returned run
    have still := current.expr push rfl rfl rfl rfl (fun _ => rfl)
    exact dot run still ((term.postfix push).input r) clean
  case Tilde =>
    obtain ⟨_,push,run⟩ := returned run
    exact reject_grace run (current.expr push rfl rfl rfl rfl (fun _ => rfl))
  all_goals cases Result.ok_injective run;exact current.active

end RustM4.ParserRoom.Uses.Expr
