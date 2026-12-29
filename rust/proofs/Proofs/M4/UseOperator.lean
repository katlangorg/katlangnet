import Proofs.M4.UseTerms

/-! Binding power can leave an expression in the register for the
next action. When there is another operand, save the current one as
an ordinary node before parsing it. -/

namespace RustM4.ParserRoom.Uses.Expr

open Aeneas.Std katlang_kernel RustM3 parser Access.Root
open Journal (Clean stamp)
open Blocks (consumes produces future reserved block direct Typed Available)

variable {p q : Parser} {a b : raw.Tree} {s u : parser.Stack} {xs : List Action}
  {α : Type} {n : raw.Node}

theorem power (start : Start p (.Expr .Power))
    (run : expression.Parser.power p = .ok q) : Active q := by
  have keep := start.carry rfl rfl
  rw [expression.Parser.power] at run
  obtain ⟨_,_,run⟩ := returned run
  split at run
  case isFalse => cases Result.ok_injective run;exact keep.active
  obtain ⟨_,_,run⟩ := returned run
  split at run
  case isFalse => cases Result.ok_injective run;exact keep.active
  obtain ⟨_,last,run⟩ := returned run
  obtain ⟨⟨_,_⟩,_,run⟩ := returned run
  obtain ⟨_,save,run⟩ := returned run
  obtain ⟨_,term,_⟩ := take start rfl rfl last
  have wait := last_push save term.stack term.typed term.safe rfl rfl rfl rfl term.value
  exact Tail.active (Tail.expr run wait rfl rfl rfl rfl (fun _ => rfl))

theorem operators {min} (start : Start p (.Expr (.Operators min)))
    (run : expression.Parser.operators p min = .ok q) : Active q := by
  have keep := start.carry rfl rfl
  rw [expression.Parser.operators] at run
  obtain ⟨_,_,run⟩ := returned run
  obtain ⟨_,_,run⟩ := returned run
  split at run
  · cases Result.ok_injective run;exact keep.active
  split at run
  · cases Result.ok_injective run;exact keep.active
  obtain ⟨_,_,run⟩ := returned run
  split at run
  case isFalse => cases Result.ok_injective run;exact keep.active
  obtain ⟨_,last,run⟩ := returned run
  obtain ⟨⟨_,_⟩,_,run⟩ := returned run
  obtain ⟨_,save,run⟩ := returned run
  obtain ⟨xs,term,_⟩ := take start rfl rfl last
  rw [Parser.expression] at save
  obtain ⟨_,put,save⟩ := returned save
  cases Result.ok_injective save
  have pass := term.safe.push (x := .Expr (.Operators min)) rfl rfl trivial
  have wait := Targets.pushed term.stack put
  have typed : Typed (.Expr (.Operators min) :: xs) true := term.typed.prepend rfl rfl
  obtain ⟨v,push,run⟩ := returned run
  have ready : Tail v.tree v.stack true := by
    split at push <;>
      exact last_push push wait typed pass.safe rfl rfl rfl rfl (pass.node term.value)
  obtain ⟨_,_,run⟩ := returned run
  exact Tail.active (Tail.expr run ready rfl rfl rfl rfl (fun _ => rfl))

end RustM4.ParserRoom.Uses.Expr
