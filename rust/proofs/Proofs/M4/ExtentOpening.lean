import Proofs.M4.ExtentPending
import Proofs.M4.ExtentLaunch
import Proofs.M4.ExtentExtra

/-! A quoted target emits both the URL and the load callee.
Its call must refer to the freshly constructed single argument. -/

namespace RustM4.ParserRoom.Extent

open Aeneas.Std katlang_kernel RustM3 parser Access.Root
open Configured.Absent (Indexed Indices)
open Meter (width reserve Protected keys key)

variable {a b c : raw.Tree} {xs ys : List Action} {x : Action} {p q : Parser}
  {i j k l : Nat} {n : raw.Node} {out : raw.Bundle} {s u : parser.Stack}
  {ks ls : List Nat}

namespace Pass

open declarations

theorem string_form {token f} (call : grammar.text_form token = .ok f) : Indexed a f := by
  rw [grammar.text_form] at call
  cases h : token.payload <;> rw [h] at call
  · simp at call
  · simp at call
  cases Result.ok_injective call
  exact trivial

theorem open_target {list} (h : Start p (.Body (.Target list)))
    (run : opens.Parser.open_target p list = .ok q) : Active q := by
  rw [opens.Parser.open_target] at run
  obtain ⟨mid,first,run⟩ := returned run
  have move := target h first
  obtain ⟨quoted,_,run⟩ := returned run
  cases quoted
  · exact Tail.active (queue move run rfl rfl trivial le_rfl)
  obtain ⟨⟨_,_⟩,_,run⟩ := returned run
  obtain ⟨_,form,run⟩ := returned run
  obtain ⟨⟨_,_⟩,url,run⟩ := returned run
  obtain ⟨⟨_,_⟩,add,run⟩ := returned run
  obtain ⟨_,push,run⟩ := returned run
  obtain ⟨⟨_,_⟩,node,run⟩ := returned run
  have last := (emit node trivial).stable
  have write := (emit url (string_form form)).stable.trans ((single add push).trans last)
  refine Expr.yielded run ?_ (move.move write)
  exact ⟨add_node node,(single_low add push).trans_le (last []).bundles⟩

end Pass

end RustM4.ParserRoom.Extent
