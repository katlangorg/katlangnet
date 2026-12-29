import Proofs.M4.ExtentExtra
import Proofs.M4.ExtentLaunch

/-! An ordinary call reads its own callee. A spread receiver
instead uses the fallback saved with the member supply. The
argument list either belongs to an existing body or is fresh. -/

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

open expression

def Args (a : raw.Tree) : Option raw.Bundle → Prop
  | none => True
  | some i => i.val < a.bundles.val.length

theorem call_result {supply args span}
    (call : expression.Parser.complete_call p supply args span = .ok q)
    (valid : SupplySlot p.tree supply) (ready : Args p.tree args)
    (current : Wait p.tree p.stack) : Active q := by
  rw [expression.Parser.complete_call.eq_def] at call
  cases supply
  case Call =>
    cases args
    · simp at call
    obtain ⟨_,get,call⟩ := returned call
    refine combine _ _ _ _ _ ?_ q call current
    exact ⟨read get,ready⟩
  case Member =>
    obtain ⟨_,_,call⟩ := returned call
    cases args
    · refine combine _ _ _ _ _ ?_ q call current
      exact trivial
    refine combine _ _ _ _ _ ?_ q call current
    exact ready
  obtain ⟨⟨out,_⟩,make,call⟩ := returned call
  obtain ⟨u,add,call⟩ := returned call
  obtain ⟨v,copy,call⟩ := returned call
  obtain ⟨_,_,call⟩ := returned call
  obtain ⟨move,low⟩ : Stable p.tree v ∧ out.val < v.bundles.val.length := by
    cases args
    · cases Result.ok_injective copy
      exact ⟨single make add,single_low make add⟩
    exact ⟨extra make add copy ready,(single_low make add).trans_le (Blocks.extend copy).size⟩
  refine combine _ _ _ _ _ ?_ q call (current.move move)
  exact ⟨Nat.lt_of_lt_of_le valid (move []).nodes,low⟩

theorem close_brackets {lhs items pos}
    (h : Start p (.Expr (.Brackets lhs items pos)))
    (run : expression.Parser.close_brackets p lhs items pos = .ok q) : Active q := by
  have wait : Wait p.tree p.stack := (h.tail rfl).less (Nat.zero_le _)
  have ready : items.val < p.tree.bundles.val.length := h.slot
  rw [expression.Parser.close_brackets] at run
  obtain ⟨r,_,run⟩ := returned run
  obtain ⟨_,_,run⟩ := returned run
  cases lhs <;> obtain ⟨_,_,run⟩ := returned run
  · exact yielded (p := {p with input := r}) run ready wait
  refine combine {p with input := r} _ _ _ _ ?_ q run wait
  exact ready

theorem retired (p : Parser) (n pos) :
    Launch p.tree p.stack (expression.Parser.retired p n pos) := by
  intro q run wait
  rw [expression.Parser.retired] at run
  obtain ⟨_,_,run⟩ := returned run
  obtain ⟨_,_,run⟩ := returned run
  obtain ⟨_,_,run⟩ := returned run
  obtain ⟨_,_,run⟩ := returned run
  obtain ⟨⟨_,_⟩,make,run⟩ := returned run
  obtain ⟨_,add,run⟩ := returned run
  obtain ⟨_,_,run⟩ := returned run
  refine combine _ _ _ _ _ ?_ _ run (wait.move (single make add))
  exact single_low make add

end Expr

end RustM4.ParserRoom.Extent
