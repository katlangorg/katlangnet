import Proofs.M4.ExtentCalls

/-! Closing parentheses copies an ordinary sole row and retains
a capture for a spread. When argument syntax is itself a block,
the wrapper receives a fresh singleton list. -/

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

theorem output {id v} (h : Wait a s) (read : raw.Tree.scope a id = .ok v) :
    v.output.val < a.bundles.val.length := by
  obtain ⟨_,_,_,_,_,ok,_⟩ := h
  exact ok.rows _ (List.mem_of_getElem? (Blocks.read_body read))

theorem stored {e} (h : Wait a s) (read : raw.Tree.expr a n = .ok e) :
    Indexed a e.form := by
  obtain ⟨_,_,_,_,_,ok,_⟩ := h
  exact ok.terms _ (List.mem_of_getElem? (Blocks.read_node read))

theorem group {id pos} (call : raw.Tree.group a id pos = .ok (n,b)) (h : Wait a s) :
    Carry b s := by
  rw [raw.Tree.group] at call
  obtain ⟨_,get,call⟩ := returned call
  obtain ⟨_,_,call⟩ := returned call
  split at call
  · exact h.pay (emit call trivial)
  obtain ⟨_,_,call⟩ := returned call
  split at call
  · exact h.pay (emit call trivial)
  obtain ⟨o,_,call⟩ := returned call
  cases o
  · exact h.pay (emit call (output h get))
  obtain ⟨e,expr,call⟩ := returned call
  obtain ⟨⟨f,spread⟩,copy,call⟩ := returned call
  have same : f = e.form := by
    cases t : e.form <;> simp [t] at copy <;> exact copy.1.symm
  subst f
  cases spread
  case true => exact h.pay (emit call (output h get))
  obtain ⟨_,_,call⟩ := returned call
  obtain ⟨_,_,call⟩ := returned call
  have safe := stored h expr
  exact h.pay (pushed call safe)

theorem close_body {kind id start}
    (h : Start p (.Expr (.Body kind id start)))
    (run : expression.Parser.close_body p kind id start = .ok q) : Active q := by
  have wait : Wait p.tree p.stack := (h.tail rfl).less (Nat.zero_le _)
  have address : DelimitedSlot p.tree kind := h.slot
  rw [expression.Parser.close_body] at run
  obtain ⟨⟨_,_⟩,_,run⟩ := returned run
  obtain ⟨r,_,run⟩ := returned run
  obtain ⟨_,_,run⟩ := returned run
  obtain ⟨_,_,run⟩ := returned run
  cases kind with
  | Group =>
    obtain ⟨⟨_,_⟩,result,run⟩ := returned run
    cases Result.ok_injective run
    exact Tail.active (group result wait)
  | Block => exact yielded (p := {p with input := r}) run trivial wait
  | Arguments supp =>
    obtain ⟨_,_,run⟩ := returned run
    obtain ⟨⟨v,args⟩,prep,run⟩ := returned run
    simp only [uncurry_apply_pair] at run
    obtain ⟨mid,low⟩ : Stable p.tree v ∧ args.val < v.bundles.val.length := by
      split at prep
      · obtain ⟨⟨_,_⟩,node,prep⟩ := returned prep
        obtain ⟨⟨_,_⟩,make,prep⟩ := returned prep
        obtain ⟨_,add,prep⟩ := returned prep
        cases Result.ok_injective prep
        exact ⟨(emit node trivial).stable.trans (single make add),single_low make add⟩
      obtain ⟨_,get,prep⟩ := returned prep
      cases Result.ok_injective prep
      exact ⟨Pays.refl _ _,output wait get⟩
    exact call_result run ((mid []).toGrowth.supply (z := supp) address) low (wait.move mid)
  | Trailing supp =>
    obtain ⟨⟨_,_⟩,node,run⟩ := returned run
    obtain ⟨⟨_,_⟩,make,run⟩ := returned run
    obtain ⟨_,add,run⟩ := returned run
    have mid := (emit node trivial).stable.trans (single make add)
    exact call_result run ((mid []).toGrowth.supply (z := supp) address)
      (single_low make add) (wait.move mid)

end Expr

end RustM4.ParserRoom.Extent
