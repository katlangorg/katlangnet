import Proofs.M4.ExtentPublished
import Proofs.M4.ExtentRecovery

/-! The assignment holder uses precisely the saved rows. Its
count check and any ensuing warning leave that address intact. -/

namespace RustM4.ParserRoom.Extent

open Aeneas.Std katlang_kernel RustM3 parser Access.Root
open Configured.Absent (Indexed Indices)
open Meter (width reserve Protected keys key)

variable {a b c : raw.Tree} {xs ys : List Action} {x : Action} {p q : Parser}
  {i j k l : Nat} {n : raw.Node} {out : raw.Bundle} {s u : parser.Stack}
  {ks ls : List Nat}

namespace Pass

open declarations

theorem finish_assignment {text part} (prior : Start p (.Body (.Assignment part)))
    (call : assignments.Parser.finish_assignment p text part = .ok q) : Active q := by
  have good : part.rows.val < p.tree.bundles.val.length := prior.slot
  have base : Idle p.tree p.stack := prior.tail rfl
  rw [assignments.Parser.finish_assignment] at call
  obtain ⟨⟨_,u⟩,recover,call⟩ := returned call
  obtain ⟨tree,stack⟩ := recover_targets recover
  obtain ⟨_,_,call⟩ := returned call
  obtain ⟨⟨_,v⟩,names,call⟩ := returned call
  obtain ⟨same,back⟩ := add_targets names
  have mid : Idle v.tree v.stack := by
    rw [same,back,stack]
    exact base.move tree
  obtain ⟨_,_,call⟩ := returned call
  obtain ⟨_,_,call⟩ := returned call
  obtain ⟨_,_,call⟩ := returned call
  obtain ⟨⟨_,_⟩,body,call⟩ := returned call
  obtain ⟨_,write,call⟩ := returned call
  have low : part.rows.val < v.tree.bundles.val.length := by
    rw [same]
    exact good.trans_le (tree []).bundles
  have after := (mid.move (scope body low).stable).move (declare write)
  apply finish call after
  repeat' extent_step

end Pass

end RustM4.ParserRoom.Extent
