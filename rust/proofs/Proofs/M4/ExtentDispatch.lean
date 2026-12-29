import Proofs.M4.ExtentRow
import Proofs.M4.ExtentOpenList
import Proofs.M4.ExtentAssignment
import Proofs.M4.ExtentOpening
import Proofs.M4.ExtentPatterns

/-! Every body callback protects the remaining row destinations. The
initial parser has a single scope and two empty row lists. -/

namespace RustM4.ParserRoom.Extent

open Aeneas.Std katlang_kernel RustM3 parser Access.Root
open Configured.Absent (Indexed Indices)
open Meter (width reserve Protected keys key)

variable {a b c : raw.Tree} {xs ys : List Action} {x : Action} {p q : Parser}
  {i j k l : Nat} {n : raw.Node} {out : raw.Bundle} {s u : parser.Stack}
  {ks ls : List Nat}

theorem bodies {text task} (prior : Start p (.Body task))
    (run : declarations.Parser.parse_body p text task = .ok q) : Active q := by
  rw [declarations.Parser.parse_body.eq_def] at run
  cases task with
  | Assignment => exact Pass.finish_assignment prior run
  | Scope => exact Tail.active (Pass.row p _ _ _ run (prior.tail rfl))
  | Head => exact Tail.active (Pass.finish_head p _ _ _ run (prior.tail rfl))
  | Target => exact Pass.open_target prior run
  | More => exact Tail.active (Pass.more_targets p _ _ prior _ run)
  | Property => exact Tail.active (Pass.property p _ _ _ _ _ _ _ run (prior.tail rfl))
  | Clause => exact Tail.active (Pass.finish_clause p _ _ run (prior.tail rfl))

theorem initial (w : Driver.SourceFile) : Active w.initial := by
  refine ⟨_,false,w.start.frames,?_,?_⟩
  · rw [w.start.allocated]
    refine ⟨?_,0,?_,Nat.zero_le _⟩
    · simp [Slot,Machine.start]
    constructor
    · simp [Protected,keys,key,Machine.start,Machine.root,Machine.setup,Machine.rootTree,
        Machine.output,Machine.blank,Arena.addBody,Arena.vacant,Arena.list,alloc.vec.Vec.new,Arena.fresh]
    · simp [Machine.root,Machine.setup,Machine.rootTree,Machine.output,Machine.blank,
        Arena.addBody,Arena.vacant,Arena.list,alloc.vec.Vec.new,Arena.fresh]
    · simp [Machine.root,Machine.setup,Machine.rootTree,Machine.output,Machine.blank,
        Arena.addBody,alloc.vec.Vec.new]
    · intro i
      cases i with
      | zero => exact Nat.le_refl _
      | succ i => cases i <;> exact Nat.le_refl _
    · simp [Machine.root,Machine.setup,Machine.rootTree,Machine.output,Machine.blank,
        Arena.addBody,alloc.vec.Vec.new]
    · exact Nat.le_refl _
    · simp [width,reserve,keys,key,Machine.start,Machine.root,Machine.setup,Machine.rootTree,
        Machine.output,Machine.blank,Arena.addBody,Arena.vacant,Arena.list,alloc.vec.Vec.new,Arena.fresh]
  intro _
  simp [Blocks.Typed,Blocks.consumes,Machine.start]

end RustM4.ParserRoom.Extent
