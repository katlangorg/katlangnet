import Proofs.M4.ClauseRequest

/-! The saved lengths before a clause attempt, for both the
original document and imported modules. -/

namespace RustM4.Clauses

open Aeneas.Std katlang_kernel modules.source RustM2

/-- Slot zero represents the original document. Module owners are
one-based, and a missing source has no previous imports. -/
def checkpoint (m : Modules) (owner : graph.Unit) : Attempt :=
  { owner
    splices := alloc.vec.Vec.len m.splices
    deferred := alloc.vec.Vec.len m.deferred
    imports := if owner = 0#usize then 0#usize else
      match m.sources.val[owner.val - 1]? with
      | none => 0#usize
      | some x => alloc.vec.Vec.len x.imports }

theorem attempt (m : Modules) (owner : graph.Unit) :
    Modules.attempt m owner = .ok (checkpoint m owner) := by
  by_cases root : owner = 0#usize
  · simp [Modules.attempt,Modules.source,checkpoint,root]
  cases get : m.sources.val[owner.val - 1]? <;>
    simp [Modules.attempt,Modules.source,checkpoint,root,lift,fetch,RustM3.sub_val,get]

end RustM4.Clauses
