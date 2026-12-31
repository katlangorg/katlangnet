import Proofs.M4.RequestedClause

/-! Initial selection starts with a fresh request and snapshots the
source table before copying anything. Missing owners and the root
have no import list to restore. -/

namespace RustM4.Clauses

open Aeneas.Std katlang_kernel modules.source RustM2

theorem EnteredArm.untried {t cap profile ops policy inputs a body r}
    (entered : EnteredArm a body r)
    (run : with_modules t cap profile ops policy inputs = .ok a) :
    r.item.refused = none ∧ r.item.body = body := by
  obtain ⟨_,_,_,x,_,_,_,hit,rfl⟩ := entered
  exact ⟨fresh run x (List.mem_of_find?_eq_some hit),by simpa using List.find?_some hit⟩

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
