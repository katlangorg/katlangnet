import Proofs.M4.SourceCopyRoot
import Proofs.M4.SourceRefundLoad
import Proofs.M4.SourceRequireQueue

/-! A selected copy is a fresh body just beyond the old arena.
Its earlier source and the scope table stay in place. The pending
edit is therefore defined, and a refund before compilation cannot
reach this handle through an earlier scope. -/

namespace RustM4.Clauses

open Aeneas.Std katlang_kernel modules.source materialization.copy SourceAdmission.SourceBranches

variable {a b d : Analysis} {item : PendingBody} {r : materialization.Request}
  {c : Copies} {t : graph.Graph}

theorem fresh_request
    (beginCall : materialization.begin a r = .ok b) (same : b.program = a.program)
    (bound : a.scopes.levels.val.length ≤ a.program.bodies.val.length)
    (copy : Copies.of b.program (alloc.vec.Vec.deref b.deferred.text)
      (one_root r.item.body) = .ok (c,t))
    (made : materialization.copied b r.item = .ok (item,d))
    (program : d.program = t) (body : Copies.body c r.item.body = .ok item.body) :
    d.scopes.levels.val.length ≤ item.body.val ∧
      item.body.val = a.program.bodies.val.length ∧
      ∃ s, d.program.bodies.val[item.body.val]? = some s ∧
        ∀ names,
          let g := {d.program with names}
          (opened g item s).bodies.val[item.body.val]? = some {s with pending := false} ∧
          ∀ j : graph.Instance, j.val < a.program.bodies.val.length →
            (opened g item s).bodies.val[j.val]? = d.program.bodies.val[j.val]? := by
  obtain ⟨index,more⟩ := source_copy_root (i := r.item.body) copy
  have pos : item.body.val = b.program.bodies.val.length := by
    rw [Result.ok_injective (body.symm.trans index)]
    simp
  have early : item.body.val = a.program.bodies.val.length := by rw [pos,same]
  have low : item.body.val < d.program.bodies.val.length := by rwa [pos,program]
  have scopes : d.scopes = b.scopes := by rw [(copy_frame (r := r) made).2]
  refine ⟨by rw [scopes,begin_scopes beginCall,early]; exact bound,early,
    _,List.getElem?_eq_getElem low,?_⟩
  intro names g
  refine ⟨Lowering.put_self (g := g) (List.getElem?_eq_getElem low) _,?_⟩
  intro j less
  have ne : j ≠ item.body := by intro eq;rw [eq,early] at less;omega
  exact Lowering.put_other g ne _

end RustM4.Clauses
