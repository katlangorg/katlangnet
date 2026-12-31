import Proofs.M4.SourceRowAddress
import Proofs.M4.SourceCopyPass

/-! A selected comparison reuses one catalog for the two views. The
first view may already label many of the addresses visited in the
second. Reserve two insertions per visit in either case. -/

namespace RustM4.Clauses

open Aeneas.Std katlang_kernel Host.Storage HostRules Written ParentGraph
  Admit.Walk

variable {a : Analysis} {host : admission.joining.Submitted} {i : graph.Instance}
  {g : graph.Graph} {x : graph.Algorithm} {s : admission.order.Order}

theorem CopyPayload.reveal (read : g.bodies.val[i.val]? = some x) :
    CopyPayload g (shown g i x) := by
  refine ⟨rfl,rfl,rfl,rfl,?_⟩
  intro b hit
  rw [shown,RustM3.write_val] at hit
  rcases List.mem_or_eq_of_mem_set hit with old|rfl
  · exact ⟨b,old,rfl,rfl⟩
  exact ⟨x,List.mem_of_getElem? read,rfl,rfl⟩

theorem row_ceiling (empty : g.levels.val = [])
    (each : ∀ q ∈ s.after.val, Finished g s.after.val q) (incoming : RowAddress.Direct g s.after.val)
    (once : s.after.val.Nodup) : s.after.val.length ≤ min (cells g) (3 * nodeUnits g) :=
  le_min (post_capacity each once) (RowAddress.capacity empty each incoming once)

theorem shown_ceiling (g : graph.Graph) (i : graph.Instance) (x : graph.Algorithm) :
    min (cells (shown g i x)) (3 * nodeUnits (shown g i x)) =
      min (cells g) (3 * nodeUnits g) := by
  rw [shown_cells]
  simp [nodeUnits,shown,RustM3.write_val]

theorem compare_again {r : Network} {first : admission.order.Order}
    (prior : InitialCopy a host) (frame : CopyPayload a.program host.program)
    (read : host.program.bodies.val[i.val]? = some x)
    (room : Keys.Room a.program empty_access)
    (ok : Catalogued host.compared.exact)
    (keys : host.compared.exact.classes.keys.val.length ≤ 2 * first.after.val.length)
    (labels : host.compared.exact.table.entries.val.length ≤ 2 * first.after.val.length)
    (bound : first.after.val.length ≤ min (cells host.program) (3 * nodeUnits host.program))
    (fresh : s.after.val.length ≤ min (cells (shown host.program i x))
      (3 * nodeUnits (shown host.program i x)))
    (order : Finishes (SourceAdmission.selected (shown host.program i x) r) s.after.val)
    (valid : ∀ p ∈ s.after.val, CopyKeys.Inputs (shown host.program i x) r p) :
    ∃ t, admission.declarations.Tracker.add_loop0
      ⟨alloc.vec.Vec.deref s.after,0⟩ host.compared (shown host.program i x) empty_access = .ok t := by
  have cap := comparison_slots prior
  rw [shown_ceiling] at fresh
  exact CopyKeys.pass order valid ok ((frame.trans (.reveal read)).keys room)
    ⟨by omega,by omega⟩

end RustM4.Clauses
