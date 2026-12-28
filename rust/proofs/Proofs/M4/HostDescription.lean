import Proofs.M4.CoherentStorage

/-! No assumption that the check can finish or that its coherence
table is sound. Both are derived after checking the submitted graph. -/

namespace RustM4.Host

open Aeneas.Std katlang_kernel RustM2 Structural
open katlang_kernel.admission.provenance

theorem checked_levels {s : host.Submission} {e : host.Entry} {g a}
    {d : Diagram} {r : ParentGraph.Network} {ps : Vec graph.Parent}
    (fresh : Registered s) (packed : Registration.Packed s.arena s.access s.parents.val g a)
    (mapping : Maps s g) (valid : WellFormed s e g a)
    (layout : Layout g .Evaluation d) (spec : ParentGraph.Describes g r)
    (start : Admit.start e ∈ d.nodes) (nodes : r.nodes = d.nodes)
    (edges : r.children = d.edges) (below : Below d (Admit.start e) 300)
    (order : ParentGraph.Order r (Admit.start e) ps.val)
    (space : WordSpace s) (zero : s.arena.rows.val[0]?.map (·.val) = some []) :
    verify g (alloc.vec.Vec.deref ps) = .ok none := by
  obtain ⟨owner,rows,sizes⟩ := Registration.keeps_payloads packed
    (by simp [Ownerless,show s.arena.levels.val = [] from fresh]) space.storage space.declarations
  have clear := cleanLevels mapping.2 owner (by rw [rows];exact zero)
  apply verify_clean mapping.2 clear
  rw [deref_val]
  intro p mem
  have hit := order_member order mem
  have here := hit.inside spec (by rw [nodes];exact start)
  rw [nodes] at here
  exact level_payload valid.2.2.2.2.2.2.1 sizes layout here
    (reachable_below edges below hit) mapping.2

end RustM4.Host
