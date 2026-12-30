import Proofs.M4.SourceSurvivorOrder
import Proofs.M4.SourceJoinCopies

/-! The filter reads a provisional copy, after its pending flag has
been cleared. The identity set belongs to the selected source. These
are separate graphs, with no agreement assumed on body handles. -/

namespace RustM4.Clauses

open Aeneas.Std katlang_kernel RustM2
open scoped Classical

def Joins (ready : graph.Graph) (xs : List graph.Instance)
    (copy : graph.Graph) (i : graph.Instance) : Prop :=
  ∃ b, copy.bodies.val[i.val]? = some b ∧
    ∃ j ∈ xs, ∃ p, ready.bodies.val[j.val]? = some p ∧ p.written = b.written

noncomputable def kept (ready : graph.Graph) (xs : List graph.Instance)
    (copy : graph.Graph) (more : admission.order.Order) :=
  more.before.val.filter fun i => decide (Joins ready xs copy i)

private theorem same_decision {p q : Prop} [Decidable p] [Decidable q]
    (equal : p ↔ q) : decide p = decide q := by
  apply Bool.eq_iff_iff.mpr
  simpa only [decide_eq_true_eq] using equal

theorem filtered_copy {ready copy : graph.Graph} {xs : List graph.Instance}
    {joined : scope.Index Unit} (found : Surviving ready xs joined)
    {more : admission.order.Order}
    (readable : ∀ i ∈ more.before.val, ∃ b, copy.bodies.val[i.val]? = some b) :
    ∃ out, admission.joining.check_copy_loop ⟨alloc.vec.Vec.deref more.before,0⟩
      copy.levels copy.next_identity copy.names copy.nodes copy.rows copy.links
      copy.patterns copy.bodies copy.members joined (alloc.vec.Vec.new graph.Instance) =
        .ok out ∧ out.val = kept ready xs copy more := by
  have rest : Rest ⟨alloc.vec.Vec.deref more.before,0⟩ more.before.val := by simp [Rest]
  obtain ⟨out,run,eq⟩ := source_join_copies (kept := alloc.vec.Vec.new graph.Instance)
    rest found.1 readable (by simp)
  refine ⟨out,run,?_⟩
  rw [eq]
  simp only [kept,alloc.vec.Vec.new]
  apply List.filter_congr
  intro i _
  apply same_decision
  simp only [Joins,found.2.2]

end RustM4.Clauses
