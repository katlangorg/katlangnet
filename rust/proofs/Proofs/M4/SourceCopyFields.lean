import Proofs.M4.SourceCopyArms
import Proofs.M4.SourceCopyCloseRows
import Proofs.M4.SourceCopyLeave

/-! The two row copies may refer to a single bundle. The arms and
assignment are then read against the resulting graph, while the
source body and its declarations are still those from before. -/

namespace RustM4.Clauses

open Aeneas.Std katlang_kernel RustM2 materialization.copy

structure CloseLists (g : graph.Graph) (o : materialization.Original) : Prop where
  opens : o.opens ≠ 0#usize → ∃ ns, g.rows.val[o.opens.val]? = some ns
  output : o.output ≠ 0#usize → ∃ ns, g.rows.val[o.output.val]? = some ns
  room : g.rows.val.length + row_slots o.opens + row_slots o.output ≤ Usize.max

theorem close_fields {g : graph.Graph} {i : graph.Instance} {o : materialization.Original}
    {a : graph.Algorithm} {c : Copies} (ok : CopyIndex g c)
    (read : g.bodies.val[i.val]? = some a) (space : CloseLists g o) :
    ∃ j u k h arms assignment,
      Copies.bundle c g o.opens = .ok (j,u) ∧ Copies.bundle c u o.output = .ok (k,h) ∧
      h = {g with rows := h.rows} ∧ g.rows.val <+: h.rows.val ∧
      h.rows.val.length = g.rows.val.length + row_slots o.opens + row_slots o.output ∧
      Copies.arms c h i = .ok arms ∧ graph.Graph.body h i = .ok a ∧
      Copies.assignment c a.assignment = .ok assignment ∧
      List.Forall₂ (fun x y : graph.Arm =>
        y = {x with body := y.body} ∧ Copies.body c x.body = .ok y.body)
        a.arms.val arms.val ∧
      (match a.assignment with
       | some (.Projection holder index) =>
         ∃ b, Copies.body c holder = .ok b ∧ assignment = some (.Projection b index)
       | _ => assignment = a.assignment) := by
  obtain ⟨j,u,k,h,first,second,shape,lists,count⟩ :=
    close_rows ok.nodes space.opens space.output space.room
  have atBody : h.bodies.val[i.val]? = some a := by rw [shape];exact read
  obtain ⟨arms,assignment,call,each,change,spec⟩ := source_copy_arms ok.bodies atBody
  exact ⟨j,u,k,h,arms,assignment,first,second,shape,lists,count,call,
    by simp [graph.Graph.body,fetch,deref_val,atBody],change,each,spec⟩

end RustM4.Clauses
