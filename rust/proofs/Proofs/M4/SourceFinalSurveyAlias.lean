import Proofs.M4.SourceFinalSurveyDefs
import Proofs.M4.SourceAliasRun

/-! Compare both role calculations on the same transported alias.
The physical output is empty. The solver saw one written output,
whose rewritten node is now the alias target. -/

namespace RustM4.Configured.SourceFinalSurvey

open Aeneas.Std katlang_kernel AliasSurvey

theorem physical_output_mismatch {a : Analysis} {eq : signature.Equation}
    (h : Transport a eq) :
    ∃ b l target ref runtime, ∃ (n : graph.Node) e u,
      a.program.bodies.val[eq.owner.val]? = some b ∧ b.kind = .Alias target ref runtime ∧
      Ownership.containsRows a.program b.output [] ∧
      a.scopes.levels.val[eq.owner.val]? = some l ∧
      a.program.nodes.val[n.val]? = some e ∧
      a.selection.system.uses.val[n.val]? = some u ∧ u.role = .Callable ∧
      Roles.row a.program (refs a) eq.owner l [] n e.term ≠ u.role ∧
      Roles.row a.program (refs a) eq.owner l [target] n e.term = u.role := by
  obtain ⟨_,b,l,_,t,ref,runtime,_,p,_,_,body,kind,_,out,level,ingress,
    rows,_,_,_,_,_,_,_,e,_,u,node,term,_,use,role,_⟩ := h
  refine ⟨b,l,t,ref,runtime,p.detected,e,u,body,kind,out,level,node,use,role,?_⟩
  simp [Roles.row,term,Roles.bare,ingress,rows,role]

end RustM4.Configured.SourceFinalSurvey
