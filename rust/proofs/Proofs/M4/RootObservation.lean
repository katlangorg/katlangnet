import Relations.M4.RootObservation
import Proofs.M4.RootRows
import Proofs.M4.RootSupply

namespace RustM4.Access

open Aeneas.Std katlang_kernel KatLang

theorem GateReport.observation {g : graph.Graph} {s : scope.Scopes}
    {facts : «structure».Facts} {map : overlay.Map} {id : graph.Instance}
    {e : exposure.Exposure} {spell : graph.Name → Ident} {root : Algorithm}
    {gate : exposure.rows.Gate} (report : GateReport g s facts map id e spell root gate)
    (source : Rows.Decodes e g id spell root) : Rows.Observation e spell root gate := by
  cases saved : e.rows with
  | none =>
    intro ctx
    simp only [GateReport,saved] at report
    obtain ⟨a,v,stored,inferred,params,which⟩ := report
    obtain ⟨answer,names,_⟩ := source.demand stored inferred params ctx
    rcases which with ⟨ready,rfl⟩|⟨whole,rfl,_⟩
    · exact ⟨by simpa [ready] using answer,saved⟩
    refine ⟨by simpa [whole] using answer,saved,?_⟩
    intro α run state
    rw [Rows.whole,names]
  | some r =>
    intro ctx
    simp only [GateReport,saved] at report
    obtain ⟨rfl,a,v,ps,stored,inferred,params,requires,_,_,_,_,_,_,ns,_,_,_,first,prior⟩ :=
      report
    obtain ⟨answer,_,output⟩ := source.demand stored inferred params ctx
    have result : rootRowGate? (wireToCaller ctx root) (Rows.written r spell) =
        some (root.output.take r.first.val,ns.map spell) := by
      unfold rootRowGate? at prior ⊢
      rw [output]
      exact prior
    refine ⟨by simpa [requires] using answer,r,ns.map spell,saved,rfl,?_,result,?_⟩
    · simpa using first.2.1
    intro α run state
    cases early : root.output.take r.first.val with
    | nil =>
      rw [early] at result
      exact Rows.stop α run _ state result
    | cons x xs =>
      rw [early] at result
      exact Rows.previous α run _ state result

end RustM4.Access
