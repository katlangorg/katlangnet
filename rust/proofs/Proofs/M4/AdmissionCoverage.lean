import Proofs.M4.AdmissionAnalysis
import Proofs.M4.ConfiguredProgress

/-! Sufficient work remaining on source admission. All input profiles,
both admission verdicts and every provisional source are retained.
The order and comparison obligations are on a specific network whose
edges are checked against the actual structural walk. -/

namespace RustM4.SourceAdmission

open Aeneas.Std katlang_kernel Structural Completion ParentGraph RustM3.Projection

def Outstanding (g : graph.Graph) (id : graph.Instance) (v : admission.Verdict) : Prop :=
  ∀ i acc, Wrapper g id v i acc → Remaining g ∧
    ∀ (d : Diagram) (r : Network), Layout g .Evaluation d → .Expr i ∈ d.nodes →
      Below d (.Expr i) 300 → Active g i (selected g r) → r.nodes = d.nodes →
      (∀ p ∈ r.nodes, Children g true p (r.children p) ∧ (r.children p).Perm (d.edges p)) →
      Stages g i acc r

theorem outcomes {decision : graph.Graph → graph.Instance → admission.Verdict → Prop}
    (total : Configured.Total)
    (bounds : ∀ t cap profile ops policy inputs, CallerTables.Fits ops inputs →
      ∀ a, with_modules t cap profile ops policy inputs = .ok a →
      ∀ id v, a.document.root = some id → a.root = some id → a.admission = some v →
        ∀ i acc, Wrapper a.program id v i acc → decision a.program id v) :
    SourceOutcomes decision := by
  intro t cap profile ops policy inputs fit
  obtain ⟨a,call⟩ := total t cap profile ops policy inputs fit
  refine ⟨a,call,?_,?_,Route.no_admission _ _⟩
  · by_cases over : Loading.Over t inputs
    · have early := Route.refused_root call over
      simp [early.stopped,Admissible,early.hidden]
    exact (Route.entry call over).2.2.2
  intro v verdict
  obtain ⟨id,i,acc,root,parsed,wrap⟩ := entrance call verdict
  exact ⟨id,root,bounds _ _ _ _ _ _ fit a call id v parsed root verdict i acc wrap⟩

theorem coverage (total : Configured.Total)
    (bounds : ∀ t cap profile ops policy inputs, CallerTables.Fits ops inputs →
      ∀ a, with_modules t cap profile ops policy inputs = .ok a →
      ∀ id v, a.document.root = some id → a.root = some id → a.admission = some v →
        Outstanding a.program id v) : Completion.SourceVerdict := by
  apply outcomes total
  intro t cap profile ops policy inputs fit a call id v parsed root verdict i acc wrap
  obtain ⟨space,judge⟩ := bounds _ _ _ _ _ _ fit a call id v parsed root verdict i acc wrap
  exact .inl (wrap.decision space judge)

end RustM4.SourceAdmission
