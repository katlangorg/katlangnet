import Proofs.M4.SourceDeclOrder
import Proofs.M4.AdmissionCoverage

/-! The declaration walk supplies the middle field of the source
decision. The first conflicting written declaration and validation
after a conflict-free walk remain independent requirements. -/

namespace RustM4.SourceAdmission

open Aeneas.Std katlang_kernel Structural Completion ParentGraph

structure Checks (g : graph.Graph) (i : graph.Node) (acc : Slice host.Access)
    (r : Network) : Prop where
  inventory : ∀ s, admission.order.declarations g (.Expr i) = .ok s →
    ∀ c, admission.declarations.conflict g acc s = .ok c →
      Written.Keys.FirstConflict g acc (selected g r) (.Expr i) c
  rules : ∀ s, admission.order.declarations g (.Expr i) = .ok s →
    admission.declarations.conflict g acc s = .ok none → s.duplicate = none →
    ∀ v, admission.validation.check g s (.Expr i) = .ok v →
      HostRules.Stopped g (.Expression i) v ∨ HostRules.Validated g (selected g r) (.Expression i) v

def AfterOrder (g : graph.Graph) (id : graph.Instance) (v : admission.Verdict) : Prop :=
  ∀ i acc, Wrapper g id v i acc → Remaining g ∧
    ∀ (d : Diagram) (r : Network), Layout g .Evaluation d → .Expr i ∈ d.nodes →
      Below d (.Expr i) 300 → Active g i (selected g r) → r.nodes = d.nodes →
      (∀ p ∈ r.nodes, Children g true p (r.children p) ∧ (r.children p).Perm (d.edges p)) →
      Checks g i acc r

theorem ordered {g : graph.Graph} {id : graph.Instance} {v : admission.Verdict}
    (bounds : AfterOrder g id v) : Outstanding g id v := by
  intro i acc wrap
  obtain ⟨space,check⟩ := bounds i acc wrap
  refine ⟨space,?_⟩
  intro d r layout start depth active nodes edges
  have rest := check d r layout start depth active nodes edges
  exact {
    inventory := rest.inventory
    order := source_declaration_order g id i acc wrap.toPrepared space d r layout start depth active nodes edges
    rules := rest.rules
  }

theorem coverage_after_order (total : Configured.Total)
    (bounds : ∀ t cap profile ops policy inputs, CallerTables.Fits ops inputs →
      ∀ a, with_modules t cap profile ops policy inputs = .ok a →
      ∀ id v, a.document.root = some id → a.root = some id → a.admission = some v →
        AfterOrder a.program id v) : Completion.SourceVerdict := by
  apply coverage total
  intro t cap profile ops policy inputs fit a call id v parsed root verdict
  exact ordered (bounds t cap profile ops policy inputs fit a call id v parsed root verdict)

end RustM4.SourceAdmission
