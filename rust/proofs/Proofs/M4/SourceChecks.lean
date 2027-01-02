import Proofs.M4.SourceFirstConflict
import Proofs.M4.SourceDeclOrder

/-! Supply the inventory on the original source boundary. Only the
independent validation decision remains in Checks. -/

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

def Rules (g : graph.Graph) (i : graph.Node) (acc : Slice host.Access) (r : Network) :=
  ∀ s, admission.order.declarations g (.Expr i) = .ok s →
    admission.declarations.conflict g acc s = .ok none → s.duplicate = none →
    ∀ v, admission.validation.check g s (.Expr i) = .ok v →
      HostRules.Stopped g (.Expression i) v ∨ HostRules.Validated g (selected g r) (.Expression i) v

theorem checked {g : graph.Graph} {id : graph.Instance}
    {i : graph.Node} {acc : Slice host.Access} {d : Diagram} {r : Network}
    (facts : Prepared g id i acc) (bounds : Remaining g) (layout : Layout g .Evaluation d)
    (start : .Expr i ∈ d.nodes) (depth : Below d (.Expr i) 300)
    (active : Active g i (selected g r)) (nodes : r.nodes = d.nodes)
    (edges : ∀ p ∈ r.nodes, Children g true p (r.children p) ∧
      (r.children p).Perm (d.edges p))
    (rules : Rules g i acc r) : Checks g i acc r := by
  refine ⟨?_,rules⟩
  intro s call c decision
  have sequence := source_sequence facts bounds layout start depth active nodes edges call
  exact source_first_conflict active facts.blank sequence decision

end RustM4.SourceAdmission
