import Proofs.M4.SourceDirectTable
import Proofs.M4.HostStage

/-! Separate interpretation of the validator from the meaning of its
active index. The former can be recovered from the host walk on the
part of the source domain that has no pending bodies. -/

namespace RustM4.SourceAdmission

open Aeneas.Std katlang_kernel Structural Completion ParentGraph

variable {g : graph.Graph} {i : graph.Node} {r : Network} {d : Diagram}
    {s : admission.order.Order} {v : admission.Verdict}

def Decision (g : graph.Graph) (i : graph.Node) (s : admission.order.Order)
    (v : admission.Verdict) : Prop :=
  HostRules.Stopped g (.Expression i) v ∨
    ∃ keep, (∀ j, keep j = true ↔ Ownership.Entry s.active j 0#usize ()) ∧
      HostRules.Judges g keep [⟨.Expr i,[],none⟩] v

theorem direct_decision
    (empty : g.levels.val = []) (direct : ∀ a ∈ g.bodies.val, a.pending = false)
    (bounds : Remaining g) (layout : Layout g .Evaluation d) (depth : Below d (.Expr i) 300)
    (active : Active g i (selected g r)) (nodes : r.nodes = d.nodes)
    (edges : ∀ p ∈ r.nodes, Children g true p (r.children p) ∧ (r.children p).Perm (d.edges p))
    (seq : Admit.Walk.Sequence g (selected g r) (.Expr i) s)
    (room : 2 * s.after.val.length + 2 ≤ Usize.max) (volume : Admit.Walk.total g ≤ Usize.max)
    (names : g.names.words.val.length < Usize.max)
    (scan : admission.order.declarations g (.Expr i) = .ok s)
    (check : admission.validation.check g s (.Expr i) = .ok v) : Decision g i s v := by
  obtain ⟨table,here⟩ := direct_table empty direct layout depth active nodes edges seq room volume
  have groups : 2 * g.patterns.val.length < Usize.max := by
    have slots := bounds.room.slots
    unfold Host.Storage.cells at slots
    omega
  obtain ⟨_,result,_,answer⟩ := HostRules.stage (e := .Expression i) table here scan bounds.patterns
    (fun a ha => (bounds.bodies a ha).2.1) groups names
  cases Result.ok_injective (result.symm.trans check)
  rcases answer with stop|⟨keep,listed,judged⟩
  · exact .inl stop
  obtain ⟨_,call,_,survey⟩ := Admit.Walk.survey table here
  cases Result.ok_injective (call.symm.trans scan)
  exact .inr ⟨keep,fun j => (listed j).trans (survey.listed j).symm,judged⟩

end RustM4.SourceAdmission
