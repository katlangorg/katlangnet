import Proofs.M4.AdmissionRecords
import Proofs.M4.AdmissionOrder

/-! Recover the exact structural stop or the actual declaration checks.
The active network is constructed by filtering only after preflight.
The first-conflict, duplicate and validation correspondence on that
network is a separate obligation. -/

namespace RustM4.SourceAdmission

open Aeneas.Std katlang_kernel Host.Storage Structural Completion ParentGraph

variable {g : graph.Graph} {id : graph.Instance} {v : admission.Verdict}
  {i : graph.Node} {acc : Slice host.Access}

theorem Wrapper.preflight (facts : Wrapper g id v i acc) (room : Remaining g) :
    SourceDecision g id v ∨
    ∃ (d : Diagram) (r : Network) (ps : Slice graph.Parent),
      Layout g .Evaluation d ∧ .Expr i ∈ d.nodes ∧ Below d (.Expr i) 300 ∧
      Active g i (selected g r) ∧ r.nodes = d.nodes ∧
      (∀ p ∈ r.nodes, Children g true p (r.children p) ∧ (r.children p).Perm (d.edges p)) ∧
      ps.val = [] ∧ admission.provenance.verify g ps = .ok none ∧
      Admit.Checked g acc (.Expression i) ps v := by
  obtain ⟨d,r,layout,spec,verticesAt,nodes,edges⟩ := (facts.tables room).describe
  have start : .Expr i ∈ d.nodes := by
    rw [verticesAt,within]
    change i.val < g.nodes.val.length
    rw [← facts.last]
    omega
  by_cases ok : Below d (.Expr i) 300
  · have here : .Expr i ∈ r.nodes := by rwa [nodes]
    obtain ⟨full,same,live,order,_⟩ := network spec here
    obtain ⟨_,passed⟩ := (check_iff layout start standard.2.2.1).mpr (by rwa [standard.1])
    rcases no_parents facts.parents facts.check with ⟨_,err,_⟩|⟨_,ps,_,nil,clean,trace⟩
    · cases Result.ok_injective (passed.symm.trans err)
    refine .inr ⟨d,full,ps,layout,start,ok,live,same.trans nodes,?_,nil,clean,trace⟩
    rw [same,←edges]
    exact order
  obtain ⟨err,stop,first⟩ := host_refusal (e := .Expression i) layout start ok acc
  have verdict := (Prod.mk.inj (Result.ok_injective (facts.check.symm.trans stop))).1
  exact .inl ⟨i,_,d,facts.last,facts.node,rfl,rfl,facts.parents,layout,start,
    .inl ⟨ok,err,verdict,first⟩⟩

theorem Wrapper.decision (facts : Wrapper g id v i acc) (room : Remaining g)
    (judge : ∀ (d : Diagram) (r : Network),
      Layout g .Evaluation d → .Expr i ∈ d.nodes → Below d (.Expr i) 300 →
      Active g i (selected g r) → r.nodes = d.nodes →
      (∀ p ∈ r.nodes, Children g true p (r.children p) ∧ (r.children p).Perm (d.edges p)) →
      Stages g i acc r) :
    SourceDecision g id v := by
  rcases facts.preflight room with done|⟨d,r,_,layout,start,ok,live,same,order,_,clean,trace⟩
  · exact done
  exact ⟨i,_,d,facts.last,facts.node,rfl,rfl,facts.parents,layout,start,
    .inr ⟨ok,_,acc,live,facts.blank,(judge d r layout start ok live same order).verdict clean trace⟩⟩

end RustM4.SourceAdmission
