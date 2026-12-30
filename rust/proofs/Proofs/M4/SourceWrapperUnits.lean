import Proofs.M4.SourceLinkBudget

/-! The source admission wrapper is a real allocation. At equality
the original graph fits the standard meter, while the wrapped graph
starts with a source failure. This does not claim that a given size
is reachable after successful elaboration. -/

namespace RustM4.SourceAdmission

open Aeneas.Std katlang_kernel HostRules

variable {g h : graph.Graph} {id : graph.Instance} {v : admission.Verdict}

theorem wrapper_units (call : admission.check_root g id = .ok (v,h)) :
    nodeUnits h = nodeUnits g + 1 ∧ linkUnits h = linkUnits g + 1 := by
  obtain ⟨_,nodes,shape,_⟩ := Access.admission_frame call
  have count : h.nodes.val.length = g.nodes.val.length + 1 := by simp [nodes]
  have same : h.bodies = g.bodies ∧ h.members = g.members ∧ h.patterns = g.patterns ∧
      h.rows = g.rows ∧ h.links = g.links := by rw [shape]; exact ⟨rfl,rfl,rfl,rfl,rfl⟩
  obtain ⟨bodies,members,patterns,rows,links⟩ := same
  simp only [nodeUnits,linkUnits,count,bodies,members,patterns,rows,links]
  omega

theorem wrapper_boundary (call : admission.check_root g id = .ok (v,h)) :
    ∃ p a b, budget.Policy.standard = .ok p ∧ budget.Meter.new g p = .ok a ∧
      budget.Meter.new h p = .ok b ∧
      (a.failure = none ∧ b.failure = some .Source ↔
        nodeUnits g ≤ 33554432 ∧ linkUnits g ≤ 134217728 ∧
        (nodeUnits g = 33554432 ∨ linkUnits g = 134217728)) := by
  obtain ⟨nodes,links⟩ := wrapper_units call
  obtain ⟨p,a,policy,before,first⟩ := Cost.standard g
  obtain ⟨_,b,again,after,last⟩ := Cost.standard h
  cases Result.ok_injective (policy.symm.trans again)
  refine ⟨p,a,b,policy,before,after,?_⟩
  rw [first.source,last.source,nodes,links]
  constructor
  · rintro ⟨clean,failed⟩
    split at clean
    · contradiction
    split at failed
    · omega
    contradiction
  · intro atCap
    rw [ite_eq_right (by omega),ite_eq_left (by omega)]
    exact ⟨rfl,rfl⟩

end RustM4.SourceAdmission
