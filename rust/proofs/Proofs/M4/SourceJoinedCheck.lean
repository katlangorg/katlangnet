import Proofs.M4.SourceJoinedDepth
import Proofs.M4.GateAdmission

/-! Admission at a selected arm checks the ordinary block wrapper.
The site adjustment and the second depth walk may change the refusal
but cannot turn it into admission or mutate the returned graph. -/

namespace RustM4.Clauses

open Aeneas.Std katlang_kernel

variable {g h : graph.Graph} {root : graph.Instance} {v : admission.Verdict}

theorem checked_at_arm (run : admission.check_root g root = .ok (v,h))
    (i : graph.Instance) (site : Option graph.Site)
    (finite : ∀ reason, v = .Structure reason →
      FiniteDepth h (.Expr (alloc.vec.Vec.len g.nodes)) ∧ FiniteDepth h (.Body i)) :
    ∃ answer, admission.check_joined g root i site = .ok (answer,h) ∧
      (answer = .Admitted ↔ v = .Admitted) := by
  rw [admission.check_root] at run
  obtain ⟨⟨program,t⟩,wrap,run⟩ := returned run
  obtain ⟨acc,empty,run⟩ := returned run
  have handle : program = alloc.vec.Vec.len g.nodes := by
    rw [graph.Graph.expression] at wrap
    obtain ⟨_,_,wrap⟩ := returned wrap
    exact (Prod.mk.inj (Result.ok_injective wrap)).1.symm
  subst program
  rw [admission.check_joined,wrap,bind_ok,uncurry_apply_pair,empty,bind_ok,run,bind_ok,
    uncurry_apply_pair]
  cases v with
  | Structure reason =>
    obtain ⟨full,arm⟩ := finite reason rfl
    obtain ⟨o,placed⟩ := joined_depth full arm site
    simp only [placed,bind_ok]
    cases o <;> exact ⟨_,rfl,by simp⟩
  | Refused failure =>
    dsimp only
    cases failure.site with
    | none =>
      simp only [bind_ok,uncurry_apply_pair,Bool.false_eq_true,↓reduceIte]
      exact ⟨_,rfl,by simp⟩
    | some s =>
      simp only [graph.Site.in_document,bind_ok,uncurry_apply_pair]
      split <;> exact ⟨_,rfl,by simp⟩
  | _ => exact ⟨_,rfl,Iff.rfl⟩

end RustM4.Clauses
