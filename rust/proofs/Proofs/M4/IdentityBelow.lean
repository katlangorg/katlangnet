import Proofs.M4.IdentityReport

/-! The two padded inputs within the execution domain are concrete
instances of the full fragment-preservation requirement. Obtain their
actual answers and demand traces from the production execution. -/

namespace RustM4.IdentityInput

open Aeneas.Std katlang_kernel RustM2

theorem delivers {n : Nat} (lo : 18 ≤ n) (hi : n ≤ 4097) (short : n ≤ 4096)
    {a : Analysis} {id : graph.Instance} {program : elaboration.Program}
    (analysis : analyze (text n hi) lexer.MAX_NOTICES .Native = .ok a)
    (accepted : a.admission = some .Admitted) (root : a.root = some id)
    (call : elaboration.elaborate (text n hi) a id = .ok (.Ok program)) :
    ∃ r, katlang_kernel.run (text n hi) = .ok ⟨a,some (.Ok r)⟩ ∧
      r.answer = .Value (.Single (.Boolean true)) 1#usize ∧
      r.state.events.val = [.Body 10#usize,.Demand 13#usize] := by
  have inside := input lo hi short
  obtain ⟨_,read,image⟩ := RustM3.Fragment.preservation _ _ inside
  cases Result.ok_injective ((Route.process analysis).1.symm.trans read)
  obtain ⟨_,plan,ready⟩ := Front.checked _ _ inside image clean
  cases core.result.Result.Ok.inj (plan.unique (Items.prepared call).2)
  have gate := (Sheet.prepared_gate analysis accepted root call).2
  cases program with
  | Literal => exact False.elim ready
  | Call p site args =>
    change Elab.Ready _ app p ∧ site = app.site ∧ args = app.arguments at ready
    obtain ⟨proc,rfl,rfl⟩ := ready
    obtain ⟨r,ran,value,events⟩ := execution proc
    refine ⟨r,?_,value,events⟩
    rw [katlang_kernel.run,analysis,bind_ok,Route.on_approval _ _ accepted,root]
    simp [project_execution,gate,call,ran]

theorem within (agreement : Completion.FragmentAgreement) {n : Nat} (lo : 18 ≤ n)
    (hi : n ≤ 4097) (short : n ≤ 4096) :
    ∃ out, katlang_kernel.run (text n hi) = .ok out ∧ Completion.PaddedIdentity n (text n hi) out := by
  obtain ⟨a,analysis,whenClean⟩ := Sheet.agreement.mp agreement _ _ (input lo hi short)
  obtain ⟨accepted,_,_,root,call⟩ := whenClean clean
  obtain ⟨r,run,value,_⟩ := delivers lo hi short analysis accepted root call
  obtain ⟨size,bytes⟩ := padded lo hi
  refine ⟨_,run,size,bytes,accepted,?_⟩
  rw [ite_eq_left short]
  exact ⟨r,rfl,value⟩

end RustM4.IdentityInput
