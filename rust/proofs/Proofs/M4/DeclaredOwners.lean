import Proofs.M4.ScopePayment
import Proofs.M4.MemberKeys

/-! Scheduling preserves the two prelude namespaces at the head of
the order. Each fresh enrollment appends exactly one new identity. -/

namespace RustM4.Lookup.Census

open Aeneas.Std katlang_kernel Ownership

theorem owners_once {g p entry s} (source : Completion.ScopeOrigins g p entry s) :
    (owners p s).Nodup := by
  obtain ⟨_,_,u,t,data,start,_,_,_,history,_,_,_,_,_,order,_⟩ := source
  have prior := start.paid data
  have paid : Paid g p t := by
    cases entry with
    | none => change t = u at history; rwa [history]
    | some i =>
      obtain ⟨_,_,path⟩ := history
      exact path.paid prior
  have once : ((owners p s).map (fun i => i.val)).Nodup := by
    unfold owners
    rw [order]
    exact paid.once
  exact List.Nodup.of_map _ once

end RustM4.Lookup.Census
