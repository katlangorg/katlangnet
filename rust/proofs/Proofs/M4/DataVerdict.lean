import Proofs.M4.DataContexts
import Proofs.M4.DataBill
import Relations.M4.Completion

/-! The context allowance suffices for all host submissions whose
reachable graph contains only expressions and rows. An unreferenced
algorithm does not turn a data entry into a call. -/

namespace RustM4.HostRules

open Aeneas.Std katlang_kernel

theorem data_decision {g : graph.Graph} {e : host.Entry} {v}
    (data : DataRoot g (Admit.start e)) (fits : FitsContexts g (Admit.start e))
    (result : PlainResult g (Admit.start e) v) : v = .Admitted :=
  (covered data v result).mpr ((graph_iff data).mpr (data_allowance data fits))

theorem charged_limit {g : graph.Graph} {v} (outcome : AfterStructure g v)
    (room : (nodeUnits g ≤ 33554432 ∧ linkUnits g ≤ 134217728))
    (reason : budget.Stop) (stop : v = .Limit reason) :
    (∃ k : Usize, reason = .Work k ∧
      k.val = min Usize.max ((nodeUnits g + linkUnits g) * 1024 + 16384)) ∨
      reason = .Storage 16777216#usize := by
  subst v
  cases outcome with
  | checked charged =>
    cases charged.reason reason rfl with
    | source large => unfold Oversized at large; omega
    | work _ amount => exact .inl ⟨_,rfl,amount⟩
    | storage _ amount => exact .inr (congrArg budget.Stop.Storage (UScalar.eq_of_val_eq amount))

end RustM4.HostRules
