import Proofs.M4.SourceWrapperUnits

/-! A necessary bound on an actual source admission that has
passed preflight and both naming checks. Read the physical children
of the returned postorder. No condition on the verdict of validation
or on its budget is assumed. -/

namespace RustM4.SourceAdmission

open Aeneas.Std katlang_kernel HostRules Structural Completion ParentGraph

variable {g : graph.Graph} {i : graph.Node} {acc : Slice host.Access}
    {v : admission.Verdict} {id : graph.Instance} {s : admission.order.Order}

theorem pending_headroom {t cap profile ops policy inputs a}
    (safe : PendingSafe) (fit : CallerTables.Fits ops inputs)
    (call : with_modules t cap profile ops policy inputs = .ok a)
    (waiting : ∃ b ∈ a.program.bodies.val, b.pending = true)
    (admissionAt : a.admission = some v)
    (check : admission.check_root g id = .ok (v,a.program))
    (facts : Wrapper a.program id v i acc)
    (passed : ∃ height, preflight.check a.program (.Expr i) preflight.MAX_DEPTH .Evaluation =
      .ok (.Ok height))
    (scan : admission.order.declarations a.program (.Expr i) = .ok s)
    (distinct : admission.declarations.conflict a.program acc s = .ok none)
    (unique : s.duplicate = none)
    (reads : ∀ p ∈ s.after.val, ∃ es, Children a.program true p es ∧ es.length ≤ Usize.max) :
    nodeUnits g < 33554432 ∧ linkUnits g < 134217728 := by
  obtain ⟨nodes,links⟩ := wrapper_units check
  by_contra shortage
  have high : 33554432 < nodeUnits a.program ∨ 134217728 < linkUnits a.program := by omega
  have run := facts.after_preflight passed scan distinct unique
  have limit := (validation_threshold reads run high).1
  exact safe t cap profile ops policy inputs fit a call waiting .Source
    (admissionAt.trans (congrArg some limit))

end RustM4.SourceAdmission
