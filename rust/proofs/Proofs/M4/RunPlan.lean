import Proofs.M4.DeliveredLimit

/-! A clean native parse below the cutoff determines both the
syntax projection and the historical application's result. A new
published-graph check can stop earlier. If preparation succeeds,
the same program still has an execution result. -/

namespace RustM4.DeliveryProof

open Aeneas.Std katlang_kernel RustM2

variable {t : Text} {d : raw.Document} {a : Analysis} {id : graph.Instance}

theorem prior (read : parser.parse t lexer.MAX_NOTICES .Native = .ok d)
    (clean : d.diagnostics.errors.val = 0) (short : t.val.length ≤ 4096) :
    ∃ result, FragmentPlan t d result ∧
      (∀ p, result = .Ok p → ∃ r, evaluation.execute p = .ok r) := by
  obtain ⟨_,_,_,_,projected,_⟩ := RustM3.run_coverage t
  cases projected with
  | diagnosed again bad =>
    cases Result.ok_injective (again.symm.trans read)
    omega
  | large _ _ long => omega
  | outside again _ _ old =>
    cases Result.ok_injective (again.symm.trans read)
    exact ⟨_,old,by simp⟩
  | ran again _ _ old run =>
    cases Result.ok_injective (again.symm.trans read)
    exact ⟨_,old,fun _ same => by cases core.result.Result.Ok.inj same; exact ⟨_,run⟩⟩

theorem executes {p} (read : parser.parse t lexer.MAX_NOTICES .Native = .ok a.document)
    (clean : a.document.diagnostics.errors.val = 0)
    (call : elaboration.elaborate t a id = .ok (.Ok p)) :
    ∃ r, evaluation.execute p = .ok r := by
  obtain ⟨short,actual⟩ := Items.prepared call
  obtain ⟨_,plan,run⟩ := prior read clean short
  exact run p (plan.unique actual)

theorem ready (analysis : analyze t lexer.MAX_NOTICES .Native = .ok a)
    (accepted : a.admission = some .Admitted)
    (gate : exposure.rows.Exposure.gate a.exposure a.program id = .ok .Ready)
    (pass : t.val.length ≤ 4096 → ∃ p, elaboration.elaborate t a id = .ok p) :
    ∃ r, project_execution t a id = .ok r := by
  obtain ⟨read,active⟩ := Route.process analysis
  have clean := (active.mp (by rw [accepted];rfl)).1.1
  by_cases short : t.val.length ≤ 4096
  · obtain ⟨p,call⟩ := pass short
    cases p with
    | Err l => exact ⟨.Err l,by simp [project_execution,gate,call]⟩
    | Ok p =>
      obtain ⟨r,ran⟩ := executes read clean call
      exact ⟨r,by simp [project_execution,gate,call,ran]⟩
  have size : Slice.len t > 4096#usize := by simpa [UScalar.lt_equiv] using Nat.lt_of_not_ge short
  exact ⟨.Err .Length,by simp [project_execution,gate,elaboration.elaborate,size]⟩

end RustM4.DeliveryProof
