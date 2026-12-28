import Proofs.M4.Route

/-! Inspect arbitrary returned deliveries over the length bound. Unlike
the progress result for inferred roots, this direction covers all
root kinds. No application or body is projected on any of these paths. -/

namespace RustM4.Access

open Aeneas.Std katlang_kernel

theorem beyond {t out} (run : katlang_kernel.run t = .ok out)
    (long : 4096 < t.val.length) :
    (out.input.admission ≠ some .Admitted ∧ out.execution = none) ∨
    (out.input.admission = some .Admitted ∧
      ∃ id gate, out.input.root = some id ∧
        exposure.rows.Exposure.gate out.input.exposure out.input.program id = .ok gate ∧
        match gate with
        | .Ready => out.execution = some (.Err .Length)
        | .Before _ | .Whole _ => out.execution = some (.Err .Binding)) := by
  rw [katlang_kernel.run] at run
  obtain ⟨a,analysis,delivery⟩ := returned run
  by_cases yes : a.admission = some .Admitted
  · have good := (Route.process analysis).2.mp (by rw [yes];rfl)
    obtain ⟨id,root⟩ := Option.isSome_iff_exists.mp good.2
    obtain ⟨same,call⟩ := Route.finish delivery
    rw [yes,root] at call
    obtain ⟨result,step,observed⟩ := call
    unfold project_execution at step
    obtain ⟨gate,read,step⟩ := returned step
    have size : Slice.len t > 4096#usize := by simpa [UScalar.lt_equiv] using long
    refine .inr ⟨by rw [same,yes],id,gate,by rw [same,root],by rw [same];exact read,?_⟩
    cases gate with
    | Ready =>
      simp [elaboration.elaborate,size] at step
      simpa [step] using observed
    | Before | Whole =>
      simp at step
      simpa [step] using observed
  rw [Route.no_admission _ _ yes] at delivery
  cases Result.ok_injective delivery
  exact .inl ⟨yes,rfl⟩

end RustM4.Access
