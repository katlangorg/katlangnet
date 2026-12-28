import Proofs.Safety.FromSource
import Relations.TotalExecution
import Proofs.M4.Handoff

/-! Totality of the historical projection and classification of every
integrated return on the same input. -/

namespace RustM3

theorem run_coverage : RunCoverage := by
  intro text
  have transfer : ∀ {d}, katlang_kernel.parser.parse text katlang_kernel.lexer.MAX_NOTICES
      .Native = .ok d → ∀ out, katlang_kernel.run text = .ok out → Projection.Case text d out := by
    intro d read out run
    obtain ⟨_,get,seen⟩ := Projection.classification text out run
    cases Aeneas.Std.Result.ok_injective (read.symm.trans get)
    exact seen
  rcases Safety.runTotal text with ⟨r,ran⟩ | ⟨l,ran,ne⟩
  · obtain ⟨d,parse,spec,seen⟩ := source_projection text ran
    exact ⟨d,_,parse,spec,ran,by simp,seen,transfer parse⟩
  obtain ⟨d,parse,spec,seen⟩ := source_projection text ran
  exact ⟨d,_,parse,spec,ran,by simpa,seen,transfer parse⟩

end RustM3
