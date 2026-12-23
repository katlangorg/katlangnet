import Proofs.Safety.FromSource
import Relations.TotalExecution

/-! The call at the root terminates on all source slices, including
those diagnosed by M3 and those newly projected to M2 execution. -/

namespace RustM3

theorem run_coverage : RunCoverage := by
  intro text
  rcases Safety.runTotal text with ⟨r,ran⟩ | ⟨l,ran,ne⟩
  · obtain ⟨d,parse,spec,seen⟩ := source_execution text ran
    exact ⟨d,_,parse,spec,ran,by simp,seen⟩
  obtain ⟨d,parse,spec,seen⟩ := source_execution text ran
  exact ⟨d,_,parse,spec,ran,by simpa,seen⟩

end RustM3
