import Proofs.M4.SourceRunsSupportLinks
import Proofs.M4.SourceRunsSupportGuards
import Proofs.M4.SourceRunsSupportLast
import Proofs.M4.SourceRunsSupportGroups
import Proofs.M4.SourceSupportProfiles

/-! The smallest support programs of every kind. -/

open Aeneas Aeneas.Std Result

namespace RustM4.SourceRuns

open katlang_kernel

/-- The same result from `analyze`. -/
theorem Decides.analyze {s : String} {keep : Bool} {errors links : Nat} (h : Decides s keep errors links)
    (cap : Usize) (profile : reader.Profile) (room : 13 ≤ RustM3.Grammar.ceiling profile) :
    ∃ t : RustM3.Units, ∃ a, t.val = RustM2.Encoding.units s ∧ analyze t cap profile = .ok a ∧
      Required.SupportDecision a keep errors links := by
  obtain ⟨t,ops,a,ht,ho,run,d⟩ := h cap profile room
  exact ⟨t,a,ht,(Configured.standard t cap profile ho).trans run,d⟩

end RustM4.SourceRuns
