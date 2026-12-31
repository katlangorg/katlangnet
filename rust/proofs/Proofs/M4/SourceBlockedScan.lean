import Proofs.M4.SourceLoadedLookup
import Proofs.M4.DiscoverOrigin

/-! A diagnostic prevents a fetch, but an existing root can still
schedule a discovery scan. Keep the corresponding occurrence evidence
separate from the clean documents used to install additional modules. -/

namespace RustM4.SourceAdmission.SourceBranches.Expansion

open Aeneas.Std katlang_kernel SourceImage SourceImage.Discovery Configured

def BlockedDocuments :=
  ∀ t cap profile d, parser.parse t cap profile = .ok d → d.diagnostics.errors.val ≠ 0 →
    ∀ b, d.root = some b → Occurrences d.tree b

theorem BlockedDocuments.separated (data : BlockedDocuments) {t cap profile d}
    (read : parser.parse t cap profile = .ok d) (errors : d.diagnostics.errors.val ≠ 0) :
    Separated t d := by
  intro root hit g h empty call
  obtain ⟨index,budget⟩ := root_budget read empty
  obtain ⟨_,first,_,count,_⟩ := Lowering.start
  cases Result.ok_injective (first.symm.trans empty)
  have zero := List.length_eq_zero_iff.mp (ParserRoom.offsets empty).bodies
  have atRoot := (Lowering.root_address (g := g) zero d).trans (congrArg Result.ok hit)
  exact Occurrences.single (data _ _ _ _ read errors _ hit) read hit index count budget
    (Reserved.empty empty).rows call atRoot

theorem BlockedDocuments.acquisition (data : BlockedDocuments) : BlockedAcquisition := by
  intro t cap profile ops policy table fit _ d read _ errors
  obtain ⟨l,run,_⟩ := Discovery.entry read fit policy
    (fun _ _ _ _ _ => .inl (fun eq => errors (by rw [eq]; rfl)))
    (data.separated read errors)
  exact ⟨l,run⟩

theorem start (clean : Documents) (blocked : BlockedDocuments) (live : LiveDeclarations) :
    ModuleStart :=
  clean.single.start live blocked.acquisition

theorem progress (clean : Documents) (blocked : BlockedDocuments) (live : LiveDeclarations) :
    Completion.SourceProgress ↔ Supports ∧ ScheduledRoots ∧ RootArms :=
  progress_from_load (start clean blocked live)

end RustM4.SourceAdmission.SourceBranches.Expansion
