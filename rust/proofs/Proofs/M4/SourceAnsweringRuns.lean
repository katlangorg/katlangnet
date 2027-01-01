import Proofs.M4.SourceRunsOpenHere
import Proofs.M4.SourceRunsTiming
import Proofs.M4.SourceRunsEarly
import Proofs.M4.SourceRunsOwner
import Proofs.M4.SourceRunsStable
import Proofs.M4.SourceRunsAmbiguity
import Proofs.M4.SourceRunsGrace
import Proofs.M4.SourceRunsIntrinsic
import Proofs.M4.SourceRunsPaths
import Proofs.M4.SourceRunsImports
import Proofs.M4.SourceRunsComplete
import Proofs.M4.SourceRunsAccess
import Proofs.M4.SourceLoadedLookup
import Proofs.M4.SourceActualSites
import Proofs.M4.SourceParserActions
import Proofs.M4.RootedSignatures
import Proofs.M4.IdentityBoundary

/-! The published runs of example programs are the witnesses of the goals. What
is left of each goal is a statement about every program. -/

namespace RustM4.Configured.SourceAnswering

open Aeneas Aeneas.Std Result katlang_kernel

private theorem documents : SourceAdmission.SourceBranches.Expansion.Documents ∧
    SourceAdmission.SourceBranches.LiveDeclarations :=
  have all := SourceAdmission.SourceBranches.Expansion.ParserJobs.source_documents
  ⟨all.1,all.2.2⟩

/-- Lookup of a loaded source, when every run ends and keeps exact answers. -/
theorem lookup_total (providers : SourceAdmission.SourceBranches.ProviderAnswers) (total : Total) :
    Completion.SourceLookup :=
  SourceAdmission.SourceBranches.lookup ⟨SourceRuns.two_imports,SourceRuns.provider⟩ total
    documents.1 documents.2 providers

/-- Access of a loaded source follows from its lookup. -/
theorem access_total (lookup : Completion.SourceLookup) : Completion.AccessConstruction :=
  SourceAdmission.SourceBranches.Placement.access_from_documents lookup
    ⟨SourceRuns.denied_access,SourceRuns.root_rows⟩ documents.1 documents.2

/-- Signatures of a loaded source, when every run ends and the signatures of its root are right. -/
theorem source_signature_total (total : Total) (rooted : RootedSignatures) :
    Completion.SignatureConstruction :=
  signature_construction.mpr ⟨SourceRuns.lift,total,rooted⟩

/-- The program with one byte more than the fragment takes is accepted. -/
theorem source_identity_above : IdentityInput.Above :=
  IdentityInput.upper.mp (SourceRuns.padded 4097 (by decide))

/-- The history of reports, from the cases of support and the shape of every run. -/
theorem source_report_history
    (support : ∀ text keep errors links, Required.SupportCase text keep errors links →
      ∀ (cap : Usize) (profile : reader.Profile), 13 ≤ RustM3.Grammar.ceiling profile →
        ∃ t : RustM3.Units, ∃ a,
        t.val = RustM2.Encoding.units text ∧ analyze t cap profile = .ok a ∧
        Required.SupportDecision a keep errors links)
    (general : ∀ t cap profile ops policy inputs, CallerTables.Fits ops inputs → ∃ a,
      with_modules t cap profile ops policy inputs = .ok a ∧
      (Loading.RootRefusal t cap inputs a ∨
        ∃ early late, RustM3.Retains a.document.diagnostics early (min cap.val 1000) ∧
          Reporting.Summary a.reports early late (min cap.val 1000) ∧
          (∀ stop, a.meter.failure = some stop → stop ≠ .Cancelled →
            ∃ notice ∈ late, notice.reason = (match stop with
              | .Unconfirmed i => .Unconfirmed i
              | _ => .StaticLimit)) ∧
          (a.document.diagnostics.errors.val > 0 →
            Loading.Skipped a.modules true ∧ a.admission = none))) :
    Completion.ReportHistory :=
  ⟨support,SourceRuns.open_here,SourceRuns.closed_timing,SourceRuns.early_errors,
    SourceRuns.after_owner,SourceRuns.stable_absent,SourceRuns.ambiguity_timing,
    SourceRuns.grace_timing,SourceRuns.intrinsic_timing,SourceRuns.path_reports,general⟩

end RustM4.Configured.SourceAnswering
