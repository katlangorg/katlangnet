import Proofs.M4.ProjectionPlan
import Proofs.M4.RootProgress
import Proofs.M4.AdmissionRecords

/-! Sufficient conditions for the original public production theorem.
Use the no-table progress work from the configured entry and the
admission address obligations on this very graph. Preserve the three
independently required positive witnesses. -/

namespace RustM4.DeliveryProof

open Aeneas.Std katlang_kernel RustM2

open Configured

theorem native_analysis (scheduledAt : Scheduled) (t : Text)
    (cap : Usize) (profile : reader.Profile) : ∃ a, analyze t cap profile = .ok a := by
  let ops := Array.to_slice (Aeneas.Std.Array.empty prelude.Operation)
  have empty : ops.val = [] := rfl
  have fit : CallerTables.Fits ops none := by simp [CallerTables.Fits,CallerTables.resources,empty]
  let policy : budget.Policy := ⟨1073741824#usize,none⟩
  rw [standard t cap profile empty]
  change ∃ a, with_modules t cap profile ops policy none = .ok a
  obtain ⟨d,l,_,read,run,_⟩ := Absent.submission_walk t cap profile fit policy
  cases decision : Absent.initialFailure l.program policy with
  | some stop =>
    obtain ⟨_,z,_,done,_⟩ := Absent.stopped_source read fit run decision
    exact ⟨z,done⟩
  | none =>
    obtain ⟨later,fits⟩ := Absent.clear_iff.mp decision
    obtain ⟨a,ok⟩ := scheduled.mpr scheduledAt t cap profile ops policy fit later d l read run fits
    exact ⟨a,by simp [with_modules,read,run,ok]⟩

theorem returned_reads {t : Text} {a : Analysis}
    (analysis : analyze t lexer.MAX_NOTICES .Native = .ok a)
    (accepted : a.admission = some .Admitted)
    (room : SourceAdmission.Remaining a.program) (places : Places a) :
    Reads a := by
  have index := Access.capture_index analysis accepted
  unfold analyze at analysis
  obtain ⟨_,_,analysis⟩ := returned analysis
  unfold katlang_kernel.process at analysis
  obtain ⟨_,_,analysis⟩ := returned analysis
  unfold with_policy at analysis
  obtain ⟨_,_,_,_,_,wrap⟩ := SourceAdmission.entrance analysis accepted
  exact ⟨wrap.tables room,(Access.reached_rows analysis accepted).1,index,places⟩

theorem complete_entry (scheduledAt : Scheduled)
    (addresses : ∀ t a, analyze t lexer.MAX_NOTICES .Native = .ok a →
      a.admission = some .Admitted → SourceAdmission.Remaining a.program ∧ Places a)
    (witnesses : ∀ n ∈ [4095,4096,4097], ∃ t out, katlang_kernel.run t = .ok out ∧
      Completion.PaddedIdentity n t out) : Completion.ProductionCoverage := by
  refine coverage.mpr ⟨?_,witnesses⟩
  intro t
  obtain ⟨a,analysis⟩ := native_analysis scheduledAt t lexer.MAX_NOTICES .Native
  refine ⟨a,analysis,?_⟩
  intro accepted id root
  obtain ⟨bounds,places⟩ := addresses t a analysis accepted
  exact (returned_reads analysis accepted bounds places).project analysis accepted root

end RustM4.DeliveryProof
