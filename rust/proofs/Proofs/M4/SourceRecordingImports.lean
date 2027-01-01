import Proofs.M4.SourceRecordingBase
import Proofs.M4.SourceRecordingFiling
import Proofs.M4.SourceScheduledReportsStage

/-! Every report of a resolution only adds notices. The table of imports keeps
at most four entries for each unit. -/

namespace RustM4.Configured.SourceRecording

open Aeneas Aeneas.Std Result katlang_kernel RustM2
open SourceAdmission.SourceBranches SourceSettling SourceScheduledReports
open SourceScheduledResolution (NarrowRoom FallbackRoom)
open SourceScheduledRewriting (Elections)

variable {l : Loaded} {a b : Analysis} {k : «structure».solve.Layers} {m n : budget.Meter}
  {g h : graph.Graph} {t : overlay.Map} {c : signature.Selection} {e o : reports.Reports}

/-- The loaded program has few bodies, and no stage adds one. -/
theorem Reached.bodies (w : Reached l a b k m g t h c n e o) :
    b.program.bodies.val.length ≤ 33554432 := by
  obtain ⟨input,⟨old,start⟩,_⟩ := w.stages.toSettled
  obtain ⟨same,_,_⟩ := SourceScheduledSettlement.opened start
  obtain ⟨_,_,nodes,_⟩ :=
    Schedule.initial_counts Expansion.ParserJobs.source_parser_actions input
  unfold HostRules.nodeUnits at nodes
  rw [w.stable.fixed.length,same]
  omega

/-- The import counts of a resolution within its limits have one aligned table with room for every
body. -/
theorem source_counted_imports (wide : Usize.max ≠ 4294967295) (narrow : NarrowRoom)
    (few : FallbackRoom) (elect : Elections) : Imported := by
  intro l input a old start b run clean
  obtain ⟨k,m,g,t,h,c,n,e,o,w⟩ := reached wide narrow few elect input start run clean
  have page := paged w.stages.toSettled w.firm.ground w.stable w.nodes.length_le
  have first := detected_files w.stages.toSettled page w.detected
  have second : Filed (units b.program) o.imports := by
    by_cases way : c.finished = true ∨ c.interrupted ≠ none
    · exact selection_files page.room first (w.announced.1 way)
    rw [w.announced.2 way]
    exact first
  have last : Filed (units b.program) b.reports.imports := by
    rcases w.formed with same | run
    · exact same ▸ second
    · exact rewrite_files page.room second run
  have count := last.few
  have size := units_length b.program
  have := w.bodies
  have cap : 4294967295 ≤ Usize.max := RustM3.Driver.platform
  exact ⟨last.1,by omega⟩

end RustM4.Configured.SourceRecording
