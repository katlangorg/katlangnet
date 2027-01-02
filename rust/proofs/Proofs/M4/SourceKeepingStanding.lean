import Proofs.M4.SourceKeepingRows
import Proofs.M4.SourceRecordingFiling
import Proofs.M4.SourceScheduledReportsStage

/-! What validation and classification read of a resolution with the generated functions. The scopes
and the structural facts are those of the settlement. The program and its map come from the
detection, the metered selection and the metered rewrite. -/

namespace RustM4.Configured.SourceKeeping

open Aeneas.Std katlang_kernel
open SourceReplaying (Assured RowRoom)
open SourceScheduledReports
open SourceRecording (selection_files rewrite_files)

variable {l : Loaded} {a b : Analysis} {k : «structure».solve.Layers} {m n : budget.Meter}
  {g h : graph.Graph} {t : overlay.Map} {c : signature.Selection} {e o : reports.Reports}

/-- The loaded program has few bodies, and no stage adds one. -/
theorem Reached.bodies (R : Reached l a b k m g t h c n e o) :
    b.program.bodies.val.length ≤ 33554432 := by
  obtain ⟨input,⟨old,start⟩,_⟩ := R.chosen.toSettled
  obtain ⟨same,_,_⟩ := SourceScheduledSettlement.opened start
  obtain ⟨_,_,nodes,_⟩ := Schedule.initial_counts
    SourceAdmission.SourceBranches.Expansion.ParserJobs.source_parser_actions input
  unfold HostRules.nodeUnits at nodes
  rw [R.stable.fixed.length,same]
  omega

/-- Every report of a resolution only adds notices. The table of imports has room for every body. -/
private theorem Reached.imports (R : Reached l a b k m g t h c n e o) :
    Ownership.Aligned b.reports.imports ∧
      b.reports.imports.entries.val.length + b.program.bodies.val.length ≤ Usize.max := by
  have page := paged R.chosen.toSettled R.firm.ground R.stable R.nodes.length_le
  have second : Filed (units b.program) o.imports := by
    by_cases way : c.finished = true ∨ c.interrupted ≠ none
    · exact selection_files page.room R.filed (R.announced.1 way)
    rw [R.announced.2 way]
    exact R.filed
  have last : Filed (units b.program) b.reports.imports := by
    rcases R.formed with same | run
    · exact same ▸ second
    · exact rewrite_files page.room second run
  have count := last.few
  have size := units_length b.program
  have := R.bodies
  have cap : 4294967295 ≤ Usize.max := RustM3.Driver.platform
  exact ⟨last.1,by omega⟩

/-- **A metered resolution within its limits leaves everything that the later stages read.** -/
theorem source_kept_standing (q : Assured) (rows : RowRoom) (state : Stood l a b) (light : Light b) :
    SourceScheduledChecks.Standing a b := by
  have targets := source_kept_targets q rows state
  obtain ⟨_,_,_,_,_,_,_,_,_,R⟩ := reached q rows state
  have firm := R.firm
  exact {
    targets
    ground := firm.ground
    held := firm.held
    stable := R.stable
    nodes := R.nodes
    rows := R.rows
    links := R.links
    patterns := R.patterns
    arena := R.arena
    places := R.done.places
    origins := fun p hit n eq => by
      obtain ⟨x,mem,written⟩ := R.done.origins p hit n eq
      obtain ⟨i,low,read⟩ := List.mem_iff_getElem.mp mem
      rcases R.found.origins i x (List.getElem?_eq_some_iff.mpr ⟨low,read⟩) n written with own |
          placed
      · exact own.1 ▸ own.2
      · obtain ⟨v,level,mem⟩ := placed
        obtain ⟨read,_⟩ := firm.ground.occurrences v level n mem
        exact (List.getElem?_eq_some_iff.mp read).choose
    routes := R.done.routes
    lists := light
    seats := firm.seats
    upward := firm.upward
    uses := firm.uses
    directive := firm.directive
    misses := firm.misses
    finite := fun i y x v _ _ body row n mem => SourceSettling.falls_finite R.falls R.arena.terms
      (R.arena.rows v (List.mem_of_getElem? row) n mem)
    imports := R.imports
    levels := firm.levels
    root := fun i eq => firm.root i (R.root ▸ eq)
    recovered := firm.recovered
    answers := firm.answers
    providers := firm.providers }

end RustM4.Configured.SourceKeeping
