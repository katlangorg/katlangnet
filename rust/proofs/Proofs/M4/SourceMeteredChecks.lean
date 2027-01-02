import Proofs.M4.SourceMeteredResolution
import Proofs.M4.SourceKeeping
import Proofs.M4.SourceCollecting
import Proofs.M4.SourceRecordingSolved

/-! Connect the calls of a resolution that finished with a clean clock to
the state used by validation and classification. The import-table bound
comes from the reports on the actual rewrite, including skipped reports. -/

namespace RustM4.Configured.SourceMetered

open Aeneas.Std katlang_kernel
open SourceReplaying (Assured)
open SourceScheduledReports (paged detected_files)

variable {l : Loaded} {a b : Analysis}

/-- Recover the selection, rewrite and import table from the resolution
itself. There is no assumption on the success of the later stages. -/
theorem kept (q : Assured) (input : Schedule.Input l) {old}
    (start : katlang_kernel.begin l = .ok (a,old,l.root)) (run : resolve a l.root = .ok b)
    (clean : b.meter.failure = none) : SourceKeeping.Stood l a b := by
  obtain ⟨k,m,g,t,h,c,n,e,o,w⟩ := SourceRecording.solved input start run clean
  have x := decided w.stages.toChosen
  have early :=
    (SourceReplaying.source_rewritten_limits q source_metered_rows x w.stages.rewrote).2.2.1 clean
  have printed :=
    SourceReplaying.source_printed_rewrite q source_metered_rows x w.stages.rewrote early
  obtain ⟨ground,_⟩ := SourceScheduledResolution.settled_state q.narrow q.few x.toSettled early
  have page := paged x.toSettled ground printed.stable
    (printed.loaded.1.trans printed.nodes).length_le
  have filed := detected_files x.toSettled page w.detected
  exact ⟨⟨k,m,g,t,h,c,n,e,o,x,w.stages.rewrote,w.kept,filed,w.announced,w.formed,
    w.selection,w.root⟩,clean⟩

private theorem from_stood (q : Assured) (h : SourceScheduledChecks.Stood l a b) :
    SourceKeeping.Stood l a b := by
  obtain ⟨_,start⟩ := h.start
  exact kept q h.input start h.run h.clear

/-- On 32 bits the total weight of the parameter lists and existing
captures must still fit in a machine word. -/
def ListRoom : Prop := Usize.max = 4294967295 → ∀ l a b,
  SourceKeeping.Stood l a b → SourceKeeping.Light b

theorem standings (q : Assured) (room : ListRoom) : SourceScheduledChecks.Standings := by
  intro l input a old start b run clean
  have state := kept q input start run clean
  apply SourceKeeping.source_kept_standing q source_metered_rows state
  by_cases narrow : Usize.max = 4294967295
  · exact room narrow l a b state
  exact SourceKeeping.source_kept_lists q source_metered_rows narrow state

theorem aliases (q : Assured) : FinishedAliases :=
  fun _ _ _ h _ => SourceKeeping.source_kept_ends q source_metered_rows (from_stood q h)

theorem identify (q : Assured) : SourceScheduledChecks.Reidentifying :=
  fun _ _ _ h => SourceKeeping.source_kept_identity q source_metered_rows (from_stood q h)

end RustM4.Configured.SourceMetered

namespace RustM4.Configured

open Aeneas.Std

/-- The three middle stages of the schedule return on every input they
receive. Only the two bounds for a 32-bit target remain as premises. -/
theorem source_metered_stages (few : SourceScheduledResolution.FallbackRoom)
    (room : SourceMetered.ListRoom) :
    Schedule.Resolution ∧ Schedule.Validation ∧ Schedule.Classification := by
  have q := SourceReplaying.source_choice_assured SourceExposing.source_meter_capped few
  have facts := SourceMetered.standings q room
  exact ⟨source_metered_resolution few,
    SourceScheduledChecks.validation (SourceScheduledChecks.identifying (SourceMetered.identify q))
      SourceScheduledChecks.measuring SourceScheduledChecks.covering SourceScheduledChecks.judging facts,
    source_metered_classification facts (SourceMetered.aliases q)⟩

/-- On a 64-bit target the two bounds need no additional hypothesis. -/
theorem source_metered_stages_wide (wide : Usize.max ≠ 4294967295) :
    Schedule.Resolution ∧ Schedule.Validation ∧ Schedule.Classification :=
  source_metered_stages (SourceScheduledResolution.fallback_room wide)
    (fun narrow => absurd narrow wide)

end RustM4.Configured
