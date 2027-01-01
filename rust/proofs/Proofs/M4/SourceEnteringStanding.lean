import Proofs.M4.SourceEnteringSound
import Proofs.M4.SourceScheduledChecksMeasure

/-! Where the open fact comes from. The stages already state most of it: after a clean
resolution the program has valid handles and every list of the loaded program. Two counts
are missing there. -/

namespace RustM4.Configured.SourceEntering

open Aeneas Aeneas.Std Result katlang_kernel RustM3.Projection
open SourceAdmission.SourceBranches
open SourceScheduledChecks (Standings Stamped)

/-- The two counts of a clean resolution. Two more entries fit into each row, and on 32 bit
the passes add at most 670,000,000 records. -/
def Slim : Prop := ∀ l, Schedule.Input l → ∀ a old, katlang_kernel.begin l = .ok (a,old,l.root) →
  ∀ b, resolve a l.root = .ok b → b.meter.failure = none →
    (∀ v ∈ b.program.rows.val, v.val.length + 2 ≤ Usize.max) ∧
      (Usize.max = 4294967295 →
        Host.Storage.cells b.program ≤ Host.Storage.cells a.program + 670000000)

/-- What the passes leave of an accepted program, from the facts of the stages. -/
theorem sound_of (facts : Standings) (slim : Slim) : Sound := by
  intro t cap profile ops policy table l b fit legal read load pass yes
  have input := passes_input fit legal read load pass yes
  obtain ⟨x,r,d,P⟩ := SourceRecording.passed Expansion.ParserJobs.source_parser_actions input pass yes
  have clear := P.trace.clear
  obtain ⟨old,start⟩ := P.start
  have stand := facts l input x old start r P.run clear
  have state : Stamped l x r d b.program :=
    ⟨⟨input,P.start,P.run,clear,stand⟩,P.stamped⟩
  obtain ⟨rows,growth⟩ := slim l input x old start r P.run clear
  have arena := state.sized.arena
  have same := (SourceScheduledSettlement.opened start).1
  have stamp := (Access.Placement.identity_stamp P.stamped).stable
  have slots := Schedule.identity_storage P.stamped
  simp only [Schedule.storage,Prod.mk.injEq] at slots
  obtain ⟨one,two,three,_⟩ := slots
  have size : Host.Storage.cells b.program = Host.Storage.cells r.program := by
    unfold Host.Storage.cells
    rw [← one,← two,← three,stamp.levels,stamp.fixed.length]
  refine ⟨arena.handles,by rw [← two]; exact rows,?_,?_⟩
  · rw [← three,← same]
    exact stand.patterns.length_le
  rw [size,← same]
  by_cases narrow : Usize.max = 4294967295
  · exact .inl (growth narrow)
  have wide := SourceScheduledRewriting.wide_max narrow
  have room := arena.size
  rw [size] at room
  exact .inr (by omega)

end RustM4.Configured.SourceEntering
