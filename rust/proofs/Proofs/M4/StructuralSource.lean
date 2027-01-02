import Proofs.M4.IdleRefusal

/-! Initial structural refusal on the actual graph. If the meter
already stopped, the existing meter theorem supplies the outcome.
Otherwise the caller sees just the structural report after any
unavailable-module buffer is restored. -/

namespace RustM4.Configured.Absent

open Aeneas.Std katlang_kernel SourceImage

variable {t : RustM3.Units} {d : raw.Document} {ops : Slice prelude.Operation}
  {l : Loaded} {cap : Usize} {profile : reader.Profile} {policy : budget.Policy}

structure Rejected (l : Loaded) (reason : preflight.Rejection) (z : Analysis) : Prop where
  program : z.program = l.program
  written : z.document = l.document
  clear : z.meter.failure = none
  structural : z.structural = some reason
  recovery : z.root = some l.deferred.recovery
  provisional : z.provisional = l.modules.missing
  events : Reporting.Writes l.initial z.reports (Reporting.structural (some reason))
  applied : z.rewrites.complete = false
  exposed : z.exposure.complete = false
  published : z.modules.published = false
  idle : z.admission = none
  deliver : ∀ t, katlang_kernel.deliver t z = .ok ⟨z,none⟩

theorem rejected_at_entry {inputs clock reason}
    (run : acquire t d profile ops policy inputs = .ok l)
    (cat : Catalogue l.program l.prelude ops)
    (opens : ∀ a ∈ l.program.bodies.val, a.opens.val < l.program.rows.val.length)
    (ready : Prepared l policy clock (some reason)) (active : clock.failure = none) :
    ∃ z, complete l = .ok z ∧ Rejected l reason z := by
  have idle := ready.withheld (.inr (.inl (by simp)))
  obtain ⟨x,old,_,_,_,init,first,order,_,_,settle,saved,_,map,_⟩ :=
    Idle.initial_at_entry run cat opens ready idle active
  have refused : x.structural ≠ none := by simp [init.check]
  have clear : x.meter.failure = none := by rwa [init.clock]
  obtain ⟨y,resolved,trace⟩ :=
    Idle.structural_resolve init.choices refused clear order settle saved map
  obtain ⟨z,finished,result⟩ :=
    Idle.finish_structural first init.idle resolved trace order refused clear
  have failure : z.meter.failure = none := by rw [result.meter,trace.meter,clear]
  have verdict := result.check.trans (trace.check.trans init.check)
  have doc := result.source.trans (trace.source.trans init.written)
  refine ⟨z,finished,
    result.table.trans (trace.table.trans init.table),doc,failure,verdict,result.root,
    result.provisional.trans (trace.provisional.trans init.provisional),?_,
    result.applied,result.exposed,result.published,result.idle,result.deliver⟩
  have writes := result.events
  rw [visible_sink init trace.preserved,Reporting.ending,failure,verdict] at writes
  exact writes

theorem structural_source (read : parser.parse t cap profile = .ok d)
    (fit : CallerTables.Fits ops none) (run : acquire t d profile ops policy none = .ok l)
    (ok : initialFailure l.program policy = none)
    {reason} (bad : preflight.source l.program l.root l.modules.enabled = .ok (some reason)) :
    ∃ z, with_modules t cap profile ops policy none = .ok z ∧
      RustM3.Spec RustM3.Grammar.language t cap profile z.document ∧
      Rejected l reason z := by
  obtain ⟨clock,why,ready⟩ := prepare read fit run
  cases Result.ok_injective (ready.measured.symm.trans bad)
  have active : clock.failure = none := (source_initial_stop ready.start).trans ok
  obtain ⟨z,finished,result⟩ := rejected_at_entry run
    (Idle.acquired_catalogue (no_table_image read fit run)) (available read fit run).readable.opens
    ready active
  obtain ⟨_,other,spec⟩ := RustM3.source_parser t cap profile
  cases Result.ok_injective (other.symm.trans read)
  exact ⟨z,by simp [with_modules,read,run,finished],by rwa [result.written,Route.written run],result⟩

end RustM4.Configured.Absent
