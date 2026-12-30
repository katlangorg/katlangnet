import Proofs.M4.IdleFacts
import Proofs.M4.TerminalMeter
import Proofs.M4.StoppedPasses
import Proofs.M4.AbsentEmpty

/-! No caller module table and a meter cancelled at entry.
Start with the submitted units. The preflight walk is still performed,
the recovery body is selected and any structural report reaches the
original sink. Cancellation adds no static-limit notice. -/

namespace RustM4.Configured.Absent

open Aeneas.Std katlang_kernel SourceImage

variable {t : RustM3.Units} {d : raw.Document} {ops : Slice prelude.Operation}
  {l : Loaded} {cap : Usize} {profile : reader.Profile} {policy : budget.Policy}
  {m : budget.Meter} {reason : Option preflight.Rejection}
  {a b : Analysis} {old : Option reports.Reports}

theorem visible_sink (init : Opened l m reason a old)
    (same : b.reports = a.reports) : old.getD b.reports = l.initial := by
  have setup := init.notices
  rw [init.initial,same]
  cases skipped : l.modules.missing <;> simp_all

structure Halted (l : Loaded) (reason : Option preflight.Rejection) (stop : budget.Stop)
    (z : Analysis) : Prop where
  program : z.program = l.program
  written : z.document = l.document
  halt : z.meter.failure = some stop
  structural : z.structural = reason
  recovery : z.root = some l.deferred.recovery
  provisional : z.provisional = l.modules.missing
  events : Reporting.Writes l.initial z.reports
    (Reporting.limited (some stop) ++ Reporting.structural reason)
  applied : z.rewrites.complete = false
  exposed : z.exposure.complete = false
  published : z.modules.published = false
  idle : z.admission = none
  deliver : ∀ t, katlang_kernel.deliver t z = .ok ⟨z,none⟩

abbrev Cancelled (l : Loaded) (reason : Option preflight.Rejection) := Halted l reason .Cancelled

theorem stopped_at_entry {stop} (cat : Catalogue l.program l.prelude ops)
    (opened : PreludeOnly l m reason) (outer : ∃ base math, Ownership.Outer l.program l.prelude base math)
    (halt : m.failure = some stop) (opens : ∀ a ∈ l.program.bodies.val, a.opens.val < l.program.rows.val.length) :
    ∃ z, complete l = .ok z ∧ Halted l reason stop z := by
  obtain ⟨x,prior,init,first,_,_,_,regions,order⟩ := opened
  have stopped : x.meter.failure ≠ none := by simp [init.clock,halt]
  have entryAt := init.scope
  rw [withheld_entry (.inr (.inr (by simp [halt])))] at entryAt
  obtain ⟨_,_,data⟩ := outer
  obtain ⟨facts,extended,_⟩ := Idle.build cat data opens entryAt init.facts
  rw [←init.table] at extended
  have settled := settle_stopped (layers := x.deferred.layers) extended order stopped
  obtain ⟨y,resolved,trace,_⟩ := resolve_stopped none init.choices init.map settled regions stopped
  obtain ⟨z,finished,result⟩ := finish_stopped first init.idle resolved trace stopped
  have failure : z.meter.failure = some stop := by
    rw [result.meter,trace.meter,init.clock,halt]
  have why := result.check.trans (trace.check.trans init.check)
  refine ⟨z,finished,result.table.trans (trace.table.trans init.table),
    result.source.trans (trace.source.trans init.written),failure,why,result.root,
    result.provisional.trans (trace.provisional.trans init.provisional),?_,
    result.applied,result.exposed,result.published,result.idle,result.deliver⟩
  have writes := result.events
  rw [visible_sink init trace.preserved,Reporting.ending,failure,why] at writes
  exact writes

theorem stopped_completion {stop} (cat : Catalogue l.program l.prelude ops)
    (opened : PreludeOnly l m reason) (ready : Prepared l policy m reason)
    (halt : m.failure = some stop) (readable : Readable l.program) :
    ∃ z, complete l = .ok z ∧ Halted l reason stop z :=
  stopped_at_entry cat opened ready.outer halt readable.opens

theorem cancelled_source (t : RustM3.Units) (cap : Usize) (profile : reader.Profile)
    (fit : CallerTables.Fits ops none) (halt : policy.cancel_at = some 0#usize) :
    ∃ d l z reason, parser.parse t cap profile = .ok d ∧
      acquire t d profile ops policy none = .ok l ∧ Acquired t d profile ops none l ∧
      preflight.source l.program l.root l.modules.enabled = .ok reason ∧
      with_modules t cap profile ops policy none = .ok z ∧
      RustM3.Spec RustM3.Grammar.language t cap profile z.document ∧
      Cancelled l reason z := by
  obtain ⟨d,l,_,why,read,run,image,ready,stop,opened⟩ := cancelled_start t cap profile fit halt
  obtain ⟨z,pass,proof⟩ := stopped_completion (Idle.acquired_catalogue image)
    opened ready stop (available read fit run).readable
  obtain ⟨_,other,spec⟩ := RustM3.source_parser t cap profile
  cases Result.ok_injective (other.symm.trans read)
  refine ⟨_,_,z,why,read,run,image,ready.measured,?_,?_,proof⟩
  · simp [with_modules,read,run,pass]
  rw [proof.written,Route.written run]
  exact spec

end RustM4.Configured.Absent
