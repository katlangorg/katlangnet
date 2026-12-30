import Proofs.M4.AbsentPolicy

/-! Enter the real analysis, including the temporary diagnostic
sink when a module was unavailable. The same scope theorem can
be used with an admitted root or just the prelude. -/

namespace RustM4.Configured.Absent

open Aeneas.Std katlang_kernel SourceImage

variable {t : RustM3.Units} {d : raw.Document} {ops : Slice prelude.Operation}
  {l : Loaded} {cap : Usize} {profile : reader.Profile} {policy : budget.Policy}
  {m : budget.Meter} {reason : Option preflight.Rejection}

private theorem gate (l : Loaded) (m : budget.Meter) (reason : Option preflight.Rejection) :
    (if core.option.Option.is_some reason then Result.ok (m,none)
     else do
       let root ← if core.option.Option.is_some m.failure then Result.ok none else Result.ok l.root
       Result.ok (m,root)) = .ok (m,entry l m reason) := by
  cases reason <;> cases h : m.failure <;>
    simp [entry,h,core.option.Option.is_some]

structure Opened (l : Loaded) (m : budget.Meter) (reason : Option preflight.Rejection)
    (a : Analysis) (original : Option reports.Reports) : Prop where
  run : katlang_kernel.begin l = .ok (a,original,entry l m reason)
  initial : original = if l.modules.missing then some l.initial else none
  notices : (if l.modules.missing then reports.Reports.with_capacity l.document.diagnostics.capacity
             else Result.ok l.initial) = .ok a.reports
  provisional : a.provisional = l.modules.missing
  written : a.document = l.document
  modules : a.modules = l.modules
  table : a.program = l.program
  native : a.prelude = l.prelude
  root : a.root = l.root
  scope : scope.build l.program l.prelude (entry l m reason) = .ok a.scopes
  clock : a.meter = m
  check : a.structural = reason
  saved : a.deferred = l.deferred
  choices : signature.Selection.empty = .ok a.selection
  map : overlay.Map.empty = .ok a.map
  facts : «structure».Facts.empty l.prelude = .ok a.facts
  held : exposure.Exposure.withheld = .ok a.exposure
  idle : a.admission = none

set_option maxHeartbeats 850000 in
theorem metered_entry {fresh : budget.Meter}
    (initialized : budget.Meter.new l.program l.deferred.policy = .ok fresh)
    (loader : (if l.modules.cancelled then budget.Meter.stop fresh .Cancelled
               else Result.ok fresh) = .ok m)
    (measured : preflight.source l.program l.root l.modules.enabled = .ok reason) {s}
    (build : scope.build l.program l.prelude (entry l m reason) = .ok s) :
    ∃ a original, Opened l m reason a original ∧ a.scopes = s := by
  let old := if l.modules.missing then some l.initial else none
  have start : ∃ a, katlang_kernel.begin l = .ok (a,old,entry l m reason) ∧
      (if l.modules.missing then reports.Reports.with_capacity l.document.diagnostics.capacity
       else Result.ok l.initial) = .ok a.reports ∧
      a.provisional = l.modules.missing ∧ a.document = l.document ∧ a.modules = l.modules ∧
      a.program = l.program ∧ a.prelude = l.prelude ∧ a.root = l.root ∧ a.scopes = s ∧
      a.meter = m ∧ a.structural = reason ∧ a.deferred = l.deferred ∧
      signature.Selection.empty = .ok a.selection ∧ overlay.Map.empty = .ok a.map ∧
      «structure».Facts.empty l.prelude = .ok a.facts ∧
      exposure.Exposure.withheld = .ok a.exposure ∧ a.admission = none := by
    cases missing : l.modules.missing <;>
      simp only [katlang_kernel.begin,old,missing,Bool.false_eq_true,↓reduceIte,
        reports.Reports.with_capacity,bind_ok,uncurry_apply_pair,initialized,loader,measured,
        gate,build,structure.Facts.empty,structure.opens.Offers.new,overlay.Map.empty,
        signature.Selection.empty,signature.System.new,rewrite.Rewrites.empty,
        exposure.Exposure.withheld,exposure.levels.Levels.empty,scope.Index.new,
        catalog.Table.new,catalog.Catalog.new] <;>
      exact ⟨_,rfl,rfl,rfl,rfl,rfl,rfl,rfl,rfl,rfl,rfl,rfl,rfl,rfl,rfl,rfl,rfl,rfl⟩
  obtain ⟨a,run,report,bit,doc,mods,g,p,root,scopes,clock,check,saved,choices,map,facts,held,idle⟩ :=
    start
  exact ⟨a,old,⟨run,rfl,report,bit,doc,mods,g,p,root,by rwa [scopes],clock,check,saved,
    choices,map,facts,held,idle⟩,scopes⟩

theorem Prepared.enter (ready : Prepared l policy m reason) {s}
    (build : scope.build l.program l.prelude (entry l m reason) = .ok s) :
    ∃ a original, Opened l m reason a original ∧ a.scopes = s := by
  have start := ready.start
  rw [←ready.config] at start
  exact metered_entry start (by simp [ready.quiet]) ready.measured build

end RustM4.Configured.Absent
