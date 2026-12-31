import Proofs.M4.SourceRestartSource

/-! A selected load can revisit sources found before selection.
The import lists are backed by the retained splice log, including
repeated occurrences. Its final reserved slot is enough to start
the cycle search with one pending unit. -/

namespace RustM4.SourceAdmission.SourceBranches

open Aeneas.Std katlang_kernel SourceImage SourceImage.Imported modules.source

structure CycleRoom (m : Modules) : Prop where
  imports : ExactImports m
  space : m.splices.val.length < Usize.max

theorem CycleRoom.move {m n : Modules} (before : CycleRoom m)
    (table : n.sources = m.sources) (events : n.splices = m.splices) : CycleRoom n :=
  ⟨before.imports.move table events,by rw [events]; exact before.space⟩

private theorem OneDocument.acquired_imports (one : OneDocument) (live : LiveDeclarations)
    {t cap profile ops table d policy l}
    (fit : CallerTables.Fits ops (some table)) (legal : ¬Loading.Over t (some table))
    (read : parser.parse t cap profile = .ok d) (clean : d.diagnostics.errors.val = 0)
    (call : katlang_kernel.acquire t d profile ops policy (some table) = .ok l) :
    CycleRoom l.modules := by
  obtain ⟨_,_,again,first,budget,_⟩ := ParserRoom.Meter.parser_storage t cap profile
  cases Result.ok_injective (again.symm.trans read)
  obtain ⟨_,_,_,stage,_⟩ := initial_more (left := Resources.count table.resources.val)
    (ops := ops) first budget (Resources.sufficient (allocation_room read) fit)
  obtain ⟨_,_,_,_,atEnd⟩ := one.recovery live fit legal read clean stage call
  dsimp only at atEnd
  obtain ⟨old,_,_,_,eq,_,walking,_⟩ := atEnd
  rw [← eq]
  have room := walking.loaded.booked.space
  refine ⟨walking.loaded.journal.imports,?_⟩
  unfold spare at room
  omega

theorem OneDocument.published_imports (one : OneDocument) (live : LiveDeclarations)
    {t cap profile ops table policy a v} (fit : CallerTables.Fits ops (some table))
    (call : with_modules t cap profile ops policy (some table) = .ok a)
    (verdict : a.admission = some v) : CycleRoom a.modules := by
  have within : ¬Loading.Over t (some table) := by
    intro over
    have early := (Route.refused_root call over).stopped
    rw [verdict] at early
    contradiction
  obtain ⟨_,_,_,_,_,_,_,load,pass,ok,pub,root,_⟩ := Access.source_entry call verdict
  obtain ⟨_,_,_,_,same,_⟩ := Route.on_root pub ok root
  have clean : a.document.diagnostics.errors.val = 0 := by rw [same]; exact ok.1
  have before := one.acquired_imports live fit within (Route.entry call within).1 clean load
  have source := (Route.retains pass).2.2.1
  apply before.move
  · rw [same]
    exact congrArg (·.sources) source
  rw [same]
  exact congrArg (·.splices) source

end RustM4.SourceAdmission.SourceBranches
