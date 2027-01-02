import Proofs.M4.SourceRestartCapacity
import Proofs.M4.SourceRestartSource

/-! Selection can start with the published interning table. The
original traversal kept one spelling slot beyond all registrations,
even after importing the maximum number of distinct documents. -/

namespace RustM4.SourceAdmission.SourceBranches

open Aeneas.Std katlang_kernel SourceImage SourceImage.Imported

private theorem OneDocument.acquired_names (one : OneDocument) (live : LiveDeclarations)
    {t cap profile ops table d policy l}
    (fit : CallerTables.Fits ops (some table)) (legal : ¬Loading.Over t (some table))
    (read : parser.parse t cap profile = .ok d) (clean : d.diagnostics.errors.val = 0)
    (call : katlang_kernel.acquire t d profile ops policy (some table) = .ok l) :
    Words.Indexed l.program.names ∧
      l.program.names.words.val.length + Resources.count table.resources.val < Usize.max := by
  obtain ⟨_,_,again,first,budget,_⟩ := ParserRoom.Meter.parser_storage t cap profile
  cases Result.ok_injective (again.symm.trans read)
  obtain ⟨_,_,_,stage,_⟩ := initial_more (left := Resources.count table.resources.val)
    (ops := ops) first budget (Resources.sufficient (allocation_room read) fit)
  obtain ⟨_,_,b,slot,atEnd⟩ := one.recovery live fit legal read clean stage call
  dsimp only at atEnd
  obtain ⟨old,_,_,_,_,path,_,_⟩ := atEnd
  have keep : l.program.names = b.names := by
    simp only [graph.Graph.slot,graph.Graph.fresh,lift,bind_ok] at slot
    obtain ⟨_,_,slot⟩ := returned slot
    exact (congrArg (fun p : graph.Instance × graph.Graph => p.2.names)
      (Result.ok_injective slot)).symm
  rw [keep]
  have extra := path.second_index.graph
  have room : b.names.words.val.length +
      (spare 380 old + Resources.count table.resources.val) ≤ Usize.max := extra.space.words
  unfold spare at room
  exact ⟨extra.indexed,by omega⟩

theorem OneDocument.published_names (one : OneDocument) (live : LiveDeclarations)
    {t cap profile ops table policy a v} (fit : CallerTables.Fits ops (some table))
    (call : with_modules t cap profile ops policy (some table) = .ok a)
    (verdict : a.admission = some v) :
    Words.Indexed a.program.names ∧
      a.program.names.words.val.length + Resources.count table.resources.val < Usize.max := by
  have within : ¬Loading.Over t (some table) := by
    intro over
    have early := (Route.refused_root call over).stopped
    rw [verdict] at early
    contradiction
  obtain ⟨_,_,_,_,_,_,_,load,pass,ok,pub,root,_,_,_,checked⟩ := Access.source_entry call verdict
  obtain ⟨_,_,_,_,same,_⟩ := Route.on_root pub ok root
  have clean : a.document.diagnostics.errors.val = 0 := by rw [same]; exact ok.1
  rw [(Access.admission_gate checked).2.1,(Access.Placement.checked pass ok).names]
  exact one.acquired_names live fit within (Route.entry call within).1 clean load

end RustM4.SourceAdmission.SourceBranches
