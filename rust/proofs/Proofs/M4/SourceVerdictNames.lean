import Proofs.M4.SourceRestartNames
import Proofs.M4.SourceBranchCoverage
import Proofs.M4.AbsentAvailable
import Proofs.M4.SourceParserFlow

/-! No caller has to leave a slot in the published name table.
Without a module table the installed prelude already has this slot.
With a table the acquisition reserves enough room even to rebuild
all the targets. Publication preserves these addresses. -/

namespace RustM4.SourceAdmission

open Aeneas.Std katlang_kernel SourceImage SourceBranches SourceBranches.Expansion
open Host.Storage

private theorem absent_words {t cap profile ops d policy l}
    (fit : CallerTables.Fits ops none) (read : parser.parse t cap profile = .ok d)
    (call : katlang_kernel.acquire t d profile ops policy none = .ok l) :
    l.program.names.words.val.length < Usize.max := by
  obtain ⟨_,_,again,start,budget,_⟩ := ParserRoom.Meter.parser_storage t cap profile
  cases Result.ok_injective (again.symm.trans read)
  obtain ⟨_,_,v,stage⟩ := SourceImage.initial start budget
    (SourceImage.sufficient (allocation_room read) fit)
  obtain ⟨safe,limit⟩ := Configured.Absent.indexed stage fit read (ParserRoom.Extent.indices read)
  obtain ⟨_,_,actual,_,_,_,_,slot⟩ := Configured.Absent.loaded stage safe limit profile policy
  cases Result.ok_injective (actual.symm.trans call)
  simp only [graph.Graph.slot,graph.Graph.fresh,lift,bind_ok] at slot
  obtain ⟨_,_,slot⟩ := returned slot
  have keep := congrArg (fun p : graph.Instance × graph.Graph => p.2.names)
    (Result.ok_injective slot)
  change v.names = _ at keep
  dsimp only at keep
  rw [←keep]
  exact stage.ready.room.space.words

theorem word_bound (one : OneDocument) (live : LiveDeclarations)
    {t cap profile ops policy inputs a v} (fit : CallerTables.Fits ops inputs)
    (call : with_modules t cap profile ops policy inputs = .ok a)
    (verdict : a.admission = some v) : a.program.names.words.val.length < Usize.max := by
  cases inputs with
  | some table =>
    have room := (one.published_names live fit call verdict).2
    omega
  | none =>
    have within : ¬Loading.Over t none := by rintro ⟨_,h,_⟩; cases h
    obtain ⟨_,_,_,_,_,_,_,load,pass,ok,_,_,_,_,_,checked⟩ := Access.source_entry call verdict
    rw [(Access.admission_gate checked).2.1,(Access.Placement.checked pass ok).names]
    exact absent_words fit (Route.entry call within).1 load

theorem coverage_from_addresses (total : Configured.Total) (actions : ParserJobs.Actions)
    (rest : ∀ t cap profile ops policy inputs, CallerTables.Fits ops inputs →
      ∀ a, with_modules t cap profile ops policy inputs = .ok a →
      ∀ id v, a.document.root = some id → a.root = some id → a.admission = some v →
      ∀ i acc, Wrapper a.program id v i acc →
        Remaining a.program ∧
        ((∀ b ∈ a.program.bodies.val, b.pending = false) →
          2 * cells a.program + 2 ≤ Usize.max ∧ Admit.Walk.total a.program ≤ Usize.max)) :
    Completion.SourceVerdict := by
  obtain ⟨clean,_,live⟩ := actions.documents
  apply coverage_from_loads total (supplied_of_occurrences clean live)
  intro t cap profile ops policy inputs fit a call id v parsed root verdict i acc wrapper
  obtain ⟨bounds,space⟩ := rest t cap profile ops policy inputs fit a call id v parsed root verdict
    i acc wrapper
  have words := word_bound clean.single live fit call verdict
  exact ⟨bounds,fun direct => ⟨(space direct).1,(space direct).2,words⟩,fun _ => words⟩

end RustM4.SourceAdmission
