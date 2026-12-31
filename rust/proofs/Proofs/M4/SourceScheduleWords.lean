import Proofs.M4.SourceScheduleBounds

/-! Validation may run even when it eventually refuses the root.
The name table still has room at entry. Recover the pre-wrapper
table from the loader, before any verdict is available. -/

namespace RustM4.Configured.Schedule

open Aeneas.Std katlang_kernel SourceAdmission.SourceBranches SourceImage
  SourceImage.Imported RustM3.Projection

theorem validation_words (actions : Expansion.ParserJobs.Actions) {l : Loaded}
    (input : Input l) {a : Analysis} (pass : passes l = .ok a) (ok : Eligible a) :
    a.program.names.words.val.length < Usize.max := by
  obtain ⟨single,_,live⟩ := actions.documents
  obtain ⟨t,cap,profile,ops,p,inputs,d,i,fit,legal,read,_,call,image,_⟩ := input
  obtain ⟨_,_,_,_,_,_,_,doc,_⟩ := image
  have clean : d.diagnostics.errors.val = 0 := by
    rw [←doc,←(Route.retains pass).1]
    exact ok.1
  obtain ⟨_,_,again,first,budget,_⟩ := ParserRoom.Meter.parser_storage t cap profile
  cases Result.ok_injective (again.symm.trans read)
  obtain ⟨_,_,v,stage⟩ := SourceImage.initial first budget
    (SourceImage.sufficient (allocation_room read) fit)
  obtain ⟨_,_,b,slot,last⟩ := single.single.recovery live fit legal read clean stage call
  have names : l.program.names = b.names := by
    simp only [graph.Graph.slot,graph.Graph.fresh,lift,bind_ok] at slot
    obtain ⟨_,_,slot⟩ := returned slot
    exact (congrArg (fun q : graph.Instance × graph.Graph => q.2.names)
      (Result.ok_injective slot)).symm
  rw [(Access.Placement.checked pass ok).names,names]
  cases inputs with
  | none =>
    change b = v at last
    rw [last]
    exact stage.ready.room.space.words
  | some table =>
    dsimp only at last
    obtain ⟨old,_,_,_,_,path,_⟩ := last
    have room : b.names.words.val.length +
        (spare 380 old + Resources.count table.resources.val) ≤ Usize.max :=
      path.second_index.graph.space.words
    unfold spare at room
    omega

end RustM4.Configured.Schedule
