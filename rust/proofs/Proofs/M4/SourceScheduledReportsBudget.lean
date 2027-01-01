import Proofs.M4.SourceScheduledReportsClosed
import Proofs.M4.BillLookup
import Proofs.M4.SourceLoadedStart
import Proofs.M4.SourceScheduleVolume

/-! The rows of all bodies together. A row belongs to one body, and a second
time to the assignment that holds it, so the sizes of the program bound what
a walk over the bodies can put aside. -/

namespace RustM4.Configured.SourceScheduledReports

open Aeneas.Std katlang_kernel Ownership SourceImage SourceAdmission.SourceBranches

local infixl:65 (priority := high) " + " => HAdd.hAdd

/-- No two bodies of a loaded program share a row. -/
theorem separated (actions : Expansion.ParserJobs.Actions) {l : Loaded} (source : Schedule.Input l) :
    RowStorage.Separate l.program := by
  obtain ⟨t,cap,profile,ops,p,inputs,d,i,fit,legal,read,_,run,image,edges,active⟩ := source
  by_cases localOnly : Unloaded.Local l inputs
  · exact Unloaded.separate_rows read fit run image localOnly
  cases inputs with
  | none => exact (localOnly (.inl rfl)).elim
  | some table =>
    obtain ⟨clean,_,live⟩ := actions.documents
    have ok := imported_clean fit read run (fun h => localOnly (.inr h))
    obtain ⟨_,_,again,first,budget,_⟩ := ParserRoom.Meter.parser_storage t cap profile
    cases Result.ok_injective (again.symm.trans read)
    obtain ⟨_,_,_,stage⟩ := SourceImage.initial first budget
      (SourceImage.sufficient (allocation_room read) fit)
    obtain ⟨_,_,_,slot,atEnd⟩ := clean.single.recovery live fit legal read ok stage run
    dsimp only at atEnd
    obtain ⟨_,_,_,_,_,path,_⟩ := atEnd
    have slots := PropertyOwners.Tracking.slot
      (show PropertyOwners.Tracking.State _ _ from ⟨path.registered.members,id⟩) _ slot
    have paid := (path.row_tables LoadedRows.mounts).paid.slot slot
    exact paid.separate slots.1 (slots.2 path.member_slots)

/-- The sum over all bodies stays below the sizes of the tables. -/
theorem body_total (actions : Expansion.ParserJobs.Actions) {l : Loaded} (source : Schedule.Input l) :
    total (bodyCost l.program) l.program.bodies.val + 6 * l.program.nodes.val.length +
      2 * l.program.bodies.val.length + 2 < 4294967295 := by
  have apart := separated actions source
  obtain ⟨placed,short,nodes,links⟩ := Schedule.initial_counts actions source
  obtain ⟨_,_,_,_,_,_,_,_,_,_,_,_,_,_,edges,_⟩ := source
  have arm : (l.program.bodies.val.flatMap RowStorage.branches).Subperm
      (List.range l.program.bodies.val.length) := by
    apply apart.arms.subperm
    intro i hit
    obtain ⟨a,mem,here⟩ := List.mem_flatMap.mp hit
    obtain ⟨b,seen,rfl⟩ := List.mem_map.mp here
    exact List.mem_range.mpr ((edges.entries a mem).2.2.2.2.2 b seen).1
  have few := arm.length_le
  rw [List.length_range] at few
  have left := RowStorage.paid l.program apart.rows
  have right := RowStorage.paid l.program apart.assignments
  unfold HostRules.nodeUnits at nodes
  unfold HostRules.linkUnits at links
  rw [RowStorage.bill,show total propertyCount l.program.bodies.val =
    l.program.members.val.length from placed]
  omega

end RustM4.Configured.SourceScheduledReports
