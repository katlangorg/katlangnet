import Proofs.M4.SourceScheduleOpening
import Proofs.M4.SourceKeyFields

/-! The declaration census uses physical property slots. Even a failed
declaration check preserves this number. In particular no uniqueness
of the declared names or condition on the pending flags is needed. -/

namespace RustM4.Configured.Schedule

open Aeneas.Std katlang_kernel Ownership SourceAdmission.SourceBranches
  SourceImage Clauses

variable {l : Loaded} {g h : graph.Graph}

private theorem local_arms (safe : Edges g) (once : RowStorage.Separate g) :
    SourceFields.Short g := by
  have cap : (g.bodies.val.flatMap RowStorage.branches).Subperm
      (List.range g.bodies.val.length) := by
    apply once.arms.subperm
    intro i hit
    obtain ⟨a,mem,here⟩ := List.mem_flatMap.mp hit
    obtain ⟨b,seen,rfl⟩ := List.mem_map.mp here
    exact List.mem_range.mpr ((safe.entries a mem).2.2.2.2.2 b seen).1
  have size := cap.length_le
  intro a hit
  obtain ⟨xs,ys,cut⟩ := List.append_of_mem hit
  simp only [List.length_range,cut,List.flatMap_append,List.flatMap_cons,List.length_append,
    RowStorage.branches,List.length_map,List.length_cons] at size ⊢
  omega

theorem initial_counts (actions : Expansion.ParserJobs.Actions) (source : Input l) :
    Distributed l.program ∧ SourceFields.Short l.program ∧
      HostRules.nodeUnits l.program ≤ 33554432 ∧ HostRules.linkUnits l.program ≤ 134217728 := by
  obtain ⟨t,cap,profile,ops,p,inputs,d,i,fit,legal,read,_,run,image,edges,active⟩ := source
  have limits := (Absent.clear_limits active.1).2
  simp only [Excess,bytes] at limits
  suffices counts : Distributed l.program ∧ SourceFields.Short l.program from
    ⟨counts.1,counts.2,by omega,by omega⟩
  by_cases localOnly : Unloaded.Local l inputs
  · exact ⟨(Unloaded.physical read fit run image localOnly).2.2.2.2,
      local_arms edges (Unloaded.separate_rows read fit run image localOnly)⟩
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
    have last := (Absent.Wiring.EagerStep.slot slot (by intro _ _ _; exact nofun)).1
    exact ⟨last.counted path.distributed,(SourceFields.loaded path).slot slot⟩

theorem census (actions : Expansion.ParserJobs.Actions) (source : Input l)
    (same : Access.Placement.Stable l.program h) :
    Admit.Walk.total h = h.members.val.length ∧ SourceFields.Short h ∧
    h.bodies.val.length + h.members.val.length ≤ 33554432 := by
  obtain ⟨spread,arms,count,_⟩ := initial_counts actions source
  refine ⟨?_,arms.stable same,?_⟩
  · have eq := congrArg (List.map propertyCount) same.fields
    simp only [List.map_map] at eq
    change h.bodies.val.map propertyCount = l.program.bodies.val.map propertyCount at eq
    have flatten : ∀ bs : List graph.Algorithm,
        (bs.flatMap (·.properties.val)).length = (bs.map propertyCount).sum := by
      intro bs
      induction bs with
      | nil => rfl
      | cons a xs ih => simp only [List.flatMap_cons,List.length_append,List.map_cons,
          List.sum_cons,ih,propertyCount]
    rw [Admit.Walk.total,flatten,eq,same.members]
    exact spread
  rw [same.fixed.length,same.members]
  unfold HostRules.nodeUnits at count
  omega

end RustM4.Configured.Schedule
