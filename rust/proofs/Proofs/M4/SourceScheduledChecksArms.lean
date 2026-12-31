import Proofs.M4.SourceScheduleVolume
import Proofs.M4.SourceParserActions

/-! Every clause branch has a body of its own, so a program has no more
branches than bodies. Rewriting and identification keep both. -/

namespace RustM4.Configured.SourceScheduledChecks

open Aeneas.Std katlang_kernel Ownership SourceAdmission.SourceBranches SourceImage Clauses

variable {l : Loaded} {g h : graph.Graph}

/-- The clause branches of all bodies. -/
def arms (g : graph.Graph) : Nat := (g.bodies.val.map fun a => a.arms.val.length).sum

private theorem arms_flat : arms g = (g.bodies.val.flatMap RowStorage.branches).length := by
  unfold arms
  induction g.bodies.val with
  | nil => rfl
  | cons a xs ih => simp only [List.map_cons,List.sum_cons,ih,List.flatMap_cons,
      List.length_append,RowStorage.branches,List.length_map]

private theorem few (once : (g.bodies.val.flatMap RowStorage.branches).Nodup)
    (low : ∀ a ∈ g.bodies.val, ∀ b ∈ a.arms.val, b.body.val < g.bodies.val.length) :
    arms g ≤ g.bodies.val.length := by
  have inside : g.bodies.val.flatMap RowStorage.branches ⊆ List.range g.bodies.val.length := by
    intro i hit
    obtain ⟨a,mem,here⟩ := List.mem_flatMap.mp hit
    obtain ⟨b,seen,rfl⟩ := List.mem_map.mp here
    exact List.mem_range.mpr (low a mem b seen)
  rw [arms_flat]
  simpa using once.length_le_of_subset inside

private theorem slotted {i} (old : arms g ≤ g.bodies.val.length)
    (call : graph.Graph.slot g .Inferred = .ok (i,h)) : arms h ≤ h.bodies.val.length := by
  simp only [graph.Graph.slot,graph.Graph.fresh,lift,bind_ok] at call
  obtain ⟨v,push,call⟩ := returned call
  cases Result.ok_injective call
  have eq := Access.Root.appended push
  unfold arms at old ⊢
  dsimp only
  rw [eq]
  simp only [List.map_append,List.sum_append,List.map_cons,List.map_nil,List.sum_cons,
    List.sum_nil,List.length_append,List.length_singleton]
  exact Nat.le_trans (Nat.le_of_eq rfl) (old.trans (Nat.le_add_right _ 1))

theorem few_arms (source : Schedule.Input l) (same : Access.Placement.Stable l.program h) :
    arms h ≤ h.bodies.val.length := by
  suffices first : arms l.program ≤ l.program.bodies.val.length by
    have eq := congrArg (List.map fun a : graph.Algorithm => a.arms.val.length) same.fields
    simp only [List.map_map] at eq
    change (h.bodies.val.map fun a => a.arms.val.length) =
      l.program.bodies.val.map fun a => a.arms.val.length at eq
    rw [arms,eq,same.fixed.length]
    exact first
  obtain ⟨t,cap,profile,ops,p,inputs,d,i,fit,legal,read,_,run,image,edges,active⟩ := source
  by_cases localOnly : Unloaded.Local l inputs
  · exact few (Unloaded.separate_rows read fit run image localOnly).arms
      fun a mem b seen => ((edges.entries a mem).2.2.2.2.2 b seen).1
  cases inputs with
  | none => exact (localOnly (.inl rfl)).elim
  | some table =>
    obtain ⟨clean,_,live⟩ := Expansion.ParserJobs.source_parser_actions.documents
    have ok := imported_clean fit read run (fun h => localOnly (.inr h))
    obtain ⟨_,_,again,first,budget,_⟩ := ParserRoom.Meter.parser_storage t cap profile
    cases Result.ok_injective (again.symm.trans read)
    obtain ⟨_,_,_,stage⟩ := SourceImage.initial first budget
      (SourceImage.sufficient (allocation_room read) fit)
    obtain ⟨_,_,_,slot,atEnd⟩ := clean.single.recovery live fit legal read ok stage run
    dsimp only at atEnd
    obtain ⟨_,_,_,_,_,path,_⟩ := atEnd
    exact slotted (few path.row_bound.arms
      fun a mem b seen => ((path.registered.sound.bodies a mem).arms b seen).1) slot

end RustM4.Configured.SourceScheduledChecks
