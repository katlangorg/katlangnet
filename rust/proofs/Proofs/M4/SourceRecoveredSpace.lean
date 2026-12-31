import Proofs.M4.SourceJourneyEnd
import Proofs.M4.SourceDocumentLoad

/-! The last spare body is for the recovery slot. Even after an early
exit from loading, every established edge survives and the new body
uses only the reserved empty rows and signature. -/

namespace RustM4.SourceAdmission.SourceBranches

open Aeneas.Std katlang_kernel Configured.Absent SourceImage Ownership

variable {g h : graph.Graph} {i : graph.Instance}

private theorem recovered_data (edges : Edges g)
    (call : graph.Graph.slot g .Inferred = .ok (i,h)) : Data h := by
  simp only [graph.Graph.slot,graph.Graph.fresh,lift,bind_ok] at call
  obtain ⟨v,push,call⟩ := returned call
  cases Result.ok_injective call
  refine ⟨?_,edges.rows,edges.chains⟩
  intro e mem
  rcases edges.termsAt e mem with source | ⟨_,eq⟩
  · left
    generalize e.term = t at source ⊢
    cases source with
    | hole => exact .hole
    | grace inside => exact .grace inside
    | ordinary term =>
      apply Host.Storage.TermAddress.ordinary
      cases t
      case Block =>
        change _ < v.val.length
        rw [Host.pushedAny push,List.length_append]
        exact Nat.lt_of_lt_of_le term (Nat.le_add_right _ _)
      all_goals exact term
  rw [eq]
  exact .inr .read

private theorem recovered_room {l : modules.acquire.Loader}
    (room : SlotRoom g (futureSlots l))
    (call : graph.Graph.slot g .Inferred = .ok (i,h)) :
    Host.Storage.Space h [] := by
  have one : 1 ≤ futureSlots l := by
    unfold futureSlots Imported.spare
    omega
  have saved := room.cells
  have valid := room.space
  simp only [graph.Graph.slot,graph.Graph.fresh,lift,bind_ok] at call
  obtain ⟨v,push,call⟩ := returned call
  cases Result.ok_injective call
  refine ⟨?_,?_,valid.parents,valid.links⟩
  · simp only [Host.Storage.cells,Host.pushedAny push,List.length_append,List.length_nil,
      List.length_singleton] at saved ⊢
    omega
  intro a hit
  change a ∈ v.val at hit
  rw [Host.pushedAny push,List.mem_append,List.mem_singleton] at hit
  rcases hit with seen|rfl
  · exact valid.arms _ seen
  change 0 + 2 * 0 + 4 ≤ Usize.max
  have := RustM3.Driver.platform
  omega

theorem Journey.recovered {o l n units tasks}
    (path : Journey 380 o l g n units tasks)
    (call : graph.Graph.slot g .Inferred = .ok (i,h)) :
    Edges h ∧ ∀ policy, initialFailure h policy = none → ∃ cost, TraversalSpace h cost := by
  have step := (Wiring.EagerStep.slot call (by intro _ _ _; exact nofun)).1
  have prior := path.registered
  have sound := step.keeps prior.sound
  have slots := PropertyOwners.Tracking.slot
    (show PropertyOwners.Tracking.State g g from ⟨prior.members,id⟩) _ call
  have safe := (Growth.fresh call).holds (prior.safe path.access)
  have read := safe.readable slots.1
  have edges := Wiring.traverse (recovered_data path.access.edges call) read
    (recovered_room (path.slots slot_price append_charge) call) sound.blank
    slots.1.1 sound (step.nested prior.nested)
  refine ⟨edges,?_⟩
  intro policy clear
  have trees := (Forest.Step.slot call).keeps path.forest
  obtain ⟨_,forest⟩ := trees.separate.frontier sound (step.nested prior.nested)
  obtain ⟨cost,heads⟩ := forest.budget clear
  have paid := (path.row_tables LoadedRows.mounts).paid.slot call
  have rows := paid.separate slots.1 (slots.2 path.member_slots)
  have counts := step.counted path.distributed
  exact ⟨cost,edges,counts,rows.bound clear sound counts,read.terms,heads⟩

end RustM4.SourceAdmission.SourceBranches
