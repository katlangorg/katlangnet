import Proofs.M4.SourceScheduleSpace
import Proofs.M4.IdentityPlacement
import Proofs.M4.ListedMembers

/-! Identification can allocate identities and write their distinguished
body field. The independent arena tables retain their physical order,
including unreferenced entries. -/

namespace RustM4.Configured.Schedule

open Aeneas.Std katlang_kernel Access.Root admission.history

variable {g : graph.Graph}

def storage (h : graph.Graph) := (h.nodes,h.rows,h.patterns,h.links)

private theorem storage_registration {self id out h}
    (call : History.register self g id = .ok (out,h)) : storage g = storage h := by
  unfold History.register at call
  obtain ⟨_,_,call⟩ := returned call
  obtain ⟨o,_,call⟩ := returned call
  cases o with
  | none => cases Result.ok_injective call; rfl
  | some orig =>
    obtain ⟨_,_,call⟩ := returned call
    split at call
    · cases Result.ok_injective call; rfl
    obtain ⟨⟨_,_⟩,_,call⟩ := returned call
    simp only [uncurry_apply_pair] at call
    split at call
    case' isTrue =>
      obtain ⟨_,_,call⟩ := returned call
      split at call
      · cases Result.ok_injective call; rfl
    all_goals
      obtain ⟨_,_,call⟩ := returned call
      obtain ⟨⟨_,k,_⟩,version,call⟩ := returned call
      obtain ⟨⟨_,_⟩,edit,call⟩ := returned call
      have prior : storage g = storage k := by
        split at version
        · obtain ⟨⟨_,u⟩,fresh,version⟩ := returned version
          obtain ⟨⟨_,_⟩,_,version⟩ := returned version
          cases Result.ok_injective version
          rw [graph.Graph.fresh] at fresh
          obtain ⟨_,_,fresh⟩ := returned fresh
          cases Result.ok_injective fresh
          rfl
        cases Result.ok_injective version
        rfl
      cases Result.ok_injective call
      obtain ⟨_,rfl⟩ := SourceImage.PropertyOwners.slotOf edit
      exact prior

private theorem storage_loop (access : Slice host.Access) :
    ∀ it self g, Returns (fun p => storage g = storage p.2) (History.identify_loop it self g access) := by
  apply History.identify_loop.fixpoint_induct access
    (motive := fun loop => ∀ it self g, Returns (fun p => storage g = storage p.2) (loop it self g))
  · frame_admissible
  · intro loop ih it self g p call
    dsimp only at call
    obtain ⟨⟨opt,_⟩,_,call⟩ := returned call
    cases opt with
    | none => cases Result.ok_injective call; rfl
    | some part =>
      obtain ⟨_,_,call⟩ := returned call
      cases part <;> try exact ih _ _ _ p call
      obtain ⟨⟨_,_⟩,put,call⟩ := returned call
      exact (storage_registration put).trans (ih _ _ _ p call)

theorem identity_storage {d s access out h}
    (call : materialization.Deferred.identify d g s access = .ok (out,h)) : storage g = storage h := by
  rw [materialization.Deferred.identify] at call
  obtain ⟨⟨_,_⟩,run,call⟩ := returned call
  cases Result.ok_injective call
  unfold History.identify at run
  obtain ⟨_,_,run⟩ := returned run
  split at run
  · cases Result.ok_injective run; rfl
  obtain ⟨o,_,run⟩ := returned run
  cases o with
  | none => cases Result.ok_injective run; rfl
  | some root =>
    obtain ⟨_,_,run⟩ := returned run
    obtain ⟨_,_,run⟩ := returned run
    obtain ⟨_,_,run⟩ := returned run
    exact storage_loop access _ _ _ _ run

end RustM4.Configured.Schedule
