import Proofs.M4.PlacementFrame

/-! Identification after resolution is allowed to give a changed body
a fresh identity. Neither a fresh identity nor a reused variation moves
a parent or changes a member. -/

namespace RustM4.Access.Placement

open Aeneas.Std katlang_kernel Root admission.history

variable {g : graph.Graph}

private theorem registration {self id out h}
    (call : History.register self g id = .ok (out,h)) : Stamped g h := by
  unfold History.register at call
  obtain ⟨_,_,call⟩ := returned call
  obtain ⟨o,_,call⟩ := returned call
  cases o with
  | none => cases Result.ok_injective call; exact .refl g
  | some orig =>
    obtain ⟨_,_,call⟩ := returned call
    split at call
    · cases Result.ok_injective call; exact .refl g
    obtain ⟨⟨_,_⟩,_,call⟩ := returned call
    simp only [uncurry_apply_pair] at call
    split at call
    case' isTrue =>
      obtain ⟨_,_,call⟩ := returned call
      split at call
      · cases Result.ok_injective call; exact .refl g
    all_goals
      obtain ⟨_,_,call⟩ := returned call
      obtain ⟨⟨_,k,_⟩,version,call⟩ := returned call
      obtain ⟨⟨_,_⟩,edit,call⟩ := returned call
      have prior : Stamped g k := by
        split at version
        · obtain ⟨⟨_,u⟩,fresh,version⟩ := returned version
          obtain ⟨⟨_,_⟩,_,version⟩ := returned version
          cases Result.ok_injective version
          rw [graph.Graph.fresh] at fresh
          obtain ⟨_,_,fresh⟩ := returned fresh
          cases Result.ok_injective fresh
          exact ⟨rfl,rfl,rfl,rfl⟩
        cases Result.ok_injective version
        exact .refl _
      cases Result.ok_injective call
      exact prior.trans (Stamped.edit edit _ rfl)

private theorem identifiers (access : Slice host.Access) :
    ∀ it self g, Returns (fun p => Stamped g p.2) (History.identify_loop it self g access) := by
  apply History.identify_loop.fixpoint_induct access
    (motive := fun loop => ∀ it self g, Returns (fun p => Stamped g p.2) (loop it self g))
  · frame_admissible
  · intro loop ih it self g p call
    dsimp only at call
    obtain ⟨⟨opt,_⟩,_,call⟩ := returned call
    cases opt with
    | none => cases Result.ok_injective call; exact .refl g
    | some part =>
      obtain ⟨_,_,call⟩ := returned call
      cases part <;> try exact ih _ _ _ p call
      obtain ⟨⟨_,_⟩,put,call⟩ := returned call
      exact (registration put).trans (ih _ _ _ p call)

theorem identity_stamp {d s access out h}
    (call : materialization.Deferred.identify d g s access = .ok (out,h)) : Stamped g h := by
  rw [materialization.Deferred.identify] at call
  obtain ⟨⟨_,_⟩,run,call⟩ := returned call
  cases Result.ok_injective call
  unfold History.identify at run
  obtain ⟨_,_,run⟩ := returned run
  split at run
  · cases Result.ok_injective run; exact .refl g
  obtain ⟨o,_,run⟩ := returned run
  cases o with
  | none => cases Result.ok_injective run; exact .refl g
  | some root =>
    obtain ⟨_,_,run⟩ := returned run
    obtain ⟨_,_,run⟩ := returned run
    obtain ⟨_,_,run⟩ := returned run
    exact identifiers access _ _ _ _ run

theorem identity_frame {d s access out h}
    (call : materialization.Deferred.identify d g s access = .ok (out,h)) : Stable g h :=
  (identity_stamp call).stable

theorem identified {d s access out h}
    (call : materialization.Deferred.identify d g s access = .ok (out,h)) : Fixed g h :=
  (identity_frame call).fixed

end RustM4.Access.Placement
