import Proofs.M4.AssignmentCount

namespace RustM4.Lowering.SlotCount

open Aeneas.Std katlang_kernel Access.Root

private theorem arms (r : lower.Region) (family : graph.Instance) :
    ∀ it (g : graph.Graph), Returns (fun u : graph.Graph => u.bodies.val.length = g.bodies.val.length)
      (lower.Region.family_loop it r g family) := by
  apply lower.Region.family_loop.fixpoint_induct r family
    (motive := fun loop => ∀ it (g : graph.Graph),
      Returns (fun u : graph.Graph => u.bodies.val.length = g.bodies.val.length) (loop it g))
  · frame_admissible
  · intro loop ih it g out run
    dsimp only at run
    obtain ⟨⟨o,j⟩,_,run⟩ := returned run
    cases o with
    | none => cases Result.ok_injective run; rfl
    | some branch =>
      obtain ⟨_,_,run⟩ := returned run
      obtain ⟨⟨_,_⟩,editArm,run⟩ := returned run
      obtain ⟨⟨_,_⟩,editList,run⟩ := returned run
      obtain ⟨_,_,run⟩ := returned run
      rw [ih _ _ _ run,update_count editList,update_count editArm]

private theorem group {r : lower.Region} {owner g u text cs}
    (call : r.family owner cs text g = .ok u) :
    g.bodies.val.length ≤ u.bodies.val.length := by
  unfold lower.Region.family at call
  obtain ⟨o,_,call⟩ := returned call
  cases o with
  | none => simp at call
  | some head =>
    cases tag : cs.grouping <;> rw [tag] at call
    · obtain ⟨_,_,call⟩ := returned call
      obtain ⟨⟨_,_⟩,editHead,call⟩ := returned call
      obtain ⟨_,_,call⟩ := returned call
      obtain ⟨_,_,call⟩ := returned call
      obtain ⟨_,_,call⟩ := returned call
      obtain ⟨⟨_,_⟩,_,call⟩ := returned call
      obtain ⟨_,_,call⟩ := returned call
      obtain ⟨_,_,call⟩ := returned call
      obtain ⟨⟨_,_⟩,stored,call⟩ := returned call
      cases Result.ok_injective call
      rw [declaration stored]
      dsimp only
      rw [update_count editHead]
    · obtain ⟨⟨_,_⟩,insert,call⟩ := returned call
      obtain ⟨_,_,call⟩ := returned call
      obtain ⟨_,steps,call⟩ := returned call
      obtain ⟨⟨_,_⟩,_,call⟩ := returned call
      obtain ⟨_,_,call⟩ := returned call
      obtain ⟨_,_,call⟩ := returned call
      obtain ⟨⟨_,_⟩,stored,call⟩ := returned call
      cases Result.ok_injective call
      rw [declaration stored]
      dsimp only
      rw [arms r _ _ _ _ steps,(SlotCount.slot insert).2]
      exact Nat.le_succ _

private theorem members_loop (r : lower.Region) (owner : graph.Instance) (text : Slice U16)
    (tree : raw.Tree) : ∀ it (g : graph.Graph),
    Returns (fun u : graph.Graph => g.bodies.val.length ≤ u.bodies.val.length)
      (lower.Region.members_loop it r owner text tree g) := by
  apply lower.Region.members_loop.fixpoint_induct r owner text tree
    (motive := fun loop => ∀ it (g : graph.Graph),
      Returns (fun u : graph.Graph => g.bodies.val.length ≤ u.bodies.val.length) (loop it g))
  · frame_admissible
  · intro loop ih it g out run
    dsimp only at run
    obtain ⟨⟨o,j⟩,_,run⟩ := returned run
    cases o with
    | none => cases Result.ok_injective run; exact Nat.le_refl _
    | some decl =>
      cases decl with
      | Property =>
        obtain ⟨⟨_,_⟩,_,run⟩ := returned run
        obtain ⟨_,_,run⟩ := returned run
        obtain ⟨_,_,run⟩ := returned run
        obtain ⟨_,_,run⟩ := returned run
        obtain ⟨⟨_,_⟩,stored,run⟩ := returned run
        have h := ih _ _ _ run
        rw [declaration stored] at h
        exact h
      | Assignment =>
        obtain ⟨⟨_,_⟩,_,run⟩ := returned run
        obtain ⟨_,_,run⟩ := returned run
        obtain ⟨⟨_,_⟩,holder,run⟩ := returned run
        obtain ⟨⟨_,_⟩,stored,run⟩ := returned run
        obtain ⟨_,_,run⟩ := returned run
        obtain ⟨_,applyAt,run⟩ := returned run
        have h := (assignment applyAt).trans (ih _ _ _ run)
        rw [declaration stored,update_count holder] at h
        exact h
      | Clauses =>
        obtain ⟨q,_,run⟩ := returned run
        cases q with
        | none => simp at run
        | some cs =>
          obtain ⟨_,set,run⟩ := returned run
          exact (group set).trans (ih _ _ _ run)

theorem members {r : lower.Region} {owner s text tree g u}
    (call : r.members owner s text tree g = .ok u) :
    g.bodies.val.length ≤ u.bodies.val.length := by
  unfold lower.Region.members at call
  obtain ⟨_,_,call⟩ := returned call
  exact members_loop r owner text tree _ _ _ call

end RustM4.Lowering.SlotCount
