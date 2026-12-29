import Proofs.M4.UseScope

/-! A callback publishes its protected address as a property or an
arm. Every previous ordinary use stays clear of that address. The
same update with no protected address covers other declarations. -/

namespace RustM4.ParserRoom.Uses

open Aeneas.Std katlang_kernel RustM3 parser Blocks

variable {a b c : raw.Tree} {xs ys : List Action} {x : Action}
  {i j : Nat} {n : raw.Node} {out : raw.Bundle} {u v : List Nat}
  {z y w : Space}

theorem Safe.publish (ok : Safe ⟨a,xs,u⟩) (step : Addition a b u)
    (nodes : b.nodes = a.nodes) (links : b.links = a.links) (after : Sound b xs)
    (used : ∀ i ∈ u, Space.body ⟨a,xs,u⟩ i) : Progress ⟨a,xs,u⟩ ⟨b,xs,[]⟩ := by
  have wait := step.toGrowth.waiting_eq ok.sound (fun k m =>
    (step.toGrowth.frozen (ok.sound.stored k m) (by rw [step.bundles_eq])).2)
  have mv : Move ⟨a,xs,u⟩ ⟨b,xs,[]⟩ := by
    apply moved step.toGrowth
    · intro k h
      refine ⟨⟨h.1.1.trans_le step.size,fun m => ?_⟩,by simp⟩
      change k ∈ pool b xs at m
      rw [pool,wait] at m
      rcases List.mem_append.mp m with old | claimedNow
      · exact h.1.2 (List.mem_append_left _ old)
      rcases List.mem_append.mp (step.booked.mem_iff.mp claimedNow) with new | old
      · exact h.2 new
      exact h.1.2 (List.mem_append_right _ old)
    · intro out h
      change out.val ∉ slots b xs
      rw [step.toGrowth.slots_eq ok.sound]
      exact h.1
    intro o _
    rw [step.bundles_eq]
  apply ok.update mv after
  · intro _ h;exact .inl (by rwa [nodes] at h)
  · intro l h _ m;exact .inl ⟨l,by rwa [links] at h,m⟩
  · intro s m
    apply Or.inl
    rcases step.opens s m with prev | ⟨lo,hi⟩
    · exact prev
    rw [step.bundles_eq] at hi
    exact False.elim (Nat.not_lt_of_ge lo hi)
  · intro k h
    rcases List.mem_append.mp (step.booked.mem_iff.mp h) with added | old
    · exact .inr (mv.body (used _ added))
    exact .inl old
  exact fun _ m => .inl m

theorem declaration {id d} (call : raw.Tree.declare a id d = .ok b) :
    b.nodes = a.nodes ∧ b.links = a.links := by
  rw [raw.Tree.declare] at call
  obtain ⟨⟨_,_⟩,_,call⟩ := returned call
  obtain ⟨⟨o,_⟩,_,call⟩ := returned call
  cases o
  · simp at call
  obtain ⟨_,_,call⟩ := returned call
  cases Result.ok_injective call
  exact ⟨rfl,rfl⟩

theorem mutation {id g back} (call : declarations.groups.Tree.clauses_mut a id = .ok (g,back))
    (y : raw.Clauses) : (back y).nodes = a.nodes ∧ (back y).links = a.links := by
  rw [declarations.groups.Tree.clauses_mut] at call
  obtain ⟨⟨_,_⟩,_,call⟩ := returned call
  obtain ⟨⟨o,_⟩,_,call⟩ := returned call
  cases o
  · simp at call
  cases Result.ok_injective call
  exact ⟨rfl,rfl⟩

end RustM4.ParserRoom.Uses
