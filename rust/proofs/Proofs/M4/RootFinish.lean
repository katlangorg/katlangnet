import Proofs.M4.RootQueue
import Proofs.M4.RootInspect

namespace RustM4.Ownership.Settlement

open Aeneas.Std katlang_kernel Access.Root
open katlang_kernel.«structure» katlang_kernel.«structure».solve

variable (root : graph.Instance) (g : graph.Graph)

theorem names (id : graph.Instance) :
    ∀ it s, RootIndex s root → Returns (fun t => RootIndex t root)
      (finish_loop0_loop0 it s id) := by
  apply finish_loop0_loop0.fixpoint_induct id
    (motive := fun loop => ∀ it s, RootIndex s root → Returns (fun t => RootIndex t root) (loop it s))
  · frame_admissible
  · intro loop ih it s h
    dsimp only
    repeat' first
      | (apply ih; assumption)
      | (refine carry (excluded root _ _ _) ?_ ?_; assumption; rintro ⟨_,_⟩ ok)
      | root_step

theorem more_names (id : graph.Instance) :
    ∀ it s, RootIndex s root → Returns (fun t => RootIndex t root)
      (finish_loop0_loop1 it s id) := by
  intro it s
  have same : finish_loop0_loop1 it s id = finish_loop0_loop0 it s id := by rfl'
  rw [same]
  exact names root id it s

theorem heads (f : Facts) :
    ∀ s b i, RootIndex s root → Returns (fun p => RootIndex (Deferred.before p) root)
      (finish_loop0 g s f b i) := by
  apply finish_loop0.fixpoint_induct g f
    (motive := fun loop => ∀ s b i, RootIndex s root →
      Returns (fun p => RootIndex (Deferred.before p) root) (loop s b i))
  · frame_admissible
  · intro loop ih s b i h
    dsimp only
    repeat' first
      | (apply ih; assumption)
      | (refine carry (names root _ _ _) ?_ ?_; assumption; intro _ ok)
      | (refine carry (more_names root _ _ _) ?_ ?_; assumption; intro _ ok)
      | (refine carry (published root _ _ _ _) ?_ ?_; assumption; intro _ ok)
      | root_step

theorem finished (s : scope.Scopes) (f : Facts) (m : budget.Meter) :
    RootIndex s root → Returns (fun p => RootIndex p.1 root)
      («structure».solve.finish g s f m) := by
  intro h
  unfold «structure».solve.finish
  refine carry (heads root g f _ _ _) ?_ ?_
  · exact h
  rintro ⟨_,_,_,_,_,_,_,_,_,_,_,_,_,_⟩ ok
  repeat' first | (refine Deferred.final ?_; exact ok) | root_step

theorem solved (s : scope.Scopes) (f : Facts) (l : Layers) (m : budget.Meter) :
    RootIndex s root → Returns (fun p => RootIndex p.1 root)
      («structure».solve.run g s f l m) := by
  intro h
  unfold «structure».solve.run
  repeat' first
    | (refine carry (rounds root g _ _ _ _ _ _) ?_ ?_; assumption; rintro ⟨_,_,_,_⟩ ok)
    | (refine carry (finished root g _ _ _) ?_ ?_; assumption; rintro ⟨_,_,_⟩ ok)
    | root_step

end RustM4.Ownership.Settlement
