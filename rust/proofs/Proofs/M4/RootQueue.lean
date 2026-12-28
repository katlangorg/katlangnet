import Proofs.M4.RootPromote

namespace RustM4.Ownership.Settlement

open Aeneas.Std katlang_kernel Access.Root
open katlang_kernel.«structure» katlang_kernel.«structure».solve

variable (root : graph.Instance) (g : graph.Graph)

set_option maxHeartbeats 1300000 in
theorem layer (l : Layers) (s : scope.Scopes) (f : Facts) (id : graph.Instance) (c : Changes) :
    RootIndex s root → Returns (fun p => RootIndex p.2.1 root) (Layers.step l g s f id c) := by
  intro h
  unfold Layers.step
  repeat' first
    | (refine carry (detected root _ _ _ _ _) ?_ ?_; assumption; rintro ⟨_,_,_⟩ ok)
    | root_step

theorem pending :
    ∀ s q l f m, RootIndex s root → Returns (fun p => RootIndex p.2.1 root)
      (Queue.process_loop s q g l f m) := by
  apply Queue.process_loop.fixpoint_induct g
    (motive := fun loop => ∀ s q l f m, RootIndex s root →
      Returns (fun p => RootIndex p.2.1 root) (loop s q l f m))
  · frame_admissible
  · intro loop ih s q l f m h
    dsimp only
    repeat' first
      | (apply ih; assumption)
      | (refine carry (layer root g _ _ _ _ _) ?_ ?_; assumption; rintro ⟨_,_,_,_⟩ ok)
      | root_step

theorem process (q : Queue) (s : scope.Scopes) (l : Layers) (f : Facts) (m : budget.Meter) :
    RootIndex s root → Returns (fun p => RootIndex p.2.1 root) (Queue.process q g s l f m) :=
  pending root g s q l f m

set_option maxHeartbeats 2300000 in
theorem rounds (count : Usize) :
    ∀ s f a b m q, RootIndex s root → Returns (fun p => RootIndex p.1 root)
      («structure».solve.run_loop0 g s f a b m count q) := by
  apply «structure».solve.run_loop0.fixpoint_induct g count
    (motive := fun loop => ∀ s f a b m q, RootIndex s root →
      Returns (fun p => RootIndex p.1 root) (loop s f a b m q))
  · frame_admissible
  · intro loop ih s f a b m q h
    dsimp only
    refine carry (process root g _ _ _ _ _) ?_ ?_
    · exact h
    rintro ⟨q',t,l,f',m'⟩ current
    change RootIndex t root at current
    repeat' first | (apply ih; exact current) | root_step

end RustM4.Ownership.Settlement
