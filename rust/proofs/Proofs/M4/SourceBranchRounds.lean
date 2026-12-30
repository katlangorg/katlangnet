import Proofs.M4.SourceBranchObserve
import Proofs.M4.SourceBranchSweep
import Proofs.M4.SourceBranchSettlement
import Proofs.M4.SourceLayerBranches

/-! Each successful queue step returns the same row and link at a
tracked branch. Reestablish the invariant after a cycle, an agreement
pass, or a marker update before the next iteration. -/

namespace RustM4.SourceAdmission

open Aeneas.Std katlang_kernel Ownership Access.Root
open katlang_kernel.«structure» katlang_kernel.«structure».solve
open Ownership.Settlement
open Ownership.Settlement.Trace (thread)

variable {domain : graph.Graph} {f t : «structure».Facts}

private theorem layer (g : graph.Graph) (l : Layers) (s : scope.Scopes) (x : Facts)
    (i : graph.Instance) (c : Changes) (h : BranchRows domain x) :
    Returns (fun p => BranchRows domain p.2.2.1) (Layers.step l g s x i c) := by
  rintro ⟨_,_,_,_⟩ call j b get kind
  exact source_layer_branches call (h j b get kind)

private theorem pending (g : graph.Graph) :
    ∀ s q l x m, BranchRows domain x → Returns (fun p => BranchRows domain p.2.2.2.1)
      (Queue.process_loop s q g l x m) := by
  apply Queue.process_loop.fixpoint_induct g
    (motive := fun loop => ∀ s q l x m, BranchRows domain x →
      Returns (fun p => BranchRows domain p.2.2.2.1) (loop s q l x m))
  · frame_admissible
  · intro loop ih s q l x m h
    dsimp only
    repeat' first
      | (apply ih; assumption)
      | (refine thread (layer (domain := domain) g _ _ _ _ _) h ?_; rintro ⟨_,_,_,_⟩ ok)
      | root_step

private theorem processed (g : graph.Graph) (q : Queue) (s : scope.Scopes) (l : Layers)
    (x : Facts) (m : budget.Meter) :
    BranchRows domain x → Returns (fun p => BranchRows domain p.2.2.2.1) (Queue.process q g s l x m) :=
  pending g s q l x m

private theorem fork {α β γ : Type} {P : β → Prop}
    {call : Result (Facts × γ × α)} {next : Facts × γ × α → Result β}
    (branch : Returns (fun p => BranchRows domain p.1) call)
    (tail : ∀ a, BranchRows domain a.1 → Returns P (next a)) :
    Returns P (Aeneas.Std.bind call next) :=
  Deferred.combine branch tail

set_option maxHeartbeats 4800000 in
private theorem round_preserves (g : graph.Graph) (count : Usize) :
    ∀ s x l m q, BranchRows domain x →
      Returns (fun p => BranchRows domain p.2.1) (solve.run_loop0 g s x l m count q) := by
  apply solve.run_loop0.fixpoint_induct g count
    (motive := fun loop => ∀ s x l m q, BranchRows domain x →
      Returns (fun p => BranchRows domain p.2.1) (loop s x l m q))
  · frame_admissible
  · intro loop ih s x l m q h
    dsimp only
    refine thread (processed g _ _ _ _ _) h ?_
    rintro ⟨_,_,_,_,_⟩ current
    repeat' first
      | (apply ih; assumption)
      | (refine thread (BranchRows.cycled (domain := domain) g _ _ _ _) ?_ ?_; assumption; rintro ⟨_,_⟩ ok)
      | (refine thread (BranchRows.observed (domain := domain) g _ _ _ _) ?_ ?_; assumption; rintro ⟨_,_,_⟩ ok)
      | (refine thread (BranchRows.retained (domain := domain) g _ _ _ _) ?_ ?_; assumption; rintro ⟨_,_,_⟩ ok)
      | (refine fork (domain := domain) ?_ ?_ <;> [skip; rintro ⟨_,_,_⟩ ok])
      | root_step

theorem settled_branches {g s u l k m m' p} (start : Facts.empty p = .ok f)
    (call : «structure».settle g s f l m = .ok (u,t,k,m')) : BranchRows g t :=
  after_rounds start call (round_preserves g)

end RustM4.SourceAdmission
