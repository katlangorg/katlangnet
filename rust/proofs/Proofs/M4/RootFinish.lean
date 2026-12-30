import Proofs.M4.RootQueue
import Proofs.M4.RootInspect

namespace RustM4.Ownership.Settlement

open Aeneas.Std katlang_kernel Access.Root
open katlang_kernel.«structure» katlang_kernel.«structure».solve

namespace UpdateTrace

open Trace (thread)

variable (origin : scope.Scopes) (g : graph.Graph)

theorem names (id : graph.Instance) :
    ∀ it s, Updates s origin → Returns (fun t => Updates t origin)
      (finish_loop0_loop0 it s id) := by
  apply finish_loop0_loop0.fixpoint_induct id
    (motive := fun loop => ∀ it s, Updates s origin → Returns (fun t => Updates t origin) (loop it s))
  · frame_admissible
  · intro loop ih it s h
    dsimp only
    repeat' first
      | (apply ih; assumption)
      | (refine thread (excluded origin _ _ _) ?_ ?_; assumption; rintro ⟨_,_⟩ ok)
      | root_step

theorem more_names (id : graph.Instance) :
    ∀ it s, Updates s origin → Returns (fun t => Updates t origin)
      (finish_loop0_loop1 it s id) := by
  intro it s
  have same : finish_loop0_loop1 it s id = finish_loop0_loop0 it s id := by rfl'
  rw [same]
  exact names origin id it s

theorem heads (f : Facts) :
    ∀ s b i, Updates s origin → Returns (fun p => Updates (Deferred.before p) origin)
      (finish_loop0 g s f b i) := by
  apply finish_loop0.fixpoint_induct g f
    (motive := fun loop => ∀ s b i, Updates s origin →
      Returns (fun p => Updates (Deferred.before p) origin) (loop s b i))
  · frame_admissible
  · intro loop ih s b i h
    dsimp only
    repeat' first
      | (apply ih; assumption)
      | (refine thread (names origin _ _ _) ?_ ?_; assumption; intro _ ok)
      | (refine thread (more_names origin _ _ _) ?_ ?_; assumption; intro _ ok)
      | (refine thread (published origin _ _ _ _) ?_ ?_; assumption; intro _ ok)
      | root_step

theorem finished (s : scope.Scopes) (f : Facts) (m : budget.Meter) :
    Updates s origin → Returns (fun p => Updates p.1 origin)
      («structure».solve.finish g s f m) := by
  intro h
  unfold «structure».solve.finish
  refine thread (heads origin g f _ _ _) ?_ ?_
  · exact h
  rintro ⟨_,_,_,_,_,_,_,_,_,_,_,_,_,_⟩ ok
  repeat' first | (refine Deferred.final ?_; exact ok) | root_step

theorem solved (s : scope.Scopes) (f : Facts) (l : Layers) (m : budget.Meter) :
    Updates s origin → Returns (fun p => Updates p.1 origin)
      («structure».solve.run g s f l m) := by
  intro h
  unfold «structure».solve.run
  repeat' first
    | (refine thread (rounds origin g _ _ _ _ _ _) ?_ ?_; assumption; rintro ⟨_,_,_,_⟩ ok)
    | (refine thread (finished origin g _ _ _) ?_ ?_; assumption; rintro ⟨_,_,_⟩ ok)
    | root_step

end UpdateTrace

namespace Trace

variable (origin : scope.Scopes) (g : graph.Graph)

theorem names (id : graph.Instance) :
    ∀ it s, Tracks s origin → Returns (fun t => Tracks t origin)
      (finish_loop0_loop0 it s id) := by
  intro it s h out call
  exact (UpdateTrace.names s id it s (.refl s) out call).tracks h

theorem more_names (id : graph.Instance) :
    ∀ it s, Tracks s origin → Returns (fun t => Tracks t origin)
      (finish_loop0_loop1 it s id) := by
  intro it s h out call
  exact (UpdateTrace.more_names s id it s (.refl s) out call).tracks h

theorem heads (f : Facts) :
    ∀ s b i, Tracks s origin → Returns (fun p => Tracks (Deferred.before p) origin)
      (finish_loop0 g s f b i) := by
  intro s b i h out call
  exact (UpdateTrace.heads s g f s b i (.refl s) out call).tracks h

theorem finished (s : scope.Scopes) (f : Facts) (m : budget.Meter) :
    Tracks s origin → Returns (fun p => Tracks p.1 origin)
      («structure».solve.finish g s f m) := by
  intro h out call
  exact (UpdateTrace.finished s g s f m (.refl s) out call).tracks h

theorem solved (s : scope.Scopes) (f : Facts) (l : Layers) (m : budget.Meter) :
    Tracks s origin → Returns (fun p => Tracks p.1 origin)
      («structure».solve.run g s f l m) := by
  intro h out call
  exact (UpdateTrace.solved s g s f l m (.refl s) out call).tracks h

end Trace

variable (root : graph.Instance) (g : graph.Graph)

theorem names (id : graph.Instance) :
    ∀ it s, RootIndex s root → Returns (fun t => RootIndex t root)
      (finish_loop0_loop0 it s id) := by
  intro it s h out call
  exact (Trace.names s id it s (.refl s) out call).atRoot h

theorem more_names (id : graph.Instance) :
    ∀ it s, RootIndex s root → Returns (fun t => RootIndex t root)
      (finish_loop0_loop1 it s id) := by
  intro it s h out call
  exact (Trace.more_names s id it s (.refl s) out call).atRoot h

theorem heads (f : Facts) :
    ∀ s b i, RootIndex s root → Returns (fun p => RootIndex (Deferred.before p) root)
      (finish_loop0 g s f b i) := by
  intro s b i h out call
  exact (Trace.heads s g f s b i (.refl s) out call).atRoot h

theorem finished (s : scope.Scopes) (f : Facts) (m : budget.Meter) :
    RootIndex s root → Returns (fun p => RootIndex p.1 root)
      («structure».solve.finish g s f m) := by
  intro h out call
  exact (Trace.finished s g s f m (.refl s) out call).atRoot h

theorem solved (s : scope.Scopes) (f : Facts) (l : Layers) (m : budget.Meter) :
    RootIndex s root → Returns (fun p => RootIndex p.1 root)
      («structure».solve.run g s f l m) := by
  intro h out call
  exact (Trace.solved s g s f l m (.refl s) out call).atRoot h

end RustM4.Ownership.Settlement
