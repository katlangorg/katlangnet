import Proofs.M4.RootPromote

namespace RustM4.Ownership.Settlement

open Aeneas.Std katlang_kernel Access.Root
open katlang_kernel.«structure» katlang_kernel.«structure».solve

namespace UpdateTrace

open Trace (thread)

variable (origin : scope.Scopes) (g : graph.Graph)

set_option maxHeartbeats 1300000 in
theorem layer (l : Layers) (s : scope.Scopes) (f : Facts) (id : graph.Instance) (c : Changes) :
    Updates s origin → Returns (fun p => Updates p.2.1 origin) (Layers.step l g s f id c) := by
  intro h
  unfold Layers.step
  repeat' first
    | (refine thread (detected origin _ _ _ _ _) ?_ ?_; assumption; rintro ⟨_,_,_⟩ ok)
    | root_step

theorem pending :
    ∀ s q l f m, Updates s origin → Returns (fun p => Updates p.2.1 origin)
      (Queue.process_loop s q g l f m) := by
  apply Queue.process_loop.fixpoint_induct g
    (motive := fun loop => ∀ s q l f m, Updates s origin →
      Returns (fun p => Updates p.2.1 origin) (loop s q l f m))
  · frame_admissible
  · intro loop ih s q l f m h
    dsimp only
    repeat' first
      | (apply ih; assumption)
      | (refine thread (layer origin g _ _ _ _ _) ?_ ?_; assumption; rintro ⟨_,_,_,_⟩ ok)
      | root_step

theorem process (q : Queue) (s : scope.Scopes) (l : Layers) (f : Facts) (m : budget.Meter) :
    Updates s origin → Returns (fun p => Updates p.2.1 origin) (Queue.process q g s l f m) :=
  pending origin g s q l f m

set_option maxHeartbeats 2300000 in
theorem rounds (count : Usize) :
    ∀ s f a m q, Updates s origin → Returns (fun p => Updates p.1 origin)
      («structure».solve.run_loop0 g s f a m count q) := by
  apply «structure».solve.run_loop0.fixpoint_induct g count
    (motive := fun loop => ∀ s f a m q, Updates s origin →
      Returns (fun p => Updates p.1 origin) (loop s f a m q))
  · frame_admissible
  · intro loop ih s f a m q h
    dsimp only
    refine thread (process origin g _ _ _ _ _) ?_ ?_
    · exact h
    rintro ⟨q',t,l,f',m'⟩ current
    change Updates t origin at current
    repeat' first | (apply ih; exact current) | root_step

end UpdateTrace

namespace Trace

variable (origin : scope.Scopes) (g : graph.Graph)

theorem layer (l : Layers) (s : scope.Scopes) (f : Facts) (id : graph.Instance) (c : Changes) :
    Tracks s origin → Returns (fun p => Tracks p.2.1 origin) (Layers.step l g s f id c) := by
  intro h out call
  exact (UpdateTrace.layer s g l s f id c (.refl s) out call).tracks h

theorem pending :
    ∀ s q l f m, Tracks s origin → Returns (fun p => Tracks p.2.1 origin)
      (Queue.process_loop s q g l f m) := by
  intro s q l f m h out call
  exact (UpdateTrace.pending s g s q l f m (.refl s) out call).tracks h

theorem process (q : Queue) (s : scope.Scopes) (l : Layers) (f : Facts) (m : budget.Meter) :
    Tracks s origin → Returns (fun p => Tracks p.2.1 origin) (Queue.process q g s l f m) := by
  intro h out call
  exact (UpdateTrace.process s g q s l f m (.refl s) out call).tracks h

theorem rounds (count : Usize) :
    ∀ s f a m q, Tracks s origin → Returns (fun p => Tracks p.1 origin)
      («structure».solve.run_loop0 g s f a m count q) := by
  intro s f a m q h out call
  exact (UpdateTrace.rounds s g count s f a m q (.refl s) out call).tracks h

end Trace

variable (root : graph.Instance) (g : graph.Graph)

theorem layer (l : Layers) (s : scope.Scopes) (f : Facts) (id : graph.Instance) (c : Changes) :
    RootIndex s root → Returns (fun p => RootIndex p.2.1 root) (Layers.step l g s f id c) := by
  intro h out call
  exact (Trace.layer s g l s f id c (.refl s) out call).atRoot h

theorem pending :
    ∀ s q l f m, RootIndex s root → Returns (fun p => RootIndex p.2.1 root)
      (Queue.process_loop s q g l f m) := by
  intro s q l f m h out call
  exact (Trace.pending s g s q l f m (.refl s) out call).atRoot h

theorem process (q : Queue) (s : scope.Scopes) (l : Layers) (f : Facts) (m : budget.Meter) :
    RootIndex s root → Returns (fun p => RootIndex p.2.1 root) (Queue.process q g s l f m) := by
  intro h out call
  exact (Trace.process s g q s l f m (.refl s) out call).atRoot h

theorem rounds (count : Usize) :
    ∀ s f a m q, RootIndex s root → Returns (fun p => RootIndex p.1 root)
      («structure».solve.run_loop0 g s f a m count q) := by
  intro s f a m q h out call
  exact (Trace.rounds s g count s f a m q (.refl s) out call).atRoot h

end RustM4.Ownership.Settlement
