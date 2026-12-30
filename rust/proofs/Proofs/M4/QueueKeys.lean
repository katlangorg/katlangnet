import Proofs.M4.RootPromote
import Proofs.M4.PathKeys
import Proofs.M4.ProviderKeys
import Proofs.M4.DirectKeys
import Proofs.M4.EndpointKeys

/-! The upper and lower layers are separate scratch tables.
Only the guard returned by the two projections enters the
census table. A meter stop can return either before or after
the main update. -/

namespace RustM4.Lookup.Census

open Aeneas.Std katlang_kernel Ownership Access.Root
open katlang_kernel.«structure» katlang_kernel.«structure».solve
open Ownership.Settlement
open Ownership.Settlement.Trace (thread)

variable {base f t : «structure».Facts} {bound : Nat}

set_option maxHeartbeats 1500000 in
theorem kept_layer (g : graph.Graph) (l : Layers) (s : scope.Scopes) (x : Facts)
    (i : graph.Instance) (c : Changes) :
    Kept base x bound → Returns (fun p => Kept base p.2.2.1 bound) (Layers.step l g s x i c) := by
  intro h
  unfold Layers.step
  iterate 18 (refine Deferred.observe ?_; port_arg)
  rintro p run
  obtain ⟨⟨_,_⟩,guard,run⟩ := returned run
  obtain ⟨⟨_,_⟩,project,run⟩ := returned run
  obtain ⟨⟨_,_⟩,providers,run⟩ := returned run
  obtain ⟨⟨_,_,_⟩,detect,run⟩ := returned run
  obtain ⟨⟨_,_⟩,transport,run⟩ := returned run
  obtain ⟨⟨_,_⟩,direct,run⟩ := returned run
  cases Result.ok_injective run
  have refs := (h.put guard _ (by rfl)).project project
  have selected := (refs.providers providers).detect detect
  exact (selected.transport transport).direct direct

private theorem pending (g : graph.Graph) :
    ∀ s q l x m, Kept base x bound → Returns (fun p => Kept base p.2.2.2.1 bound)
      (Queue.process_loop s q g l x m) := by
  apply Queue.process_loop.fixpoint_induct g
    (motive := fun loop => ∀ s q l x m, Kept base x bound →
      Returns (fun p => Kept base p.2.2.2.1 bound) (loop s q l x m))
  · frame_admissible
  · intro loop ih s q l x m h
    dsimp only
    repeat' first
      | (apply ih; assumption)
      | (refine thread (kept_layer (base := base) (bound := bound) g _ _ _ _ _) h ?_; rintro ⟨_,_,_,_⟩ ok)
      | root_step

theorem kept_processed (g : graph.Graph) (q : Queue) (s : scope.Scopes) (l : Layers)
    (x : Facts) (m : budget.Meter) :
    Kept base x bound → Returns (fun p => Kept base p.2.2.2.1 bound) (Queue.process q g s l x m) :=
  pending g s q l x m

theorem layer (g : graph.Graph) (l : Layers) (s : scope.Scopes) (x : Facts)
    (i : graph.Instance) (c : Changes) :
    Keys x bound → Returns (fun p => Keys p.2.2.1 bound) (Layers.step l g s x i c) := by
  intro h p run
  exact (kept_layer g l s x i c h.start p run).toKeys

theorem processed (g : graph.Graph) (q : Queue) (s : scope.Scopes) (l : Layers)
    (x : Facts) (m : budget.Meter) :
    Keys x bound → Returns (fun p => Keys p.2.2.2.1 bound) (Queue.process q g s l x m) := by
  intro h p run
  exact (kept_processed g q s l x m h.start p run).toKeys

end RustM4.Lookup.Census
