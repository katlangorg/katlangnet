import Proofs.M4.QueueKeys
import Proofs.M4.CycleKeys
import Proofs.M4.MarkerKeys
import Proofs.M4.ObserveKeys

/-! One invariant for the actual table through repeated runs.
Cycle checks on the two auxiliary layers are independent. Of the
three agreement passes only the formation pass writes this table. -/

namespace RustM4.Lookup.Census

open Aeneas.Std katlang_kernel Ownership Access.Root
open katlang_kernel.«structure» katlang_kernel.«structure».solve
open Ownership.Settlement
open Ownership.Settlement.Trace (thread)

variable {base f t : «structure».Facts} {bound : Nat}

private theorem fork {α β γ : Type} {P : β → Prop}
    {call : Result (Facts × γ × α)} {next : Facts × γ × α → Result β} (count : Nat)
    (branch : Returns (fun p => Kept base p.1 count) call)
    (tail : ∀ a, Kept base a.1 count → Returns P (next a)) :
    Returns P (Aeneas.Std.bind call next) :=
  Deferred.combine branch tail

set_option maxHeartbeats 4800000 in
theorem kept_rounds (g : graph.Graph) (count : Usize) :
    ∀ s x l m q, Kept base x bound →
      Returns (fun p => Kept base p.2.1 bound) (solve.run_loop0 g s x l m count q) := by
  apply solve.run_loop0.fixpoint_induct g count
    (motive := fun loop => ∀ s x l m q, Kept base x bound →
      Returns (fun p => Kept base p.2.1 bound) (loop s x l m q))
  · frame_admissible
  · intro loop ih s x l m q h
    dsimp only
    refine thread (kept_processed g _ _ _ _ _) h ?_
    rintro ⟨_,_,_,_,_⟩ current
    repeat' first
      | (apply ih; assumption)
      | (refine thread (kept_cycled (base := base) (bound := bound) g _ _ _ _) ?_ ?_; assumption; rintro ⟨_,_⟩ ok)
      | (refine thread (kept_observed (base := base) (bound := bound) g _ _ _ _) ?_ ?_; assumption; rintro ⟨_,_,_⟩ ok)
      | (refine thread (kept_retained (base := base) (bound := bound) g _ _ _ _) ?_ ?_; assumption; rintro ⟨_,_,_⟩ ok)
      | (refine fork (base := base) bound ?_ ?_ <;> [skip; rintro ⟨_,_,_⟩ ok])
      | root_step

theorem rounds (g : graph.Graph) (count : Usize) :
    ∀ s x l m q, Keys x bound →
      Returns (fun p => Keys p.2.1 bound) (solve.run_loop0 g s x l m count q) := by
  intro s x l m q h p run
  exact (kept_rounds g count s x l m q h.start p run).toKeys

end RustM4.Lookup.Census
