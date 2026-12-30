import Proofs.M4.AgreedKeys

/-! Walk agreement by occurrence. Preserve the state when a
budget check stops the scan immediately after a new observation. -/

namespace RustM4.Lookup.Census

open Aeneas.Std katlang_kernel Ownership Access.Root
open katlang_kernel.«structure» katlang_kernel.«structure».solve
open Ownership.Settlement
open Ownership.Settlement.Trace (thread)

variable {base f t : «structure».Facts} {bound : Nat}

set_option maxHeartbeats 2300000 in
private theorem occurrences (a : agreement.Cover) (g : graph.Graph) (s : scope.Scopes)
    (id : graph.Instance) (formation : Bool) :
    ∀ x m flag i, Kept base x bound →
      Returns (fun p => Kept base p.2.1 bound) (agreement.Cover.apply_loop a g s x id m formation flag i) := by
  apply agreement.Cover.apply_loop.fixpoint_induct a g s id formation
    (motive := fun loop => ∀ x m flag i, Kept base x bound →
      Returns (fun p => Kept base p.2.1 bound) (loop x m flag i))
  · frame_admissible
  · intro loop ih x m flag i h p run
    dsimp only at run
    obtain ⟨_,_,run⟩ := returned run
    obtain ⟨o,_,run⟩ := returned run
    cases o with
    | none => cases Result.ok_injective run; exact h
    | some n =>
      obtain ⟨_,_,run⟩ := returned run
      obtain ⟨_,_,run⟩ := returned run
      obtain ⟨_,_,run⟩ := returned run
      obtain ⟨_,_,run⟩ := returned run
      obtain ⟨e,_,run⟩ := returned run
      obtain ⟨⟨y,_,_,_⟩,read,run⟩ := returned run
      have hy : Kept base y bound := by
        generalize e.term = term at read
        cases term <;> try (cases Result.ok_injective read; exact h)
        obtain ⟨⟨_,_⟩,_,read⟩ := returned read
        obtain ⟨⟨_,_,_⟩,look,read⟩ := returned read
        cases Result.ok_injective read
        split at look
        · obtain ⟨⟨_,_,_⟩,rule,look⟩ := returned look
          obtain ⟨_,_,look⟩ := returned look
          cases Result.ok_injective look
          exact h.rule_out rule
        cases Result.ok_injective look; exact h
      obtain ⟨⟨z,_,_⟩,step,run⟩ := returned run
      have hz : Kept base z bound := by
        split at step
        case isFalse => cases Result.ok_injective step; exact hy
        obtain ⟨_,_,step⟩ := returned step
        split at step
        case isFalse => cases Result.ok_injective step; exact hy
        obtain ⟨_,_,step⟩ := returned step
        split at step
        case isFalse => cases Result.ok_injective step; exact hy
        obtain ⟨⟨_,_,_⟩,edge,step⟩ := returned step
        obtain ⟨_,_,step⟩ := returned step
        cases Result.ok_injective step
        exact hy.edge edge
      obtain ⟨⟨ok,_⟩,_,run⟩ := returned run
      cases ok with
      | false => cases Result.ok_injective run; exact hz
      | true => exact ih _ _ _ _ hz _ run

theorem Kept.apply_cover {a g s id m b c u} (h : Kept base f bound)
    (run : agreement.Cover.apply a g s f id m b = .ok (c,t,u)) : Kept base t bound :=
  occurrences a g s id b f m false _ h (c,t,u) run

theorem Keys.apply_cover {a g s id m b c u} (h : Keys f bound)
    (run : agreement.Cover.apply a g s f id m b = .ok (c,t,u)) : Keys t bound :=
  (h.start.apply_cover run).toKeys

end RustM4.Lookup.Census
