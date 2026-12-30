import Proofs.M4.RootPromote
import Proofs.M4.EndpointKeys

/-! An open may supply the last missing endpoint of a completed
body. Recovery writes the link before it sets the endpoint. -/

namespace RustM4.Lookup.Census

open Aeneas.Std katlang_kernel Ownership Access.Root
open katlang_kernel.«structure» katlang_kernel.«structure».solve
open Ownership.Settlement
open Ownership.Settlement.Trace (thread)

variable {base f t : «structure».Facts} {bound : Nat}

set_option maxHeartbeats 1300000 in
private theorem recovery (g : graph.Graph) (v v1 i i1 v2 v3 v4 i2 i3 i4 i5 v5 v6) :
    ∀ it x, Kept base x bound → Returns (fun y => Kept base y bound)
      (deferred.Facts.recover_opened_loop it x g v v1 i i1 v2 v3 v4 i2 i3 i4 i5 v5 v6) := by
  apply deferred.Facts.recover_opened_loop.fixpoint_induct g v v1 i i1 v2 v3 v4 i2 i3 i4 i5 v5 v6
    (motive := fun loop => ∀ it x, Kept base x bound → Returns (fun y => Kept base y bound) (loop it x))
  · frame_admissible
  · intro loop ih it x h y run
    dsimp only at run
    obtain ⟨⟨o,j⟩,_,run⟩ := returned run
    cases o with
    | none => cases Result.ok_injective run; exact h
    | some id =>
      obtain ⟨_,_,run⟩ := returned run
      split at run
      · exact ih j x h _ run
      obtain ⟨s,_,run⟩ := returned run
      split at run
      · exact ih j x h _ run
      split at run
      case isFalse => exact ih j x h _ run
      obtain ⟨_,_,run⟩ := returned run
      split at run
      case isFalse => exact ih j x h _ run
      split at run
      · exact ih j x h _ run
      obtain ⟨_,_,run⟩ := returned run
      split at run <;> try exact ih j x h _ run
      split at run
      · exact ih j x h _ run
      obtain ⟨_,_,run⟩ := returned run
      obtain ⟨_,_,run⟩ := returned run
      obtain ⟨⟨_,ok⟩,_,run⟩ := returned run
      cases ok with
      | false => exact ih j x h _ run
      | true =>
        obtain ⟨⟨_,_⟩,write,run⟩ := returned run
        obtain ⟨_,step,run⟩ := returned run
        exact ih j _ ((h.put write _ (by rfl)).endpoint step) _ run

theorem Kept.recover {g s} (h : Kept base f bound)
    (run : deferred.Facts.recover_opened f g s = .ok t) : Kept base t bound := by
  rw [deferred.Facts.recover_opened] at run
  obtain ⟨_,_,run⟩ := returned run
  exact recovery g _ _ _ _ _ _ _ _ _ _ _ _ _ _ _ h _ run

theorem Keys.recover {g s} (h : Keys f bound)
    (run : deferred.Facts.recover_opened f g s = .ok t) : Keys t bound :=
  (h.start.recover run).toKeys

end RustM4.Lookup.Census
