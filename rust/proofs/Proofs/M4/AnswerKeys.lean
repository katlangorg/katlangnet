import Proofs.M4.PostedTrack

/-! Retained open answers extend the answer index independently of
whether the batch ends on a duplicate. -/

namespace RustM4.Lookup.Census

open Aeneas.Std katlang_kernel Ownership Access.Root
open katlang_kernel.«structure»

variable {base f t : «structure».Facts} {bound : Nat}

private theorem keptAnswers :
    ∀ x c i, Kept base x bound →
      Returns (fun p => Kept base p.1 bound) (opens.Facts.keep_loop x c i) := by
  apply opens.Facts.keep_loop.fixpoint_induct
    (motive := fun loop => ∀ x c i, Kept base x bound → Returns (fun p => Kept base p.1 bound) (loop x c i))
  · frame_admissible
  · intro loop ih x c i h p run
    dsimp only at run
    obtain ⟨o,_,run⟩ := returned run
    cases o with
    | none => cases Result.ok_injective run; exact h
    | some a =>
      obtain ⟨⟨_,k⟩,write,run⟩ := returned run
      obtain ⟨_,_,run⟩ := returned run
      obtain ⟨_,_,run⟩ := returned run
      refine ih {x with offers := {x.offers with answers := k}} _ _ ?_ _ run
      exact ⟨⟨h.size,h.candidates,h.absent,h.branches,h.recovered,h.offered,
        h.provided,h.answers.inserted write⟩,
        h.prior.declaring,h.prior.offered,h.prior.recovered,h.prior.candidates,h.prior.branches,
        h.prior.posted,h.prior.listed⟩

theorem Kept.keep {c r} (h : Kept base f bound)
    (run : opens.Facts.keep f c = .ok (t,r)) : Kept base t bound := by
  rw [opens.Facts.keep] at run
  obtain ⟨⟨x,b,v,i,j,w,k,l⟩,step,run⟩ := returned run
  have indexed : Kept base x bound := keptAnswers f c _ h (x,b,v,i,j,w,k,l) step
  change (if (l != 0#usize) = true then Result.ok (x,_) else Result.ok (x,_)) = Result.ok (t,r) at run
  split at run <;> cases Result.ok_injective run <;> exact indexed

theorem Keys.keep {c r} (h : Keys f bound)
    (run : opens.Facts.keep f c = .ok (t,r)) : Keys t bound :=
  (h.start.keep run).toKeys

end RustM4.Lookup.Census
